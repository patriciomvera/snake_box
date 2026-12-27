import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s39324 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260753) (lf 8560009910810986151962) (lf 155653)) (node (lf 56628540153895) (lf 8265105209906579554348) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906513093) (lf 1008926171352268890) (lf 15906513093) (lf 15906513093)) (node (lf 57731273498697) (lf 5903597691702104670220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812045835) (lf 3441021) (lf 8560145022098342395936) (lf 1812045835)) (node (lf 1062946280693858444) (lf 8265123228703135580212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 1022425976460066828) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 1044912086343712780) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954846693886673028) (lf 1008908577555300357) (lf 120959567183932) (lf 954846693886673028)) (node (lf 828761849185206420) (lf 123153356161078) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769417) (lf 1022407285701640218) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 999920073085534222) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214813719) (lf 1035953267547095140) (lf 2214813719) (lf 2214813719)) (node (lf 12819308721) (lf 8265105231896812109908) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018337) (lf 1022439173015715888) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 6493947550754970746902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3277145) (lf 999883785980313626) (lf 1335435)) (node (lf 3825606697) (lf 9298167914032467279916) (lf 3825606697) (lf 3825606697)) (node (lf 14966907023) (lf 9372081016405773746266) (lf 14966907023) (lf 14966907023)) (node (lf 909421) (lf 8191020978444014092300) (lf 909421) (lf 909421))) (node (node (lf 774698310208405636) (lf 837764097616855084) (lf 6789194542823244169252) (lf 774698310208405636)) (node (lf 62125695672337) (lf 9298185932829023305780) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771093) (lf 1022425976594284558) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023651) (lf 5903633721598635327502) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 1026937272199315540) (lf 7969930296323065118788) (lf 5972893719)) (node (lf 1515577) (lf 139646433427510) (lf 1515577) (lf 1515577)) (node (lf 1008925627771322520) (lf 1022439171539320858) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 14020088513050675347516) (lf 7674539170375017906196) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228046863) (lf 1144046255808168048) (lf 4228046863) (lf 4228046863)) (node (lf 1613893) (lf 8855446078252865290324) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 124808529051708) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 7969714098252183502870) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3424613) (lf 6125057710773940551712) (lf 122887)) (node (lf 3959775267) (lf 9372080991117006307372) (lf 3959775267) (lf 3959775267)) (node (lf 1712273) (lf 8855473108646722584676) (lf 1712273) (lf 1712273)) (node (lf 137454793015466) (lf 990876589812301836) (lf 137454793015466) (lf 137454793015466))) (node (node (lf 9731956877) (lf 1008905281503756340) (lf 8560081975002093977638) (lf 9731956877)) (node (lf 3691421747) (lf 1026922976333217846) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1022424877485293588) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 7231817309306648477710) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 1026938371845161046) (lf 14564139161) (lf 14564139161)) (node (lf 33539064422427) (lf 963872582892437562) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890978005) (lf 138003474546720) (lf 123709890978005) (lf 123709890978005)) (node (lf 2089213) (lf 738671706776043540) (lf 2089213) (lf 2089213))) (node (node (lf 2617548835) (lf 810742498980167724) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1135023662652391508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 8191183113528157863958) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253511) (lf 3391859) (lf 828750296393383968) (lf 1253511)) (node (lf 33538124849165) (lf 837768494790950964) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839151123) (lf 1144046255204139120) (lf 5839151123) (lf 5839151123)) (node (lf 16980484269) (lf 7231862344203410636812) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 117653515976709) (lf 7969876242132420296752) (lf 14161191059)) (node (lf 31339638579221) (lf 1026938369496236086) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976533143) (lf 82470016352278) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 8560009904213916385294) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 1135026961187028999) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124077) (lf 8486529196882861523002) (lf 4094124077) (lf 4094124077)) (node (lf 8523620447) (lf 1022413883576811558) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 972858889278554132) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 8264979109117012951084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 8855464093750886432854) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 1022439175163199568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 8191291199919214952470) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 792718200839471130) (lf 286739)) (node (lf 88859811120682653817520134) (lf 9298122878036193493036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513037) (lf 8855464095949909688410) (lf 15906513037) (lf 15906513037)) (node (lf 66527500738633) (lf 7674485122781442850828) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3359103) (lf 8560172043696106668064) (lf 11476770955)) (node (lf 11879637135) (lf 981883682867068980) (lf 11879637135) (lf 11879637135)) (node (lf 12544308434414017740820) (lf 1022439170599796748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974947) (lf 8191291194421656813580) (lf 974947) (lf 974947))) (node (node (lf 3691192343) (lf 1080966174076698682) (lf 120960238354492) (lf 3691192343)) (node (lf 1098977826827436180) (lf 1080989262411497526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103972048137830297584074776) (lf 1022418280818081818) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 675621311992741908) (lf 1040507) (lf 1040507))) (node (node (lf 2214780943) (lf 125353252028516) (lf 2214780943) (lf 2214780943)) (node (lf 1564833) (lf 963886876543598676) (lf 1564833) (lf 1564833)) (node (lf 1585320401457315872) (lf 882806688678707256) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326231) (lf 7305604289999667413014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3440987) (lf 990896381961420826) (lf 1597603)) (node (lf 11879653543) (lf 1026915281094344748) (lf 11879653543) (lf 11879653543)) (node (lf 122059750949006) (lf 9298185957018279116896) (lf 122059750949006) (lf 122059750949006)) (node (lf 909411) (lf 6124994649384040972300) (lf 909411) (lf 909411))) (node (node (lf 1171595) (lf 1035922479140667399) (lf 8191147092427720228900) (lf 1171595)) (node (lf 1450157) (lf 9298194940028278063156) (lf 1450157) (lf 1450157)) (node (lf 134704470204565) (lf 1130525561790906382) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056403) (lf 7010438366023221690382) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 116557159006292) (lf 8560262142076933308496) (lf 3825475609)) (node (lf 66524279136281) (lf 8265096210403906191418) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844702937114) (lf 1022407286104293408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1139548161054703836) (lf 8559982885914686996500) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960966120767406094) (lf 1144052852273938437) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 11953940559313576148996) (lf 8486529211176512684116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890896033) (lf 16846127164) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 738672806287671318) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3359079) (lf 6789149504627947126816) (lf 1171591)) (node (lf 12550774955) (lf 1008905279020384308) (lf 12550774955) (lf 12550774955)) (node (lf 16174948497) (lf 9298240002412830916708) (lf 16174948497) (lf 16174948497)) (node (lf 7584194605) (lf 6493974566855176880140) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 1080962875541815348) (lf 936839987327369254) (lf 10805715085)) (node (lf 3959873587) (lf 1135009369000722486) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 1022435872601735188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 8191048001141289992206) (lf 7852433461) (lf 7852433461))) (node (node (lf 745499) (lf 1080981567373705302) (lf 745499) (lf 745499)) (node (lf 94905178115550791936065562) (lf 8412697184591615311930) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103053766869) (lf 1022408385884373028) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072801) (lf 6789149498030877360148) (lf 2072801) (lf 2072801))) (node (node (lf 11476967587) (lf 954857684640120876) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 8412697199984778100822) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280612) (lf 124809335308356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 972859988790181910) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3252619) (lf 8560118000500578123808) (lf 1253509)) (node (lf 97318390292645) (lf 8265096207105371308084) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1022395190134030348) (lf 14698586323) (lf 14698586323)) (node (lf 8523735143) (lf 7010510422517748121612) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 123154362794038) (lf 8191210153817619808312) (lf 12013756563)) (node (lf 33538661720085) (lf 1135024762163740726) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1022424877619511318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8191147080333092323342) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093911067) (lf 1144034160575987719) (lf 4093911067) (lf 4093911067)) (node (lf 68723570810925) (lf 9371972912422530613306) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523604055) (lf 1022431475763118118) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 7674701299961603538964) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565667) (lf 837764096744439852) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 8855473100950141190230) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 124809335472216) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 1044956069896192022) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 828746997858500634) (lf 1138821)) (node (lf 1384489) (lf 8855419034664868462636) (lf 1384489) (lf 1384489)) (node (lf 129757137731780) (lf 8855473103149164445786) (lf 129757137731780) (lf 129757137731780)) (node (lf 132506789388489) (lf 6051198665889813790732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 765696608578928779) (lf 3473791) (lf 8191291205416773091360) (lf 765696608578928779)) (node (lf 12819193999) (lf 8486511179185817124916) (lf 12819193999) (lf 12819193999)) (node (lf 119311307530389) (lf 1022401787338113038) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 1044956069225103372) (lf 679987) (lf 679987))) (node (node (lf 83573018345606) (lf 1135009369000722439) (lf 999917870841004092) (lf 83573018345606)) (node (lf 31339772796951) (lf 1080990361923141686) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441764505) (lf 1022424877887946778) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089211) (lf 990874391325884436) (lf 2089211) (lf 2089211))) (node (node (lf 6375612431) (lf 131950321795184) (lf 6375612431) (lf 6375612431)) (node (lf 1450145) (lf 8412697198885266473044) (lf 1450145) (lf 1450145)) (node (lf 15101321437) (lf 1022435875017654328) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 6125039690877872898070) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3318163) (lf 990900780007997466) (lf 172037)) (node (lf 12416524453) (lf 1035922480349102124) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192721) (lf 9298194964217533874272) (lf 62128917192721) (lf 62128917192721)) (node (lf 811051) (lf 8191029985643268849676) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 1135001672419213317) (lf 8560118002699601379364) (lf 3288473615)) (node (lf 1974449) (lf 9372026952319524274228) (lf 1974449) (lf 1974449)) (node (lf 9002984002601856041108) (lf 1022405086275698708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 7969669057857863204878) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 1135023663390621780) (lf 10805780631) (lf 10805780631)) (node (lf 94300641405253634983526424) (lf 954865383637680186) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610379350171) (lf 124805307662368) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902398014) (lf 720657308266528788) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 810742494550982700) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 9371972926716181774420) (lf 15369543875) (lf 15369543875)) (node (lf 15101272225) (lf 1022431477373730878) (lf 15101272225) (lf 15101272225)) (node (lf 3457325) (lf 7305658333195195957270) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3457387) (lf 7969741125347505913888) (lf 204817)) (node (lf 1400971) (lf 1135006070465806388) (lf 1400971) (lf 1400971)) (node (lf 132506252353737) (lf 9372081021903331885156) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177957) (lf 7231844329804901122060) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 98965107179572) (lf 882802288551755824) (lf 14027071633)) (node (lf 12550840499) (lf 1008922871206674486) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 1044959918052671508) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547861) (lf 720654009731645454) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107127819) (lf 1135024762768031830) (lf 6107127819) (lf 6107127819)) (node (lf 1126004372998078634) (lf 9298140900131284402234) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353237) (lf 1022421580024102948) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 828743699323617300) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 1026915279751790636) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 9371927891819419615318) (lf 1646665) (lf 1646665)) (node (lf 134705812644005) (lf 1022435875957178438) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309881) (lf 7305766419586253045782) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3449251) (lf 972865486348320800) (lf 1384593)) (node (lf 130304007577765) (lf 9298113875234985246772) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 1022405085738827788) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 990888684440387596) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5704425491) (lf 131950321729590) (lf 120959030247484) (lf 5704425491)) (node (lf 93091568025196665124454420) (lf 1035947767908483126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1022435872735952918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 936826793187835918) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214764557) (lf 1035951066443415559) (lf 2214764557) (lf 2214764557)) (node (lf 4228341815) (lf 9371981919621785370682) (lf 4228341815) (lf 4228341815)) (node (lf 15101321431) (lf 138000520937520) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 990906277163565076) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 8043735273822407524396) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 9298239994716249522262) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 1044959922616074328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 720660606801412122) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 882790193923850266) (lf 1138823)) (node (lf 7046766631) (lf 8412724198492798189612) (lf 7046766631) (lf 7046766631)) (node (lf 129757137633420) (lf 9298239996915272777818) (lf 129757137633420) (lf 129757137633420)) (node (lf 8855486620552901755048) (lf 7010429357724455305228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95117487743115) (lf 125353386082309) (lf 8560262115688654241824) (lf 95117487743115)) (node (lf 104465417191566) (lf 9371954894725486215220) (lf 104465417191566) (lf 104465417191566)) (node (lf 134705007239381) (lf 1022413881966198798) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007267) (lf 7010429358823966933006) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 981901273039798279) (lf 7969930293024530235454) (lf 1253401)) (node (lf 34638307581975) (lf 131949449314358) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265118743802991411352) (lf 1022435873004388378) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1711436586065756268) (lf 6789095454835348815892) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6375563287) (lf 1135039055815114759) (lf 6375563287) (lf 6375563287)) (node (lf 5570601027) (lf 9298140914424935563348) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179297) (lf 124807320944700) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490079) (lf 7010483406417541988374) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3490145) (lf 8191327230915257237530) (lf 1220741)) (node (lf 15637881001) (lf 9298239971626505338924) (lf 15637881001) (lf 15637881001)) (node (lf 12396716473473078722576) (lf 9372026976508780085344) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056429) (lf 693631312455745548) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 837768495663366196) (lf 999889283538452516) (lf 5435957261)) (node (lf 132503030833297) (lf 954865381221548086) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587207) (lf 1022418280415428628) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131109) (lf 5903651735997144842254) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 981902375437156438) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 8265105217603160948794) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029675162) (lf 1022425977802244128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783935) (lf 7969714097152671875092) (lf 17114783935) (lf 17114783935))) (node (node (lf 6509830161) (lf 8264952087519248678956) (lf 6509830161) (lf 6509830161)) (node (lf 8412670170696942895236) (lf 9371981933915436531796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843875) (lf 124809335259198) (lf 843875) (lf 843875)) (node (lf 3260721) (lf 990888685111476246) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598041) (lf 3441009) (lf 7674638256163890004000) (lf 598041)) (node (lf 26941055131685) (lf 8264979113515059462196) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1135033558257041510) (lf 6107603027) (lf 6107603027)) (node (lf 16980484325) (lf 8191075021639542636556) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422773267) (lf 1144013270325116980) (lf 120958090706992) (lf 3422773267)) (node (lf 12550824083) (lf 1135023662652096566) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1130491477466808342) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 7674566188674247294990) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 1026940570868416602) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 8855446063959214129210) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 1022435873675477028) (lf 69825498701915) (lf 69825498701915)) (node (lf 3449251) (lf 8191183112428646236180) (lf 3449251) (lf 3449251))) (node (node (lf 29140078338083) (lf 1135001672419295276) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047028807) (lf 1008923972329013334) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 1022435876628267088) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473723) (lf 8191210135125922136086) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646761) (lf 3219847) (lf 7674701306558673305632) (lf 1646761)) (node (lf 1062946280693907620) (lf 8855401024664405458996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 1022418279878557708) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 936825693676208140) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516071190675) (lf 138546787041287) (lf 972885277557686332) (lf 99516071190675)) (node (lf 101716973625493) (lf 1144034160575987766) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 1130525562327777302) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 7674701296663068655630) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1279039888104259596) (lf 123154362990688) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1564859) (lf 1135009369001230394) (lf 1564859) (lf 1564859)) (node (lf 17114587351) (lf 1022431476434206768) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 999920073488187412) (lf 3227925) (lf 3227925))) (node (node (lf 8412526040113556504708) (lf 954857687056285740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 9372081014206750490710) (lf 15638143177) (lf 15638143177)) (node (lf 1108012517094375590) (lf 127558584336488) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342663) (lf 7674566195271317061658) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 6789149501329412243482) (lf 548869)) (node (lf 56628540137507) (lf 8412679162496524402732) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027366541) (lf 9298167939321234718810) (lf 14027366541) (lf 14027366541)) (node (lf 66528037642343) (lf 6493893502061884063756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033385995) (lf 3473789) (lf 7305793446681575456800) (lf 5033385995)) (node (lf 11879669927) (lf 8412697181293080428596) (lf 11879669927) (lf 11879669927)) (node (lf 12544308436063486623812) (lf 1022431474018287628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974965) (lf 990896381021896716) (lf 974965) (lf 974965))) (node (node (lf 954862087049461892) (lf 1008908580038639674) (lf 999907975236206652) (lf 954862087049461892)) (node (lf 1098979476296319140) (lf 1135030259721961526) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769369) (lf 1022408385213284378) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466033208) (lf 8560289127390813863950) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214813711) (lf 1035953267681312868) (lf 2214813711) (lf 2214813711)) (node (lf 12819308705) (lf 8412679184486756958292) (lf 12819308705) (lf 12819308705)) (node (lf 53332689952801) (lf 1044959919931719728) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 693636810013884438) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3342681) (lf 1044919782925107226) (lf 1597579)) (node (lf 7046832169) (lf 9371954890327439704108) (lf 7046832169) (lf 7046832169)) (node (lf 14899871942) (lf 8486529217773582450784) (lf 14899871942) (lf 14899871942)) (node (lf 893027) (lf 8559955859918876213260) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 954857687928700972) (lf 792723698397610020) (lf 1171471)) (node (lf 1369121227708629008) (lf 9371972909123995729972) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134705007206597) (lf 1022431474152505358) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023635) (lf 6493929531958414721038) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 1080980466318344197) (lf 8560226106682844512324) (lf 2214797333)) (node (lf 31339772813353) (lf 1144052852273938486) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 1130525562596212762) (lf 1794139) (lf 1794139)) (node (lf 1711436585663037500) (lf 7969687075554907602964) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 6375530511) (lf 138546787581957) (lf 6375530511) (lf 6375530511)) (node (lf 55531042021443) (lf 1008922872817385556) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305049) (lf 118753900298300) (lf 15101305049) (lf 15101305049)) (node (lf 3260709) (lf 990879889018322966) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3457381) (lf 6789140497428692369440) (lf 188423)) (node (lf 3959775243) (lf 837768490630168628) (lf 3959775243) (lf 3959775243)) (node (lf 15101206729) (lf 9298194966416557129828) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 8191048000041778364428) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 1026919680013271092) (lf 828753594928267302) (lf 10805715087)) (node (lf 3959857203) (lf 1035930175722176566) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1022425976996937748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566517) (lf 7305604285601620901902) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161576596) (lf 1035945570965700694) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665770) (lf 9298122885732774887482) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 1022439171941974048) (lf 15101305051) (lf 15101305051)) (node (lf 2089201) (lf 7010501419716539875348) (lf 2089201) (lf 2089201))) (node (node (lf 2885984291) (lf 9297969755648862617644) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504451858438) (lf 1144030862041350228) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1876069) (lf 1022425980218163268) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 855766396733718550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3424627) (lf 7231952427191074488352) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 9297996781644673400884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586627) (lf 9372081028500401651824) (lf 6107586627) (lf 6107586627)) (node (lf 1941677) (lf 7969732107153134878732) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 117656670355510) (lf 855785088431390776) (lf 10403111059)) (node (lf 33538930286629) (lf 1035945568885194806) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 124804636573718) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 747675607495917582) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 1135026961925505114) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 8855464078357723643962) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 1022418281623388198) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 120956211658772) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 8412553061706957799468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 1026938370838528086) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 1130525566220091472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 990910675344359446) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 7010555466210603302938) (lf 548883)) (node (lf 10847144912192706764806) (lf 8265123224305089069100) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15906611397) (lf 1026940569861783642) (lf 15906611397) (lf 15906611397)) (node (lf 66527500738601) (lf 8190993956846249820172) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3383707) (lf 8560181050895361425440) (lf 10403045515)) (node (lf 12819243151) (lf 9298140896832749518900) (lf 12819243151) (lf 12819243151)) (node (lf 12544308436063486509076) (lf 1044959917515800588) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974931) (lf 8560226075896518934540) (lf 974931) (lf 974931))) (node (node (lf 5838921751) (lf 102263507845178) (lf 999913472794427452) (lf 5838921751)) (node (lf 1098979476296204436) (lf 125352379449398) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103972048137830297449857048) (lf 124804905009178) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007707) (lf 7010438369321756573716) (lf 1007707) (lf 1007707))) (node (node (lf 4228128791) (lf 1135032459349426276) (lf 4228128791) (lf 4228128791)) (node (lf 12416589985) (lf 9298122900026426048596) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457250336) (lf 1022424879901212728) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375389) (lf 7674539171474529533974) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 8191210137324945391642) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 9298185928430976794668) (lf 12416524455) (lf 12416524455)) (node (lf 14899789966) (lf 9371972933313251541088) (lf 14899789966) (lf 14899789966)) (node (lf 909387) (lf 675616913946230796) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 1080958476085460999) (lf 8560081973902582349860) (lf 1187857)) (node (lf 16174686381) (lf 9371981916323250487348) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 1044959917650018318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056371) (lf 7231799294908138962958) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 1135023662652096517) (lf 999920077514719312) (lf 5972959257)) (node (lf 66524279119913) (lf 8412670162993851039802) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765696388194831515674) (lf 1022408385615937568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 6051252713483388846100) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844508694) (lf 1144052852743716988) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 97926681115941660810297348) (lf 8855464092651374805076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 124809468690492) (lf 15101304993) (lf 15101304993)) (node (lf 3227943) (lf 990882088041611286) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3408231) (lf 747685503100567584) (lf 1237127)) (node (lf 11611234443) (lf 1026919677798301748) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 9372026978707803340900) (lf 16174948553) (lf 16174948553)) (node (lf 8389501029) (lf 6789122472035066576908) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 98964099989509) (lf 828759092486406192) (lf 11879456909)) (node (lf 3959840803) (lf 1144016568389681206) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 124809334915092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 6051252710184853962766) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644171) (lf 117655797940229) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124557991190806554) (lf 8486484160886587736122) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 1022413883442593828) (lf 16980353243) (lf 16980353243)) (node (lf 1974497) (lf 747678906030800916) (lf 1974497) (lf 1974497))) (node (node (lf 12013838499) (lf 963864884029079596) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8855419057754612645974) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 1022439174357893188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 120956345876502) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384581) (lf 3375481) (lf 855771894291857440) (lf 1384581)) (node (lf 97318390292621) (lf 8412670159695316156468) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1022398488668962828) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 792710504258076684) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 125351036895237) (lf 882809985133166652) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1144031961552699446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1022425977131155478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 828740400788733966) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111373) (lf 1144034161180262490) (lf 1812111373) (lf 1812111373)) (node (lf 8389107765) (lf 8855473085556978401338) (lf 8389107765) (lf 8389107765)) (node (lf 123710025195735) (lf 124809335062566) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195149) (lf 990896381558767636) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436579) (lf 9297996777246626889772) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 9298194958719975735382) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 999917871176597592) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293509) (lf 8560289131788860375062) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 990893083426488346) (lf 1204357)) (node (lf 2751782949) (lf 981879284820557868) (lf 2751782949) (lf 2751782949)) (node (lf 120960239304844) (lf 9298194960918998990938) (lf 120960239304844) (lf 120960239304844)) (node (lf 132506789388457) (lf 6493920523659648335884) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3506559) (lf 8560226086891635212320) (lf 1155085)) (node (lf 12819161231) (lf 8855446060660679245876) (lf 12819161231) (lf 12819161231)) (node (lf 121510330785941) (lf 1130488178395004942) (lf 121510330785941) (lf 121510330785941)) (node (lf 111830139851395718072385586) (lf 5534689832924518449166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 1144016568860000314) (lf 122060555403324) (lf 963853893275631750)) (node (lf 34638441930791) (lf 126451891093558) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509769) (lf 1022425977399590938) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 8191029990041315360788) (lf 2056411) (lf 2056411))) (node (node (lf 6375858209) (lf 131950456012912) (lf 6375858209) (lf 6375858209)) (node (lf 104465954111648) (lf 8486484175180238897236) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212065) (lf 124809335210040) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359007) (lf 6493974572352735019030) (lf 3359007) (lf 3359007)))) (node (node (node (lf 303109) (lf 3375457) (lf 990906277566218266) (lf 303109)) (node (lf 15637749925) (lf 9298194935630231552044) (lf 15637749925) (lf 15637749925)) (node (lf 1513262256791027728) (lf 9371981940512506298464) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 614443) (lf 5903651734897633214476) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 855774093315112996) (lf 5435957263)) (node (lf 11879686313) (lf 1135006070466347060) (lf 11879686313) (lf 11879686313)) (node (lf 9003002017000365523092) (lf 1022407285298987028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056518695862450) (lf 990874390923231246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 1144030862041055237) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9298113878533520130106) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733439131) (lf 137999447195680) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544365527102) (lf 7010483405318030360596) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 270361) (lf 6862999537914772619308) (lf 270361) (lf 270361)) (node (lf 125908377182403) (lf 8855473099850629562452) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 972881979761164350) (lf 15101206689) (lf 15101206689)) (node (lf 3522861) (lf 990883187553255446) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335889) (lf 3285391) (lf 8560036935707285307424) (lf 335889)) (node (lf 12550758563) (lf 1144013269854765108) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353681) (lf 1080990362460094566) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517101) (lf 7674566187574735667212) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 1135006070465789957) (lf 891809487940714544) (lf 14027202705)) (node (lf 12148170915) (lf 1026937269984591926) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1022401787874983958) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 7010483402019495477262) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 1144031961552699397) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078618) (lf 9371927876426256826426) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520916) (lf 1022424878559035428) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3227907) (lf 7010591491709087449108) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 1035922479140749356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 8412724221582542372950) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 124809335324742) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 7674701301061115166742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3473785) (lf 120957016965152) (lf 1646737)) (node (lf 130304007577741) (lf 9371900851529957670964) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 1022407284762116108) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 8191147079233580695564) (lf 16175177961) (lf 16175177961))) (node (node (lf 5704458261) (lf 131948911968263) (lf 999903577189630012) (lf 5704458261)) (node (lf 101716973740197) (lf 1080983764853276726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 124809334931478) (lf 1777753) (lf 1777753)) (node (lf 139654554501334) (lf 120955809005582) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 4093911061) (lf 1080987063388209157) (lf 4093911061) (lf 4093911061)) (node (lf 69823216705591) (lf 1080966173204283450) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 1022421580829409328) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 8191291198819703324692) (lf 3293455) (lf 3293455))) (node (node (lf 6641602578041397330052) (lf 8265096202707324796972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 9372026971011221946454) (lf 15638012101) (lf 15638012101)) (node (lf 1108013067185963206) (lf 122060555444318) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3227975) (lf 7010483408616565243930) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 936833390257602586) (lf 1204359)) (node (lf 3288670245) (lf 8486511174787770613804) (lf 3288670245) (lf 3288670245)) (node (lf 14966988999) (lf 9372026973210245202010) (lf 14966988999) (lf 14966988999)) (node (lf 1049465172316979368) (lf 7231790286609372577804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731940491) (lf 126452897726469) (lf 999920074293493792) (lf 9731940491)) (node (lf 104465417158798) (lf 8486529193584326639668) (lf 104465417158798) (lf 104465417158798)) (node (lf 121510599237781) (lf 1022418280012775438) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007251) (lf 990873291411587086) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 981901276059746388) (lf 990910678028714046) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 1135039055815114806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905638552) (lf 1130522264061280282) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 14020088513050675347516) (lf 693635710502256660) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228079631) (lf 1144046255204073477) (lf 4228079631) (lf 4228079631)) (node (lf 13356277955) (lf 9371927890719907987540) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 138001460478012) (lf 15101321425) (lf 15101321425)) (node (lf 3522847) (lf 7231844335302459260950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1351813) (lf 3514795) (lf 999920073890840602) (lf 1351813)) (node (lf 8560118009301034123428) (lf 9372026947921477763116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712329) (lf 1135030259722158176) (lf 1712329) (lf 1712329)) (node (lf 1941675) (lf 7010456379322219577356) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 954862085975212084) (lf 1044925280483246116) (lf 3288604689)) (node (lf 16174686377) (lf 963872580610506806) (lf 16174686377) (lf 16174686377)) (node (lf 52232775721031) (lf 81370504724500) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131093) (lf 6493947546356924235790) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877013) (lf 1008923970718318597) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 8412679170193105797178) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051418) (lf 1022431475360464928) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 17114587327) (lf 990879888884105236) (lf 17114587327) (lf 17114587327))) (node (node (lf 15100813457) (lf 8412526040109193527340) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1080980466855444564) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 138003474792510) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 8191147084731138834454) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3457393) (lf 990888685782564896) (lf 598057)) (node (lf 33538393350181) (lf 8412553066105004310580) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933443) (lf 1144040757646000230) (lf 5704933443) (lf 5704933443)) (node (lf 1941733) (lf 8560009903114404757516) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 1144013269854748679) (lf 999895880608219184) (lf 10134659219)) (node (lf 837768498751226002) (lf 1144030862041055286) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976631495) (lf 1022408384944848918) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 7969714093854136991758) (lf 8523817079) (lf 8523817079))) (node (node (lf 119857170497674) (lf 119855693889626) (lf 119857170497674) (lf 119857170497674)) (node (lf 33539064504365) (lf 1008908579166224442) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338139) (lf 124809335046180) (lf 6510338139) (lf 6510338139)) (node (lf 3514795) (lf 855765297222090772) (lf 3514795) (lf 3514795))) (node (node (lf 55528357437477) (lf 1144008871808253996) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416069) (lf 9298167937122211463254) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 1130522267685158992) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506491) (lf 8560145016600784257046) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7379454317793767374980) (lf 3375485) (lf 7969849211738563002400) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 963869284357554228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972369477) (lf 124803965485068) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175145137) (lf 972854491232043020) (lf 16175145137) (lf 16175145137))) (node (node (lf 117110136283283) (lf 139646903238710) (lf 1044942872669356092) (lf 117110136283283)) (node (lf 134702591025317) (lf 1026943867054456886) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769429) (lf 1044959918186889238) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 990896381156114446) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1279055281669750804) (lf 1135030260326170720) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 17114325179) (lf 1144016568390189114) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465621479638) (lf 972874283179769904) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 1044956069761974292) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855876) (lf 9298113870836938735660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521091) (lf 8412724223781565628506) (lf 6107521091) (lf 6107521091)) (node (lf 1908841) (lf 1044959923018727518) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 7969714100451206758426) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286727) (lf 3342673) (lf 7010510430214329516058) (lf 286727)) (node (lf 10846928731713944436742) (lf 8855401020266358947884) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15906611409) (lf 9371954915616207143002) (lf 15906611409) (lf 15906611409)) (node (lf 66527500754985) (lf 639588116927201292) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3506557) (lf 7674728328156437577760) (lf 9597722763)) (node (lf 11879669903) (lf 8486484157588052852788) (lf 11879669903) (lf 11879669903)) (node (lf 12544308436063486623764) (lf 1022435872064864268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958547) (lf 8191210129628363997196) (lf 958547) (lf 958547))) (node (node (lf 954862087250813060) (lf 1008908577555300359) (lf 1044943972181000252) (lf 954862087250813060)) (node (lf 1098979476296319124) (lf 1144037459110920246) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103971162662587912732344344) (lf 1022413882771505178) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496542763149099064) (lf 5903633724897170210836) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4228128795) (lf 1080989263820882020) (lf 4228128795) (lf 4228128795)) (node (lf 1564857) (lf 8486466160781729382484) (lf 1564857) (lf 1564857)) (node (lf 53332287299617) (lf 124806918275128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 7010456384819777716246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7674701303260138422298) (lf 1335443)) (node (lf 7046897705) (lf 8486529189186280128556) (lf 7046897705) (lf 7046897705)) (node (lf 13960265870) (lf 8855464099248444571744) (lf 13960265870) (lf 13960265870)) (node (lf 893003) (lf 5682272791614206427148) (lf 893003) (lf 893003))) (node (node (lf 1215980696489771014) (lf 981879285692973100) (lf 7010555471708161441828) (lf 1215980696489771014)) (node (lf 1369155862660448272) (lf 8855473082258443518004) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510330671253) (lf 1022435872199081998) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 6789077437138304417806) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 1080980467727859796) (lf 8560262135479863541828) (lf 3825410069)) (node (lf 66524279136309) (lf 7896161328929044070458) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002698) (lf 1044959918455324698) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980549853) (lf 990876590349172756) (lf 16980549853) (lf 16980549853))) (node (node (lf 6375858199) (lf 138547391594616) (lf 6375858199) (lf 6375858199)) (node (lf 55531042054213) (lf 9298167936022699835476) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 124809065988156) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309861) (lf 8191075027137100775446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3506533) (lf 738678303845810208) (lf 319495)) (node (lf 1417387) (lf 954862082686631988) (lf 1417387) (lf 1417387)) (node (lf 16174948553) (lf 9371981942711529554020) (lf 16174948553) (lf 16174948553)) (node (lf 7584194661) (lf 8559982881516640485388) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 1026919677798285319) (lf 8560118003799113007142) (lf 11879456911)) (node (lf 3557187619) (lf 1080966172666970166) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1022431474555158548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564565) (lf 7674539167076483022862) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9371909862027747311674) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 1130525562998865952) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089185) (lf 7231862348601457147924) (lf 2089185) (lf 2089185))) (node (node (lf 3422855203) (lf 9371756731943835041836) (lf 3422855203) (lf 3422855203)) (node (lf 14430052551) (lf 9372081013107238862932) (lf 14430052551) (lf 14430052551)) (node (lf 57731139018789) (lf 1022431477776384068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 891795194289553430) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646727) (lf 3506547) (lf 7969822190140798730272) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 9371783757939645825076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107586579) (lf 1144052852273938552) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 8191093036038052151308) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 119855693643830) (lf 999900278654730296) (lf 12013723795)) (node (lf 33538930286613) (lf 1080981565829988406) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1022421579084578838) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 792711603769704462) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813717) (lf 1144034160575987717) (lf 2214813717) (lf 2214813717)) (node (lf 8389107771) (lf 1026922977675739194) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 124805710315558) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 999880487445430292) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414894044227608580) (lf 8486340038001930223660) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047159881) (lf 9298185951520720978006) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 1044959922079203408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 8191327228716233981974) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 990888685379911706) (lf 548899)) (node (lf 15503515811) (lf 8412697176895033917484) (lf 15503515811) (lf 15503515811)) (node (lf 14832672909) (lf 9298185953719744233562) (lf 14832672909) (lf 14832672909)) (node (lf 132506789404901) (lf 5682263784414951669772) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3408255) (lf 7969930276531855818784) (lf 11476787339)) (node (lf 12819194023) (lf 9371927873127721943092) (lf 12819194023) (lf 12819194023)) (node (lf 121510599237843) (lf 1022398488803180558) (lf 121510599237843) (lf 121510599237843)) (node (lf 974899) (lf 8560262104693537964044) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 1135009369000722437) (lf 1044949469739221052) (lf 84023517546404981246148614)) (node (lf 34638441930803) (lf 1135032458745249846) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509781) (lf 137999044542490) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007675) (lf 7674521155976508391444) (lf 1007675) (lf 1007675))) (node (node (lf 6375612439) (lf 1144040758115811430) (lf 6375612439) (lf 6375612439)) (node (lf 1515697) (lf 9371909876321398472788) (lf 1515697) (lf 1515697)) (node (lf 1585320401054597152) (lf 1022431476971077688) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391773) (lf 990876590483390486) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3490139) (lf 990899680496353306) (lf 1089541)) (node (lf 15637749927) (lf 9371972904725949218860) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 8855473106447699329120) (lf 1712209) (lf 1712209)) (node (lf 909355) (lf 7010438364923710062604) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 94566926450732) (lf 828752495416639524) (lf 1140973581)) (node (lf 1450153) (lf 1080962874669400116) (lf 1450153) (lf 1450153)) (node (lf 8117540287063797563540) (lf 1022399588717477908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1859795) (lf 7305586271203111387150) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 1135023663256404052) (lf 999920078051590232) (lf 5973155865)) (node (lf 66524279119897) (lf 8486457139288823463994) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825607806998102042) (lf 1022413883174158368) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 6493974571253223391252) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613844508686) (lf 1144052852273938439) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 11953940565910847266820) (lf 1026937271326900308) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101272273) (lf 138003608223804) (lf 15101272273) (lf 15101272273)) (node (lf 3309863) (lf 8191093041535610290198) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3424615) (lf 7010510433512864399392) (lf 1368199)) (node (lf 1400995) (lf 1080962874132054068) (lf 1400995) (lf 1400995)) (node (lf 16175079633) (lf 1135032458745413732) (lf 16175079633) (lf 16175079633)) (node (lf 7315693613) (lf 720652910220017676) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 98964972961844) (lf 8560118009296671146032) (lf 14026940557)) (node (lf 3959840787) (lf 963886874261880886) (lf 3959840787) (lf 3959840787)) (node (lf 122610110882003) (lf 138003474448404) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549845) (lf 6493974567954688507918) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107389979) (lf 117656670634070) (lf 6107389979) (lf 6107389979)) (node (lf 105015911276699) (lf 8855419042361449857082) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 1022418281489170468) (lf 15101305045) (lf 15101305045)) (node (lf 139654890127584) (lf 792714902304587796) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 11476983971) (lf 981879282806997036) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 981902374564741206) (lf 15503909063) (lf 15503909063)) (node (lf 130307766132901) (lf 1044959921273897028) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227961) (lf 999881586957058070) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646725) (lf 3408249) (lf 882793492458733600) (lf 1646725)) (node (lf 95119232770189) (lf 8855392017465150701620) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1022399588180606988) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 7010555458514021908492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 125353251864630) (lf 936853181466918972) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1008926169741606966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1022431474689376278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 8191183109130111352846) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093861909) (lf 1026943867054456837) (lf 4093861909) (lf 4093861909)) (node (lf 8389107757) (lf 1035930176930496570) (lf 8389107757) (lf 8389107757)) (node (lf 15101321435) (lf 1044959919260631078) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 8191210134026410508308) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 9371783753541599313964) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 9371981935014948159574) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 1022439175700070488) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 6493974574551758274586) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8191183115727181119514) (lf 1335429)) (node (lf 3288670247) (lf 9298140892434703007788) (lf 3288670247) (lf 3288670247)) (node (lf 129756332327052) (lf 9371981937213971415130) (lf 129756332327052) (lf 129756332327052)) (node (lf 1080992019110461640) (lf 6789068428839538032652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3020038157) (lf 3539327) (lf 990910676015448096) (lf 3020038157)) (node (lf 104465417191590) (lf 1008905280631341108) (lf 104465417191590) (lf 104465417191590)) (node (lf 117112149942421) (lf 1022405085873045518) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 117657945956486) (lf 981901273039798277) (lf 127558113624124) (lf 117657945956486)) (node (lf 34638441930775) (lf 1135033558256894006) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509721) (lf 1022431474957811738) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 5903651739295679725588) (lf 2056379) (lf 2056379))) (node (node (lf 1812127759) (lf 1135039055815114757) (lf 1812127759) (lf 1812127759)) (node (lf 4765294659) (lf 8855419056655101018196) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1022439173552586808) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408159) (lf 6789122477532624715798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 565253) (lf 3408225) (lf 8191291202118238208026) (lf 565253)) (node (lf 12416589993) (lf 9371981911925203976236) (lf 12416589993) (lf 12416589993)) (node (lf 1513271052884049936) (lf 1080987063925211232) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 109412288176133264657432618) (lf 6493947545257412608012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 1144008871808172039) (lf 936838887815741476) (lf 2214731789)) (node (lf 11879686289) (lf 1144013269855305780) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834291348) (lf 1022408384810631188) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 8191029986742780477454) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 1144030862511161428) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 9371900854828492554298) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1022421579755667488) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 7231844334202947633172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 270353) (lf 7822230229749414133804) (lf 270353) (lf 270353)) (node (lf 14295834821) (lf 1035944470581657684) (lf 14295834821) (lf 14295834821)) (node (lf 8302034753247350751392) (lf 1022435875420307518) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211569) (lf 8191102048734865047574) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598033) (lf 3375473) (lf 6789194540624220913696) (lf 598033)) (node (lf 12550758539) (lf 7896044232040197341236) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 9298240003512342544486) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 7969714092754625363980) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 1135006071070359604) (lf 936845484885508144) (lf 1204243)) (node (lf 12148170899) (lf 1080980466318344246) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1130488178931875862) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 7231844330904412749838) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073868947) (lf 1144031961552699399) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004372998013082) (lf 8412724206189379584058) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1022425978070679588) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 7969822183543728963604) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1080958476085542956) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 8486511197877514797142) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 1022439174492110918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 7969849206241004863510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384601) (lf 3506553) (lf 999887084515196960) (lf 1384601)) (node (lf 130303739076749) (lf 8043744285419708792884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1022408384273760268) (lf 14698569923) (lf 14698569923)) (node (lf 16175177937) (lf 828739301277106188) (lf 16175177937) (lf 16175177937))) (node (node (lf 5704687637) (lf 8926462006) (lf 1044939574134423612) (lf 5704687637)) (node (lf 101716973740181) (lf 119854821228598) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 138003474464790) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295481) (lf 999877188910546958) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 4093911053) (lf 1080987063388209159) (lf 4093911053) (lf 4093911053)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 1022424879364341808) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178773) (lf 8560226080294565445652) (lf 3178773) (lf 3178773))) (node (node (lf 8412490009117514285188) (lf 8412670155297269645356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1135024762164019286) (lf 14564335817) (lf 14564335817)) (node (lf 1108013067185963174) (lf 124809469722718) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3260743) (lf 7231844337501482516506) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 972862187813437466) (lf 1597575)) (node (lf 3825541157) (lf 8855446056262632734764) (lf 3825541157) (lf 3825541157)) (node (lf 14027382927) (lf 1135026961187274842) (lf 14027382927) (lf 14027382927)) (node (lf 1080992019110232232) (lf 7674512144379207122956) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11610988683) (lf 810742499852582956) (lf 1044956070567280672) (lf 11610988683)) (node (lf 104465014505614) (lf 8855464075059188760628) (lf 104465014505614) (lf 104465014505614)) (node (lf 134704738771141) (lf 124804099702798) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007219) (lf 8191020979543525720078) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 1008922873689800788) (lf 999920076306759742) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 1144046255204073526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 977398781112287384) (lf 124809334964250) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1711436586065756220) (lf 7010456383720266088468) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 6375563279) (lf 1144046255673950320) (lf 6375563279) (lf 6375563279)) (node (lf 14161600707) (lf 8412724220483030745172) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 124807723647036) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178789) (lf 7305631311597431685142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3375461) (lf 1044956070164627482) (lf 1613957)) (node (lf 1400875) (lf 1135001672419835948) (lf 1400875) (lf 1400875)) (node (lf 1843409) (lf 1144037459111116896) (lf 1843409) (lf 1843409)) (node (lf 1859755) (lf 7674539165976971395084) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 963869285229969460) (lf 6789194543922755797030) (lf 5436088337)) (node (lf 16174686353) (lf 981886979388424246) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 124804502355988) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131061) (lf 693632411967373326) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 1008923970718318599) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 8486466146488078221370) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020867820241050) (lf 1022435873407041568) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204310257855) (lf 8191075026037589147668) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 123156108083344) (lf 8486313016404165951532) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027664485213765386246) (lf 9298239993616737894484) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892579) (lf 1022439173955239998) (lf 1892579) (lf 1892579)) (node (lf 3277107) (lf 828744798835245078) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 8191147090228696973344) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 8486340042399976734772) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 9372081023002843512934) (lf 5704933395) (lf 5704933395)) (node (lf 15906676909) (lf 738667308729532428) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 102263507337270) (lf 1044931877553012784) (lf 10403094675)) (node (lf 1482805) (lf 981902372551442486) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1022413882503069718) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 990879888481452046) (lf 8121147495) (lf 8121147495))) (node (node (lf 119859250946194) (lf 1135026961187028997) (lf 119859250946194) (lf 119859250946194)) (node (lf 4094124085) (lf 9298167921729048674362) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 1022439172210409508) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 882786895388966932) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 7822257251347178405932) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 9371954913417183887446) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 124809335406672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 8191246163922941165590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3391869) (lf 990896382364074016) (lf 1138699)) (node (lf 1062946280693907596) (lf 9298122882434240004148) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 1022421578413490188) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 120955674787852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136316053) (lf 954865384510095418) (lf 936857579513495612) (lf 117110136316053)) (node (lf 134702591025301) (lf 1035951066443415606) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865737) (lf 1022405086678351898) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 8191210130727875624974) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1279055281669750796) (lf 1144037459110920197) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 2089151) (lf 9372080998813587701818) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 1022435874480783408) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 5903651740395191353366) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 9371900847131911159852) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 8486511200076538052698) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243941) (lf 5460875833932270125068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211601) (lf 990879889286758426) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548875) (lf 3375445) (lf 990883187821690906) (lf 548875)) (node (lf 10847144904496058220550) (lf 963864886311043116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832771213) (lf 8486529214475047567450) (lf 14832771213) (lf 14832771213)) (node (lf 66528037642341) (lf 7010402336126691033100) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3539325) (lf 7969876233336327274528) (lf 10403029131)) (node (lf 12819243175) (lf 8855419039062914973748) (lf 12819243175) (lf 12819243175)) (node (lf 102762974708232082422267924) (lf 124809334849548) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958515) (lf 990906276626694156) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1026922978548154426) (lf 972891874627551292) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1035953265466703926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048106303450790821912) (lf 1130500273828397082) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 6375612443) (lf 125352379449349) (lf 6375612443) (lf 6375612443)) (node (lf 1564849) (lf 8855401042256591503444) (lf 1564849) (lf 1564849)) (node (lf 1585320401457315920) (lf 1022421581366280248) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293463) (lf 7231817313704694988822) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3391835) (lf 7969849208440028119066) (lf 1597587)) (node (lf 11342766245) (lf 8855464070661142249516) (lf 11342766245) (lf 11342766245)) (node (lf 14899871886) (lf 1026943868396666976) (lf 14899871886) (lf 14899871886)) (node (lf 892971) (lf 5903633720499123699724) (lf 892971) (lf 892971))) (node (node (lf 1187983) (lf 1026915281966759980) (lf 7969786163542802956324) (lf 1187983)) (node (lf 11216124826914660876304) (lf 1035926878395613236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134705007206549) (lf 124809334865934) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056419) (lf 675618013457858574) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1080980466318344199) (lf 990910679236673616) (lf 5972893717)) (node (lf 66524279136297) (lf 8043735281518988918842) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844703002650) (lf 1130531060154433562) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980484317) (lf 8191048004439824875540) (lf 16980484317) (lf 16980484317))) (node (node (lf 6375858191) (lf 139646903238776) (lf 6375858191) (lf 6375858191)) (node (lf 11953868501719538221060) (lf 9371954912317672259668) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101305041) (lf 15235514428) (lf 15101305041) (lf 15101305041)) (node (lf 3326245) (lf 8560009908611962896406) (lf 3326245) (lf 3326245)))) (node (node (node (lf 581639) (lf 3539301) (lf 8560027928508030550048) (lf 581639)) (node (lf 11611234467) (lf 981883680853508148) (lf 11611234467) (lf 11611234467)) (node (lf 15101206673) (lf 1080989262948466788) (lf 15101206673) (lf 15101206673)) (node (lf 8389533805) (lf 6051252709085342334988) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 1035926879268028468) (lf 855775192826740774) (lf 14026940559)) (node (lf 3557187603) (lf 102262634922038) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 1130517865612050452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564533) (lf 990876589946519566) (lf 7852564533) (lf 7852564533))) (node (node (lf 483355) (lf 1080981567239487574) (lf 483355) (lf 483355)) (node (lf 94905178124558541550600218) (lf 8265123232001670463546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 1044959918857977888) (lf 14832853205) (lf 14832853205)) (node (lf 2072817) (lf 990882087907393556) (lf 2072817) (lf 2072817))) (node (node (lf 11208532131) (lf 837764092583657516) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 8265123247394833252438) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280644) (lf 1022435875822960708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 936831191234347030) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3539315) (lf 8191183119025716002848) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 8043735278220454035508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 124805308178464) (lf 14430150867) (lf 14430150867)) (node (lf 8523751535) (lf 747674507984289804) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 123154228576310) (lf 1044936275599523896) (lf 14161207443)) (node (lf 31339638464533) (lf 117655797940278) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1130507970141470742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 7674638246268285353998) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813709) (lf 1144034161046044762) (lf 2214813709) (lf 2214813709)) (node (lf 4094074925) (lf 9298185936127558189114) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 1022425978204897318) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 1044916484390223892) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 8855274919476792344620) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 9371972927815693402198) (lf 13490512069) (lf 13490512069)) (node (lf 108203214755541699262988326) (lf 120960775381080) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227973) (lf 999920073622405142) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 8191147086930162090010) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 8486484153190006341676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906611341) (lf 9371972930014716657754) (lf 15906611341) (lf 15906611341)) (node (lf 128108608659657) (lf 5903624713299868942348) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11476885643) (lf 3441023) (lf 990906277968871456) (lf 11476885643)) (node (lf 11476983951) (lf 8412724202890844700724) (lf 11476983951) (lf 11476983951)) (node (lf 119311307530437) (lf 1130485979371716622) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 999920072951316492) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 1135009369605242938) (lf 120960775290940) (lf 118207768879251)) (node (lf 31339772796967) (lf 1144039658134208566) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441764553) (lf 1130507970409906202) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072827) (lf 7969669061156398088212) (lf 2072827) (lf 2072827))) (node (node (lf 4228128783) (lf 1144040758250029158) (lf 4228128783) (lf 4228128783)) (node (lf 1515681) (lf 8265123246295321624660) (lf 1515681) (lf 1515681)) (node (lf 123710025212121) (lf 972878681226281016) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490077) (lf 8191048005539336503318) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3539291) (lf 8191237158922709663770) (lf 106501)) (node (lf 11879653541) (lf 8855473077860397006892) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192777) (lf 1035951067651424352) (lf 62128917192777) (lf 62128917192777)) (node (lf 811083) (lf 990874390789013516) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 94566053412871) (lf 7010591500505180471332) (lf 2214731791)) (node (lf 1450129) (lf 9298239976024551850036) (lf 1450129) (lf 1450129)) (node (lf 9003002018649834406036) (lf 1022401787740766228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 7674521152677973508110) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 1135023662652096519) (lf 8560289168072744091736) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 8855392020763685584954) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350227) (lf 1022418281220735008) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884496544902529086) (lf 6789122476433113088020) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551960982613441822734) (lf 1144052852877934716) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14295802051) (lf 9298185950421209350228) (lf 14295802051) (lf 14295802051)) (node (lf 123709622460577) (lf 127558583386172) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326247) (lf 747680005542428694) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3457383) (lf 7231871362397781671968) (lf 1630343)) (node (lf 1532075) (lf 98964100005940) (lf 1532075) (lf 1532075)) (node (lf 16174948497) (lf 1144039658134372452) (lf 16174948497) (lf 16174948497)) (node (lf 8389500973) (lf 7010483400919983849484) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 98964099989511) (lf 855780690384879664) (lf 11879587985)) (node (lf 92484965266054652776169490) (lf 981901273039798326) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 122610110881991) (lf 1130525562193559572) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 6789122473134578204686) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127827) (lf 117656804851798) (lf 6107127827) (lf 6107127827)) (node (lf 105015911211163) (lf 981886981401952314) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980386013) (lf 124805576097828) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 7010555462912068419604) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 1008900880973873196) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 9298140915524447191126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644037) (lf 1022431477910601798) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277113) (lf 1044917583901851670) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3424633) (lf 936836688792485920) (lf 1253521)) (node (lf 97318390243469) (lf 954862085102796852) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1022401787203895308) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 7969786150348663422988) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 126452763508790) (lf 972881979022753852) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1026940568519524406) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 972859989528608790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 855761998687207438) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093861901) (lf 1026943867054456839) (lf 4093861901) (lf 4093861901)) (node (lf 1564735) (lf 9298194943326812946490) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 124806381404208) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 8560145015501272629268) (lf 3162383) (lf 3162383))) (node (node (lf 125906229469349) (lf 7896161321232462676012) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 1080981566367072342) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 1130525566756962392) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 6789122479731647971354) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 855768595756974106) (lf 1597573)) (node (lf 3825541159) (lf 9371927868729675431980) (lf 3825541159) (lf 3825541159)) (node (lf 129757137731724) (lf 1080983765390327898) (lf 129757137731724) (lf 129757137731724)) (node (lf 1080992019110461608) (lf 666609714691473420) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887652990688889487364) (lf 8925921287) (lf 8191327234213792120864) (lf 9887652990688889487364)) (node (lf 96768433111182) (lf 9298167918430513791028) (lf 96768433111182) (lf 96768433111182)) (node (lf 121510599237829) (lf 1130491476929937422) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056437) (lf 666610814203101198) (lf 2056437) (lf 2056437))) (node (node (lf 117657878806662) (lf 981901275925528660) (lf 1044957166320730172) (lf 117657878806662)) (node (lf 31339772698647) (lf 1144040757645852726) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638600) (lf 1130517866014703642) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2072701) (lf 6493947549655459119124) (lf 2072701) (lf 2072701))) (node (node (lf 4228079639) (lf 1135039056419192944) (lf 4228079639) (lf 4228079639)) (node (lf 5033730115) (lf 981901275053113428) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 1044959920468590648) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 720658407778156566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155205) (lf 3440993) (lf 990910675612794906) (lf 1155205)) (node (lf 15637815465) (lf 1080958476622889004) (lf 15637815465) (lf 15637815465)) (node (lf 12396716473473078722576) (lf 9298240000213807661152) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941731) (lf 6789095450437302304780) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 98964972421172) (lf 972867685371576356) (lf 3288473613)) (node (lf 16174686381) (lf 9372080995515052818484) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 1022413882368851988) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 8559964868217642598414) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780629) (lf 1144030862041055239) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 8043744288718243676218) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967399051474) (lf 1022424878290599968) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 17114783967) (lf 7674566191972782178324) (lf 17114783967) (lf 17114783967))) (node (node (lf 794657) (lf 8043591158634331406380) (lf 794657) (lf 794657)) (node (lf 15369674949) (lf 9298194957620464107604) (lf 15369674949) (lf 15369674949)) (node (lf 827491) (lf 120959030550590) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 792716001816215574) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335897) (lf 3408241) (lf 792721499374354464) (lf 335897)) (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 9372026979807314968678) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 990879888347234316) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1144013269854748677) (lf 972874282441343024) (lf 1543675923)) (node (lf 12550824099) (lf 116556286296118) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 7305631307199385174030) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120409073868939) (lf 1026940570734198874) (lf 120409073868939) (lf 120409073868939)) (node (lf 1126002723126591642) (lf 8486511182484352008250) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034775) (lf 1022431475628900388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3416479) (lf 990893083023835156) (lf 3416479) (lf 3416479))) (node (node (lf 29139809902627) (lf 94566053494828) (lf 29139809902627) (lf 29139809902627)) (node (lf 5973286983) (lf 8855446079352376918102) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 1044959921408114758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 990896381692985366) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646745) (lf 3187075) (lf 1044923081459990560) (lf 1646745)) (node (lf 792728653582860428) (lf 8265105214304626065460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1022413881831981068) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 855760899175579660) (lf 16175177905) (lf 16175177905))) (node (node (lf 83418980840614172431630340) (lf 138547391594550) (lf 936856480001851452) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1135026961187029046) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 1022439171270885398) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440164409) (lf 1044913185855340558) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 4093812749) (lf 123154228772960) (lf 4093812749) (lf 4093812749)) (node (lf 8523341879) (lf 9372026955618059157562) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 1022425978875985968) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 8560262109091584475156) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 8855392013067104190508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1144031961552978006) (lf 15638077641) (lf 15638077641)) (node (lf 1044962122311188646) (lf 138003609256030) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3293511) (lf 7305631313796454940698) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3227993) (lf 120956614311962) (lf 1204363)) (node (lf 7046766629) (lf 1008900882584829996) (lf 7046766629) (lf 7046766629)) (node (lf 14966988943) (lf 1144034160576233562) (lf 14966988943) (lf 14966988943)) (node (lf 1080992018976014504) (lf 990873291277369356) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11611021453) (lf 94566925910060) (lf 8560289137286418513952) (lf 11611021453)) (node (lf 1450033) (lf 1026919679140855860) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1022424877082640398) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056439) (lf 5682272792713718054926) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 1026937269984591877) (lf 1044956072580546622) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 138546787582006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905540248) (lf 138003474497562) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065690684) (lf 7231817312605183361044) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6375858203) (lf 1144046255204073479) (lf 6375858203) (lf 6375858203)) (node (lf 1017928977795809475) (lf 8486511196778003169364) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 15101321377) (lf 124807857881148) (lf 15101321377) (lf 15101321377)) (node (lf 3195173) (lf 7674566193072293806102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3391845) (lf 8560289133987883630618) (lf 1105927)) (node (lf 3959791659) (lf 1144008871808794668) (lf 3959791659) (lf 3959791659)) (node (lf 1974481) (lf 9372081019704308629600) (lf 1974481) (lf 1974481)) (node (lf 2056363) (lf 7969687071156861091852) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 981883683739484212) (lf 792724797909237798) (lf 5436219409)) (node (lf 1466419) (lf 1008908577555300406) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 81372115337236) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 7010456380421731205134) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 1008923973335646294) (lf 14563942553) (lf 14563942553)) (node (lf 33539064487963) (lf 8855401027962940342330) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126021967331868826) (lf 124809335013408) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1148555360443547838) (lf 8560009907512451268628) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1335331) (lf 8855247897879028072492) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 9372026969911710318676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859779) (lf 1130525565012131902) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 990893083158052886) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187975) (lf 3359091) (lf 8560081971703559094304) (lf 1187975)) (node (lf 33538393350157) (lf 8855274923874838855732) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 1135039055815180400) (lf 6107619411) (lf 6107619411)) (node (lf 2072813) (lf 7010501415318493364236) (lf 2072813) (lf 2072813))) (node (node (lf 12013707411) (lf 116557158711350) (lf 8191210149419573297200) (lf 12013707411)) (node (lf 31339638579237) (lf 1008923970718318646) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068487) (lf 1022418280549646358) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 8191075022739054264334) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250946186) (lf 1135026961791287386) (lf 119859250946186) (lf 119859250946186)) (node (lf 68723570860085) (lf 9371954898024021098554) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338135) (lf 1044959919126413348) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 936830091722719252) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 7896044227642150830124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 8486529212276024311894) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 138003474939984) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 990906277297782806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3416479) (lf 8191210140623480274976) (lf 1006739467)) (node (lf 1062944631225090188) (lf 9371909858729212428340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 1022424876948422668) (lf 46734814781461) (lf 46734814781461)) (node (lf 16174948529) (lf 999876089398919180) (lf 16174948529) (lf 16174948529))) (node (node (lf 810731505810817156) (lf 963872583764852794) (lf 972886377069330492) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1080987063388209206) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865689) (lf 1130491477735243802) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 8191327224318187470862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1279055281267048460) (lf 1144037459110920199) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 17114325179) (lf 8043744303011894837332) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 124809335144496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 6125012669280108625942) (lf 3326229) (lf 3326229))) (node (node (lf 30239321546787) (lf 8043744281021662281772) (lf 30239321546787) (lf 30239321546787)) (node (lf 14832771269) (lf 8855446081551400173658) (lf 14832771269) (lf 14832771269)) (node (lf 66527500755045) (lf 5534662810227242549260) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 8191075029336124031002) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p39324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92491888330eba1e4c0d680a3053148c6110858b0b1202fc1f0812d23c301748f08332a45f14a429386250d0a1c62916c6c10e3148ae39f86a506a148a60718116a44f1cac3a6522589ea1312911c7411565146e2a88a6e8a2f145c03b851aa43f11ac236802a89df488c53d921f156a157c2775223a43e2ad4377855524431c541bd873e89df1d1454a44e989de1a8c274521f8ad229ec2aa87150ace15845448a9508de150c29b521d8e121c6490dd1e30e5f1c2437186690e5d486611b861a8bd316e42f452178b7a0f3437885f88e471b04391482d8eb620b290ac87f104d45f68be8826a427009c0ad520f8e922aca906c5fd0bc9482e8fb888ea3eb1a2c39648558b7e17040154759a3ea1cb21d9c37907662a9c12785bd0cce1c2438a81fd241a482c1a882bf0d4a293c37383770e5e2224447875d0eb221543e48671063e17ec907521186ee293a905c667053e293c1bb871506a2293c3738355028a1ac435282bf0e1207f4397888f11261d643ad87c90f320c7c18d810724160c841c981b10532028c08581ad14f61554278520fa41617ca906c6430c81482e1e6810b14f54826338887d10fe215a903d13b10a9481633191bca407199c426c7090e5d0ece1bc86e30bbe199c38481fd11a223348a382bf0d4a1abc3589141039e0b6403a80790452293c088824f05320ddc054802b07661d64447872e876716e43e4884d063e17942f4810b0bfa0eec53d8a9f073e13c427683b30ae21482900c65b0c8147fe1278298a3fb028c21251fb8b7619748de51e3a3c622228fcc36d138147de438884ca3eb1b9c52751f38e161494342871ca3e30b241a151ef826a04428f6c64723d71c1c38c51e988de14da396c7090e59479e43d8718a3cb20948f1c88b10f547863e7876590a61d92185c03b044e071c0fb430186021a7418551df81c2037c35951dd85a20d42050c0a10caa476e128864089a31a9435884e6899b133426886b2a3b3476482a822520bd4766110822320d1475e8eb909907c642328ebc3e507c2424a8eac039027201ea8e9c5ef07da46aa8e8c1c703ea07cc8e7c6d3060947360e381f4a3970c1418086d30466186a8e4c3050daa173c1dc51c786c62fa28e2d1bd0c821c4c0b151c38452089c13c5089a38642241ed9092a11734e41ea8d3aa107420c84583d32111420e1ec83df2105470e1f183df210947068e083cf08360e6c20851c187ce0fa420851bf8446087c82a826f208546f638a82490c8146ee0a083f9237546ae02691aaa3770134115807aa373037407f51b784420cba8dac159069e19028d9c0dd027203fa8d8c713235f46748d6c2450cc619028d5c20f00520f3a26dc4df09b61aca8d4c04f07da01ea8d3c0eb006e04048d2c46902b5468e2de87110dda1aca8d0c0dd05f203fa8cfd19d0cc609e28cec03701411e7e43c879e8fdf01343f75199844e46628cdc3830716433a8ccc04d038e083a8cbc04d04561fbe107801500f51f5643b87ee8f2b0d2c0d787d510fe1e528cac707232614a41a288250d0e1d74390c87b0e41464e38387d30fb61d743ad887b105a149c29486850c4a1c828c8c7090dce0ddc39a518f8d821c243728457231b4634390887b0eba1f4c42f83430c621a4a8c6c6230c4e1a4c1a1918b90c621c43eb518988d215048c3c7130ada14da8c2c70906ea45c489b8734a307222c3e951818e120b24373834b226e1cba8bfc88b106545f63ab888ca26344c429f517b8e2a09241aa51798e121f543ed87570eb62234416872d0c5614a28bbc66104f9456e2db86c70c9a456a2eac5bb0ba945d6389853ca28b1c4c8a251738e1e197c394869b0a7945c63848375028e0d8411f8346a2df0d9c0ee916d81ea3d028b5c153069545a689d883296232c446295167821606aa8b2c3b10055458e0f6807aa2c31c4c23785730a6d457e389846f0ae614fa8aec1f122b316ec1db85dca2af1b0c32783690e352fa63848be8a2a31584384814717d32fa43ae887b0e3a1a0c3438731068a44de4468c4190fe1f525f4c7090fa622241a2868d0e612c468a88c5516221ae462086590d6a1c3c62b86db0ac215f4384872922b21cc41ba913716d52c4662b915722a2315462b86db0ac21c243988b11154a1b3c32f915118aa1c3c62b856122b21ca2588cc570ac21b6c384873111121d74435915118aa2fa4381832516212fa6444875d107a1c3c27984fb09f22ecc5f486cd08ce456439484ab0c86196433083a1188228bc2db915b83ba172a8acc8890eba20cc0db858909f615445d9515198ae1b6c2b0870922a221ec3ae88890e62455e1bb8b10a2a31adc62b87090e321c74321864b0c9e3104517915106ca2daa8a9c3f30c39454638a824922a645441ab51538492454c1a6836b154a1b4c0f8915584f20e0418151538e2a0d448a8c2d106d62a928a7c709104a209c3ae875710f6223438c86210e5944de6168c570ac21d3489b914d86f2451a8a5c4fb229306dc2c451478e2a093c1a8513798ae1b6c38a87090d3a0b4489b8b11154a222419286bd0cbe1d74394886b0aa22ecc27d8702a28b11bc29f514385920d228a0c2d7041d44fe38584590a4944f63858153068d44ee4458888a2731b34394513796221b9c1bb8730a26b14f43588356a26714f4898c47508ee00aa30bc5490a6d185630a80790c2d) (ReplayFast.packedGroup 6 0x175e2dd85d68bb716ec2ed45f78b7a17da2fac5bd0be917ce2de85f283e700ec0f941fb807607ea0fbc03b03ed07e601d81f8877300f41dc43518e2a0d421a9c71506a50d5638a835486af1c541ab51578e0e455a2ecc5bb0bb117762dd85dc8e531c3c394529d8e0e4a7294ac707252948ce3899232a4b31c4c92c52af830216223a7c74f001d4ab6298815ca5570f3c2df839d0d654aa67138f0502d63df2953c47108e600aa952c63d01222152951d0bf21960c5c7db52a18cd2179294fc049009a0a5a94ec70b0e1a2d4294dc64d03ba098a94cc561252f159c60152958e161c2461052938b8218f40fb827aa523119c258528f87d60fc41cf528d82ca05c4720528b9d7238040b58e949f373b547cd81951fe94a267fe8fa3032a3b72444c0190036056a43ec88910f91c8635f864b0e0e1c82943c6bf0c961c6e383871aa50b394478d47b190ba1ec2801c16b19f91c76383871c9e93400c7a4816520914a0e22f85630a4d43ae87a85c521d53cd62b1872c9ca338e4726816b1fe138e60b281711c71210e01c8037007a3cd4728816b1fe91f16421885d0f894a06155824504f5462e8c58692a4ff07746a7527d842635b293dc85d108549e633485e28ec721a43b1805c886f10dc933d26700b949de1dd8424a4db017493681de908321044388880991f49dc6548c9309c2060464752778312060c66a84e11a4533666a28cff192e13840ca8cd88f0321dc3c0486190fe2184349477790f21dda93ac9c506be27b23b9c7bb10621dca229c45300f51f2643887c8a4e71b1c431c87110c61a4a3e0c87f0f81207e434881e8edf21dc3b752718ffa1dae43c876aa4df034403d49598742120a4abc95912ae01ea936c79f0ec149ae285876580ba1d944105267a4ce1d8a934c81f24cf21a43ff47a190d21e82932c0c700f5057e0a0807a82bb057c00f815c857b0af415d807aa4c708fc1b18346a27f0aac14c4719a27e1b043128718896b0d1c92b852c895b12b434d84b48a7b496429e864108ee11d41258247005549860db858aa4bf0e741cd84aaa4af1f743f0882ea2ff1c341b9922e904b45fc41252538dd6495a40ac8711029185e234861681a7034c03d51f98fc21f728f8c2a90529213e42e884ea27b1c341b991f08fa71c34164837106850ece32f83b289df11bc53d43b395660ecc33189c0876713bc55a83b314c247e443d888b0fa613bc55a83b322e22982527c6e50ad21cb2277d223227a2a242bb84ef14c244f4544836524a6293a92ec8350b11494e38682c906e2494c22a846f08d229ec53786eb0d824632929c70d0c7214fc0a291f9068a48468c1887aa27b13bc5308741156647e443d888b104a1f4c440887110c61c3433189c106c608fc32d8a9f0b6e1afc89e92110aaa15e453d815308be149a908c70d0c721cfc36c86ef149e29ec164845f0d2544f61b7913ca3f31c3432187190e3e1afc1b18a9f0cba2702399c45f0aae149228dc70d02a6156c29444ef8a362a240a4863b0a362a24399857914f6117c9088ab30e0e13bc3218527104a222c43d87190e3e1afc54f865d23f148461d98ab50e66197c38a873b24a5232e42a8640911321fc41a451b8e660ecc2bb8ab48767495428d8ab3049e0de4444836d13820aa432b829507662ab2444c4ef0a362acc92a86430e121c7c43d875d8eba222490888caa4b71b8c334872c91971c2446552598d5a14f292bc10b063d47d687491f4a4ab093c38a837924a70d443578640a4a31a7416b84ab075e00aa28dc65f0e2a093c1bc83510d3a1d1c5568667149e1b9c1aa81450e6613bc39485311512146c396524f876e1062926c43f084949061f9807aa46711a42a3853ca26b1c548999134a45b1d9402e51338e2a094c12a91328f9b21a43e6520f846618723e8c8310fa1479e22f84c4a1bf143492048cf8bde186a428c66723cd20e6333872c8c6b214431a4733919e1ccc27790df21e51d6623a802a8e67233c41c8a890e6613bc38a87450e961d2455a8aad15661c24333864706da270412483510d621d6444485370eba150491948cf8e66483c383883915121ccc3a588cf155a2224323875d10f64624916524b8d8229ba3abc75710f920e60a48838a3e71c2c444888d0eba1d5c43d882723e6189438f52498e2a093c1bc8354a48f093c32052458e8a2ad2921c3b70821479e38590e923ce47d2920c46709d548fe34e86b1095d48ae38a824f06fe48aa91ec4f3095d20e6385873309de20e455990e90e8a1d2c55a8aad23ea191c33391e7904a1cb43ae868323cd48c64458824a3eb1c2c29485270c5647d241cc7490e65146e385851a8e6748c491e8a8902921c2c41c84ef21be1d043a38ab5155a199c399851b911a1d5c413852708b2146a91ec8390a9648c291dc741156948e63848732a46f01cc03b81bca4632a540db84ef2136437c1c4911c919f0dbc277837b156a232e9178a4e9073437c41c8a9515661c1c27788cf11960dec1c38389070a2ad4527922f11121d7441981b720ba48c48334839907248d638a824f06a948ce43d922da45a29ba917c6e70e6143a63838889111a1d743ab887b104e48ba86fc37921d120e6559837921d2437a3adc75b107143a638a824f06a21a9452783770e7e2ad286fca95036e051427788cf119641fc1c8838f21e6437c874836d1382)) (q (ReplayFast.packedGroup 6 0x4d4c99c8b1b08b21b0457f855b266a06dc0a4909b0a4e20b41c48885266618948f553538aa62c6c56a8af3267311643a28b19163a1b6c2b38718a66b4cd42b69338a6a30b0c1a4534d847e0d1a99cd34d16362bfc99a933916322c7436d87130aaa06dc2b98ae509f21624419913b24b61cc458883750b7a2b14127865f0c814d3e37284f50e6245a42c45339a6724d3638b9335269715dc3a6487786ea21da8a8c4692466151c0ab9150a69309241a8534785a21aca9a2c87d0b110b863f6880b10c612141708702a4cf499c21a533595e64cd43a28b1d163215542b88ae508be4cf43a48b1aa67b1b6c35b9308a66b155499a8af3267a2b5499d8b1b2687197c9a0c55122714cfe32586bf23d54cf657f932388b24c8c58c533b8e2e1d3299cc74116354cde22c9322a66b2bfc5798555163215e4572931788be4c5a957c4c5255e149a999c1490a5220b4442871d06d60d941b68a4d158a2754998c24923b94cbe129932d84aa487a995c08923394ca60f38278a64f116438c5325879a108a991c4fb25414c869898588a63f47744ea836714994c3e1e685f2a613453c29286250c564c2238cc6c10e32453c292888d261d4c768a7931b829247d298cc4f90b114c5e27c92a0a62b1f843ff5313906a20cc3ab913b23d618843965311a2761494987c62b0e594c362fd83bb0be54c2e4168526a6131cb4983c88d260b1d5c8f553038cb60edc961859508214c062fd84f30dfd4bfe8f1871aa5fb072c0f952fb81ea0dac244871b101a221284cc54708d24b0c84c83b707f2147c09d84b2a5f31c6c9088344a5ef205c3b452f58dda0fac1fc85f2a5e71bb42fc85f3045a187a978c46709554bbe08884eca5db22148f552eb86d61c6a974c3a70fbe0172973c4f709854b96430888ca5c70c8418152bf8cb24afa970c75710d94b7e07192dd8266044296dc6b90bfe1c0296cc2390c39497638c925ca5af1adc27d871910da1c0a96ac2990536093410752d3902a20a2968c7bb0ec14b3e09c80fea5070b0c1a250998cb64a0a828d0510bc24262966c5bb076e12c4965d1df01fd0a963b087bb05494b260f88302a58f479438d52c58c9e1c6a961c4690a8e0edc25552a1836e05249504719a42a1d5c38c52c1821a1e043aa52bf8d96175295ec54d076e119c28686d10955490e21e865b0a9a490a95dc65b24854ae60718158a56f10f421152b58a8e4ace2348536a543149c412c8250b114a4e32d86d125070edc2ea45458a8a14da940d211068d49e606881bca4c7133c28f52518a8614da917c5510771474611781fa856b08dc30c42b3856a0acc03d51c981c604428e0c6bb09f61bfa8dfc7610f760a9a8d3c4e909ce11cc08851a189f21bfa8c6c2370c3946061cd83cea2d713dc37f515185b2494229ec7130a7912d638684b4a28700f48e447958e1a1e52898c707231933662dd9292991f323c66c47198e0e1c62050c037014138e63899130911700ec8e8487f809e470243cc225237d21de1b2915090e31c348b5486f86e64602434c5b92541219e0b98e3890cb16e493c485f8cae4a0242ec7092505216e38692628e671c2c39948538e1248ba424c139234120fe04391a68bcf16e42f343478e1a0d1a2e3c5b70b8d178e2dc85e283c300cc0f041e38066078a0efc03303bd0ea601a83a8874f00d41d343ab806a0eaa04bc02f012d0436021810c81ef00c407b40a580820292103c045040d08260228208840b011410243ad806a0eb20f2c03303c9082e022820a90771c348a143bf808e0efa1e0c04707810ef602383bc8787011c1e147318e121cc22f2c5b90bc91e3643f878c901321fc404483190fe20fa3b3c88b0ecd204644588489003222c408479391161e4a007c853001d1fa642987e88f47214c3d147b990a61ee23fac85310011fce42987f48ea721a43a947e790d21f9a3d5c8690f551de643487788fc321a43f947cb8fc21f2a3d9c7e10f651e6e3f0879a8f231f843c848179076205a406c83b10191e6641d87988f1f20ec3c7463590ba18d2411c85d10b5202e438886e8f8721c43e147ed90e2202a3efc7df0fd920163ef88228ff31f7c40247e58fbe1fe23ddc8310f751eb641887ac8f4b20c43d2475190f21d423dec8790fc91d3e43b874e8f5321dc3d4469390ce1a4a3b4c8650d251d9e42f8692859f1ef4167405d8ed201723b0c76700b91d7e3b0805c8eab1d7c02e400f8eaa003a3a9c753001d1d463a8800e8fbb1f743f088950e69483633285b92419209e2b3837502a60d143488709068e18cc346862d0e6a223443f88270a590d0e386834286971c341a543458e1a0d121a4c70d06911c7e383871e8e6b1c2439a45298e1614a2296c70b0a59149638585248a4f1c2c293452b8e1614aa2e4c5b70b91172e2db85caa51f16fc94751ef809647ba958c43f084d47a638991e8a27f091489f51398e1e44e2914c04b2451477638a91dca39b089c8e651b3807246ca8e9c22d23a546e601c91b8841f013410743cf809e0f3a39fc7110e7d07d601d81f4a28301348a0453b8e2614ea29cc7130a710d6638a83588a7f1c4c29f45378e2614da30bc7130c2d45ce2a5917283a717040e9439f8b7e0e7a081c0390205040601c810081ff00e407f45f98b7a17e2089c04b0225045e0258116822b012c08a411180960442082c0390209) (q (ReplayFast.packedGroup 6 0x26545df53e5905a224c526855127c94f9e0ea85c8a61f1bc498753e5a7c24cde61c8bbf266e31829f1c1dd0d8e17229f0c37710a54f7e1608862a7bb18cc1a541098a4604229edc37524721cc4316868d06951c6622c86db0e314f66360871ca7af148c3a081d8a7ab1b7443153d3848a09f29e8c24505314f3e1228640a783054c1a453338c96193c5135317977626560a487fb88b2149a084ca4d0ff630640848b7506e20b240a9899518c6266429486330c5621c489b919093330b241b88998932b1fec0848a4d03b230645ba837106fa4f02084ca4d0ff6076460c931718c604242a68994a62f0dec3a28c5f186e4c5c9998bf0932b30643858bbd132a4ee4557410982121fee0ec87fb26e62d340ae8365028e40829e6c7b70f9a0cca9b9c7fb03b229349158c1b0dce0ddc398888d0eae4e4c54382d1182e1adc8f5871d0c96193c9b98c0914220e14964c6d325914f2e8f593aba3c61cc29b9c36d06d628449988a868ff729343fd83770dce4e323fdca4d0ff64eac9b98b76a7571fec52693b318c21adc3a6854d177e116438381490a4e20a4416888523d64eac321864b0c9e312c51d86d303e21774124840d04fd4f2637886b2a78f10f499253c58cb64f0e36985d4a6db18bc29247fb83b24db49e187faa78305249e047fb829205743fd9020a7870764915536d83b229343a293b9278a0df49e18b5926da2dca9e2c1d926ad4f0e1b881532783057481553bf810a00aa9dec64f23d54eee0a48526a7730de49ca53b78d6e47aa975c6c325d5455616882490da607c48aa8350a76b0d948c98826a7671b9c3708c60a7572ac416086c306d64eac43141d98b2207629d8c10b09ee13129bec2c926f94ebe27b8482a75b13dc8f353ab8c461c6a9d4d14f23e94e5e0978110a5cb0b441ab4999905e20b48fc889310e218b48c8499588b21b9c16086c9274a4b942924109949a1b9c1bb8c37183226544cc8149036e317c429888f111a224c3e492150f321d6c2938529035a06ac2c585890d22119423183fd016604249cb53a783e2175a0ecc1d90e994b96315862f25ca46429d2c6e7105220b443188930c5246429d1c3e324cd1ba62dc86e910c54e861688352a73f0dc45bb539787c207fe21a87ff0ec61d4c19381ff06354e360a49377a1d21cc29b7c6330a51076652681d90aa54cd612a835483b3076460c8c3718be4c5c9b741d98e7607645ff9335169a05741b88365028e405a99acc170d6e06dc99a88850eb6162427c857917954cd69c691ea83b31cec99a86b703b24ddc5ac937382920dc4164836526e54dde9cb887b230648c49cc81490a4e117c9bb539986e20b240a9834b0c66146a9cbc71d23d6190c325864f272e2d8c4f3936922bb1b448ae53978c4a189c1b882c902a60d2c92b851a83b31adc9cc887b246207640a4939683b311e40ec836d06d64e544df939da40a4e6e3579146a7331c748f5864b27264e5498f91fb15394e5e293845f0af22f5a99ac149266a20bc41691f9110a4e4c556939516e60dc4164836506894e5612791dca7270dac9c8c6c30e394cd699a8526a71f08fc1b187d2a71b192c3278c0923f628429c5c117245203941a953898d6e1b045dd53878ece21ea929c2c924a54e1603c80750a414e0e62087d2a5af1b8496b5381a5ee13129bfc10b0dd6489622b9224a6fb0b0452f537b8216479a9bcc10b0dd6479a9bbc579167d4dd61648344a6e7464c1a25371826a04529b7c57917e14db698b8b3ea6d7032420a53698ff62abc1ae8b748ff70dac1b28a5e83b306dc0a486b70e3a220443d88850f861e4c918878f0eb6149c294817b02fa49842c4869108ca118c1fe803107c202e428184350ffe1fec3fe87790ede1dac07b80a5012e0c940d482eb008607643a7535f80e201d40de533588be15e45f753238bf6175a98fd31f06d60d9c51c531f955e0db44df4a4d949a4c8c98f48cb82ae05541a788caa6471d043a48b1d0ac22bfa98fd323149a4cd430b8af326be29343a48aff26464cd40db8149213640ec1c4815d222644e431d8661263d4d7e5268551264729343a48ad5149a4cd432f93230a9614dc34d8728a6472bfc9918af2958b1b541824a4d958a29343a28b1d26be159c8c48af2a6bf2b14526918926be2bca9b3c38706a14d961d784aaa6bf2c6c5628b190d6e1d1458e86db26392b16526933526be4acc56253638eb621d29afca4d0a8e2b129aec14706894d66051836f03592b16562874ca3d30b441824ac595fe2bcc58d93350ab62c6435b8149158a47a438e836f10f648c4293845f15ca4cce377873ea3d3156c0db8149158a1c7443d88850f2648c43ad81ab0a4e1624083845508be13cc57286ef09d5293699a8a4d26664d6434d92509be70e1c39f4a4d95aa2c6c99a933326ba4d643a28b1d149a15a49af4a4da66a1d1458e91e90d821c1c99a8df315ca115c3728b1909ee44b42d8909b26c61cc488e888f070a1fb41708863090a293415f80ef06094d8e0c2818b207648a47f34eff9fca062477f5361826204429afd1e915c94d76999854326b14b9e22b92e6a6b34d643a6535b83e219742ee535995aa2bfc58c84fb16361b0499a81b7158a1c74442875b0b12157c57293578dde4d561be873ea6a701bc2904ac586ca0db41b58ac513aa293499cc37b26614cce56a8b1b15e6) (ReplayFast.packedGroup 6 0x54d624d9404aa671b2c39455318cce1b6c42653a78da64e9a467c3ed119d1d963b28504aa5f0f842bf83bd262a10caa96c7610fa246daa95c63b053154a61eb839509020f0428387f31041549e18581c72a4b19742ea552381b603faa90c77701ed547e09a84d707d61472467c22d119d13961cd83b889bb137427286b2aa3b08ac107551b81b604bc08941c7838e07caa8cc0cb233950ae22f942aaa2f0b5c1298350aa2b177411985d4802f48cc2a38016aa27196c1d885dca66b198c13f515182ae4cd200bc01705a21ac434e9151075e12cca88c13b2371528635c94a0a17339fc85c825d21b54dae068936aaa1f195422780c9082d543627d86db22d345a42c4475984a61d6429b550b8a8614eaa84c6b10a7d541e12982551c715416373884caa0710fc99255018bf64c3aa7fc5ff25c553f62de86f1124553ee258840d095d53e627d925c9247119c49154f790d61c0a984c6e508be4c22a7ad2ff0e5953ce0d08ed0a9e304c408951338d6214bc29a913306b153be36f84f929db47aca75d2e10dfd53a616086eb0ecd539e2ba873ea97f52fc33754e5877610b421154e38dda4882a70c13302292046408887aa4ef11bc27344cba4ee132aa6fc3cd0de2139a79ac6e51e69537629a9134a9b7197413e54d98c0e1bfaa6bc549227153562de8640a9a70e842e354d1911e202c37f54cfa3f2225442651598da24562a66d49f0b91532e0858fc2a99315ac92854c7a93e1bfa3e0c7c110d95316426862d0685530e3e1880b10c60bb423e8702a9831c04a5fc80b10b152f637885f2a977503442654b9846607eaa5bc2c10ecd52d6442871ea96708fc1a154b18bf652be14f8670a40f199c36d8607240e2132996c6b128fa4cb41ab54ad887a10428aec66322b9459e1bb9166a5c72244447927b1016172438081d525c552ae3528302a953191c38f5497a92e2242a53c799035552960f8865d04f150bea17888ea947181c2e4949f0e01528630385c6a93f20c443653e7a4f64f9aa4ed13b1099526e140827d03ce092c015549986ca1c7aa4bc8230ce15256361835f0e3545a68b4872ca927191c9755491876e12ca9d3c65d274d481e903866ea91f1b048f5548d962230b2087c025003e043ca0a548ba3be1faaa44c0e701ca1aca8d7c085018246baa43c20d052952169dc8158a90708143aa54818902035c07b547f881e1902a3ec2d704a60d5a3f5c13702011e963d287eaa8f7178410354798ffe10ca3d7c5e1040e0f0c3f287ae840b1ea41025477805e02e43aa54758bd613541e75473827a030c92054718da61772a37c7e50f1151b62408395074d3f7602380431fb951ae30e946980ea147aa33c06f0a3d5196a3284fb09f227baa32c9f909ea281aa31c13f0a3d518607191eea413191c904545f87b21d8aa2ec3350725516e33094598d9e1ca2204c4090c81127609380d7097e0432198c05100a61bf4198448f891e1274359545785aa0ce2a2ac5d30771514e07486b2a8a3111c28f544f839607daa26c2f701fd0bfe119802523be0bfca25c5d103ed51262e9861ea88f17ac30d544581ba0402a21cf3302ee41aaa20c08f02b550fe18b81c1041150f6030806900ea091412881f305aa00aaa1dc07f014950e624d8100a86f173c24e83b88d131a243479435909a44dc1a15433845e07da904d20923d54dde2ac9376a48300f4920400ba45a01743c287e5021a002c1de5431901221b2a17c80b0e0150b622f8457173150ae36f84f90aae130a883d111220e160c83854298daa487c25854278c422132a12c76710d5508e1649130a84321042e35059816202bc82c541f817a02cc76650e187c20f6c870541d87c23792a0dc5bb0b7e105420b83e7245d50663d28760a82f17fc27b8b9ca82b4a9c27552fb8d864beaa09c6e30e5e482c43254118d4a1ac4275518187ce4602a06c80b111d4fae0e081dea6ff09bc0fa46cd8e4a1b3436583b90821076691c91690b15042608481d90b2250342a4937f18722e8461a8a4d0db64f84447881527e615cc5eb537fa6fe29349f088930eb606dc2c493e90ae64faa9bfc1b7177e318452684fb0b1220dc40a857326fd503e1bb8a4ca81b07642c8874ca8170db4a04c64f0e3d501e8f19392a80b04ec082540380e606f2a00c2d906ad140e43d913b0a054dce098811482132934084859117fe06dc0ec8c1b27c2224c3ad858926e6305c27d855117294ffe043815aa7fb022c0ad537382124dcc60c41d98e8207629fdc1951da54f6e07a82ec83b315dc0ec522589ea4f6c91253f9885a4cda9fbc6b70e394dfe61c8bbf26fe2fca9fac36d25894fce22b93b0a58b1b0496253f189ea16229f7c0f509114fb636d8730a7d72e1c27d8beea7d313e427a8bbaa4e349c404b53e581c6044a9edc589100220ca9ebc2c106394cde0498414a62f1b6c9e549238daa1aca0ffc6e7149904269eb810903fe16442a88922a29720bc41691f911264f6a493c529105a224c281492382924cdc49185270a521a2c34884590c6645e4597837510e1248e417882d246247e4449883327b62d64597914b16e5140e9f08a4c83ff16442a893e527d24fac98b86db0e5a223c44987c90f321d6c526837727761a4422c846508c6249c4918ba1029206dc29485890b1606b41fe85030a0202cc0ff53eb8c5614a40a29248a7d3)))) (q (q (ReplayFast.packedGroup 6 0x101ca9b8173118a33441f18cc4952336bc0db8a90aa9b0464330957d0b7e16ec34c872910f248bcad080f10c7a4d0435785c104fe07dc16e830501ba04bc09d88550116506490c8c9d0312338a90cc175191631fc6428c6907ca089490c54199b0a05d463c5341807600dc13f4879ab4203c4abe86610d321ca4032806d00ee01e41e8887923b2095c9a08daf1b0a089409491e104de021ca9b8d4f10aa103420395932b4e038c6ce8da119c6171405e80432831478609482250c7a16ec2e0827f2b2231ec0fb80dd005e02d416e810110aa126c0458da5193a1bf402091e0a683476431e85bb0b8205d40b988c504fe560c6458c7903ee0374112812905ba040442a84a50936022c63f8c8518d2486601a86fd008202bc8f048c58d5e16ec34c825704de54dc1818cb3081a101cac98cd119723314660821d05c6171409480bd118a50628ecc63d0d5e16ec2e0869904fa09e4a9b95b690f30f4403c95a101e255f433086990e5218f42dd85c104ae5664374812910f209f413c95b103ee0b748ec81691a4a34146888225017600d42a884072b56345490c8cd2a3b304a41e8806d00ca36bc6b78d9d044a02ec01a91d910aa101c06d8da119c648663368043237d476611283d100ee007c0428101193a126c0208da518cf48b437e87cf066521e6078959900ee5684abe86610d321ca435786f91a16059c63d826f06064d0408246f98dd2566435785bb0d3205d40b48c6f1a4a09bc20683031a023444a9a82e30b8a346437e8a9e8dd336140b48d0883cb07941108d6f02d234121cbcd9f02d2344a0f2c129072e05a46b781e51b390e5e0948d051a22079601a955e81e316ec2de91d92b7a4864abe86610d32553439485a32b7a18f435791d92b760c14adf827f072234bc65881252a7234a42df85bb2ae234dc63385bd04ae351c43c95892ad20f7c0a286f90b8a15442a581e5153629ac54195b50a2e14843ce80f108fe0e5c25b81350f0214ac66b810d10520c4437455bf8b761704a1955bd8b76198434c87292a9a168c8ec95bb0d5e55f4182863d0b8209e40fb807526821482addc13b09361482adcc16f19f9561eac38cfca3b355341fa83eb07f20f4403c85bf0b76198434c87292ae255f431e86af0b8210548ec830503ee09e41c88d371a7254e469483951a8e56d612b88790b8a07943d283a8a3b316fc2dd86610d321ca4aa6957107ea10542d1855107d60fe41e8807900ee01ccabe86af0b82095ca9a95ab06064dfc8ec81bd1a5d4766ab091d9037a0e4aabac0bf0162328a8ecc3891a6e351c69691d91a76335c01a80bf0cda55d2ab8c3f1245d55362df85bb0cc21a64394954d245e01e4abe95b10b7a17041079571072234baab8c6610d321ca4abe954d2b6218f435785bb0b8256d413f9571045e56de18281f6aae316ec2df84a52b560ee41f98747072255c469e86fd1a8d56d633086990e521034aa655b18c7a103413e554d8e9255341c883890d5e18f433082790b7655f434c95b1060a0c2cad9c63d052956c6330863d04fa56be06495ad826e06f2abac11f237d55362de85bb0e8e1854abe85c11a5e34f469b8d470dfa55a4ad495752a9a32c4ad295ab041e55c2ad5c12f01b60402ad4c661268155c669585bd0b7618546a38d2f19ae0c5c5858b130bfa2c62ab7c5bb0b7a1bf4ab84aa7aade2a9a522c3171489569ead38cbd05c632caad3c2e505ce353aab4cd311a5e1abc2dd86991a520c0c1719568ab4b01d40f68104ab4736842c28da4ab4316f42dd959f8e8e18526a4c21f04323522a0cd41903c956761f183df1b89566e0e0926c952316ec2de8a95151e17fc5485599ab3205cc0b48caeab3332f40b28d0aab2f02d405e8c82ab2b34c4638817719612e165c28b88ab2700c401a8cc0ab23560c63d81711979560e0b99582ab1f0be4a9d558d9bca16146f8558b9aca05cc65a558999fa34c4ac3c16d196155f6330863d0b7a1704abe9585a386083aabec38d2af9560e0ba8c6aab0355e4abf858502e636928ebd1d72afe0f8c1f08df09ac335846c182151ad9358611182191ac125ce0b98dae92df02f46648cd1196e5604095896f0cda1edc4b98762aa8f0facaa35581817a334465b866d054d55fe6d08173198955f631e8385052955eeabd8d3d1a8615fc69d557baaf637642c08de0aaf716142c18decaaf333242c28cc4995b330c25f8caca40f19149035577826e0412abac5bb0b7a2eec5dacbad0bfa2ed2a97c4bb2a5d55ce06e8102aae32a9c54f956f8bfa2ab2ab6c0ad245955ae8dc80612a6d55a62e28a9eaa4704bca91553b8b761704a9d4c25984a308c3038c2c984b17fc3018c24aacf460c3df55658b8a34daab1c7e90f095586023804319d5557e05d91beaabb007c07f4b858b7616f45c285ff1705556e35086ad09da106c27555598b7a170410755579a7e37742c28de8aaab0d24aa9c6330a5555462dd85c12a9f08cc0fb554d9a6e120469e554b8aae117c29355498b7616fc24b83b8aa8f16f42df84cf079d551618b8cd6aa6f00e4a9b554382720412aa0c05d0fbe0eb24bac88d18820d124b8d1b3095d25be2dd85bd12de25c42fe8974a5a34b44151553f86160a52a9ec049009e10aaa9dc23103ed54e66978d2905ce32c26eacdd51bda12fc67b553781ba021c42a46198b7616f403b80750c31) (q (ReplayFast.packedGroup 6 0x946b78d7100ae2b16b0a82fe80af583c8658217217e08440128057041d17b62408395093a558c1d54057804e583c865821d2146089486e8ac528aa43447a68217217e17447db80570bbe17bc86985ed21ae580425f832b2a5117b6b0790cb043a428c11290dd158a085c85f8025042258842f6944b0ba23edc6b78d712c4a147409f90572c521acc0759626ac5317447db80e92c4f06048045625ac1e432c11290dd043a428c012821103ee1734a2581f30ba23edc00f801b002635bc6b892a7048a1acc13e80e92012060482b9623827e56c2b10c0272c1e432c10e90a3044a4374562945521a23d3410b90bf0ba23edc16e82d5060a472c34a869b0d9e17bc07690d32c02435caed84f121b2168cb0355db8a2e168c86c4ac5ac1e576c16a8ac4abb7006c0098025003e487c7a6960f2196089486e821d2146085c85f821103ee512c2e984b1041e576cb0790cb043a428c11290dd0ba643442e1801b0026009400f921f08f2085c85f805b1ade35c42ef85ef0bda434c359839501d20eac80487e30faa0f040b284b728c6415ab0fc26d28fd58761f980271ae20504a9094372c1a515c18494fd2c37174c30d5619831a415ab0bd0bf2c2b17b41075601897e015ca4087750faa5802b07c5d11f6e0e3cb075613881a4362b08c01f2339583e82b818b070a433ab06c1410671582e2f7820eac07580c21095f6ac13108477256078a62154ab02c1712bbe39aab01c18d21b5580602d95e5872a0ef2af1c3f3077156061f683ceaa4305041fc87f128e7576c28f527183e654940fb488b82d6103473547f182820fe428e45d18422174486581330fe1174606d8f4d01c640242e8813128d9174611290dd0422009410b90bf041e17bc8698027043a428c6b78d710bda5224ac086d528aa43441ca82dd0bbe036c7a6805b00ae03542e890d7090203dc3ba87d5078212dc08a45d1804e0874851822521ba35bc6b88211004a085c85f820f0bda5224ac086d528aa43442e8832101b6039444582571e9a038c80483f924e251b60b290568fe31fc419c52718036004c03d861f2b62030c068866b1cd63b9493890d48fe304cca3680e71ade35c43f890bf0426428c17986f102291fc607190090fe2415cafa81852377579477247f1842204cc06d95e321ba51b42f790d30bbe0b747a6805b00ae035400d8013233658040619473022a46ec86884b721ae0f0c24095210fe15806071900903363b92affc0c92339578e071900901ce35bc6b8821f044a428c86595e305e551b6108802528da437410c95f8a8db0b7406d8f4d00b6015c10880d51ade35c4aff94890da651b430d55ff81b6038c80480e50d2a0c14af1d5e32bfb0e3c82b55e38266061caf184e321b551b61f683f907e6434c86b90d1090203dc3bd87e928d957ee073802529120bcca2555f9841e42faafbcee52beb06240c18fb701c64022af9c6fd2bdd57c637785790e7d57be1c790caabdb0f541de55eb847201eaaf4c46922e9579e86a841d1dc9579614990ceabc7060408a8fb6abb7576caf0c59721b5577e6b78d71031257768d78ee4abb716c482b850d2bad576611991a8abaf061c0c68fb72b7a4022aeac0dd2871517e023945eaba7004c00d807aaba3072c16d55cf8022006403d55cda3be0402179c2fb05e61acaae5c3d5086555fea44957eab93011c1ca92e8ab8f0bcc0fb55c58472186aa2ac3f328a9071e11381c6ab8701d408a55c1872a17841df407f80fe025aadec13527c956de060919cab6b119c27855b1806e032403d527187b602cc03f9271086956a61e98395077a0e9c3de87f0ab3b15e49105593850a1902ac5c3d10fc651b2ac4c25d012d51261f99448ab07164c0de55818ba20c2aabfc13509a6044aabec0452ae31d84197c7d1065d08263d68208a87304eca1c5569842607040f1555f8fe648b400183bc9c1b00d41ee922c85fb0bf4253954290cf219c70681691c2d2316462817502d231baaa6d22f02d2568aa3ccdf10b0237ea93ec08b10a948be68c85851a2947866d781691a49352631e8d48a3af569c6a68d8505d232e28e1c0af1945352613f95bf04f92ea63368d3a953b126cad54a9b9962049c69e496f8c062ea243cc5bb0b7a2a6c54f860315391be66a4927d1abd19ee17493ea856719ec30a41e58256048c66440f1aafa03c4ad08879056625bc37c86610b7e16ec34c8729245e095cacc86e92b5256ac0f28169080e470a0f2cd251a22334c68283df0086079433684071a29470e6d78d6f19c63684ace866d0086079237cc96f0d5e0acc33086990e525684078957d04de0c0cacc86f92a46342c0c08ce292df0accad080f12afa198434c87290c7a09f437c88c59a16059c63d42b38c7a198446282b304fe08bc13e42b38cc218f446291c3042201d403185bf0b761a643948879245e568407881b104ae54dc2a78551080e564c29082b3045e1a04abf958b23ae560405e804512de048c548c76328f10ace03a80630c7a4d041598278918b198434c8729118a152c44448c58b7e16ec33086990e5221e491795a101e255f431e93410d5e17048ec88c500de0314065827f03ee0b7418280dd0202126ca0c8129243236bc6d283e523c12316330957d23b21a6439488792b4203c431e934100f655342a7826f0d5e1a641819537118a3614ad38a90918b) (ReplayFast.packedGroup 6 0x39aa8a1c18d2bea54a486d42f39e9a082c82b82f321a205c42ccd6131cd50bce7a68031008e016c86e83d900ae1dd405e875f0f7a0e541d4805b21ba3d340128d6f1ae2170c2e290a303ea05c4735961f21b1082e00d8013027e450c7db820b21b61664179807b01863b940d08389219d0bce09f94028417472c86991431f6e010c02d90dd05e643541f1813f0eea3d3401880571ade35c4260820b07e243441ca83bd0faa51463aa9477239f02cc2e6420b8036004c03d80c30415472e8a18fb7027e006c00983eb00f6030c77291cb0346436a8e5c3eb027e133c2cc851ea2873d34870c0e3201243840b58e6aa1c304fc06490d91c1b16940de42f387ea0bca3cfc3eb05011dd67a681252196048cafe451d826204f495144d5a8e61472140c4d728e6547a105c1a31dc9016e10590a31e9a0a0423c80f301ea13543ba8e6b02d6402486c80e301d603a47db805b0f3e435c562c5a5027e14823cfc05b008611e40188057004a009c6b78d71090243441ff83b921aa170c2e780b907c21acc3af879f2ad2585a3bac01b0eea435c240961321a11dd61fc962289ab415c0b28171201239ac07195df1f6d1276240840d21a10a067a687750fe63edc1409142874f02f420390d485033d343ba87f31f6e046c10590a30062015c6b78d71074e402407580e921b20a04ae980ab01a2435424e90d70b4a148428f8499092e1acc86884d507b65724869449d81a24354055811b008600c402b80d507c248b43bd80f705ce57ba140cf4d04161dd43f98fb7158a39ac86c811b0086428c018805701aa009409f813d21ae432c17380f70ef61e8c14081df27d6003485f849d2c16434a24ec3d709390a0602b8095245a38341f090d107fe435213bc2770c760a02562c01f019246743f4c245233d0e9e3f98fb70236015c00f801b02d639ac86c95b101924674203888b027e04f412b90d521a2435c86590e105ce52043bd87a30fd2077c00683a68fe7006c071900902ca05ac82b8e6b026256c23bac3d107da0fdc1fc83f321a6435486b90d1024e016c17d8fb680b70fe486b83f321a20fb4869839507ee435425f805b0faa57b217dc03100ae35bc6b880e3201205ac73591af23963b92105cf4d0062015c00d8d6f1ae2082c7db80e320120bec3ba905702621fcc562816b1cd64364ad891af080e222c1f68ee521aa434486991cb81665722562c131004e11e4a2a90d10902435c86c83f90b4a14823f9cd6f1ae2049c09290d7219657ec26c95208eeb082c7db80e3201205947a645cdabba39aa17dc20b1f6e35bc6b883d10fe6434c56290d107ba0f6c86b90d5026a135ca2895d2841735bc6b882fb21a62b14868820b07ba435c1ed90d50836436c1f6961905e704fc06895d284170bec86983ed1e9a046c021803100ae006c0128027041651d42e6806f01561d8c3b682f32c06415cad880c31cd63b9403f825703e607d416a91ce85e7007c00d8013004a35bc6b89521254e0bcc19c45cd802646a409f960320ad082e6b88d6f05f6434c56290d11e9a009486b820b0eea07cc2e685c30902046c021803100ae35bc6b883ad0f7a1d7c8e5942984da19028e5ce6b017202b4af347a980de0ce23bac20b0b863d346b88d6f05f6434c56290d10902046c16e94810ef61fa41d6420b9ae235bc17d90d3158a43441f68f4d0236010c083803100ae00940fb82dd05aa52043ba877b0f5248b4a1491cb0bbe17bc85f92a30415511eb0490daa853004c05591a9027a415c05e80af2bcd46ee00f801b00260094a144ac587da007c00d8013004a009ca2a85d3243e07dc16a86d5288e1aca17dcf4d0236010c018805701aa007c00d8013004a009c3f982fb21ae174486894550ba611e490f81f705ba1b5407b84af29f61dec1ff8e6b245a02e486a45d1897e046c012839509021274a4082dd03ee170c1d583230fc5127625f877506471f541de42fb8fe60c8c7a6811b008600c402b80251ade35c41fc849d21a20e548dd8755158a1f540fb85d105aa0bec8e585df078212dcaed51bb820e006c00980ab00f6050409f90cb2546415c18a80af23752b162e1839507f2046c021803100ae00943aa805d0faa1f7c1d58479158a574c29081bb2287581482b4ac5820e0504951820f0bbe0efa3f9c3d707a6435c24e90d086473d3408d80430062015c19190d707f21274868839522861fcc26090db2ac601743ef8ac50b860eac23c90d90b1e145a562c025158a07daab1c01b002602ac03d813f20ae02f405790d52a53107c772546f880e43623f9c39501aa1fca8a1c39501aa12dc3f9c10d0f0a1fcc1de4ac585aa3d3419190d7093a43441ca83f9023603546b78d710ba20bec8e585df0bda12dc26095e10a2d17b6086946f07810bee16a83f9003e006c00980250fe20bec30d92a72791174616a83f91ae21b54182952129fa186a24ec3f9004a009ca2a85d303ee0b54b0e91428647046c06a8025004e12743c1877706464344a2a85d308f207dc16e80f6864712743c18777023617b4a4085c305ba07da02dc3f32b16434202bc0250422016c2e88fb72c1e432c10e82252146437402b83ed07f20fcc86990d721a22b147a6960105ba0c8c0fb85c30bd92b16b0790cb044a437410e90a3042e42fc10880251ade35c45624057ac1e432c11290dd043a428c10b90bf0422))) (q (ReplayFast.packedGroup 6 0x15c1188227219642fc37e804503c5039e0708fb71ae20bec86980e51ade039c26e859921ae036c7a6848100b6428c2e2823b0456432c18086fd05ce2a7c3688a6e83c7141c0b283311042415c772922d03c6147211dc5fb00b608ec07382fb21a603847db84e121b6038c8048187033e466c82b40e78b32435c0708fb701b63d3424083a10bf60bec86980e700b601e40138783093a1a542588b890dfa432c11890a30bb617145c147838b32435c0708fb701b63d3402d822b044e432c85183010b9b1bf41738a7a8b330bec14090d289ab009c0708fb701ce03943c390d501b63d3407190090502435c0b583dd1cd6100c868428181c23edc02d807500f20a0217dc0e11f6e016c03a8079004e35bc6b882fb07ae0f4c1ec90d721a24374a1b84d509b2522217dc05901c23edc06d8f4d01c640240b2816b20ae4364735888b080e434486a82fb0902438486b433181c23edc06d8f4d01c640246b78d7102d646bc735405981c23edc06d8f4d00b601d403c805700b2049c09290d7219608ac3cf8231047242fc86990a321ba070426a84b70f5d0386070805b00f212dc03a833109aa435a24ec5f5079d0eae07594528663038425f84bd21a6436c2108ee500b601d403895f50662415a070c0e10fa2078c82b43238cb645620f1c5b326be016a070c7d120ae4354070811b023e3d3486580dd2012065c8cd40e18b9a009c0f18f4d01be03843c380dd20121f4482b8043020e015c06a81950646065c77290d3219e557c14987850fe60432006c00d03c10e9e1ca95ec83c700c4021805b00ae035401383ab0f4617341d3828d245a1e0c86883e30eee43741168233047242fc85190cb03820b9c0f180f70b8611e4af143ab9ade35c43c2849d074f03540868031074e402407580e90b310e9e021805b00ae06541918ee521a60f541d583a68b33035408680310fa2415c021805b00ea01c402b80270f0e1d543ea881d1dca068c2cc481d8fa2415c083805b074e434c21090db034a433c14987f3a3364a8a1d3c1070786177c1d390bf2546178411c90dc874f01d40388079232e0a4c1d347d18086041c02d805701aa009c08e8181201203ac07480dd1e9a00c48a190d5017a1e1c91687550f0a1f54086818d031657d486d90cf1dca0a4c21090bf2546434c11c83c30bc24372146c03507b648b202dc05b01ba036c8048fb7051a060482b47bd87d601ea3c3c3d107c60f5486e90d31ade35c41ed83e121a21ef486b428d80b604dc14687872ba51ef6a1b94750d651e1e06e900901b63edc06181951dc90a3614690d700e6016c09b85b103790a3602d80db1f6e0374804828d0646434a2ccd0db066306f42c990d8864706640ca9446851b016c06d8fb707a20a3486a8025097e0c8c86883f321ba16643ea83310785166619190d101b63edc09083d10086015ca3b85988647036c7db84bf07a20e54191803501b63edc090804300ae35bc6b89450851b016c09b80d121b216a40de420b8186574a02dcf4d051a038c804820b21ae016c3bac48121a20bce44590d880b70bcc14680e32012016c86e820b21ae0f943ba8f4d0062015c06a80251ade35c40b58e6b21b246bc2068ee521a20104916875f0ef61ef43c380f68ba34024a368f4c85e70a347a687f30ba201dc17990d300b6437410590d707ca3d3401283ef21a20e54ac587d50fa20cc41e047d18416435c17990d3015612ec86d841f1dca02bc82b87818b3a06f22e8cd6f1ae2127486a42f3851a038c8048f4d1ade35c40b587f31cd646bc1f482f28a3b02cc86a43ab8fca01721d3d0cf062a432a198c5df0bc257e2146cfb70086016c86e820b21ae1dd47a6803100ae0cc486984bf074e415c1d590d1051a02ac06480c328be39ac772877128750eae10590d7097e016c86e83e50eea3d3424083950ba2428c2e283ab0f7a2074af98506851b0a3486a83ff21b10a3602d90dd0416435c3ba8f4d0fa2166402d90dd0416435c09e90cb00860f943ba805701aa35bc6b8947721b21e04086851d062a433c205828d0c811f4602183e50062015c86c840d1cd602e49168821037a15f4af98508874f437486b83e5074d0cc67db833107d20f9c86a90d10b9a082c86b8f4d0902010c02d90dd07ca1dd40188057004a48b43af877b0f7a52043c3c3ad05ba170c2e281f7214517366b78d71093b02e48e743319f6e010c02d90dd0416435c1f287751e9a00c402b801f0036004c0129473096e0e9c82b85cd21b65054378820f2a3e1e1c3c287890fa248b440280ab00f604f428e90cb06621bf407a8506874f00c402b8171280639ac86c90d5074e12742c287648b9b3edc7a68d6f1ae24364a90900902d606542e6552181d2453495654739f6e51cca8f90db08423b94afa81950342415c80490cf21b2164c29892ad06f615eaa8fc20b21ae1dd406a801b002612f40c681a3034a043482b8ee5219e030c149851d00f551ce021805b21ba082c86b83e50eea3d3401880570036004c3c28789245a2014055807b28de436c25e94732397435420e8ee5015a472aa39c3e5017a15fc82b8509027a1bf4865546f88361084179d0d501663b92105c20b20ae0bcc86995f720ae108486d818d1f6e135caeb42f38416415c17990d507ea51bc7db81352ba6031cafb546f8416415c179914321a9500e0b891cba8de) (q (ReplayFast.packedGroup 6 0x39b2b1fcf631cfa05c4839563d89ee2fe2b1dcfa103463b6ab1cced11f2e068c83a506782ee41ca7e0cedd1f46068c84d4eed9d9e3edc7e64ecf831a062477a4ea59d4a419c7ca81a31d9d3a967768fc103223a92b1bd63302ee58d67828f3d03463a52b19ce591c02068c713563182725112b17c16d1fdd4b9612492e4ac5b0644751562b8c0619c2b14c43d084d541ea83950906ad45963699164ac4f317c624cc490bfe3152b12c60718b158861bf8352a9471914a51561f82e605d4711561d8cbe52b2b0dcef320e606247e551658cb617548b285d6ac2f585c82b52138046484ab0ccfed02de3922b0bce6b02ce4022b0ac3e11521584e36f84f70e050f2e02783cb0055583e06680e6ab83570429b560b8c063112b04c087082d581622c852aac070fb4afa5431a8621bfab00c0f5156157f627b8a7eabf747bc27855f985ae54a41ac55f78c3a175aafad5150c3a1752af9d5e700f20fcc0f985d6abdf1c2c22c8860a2a7175c8a985dcabdb541ca848358a2cb07ac8b255e78bba54540f955e18caa4ac4211943709ca1052aefc655256250dc20b44a98a9e12a29f3c6070d721914a4b9531053e22449f38278a9571a54a555329848e4ca2aeec37115b5576e93d88230b92096c33854b1852a52c42fa55d7a9c20454ae4c12f0609571e32586bf0b91570e23a8536ab831ab432055b78e3648443e9531b8ace4c6aacec6572b17092413c5589aa5251f2ab4c6072ac750bca9854978cce1914a988607292d194e329866113ed557e12295498cae190225ac56702a648e4398862d0c561a2c25a55338d8e181ca8f51bd8cae46f2a64c46f299150ce3319335286609f2a94c021004a056aa60d4c10ce1527e32686c70c0e547ca4f93e2a5ff5034a984453a5fe2132228c45108a55486161835d26b952ce161835b296525be303896eaa3f0c943708700a59b1b4496648cb8e2a232a951c6472545473e32391ceaa0b1a749a4400187ae0002197c21d065d53761e995c88eb309543ac51d98c6e4762a67c0472abd1b3632f86cca82f13e4a0b534f8aba4d3a9d8c6eb27614e9638493a4a557013c95553c38dce4f0a8e5c6d3239552860379444a2cf15a48b3410f80d2043a9cbc0db272d51ae1fc946aa90314bca6e46898c521a22a0dc65f28354fce37593f2a607153498150998da2426266cc63719b14d1e1649346a8f7199ca82480580962012a3bc0b72b1151d61ef95c080ff02cc03f467b842619eaa39c21928f550f60e5943c82131554084546f8ac24f824ccc56713314b6e36e92da892b08cc24a544b8466512a8ddc0fb237551b611895c6a89308cca245467845a582aa29c6ef2b394fae10993eaa8a31914a504d498c6e3522a23c3f928e950ee056943aa6ff08bc9bf505981664162a0fc0bf283d4cce32393328a8b15b42a252c38da24b0a434c6e310d121963718864909300e44245437810a56daa1ac137288913961f384e4a82b0fc4aa454038dda1cfa9adc6d326b5473601d91cca7870dcca67913ca68f08fc1b983429ddb06240c68eeca5474c1ca824a9f85aa2a7a8e7d2ff2a09472e0f8935b081a4cd28cdc2ab27a545660a6852886370c6c4f9864f0c92456218dd19b174a191c5d0914323362e943238ba1056e0c6c8e58b2906ca473c95190e10dce2b42951c36f24df091414a51cf85922b428e5d1cb23f62e728cdd1cb173a466c8fd8b28a337190c8e58b9d0d961ca42a58b8f0e82466a8e5c6450c9645665d0874717491cd6294917d0e690c6e8ac831b174d466e5d386210c4e05344378ad0a32f1d1c5d05159a2b21d045d251598c8e2e8418d91438e862e9a18dc31b15a14386310862728690c6e1bb8ba315a21b9c310884d03fa2b44448888f109e1f248708a6905820c9418d50e183fa18848708ba50c8e192c3278ba1173a27cc9d385fb0c1a17945cf50e18c861b3c3a38729174219143248b9d13e607c49ad840d048a09fa86ec3f90a41057e11a815ea1ab08dc30f47a587c202fc3aa47858da2176a1d6c3df0b8a467412b83ad0f4a0782254c65f0e5112561f9961a8017125425486b28003011c25f800b2abe00043c2810ca1a7010c0908762a1a307cc9e181f483c308642e281c103c1432e32b8680a17f0404082801f2ba607b48ce50a38196039a7dbc1911d4d3b9697986149ae3023c3204a9f85a600aa445c02903e9207632a8640900b04c493747f38e2a4d1a3e8c6552b264ac23d7c68b09051e8e97582c1270d1e7e25684ab0daa46e23c3c07328cd1e0e32c95328eff4774367863b0e511dd612282a92a5609f22ccc37d049e0e4414c451d87121cfa283c8952321016e02d841089ab104c20b865b09c91276441927b0b950cc62df85bb07710bee23785750a6d0bce158829885031a54352830484770d741a2422787221a020f1c0c901cf021c8ce40e1813a092c048405b8cc646742094059a45a2084284405780b6015c25b80e12b863eda02bc05901c23edc06d8f4d0062016c02b80d505f6434c26a80e721ba08b41198239050242fc85190cb21ae011417381e301ee1dec3bf922d100a51bc28290db0afe472a0f1c2fb21a60a0486b80e11f6e036c7a680e30eea4022073c0e721a203847db80db1e9a038c179900881cf039c0708fb70b32435c06d8f4d09020bec86984d500b200c4071900900b6) (ReplayFast.packedGroup 6 0x577abadc74327595b8e58196e3157d5d665a382c915d95d5e8bf96dd111e18a443156ab88b21aec5ae8b590c8e47ac440887b10c64f54918862f16ae5aac292575589ee36cab43c6bb0c0e5a1aba9c23f06c65c249088342a98f181ca639450a75b1aec1648b5d16b2191c8f5888110164eb4b0995f116714eb635d82c916b2191c8f58883109e0c3c188967b16ae1bb4af893acaea31164a01855502a6149aba7d57302060b641a9574d8f7e0bb2969c10b0aca05248f392d30a4d5d2e89b834aae931bc41e694df2e8f5184278518b8ace0dc4164870d08b2054cb93852d0c6618bc8c58870a84f1c1c4308863111a2204a1352f7859213dc22b86e10d760dc49d88db325ed5c9e1b882c902a65932aaac6030bc545f636d883890bb21748be8f3490af1c2c5ee8a990dbe5c9a37bc14d08b21c2c54c82c306ba5c9caaa86f70dba215c293852b18661554312862b261e4c94a8185fb085a19bc61c46f7829a116438580f50ded5d166b88160adbb1c2c396888f2dba2232af0c43f2bc11a3e1b0823f0c921a3ab58c6bb08ae5ac2ba1c54b22c15d061ba9171226e54c2b51c4572d455a2e40587ed0d76122cb4586fead431d9c403886b2d4145be0fc916e8f8b07749f187c505e15cfe21f96db09ca1042b6fc65f2dbd559e161823f03ba0d24ab382f0ae7b0dd4a59573b83ba0d9c7a057399ae205624bac14706ea25d442657378e8230e2b9ac6070c8a1b6c35d8891111e5cac93d880b05bf172416f8700ae6745f429357318bfe4b6cb97c2df0b911fd63fa8432ae5b218c4148524ae57181c2db86db0e121aec448888f24f6202cb438862ae53460c41e47e383223bba1d4c74f0fc60ea2962c3632dea4b12b93c45901ea1aec161814d06ba1bdc29586330c5e462c1a4433f867e43bab92c6510ba9509ea1391ea87970f2c1d8839eae471aec27f832d0e055c8643d913b23065312b8fd1eb0e3a193c1b589b8ae3b2134b8dc62d068d5c662ff8868a6034c3c98094deae2f195c13e45e98cd217a2b8ac17b0326496ab71c3652dc55c4e2618880ae071554261552d8c0e308a3b4c2212a591bde16186bb105220bc41687ed0f8647e424282ed06921bdc3188768adff47ac986864716b14eb6440887b24624eb4a01855509862f1cb8187faa75b220440a8883109e5bfc9d697118aaa1cfa986c3650e39130e36f84f708ae205440584c3261a45aab87c2770cba07dab86c6bb08ae13dc36f970b9b46218ab84c36325895c1e8f287faae0b220499f570382a62ce2b61c6bb2c2659d45ea55f7a3064f029d6d3ad2cf65b0c5ea53ad985a2f5c36e93acabe707ccaf995f6a6674ccc8f557018d3216ec8e68302adff2ffcb3d8bfcadfb223c42956fb8d96175ab7cc6ef0d655bde11f95b6adeb484442d56f38aaa4f2ab78c46f0aea14fab77c1651ec15bb601d803906115bae2bb873ea9cf1bbca7356e9828a457ab73c6a50e7d5b9616682cb0e9e1e740ef514b82a6159c8a58526adc71c74b42887aadc315a45e356df8a961ca2b6ec863242a4db2993c43f0d011a4e3848692a4b3158c9934475a4b211d48ba56db887e5a64b60549da93a21eab6cc71323595b5e3eb96d68d271a24349886323f25b5e44794c48d1318c434456d5a2fa1feab69cb4716ba1c645af56d18ace4c9ab36c655007a00dcb5d447389d613a435486ad08e611c4027966cad9f1c4492356cd82ae055442a566b9ae259aab65c71123595b26a618880ad8f559ca9055df887e577ab62c60d0d015b0e27b86df23cd11d623a84772cdb59b432056c18caa10fc20b56bf8bfe30c2b5ecefb1fae062483e56bb887e1052b5ccb5d267e2d52991c1d50d964c8aaaad21518825552b21cd712c855ade0bb8e32a543156c9504825904a1feab5aca270bfe28bab59c37f228d52de37094b6ad631b7cb57d42522d55ab633080f1279d5aae2aa9402ad5319642ee56a7807a00ec2ee49598d761fb440587050e0617ec34589590ba9593e22b964ead4b1b8456553d58b724f52b51c4f72d4345acb4fd68b09055a762fd8680ad3718349d35699a86e109226ec04f254e1374076513185921b04898569787ca0162347c68f069144c622b9130ad2b196c20a56938b8a0ea2b48c55513295a3e0b58e56ad1b03d446c568b8bf60e842ea5689832a3c02898c6eb22615a1e37f847b28a15a168c1923108b20534b30568382ca1212b40c04d009e17e2b15c6652c5559fe301916aa8471b84a11567d8dc20b04a61567b8cca180c36e85e4a4ef1bbc93b567996c24f1452e5677806200d424456758c061b7438056738da6176ab38d1df020559be2b6853aacdb0944126802aacd70eac0ac566981de1212b33c64d0b8d599623786b2acc700a41d895e6a2d71aec8b556618a56597e3198346ac271aecb0953af88ae4ebab2ec6330691596e0438160890f51c41d08486acb3007c08056578f2205ea243c6bb0bae0c1c2fd80ef090d45ae36f916aa86301dc03a861e890f50c42435655a46214aab29c7d70a5618bc43156518c06310ab27c4f7090959363868829105e218c8fc86310695530e35d94c2a13f427c77081a31f4d592e2dd91acac9300ec01b8276ac8f008c0138158ac8b10f420b4163804e058ab21c3ab02c51a3e3478634a7bf1b849ef564186020c1411786d303e93d3e7a7900b02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c192836b2cf9215e38a824f253e0a5492385c10b7a1abc107835900d65b32415d393267e2a3a1ecc2b72b39052e0a596c307b21bde3a08b0487b3052c3a096c307b22f7427b84790a2e5d3422c814b2d5e1964365897d05921b84386868f1b46215c1b0975a8d1f13dc35d96a087b35b0c1ec8c392e9a052cb57897d08b21b8438686bb029a1bdcb9b862f0c5214ac415882f23f21a3cbadca232ea30aa4b71573788b20b243869736ae9b052c3a096c3180a052c6bd96aeae6f218c41487d72e995abeb61814b2e6e5abc22c897d05921b84b61870d02961aec2db88630fae20a43a0974d88b21c3c0a6852b0c6620ecb56836114455cde3a08c2aad5f5d34b9b897d05921b84b61870d02961aec3a08c2b17ba16dc30384572d5d5d36b61814b2e9a1d04602574dae86052ab9bd6c307b25cdc0a556c3ae9a25f4b618aed229711648a5574d82965d444be83732e9a54c444696c30f065d6c620837305925d545059521028e2a041a5823d23955d6e62096aaaeab1b6c35d918aaea325f4164974d06e654c4b95888d0cce5b0c36d86bb17f657bc318814d10dd5d361ec86bb12fa1b6cb619749a3162ffab61c14b2d865d24ba5cd7b15f54f2623793c8ae935b0c1ec8aff12fa052cb9083752a615cd62a596df0d3614dab90c6070c8a1b6c35d972b2e6a0afc52486cf25c55b0e4be96c32e3b0d74344c32506e60b2436d870d2dae1a24b3e56c3ad8635ec0a556e9869608f432056c392fa0dcc16483d90296577c54956ab86c24d1a616d5310e5e30b2549ca93260a2a3aaefc6cf2dbd4fce0a3834aa777051c43753ad86e60b2429b91750aaa0514ba58730a6db287450c9305ae5654c294ec45908ae2f1a898c02502b1446607a87672e9925f60a5874112f9409e30186e123ee202cb3d83130e0125f655f8b5f06ee2d7c55f86e102961aec1ec8b592a622244447888d109e202c4be8b570b7259d4b3d830f2e5657bc5aa8b471af7152c3c1497d92fa2d1c22c95310ace223490a93ba92fb54c44478815157e117419f8b3888bb15a49f943d98e8e052a19fc46f0ae65d248af414b8d76052c19f83d908ba25f45818aed0e862bfc32391eb110221ec40592312ea22bf4301916b12ff57c456f497d82960dc419f493d910221ec431923126d9240637084f72c260c54262445d88ba0f6435d86e106e630fc602930d08b20b24386888110f6218c918862f0baf0534b0243d98d7624041ec837116062b7c36f874315fe49dc98643d988ba11e4480851706e630fc5ee874d05621aec986866b09ee115c1b9897f12fa0b24370870d0d76220c44087b1102a202c431961322d616dc31886231af60c541948327064a17ec61584c715324e9c32883d90da6288c15285d706c602dc0ea82669203539c1b8845d86ea2c1219fc33f0e86052c5ae833f08ba2d1c55f86e10e0e4eb4b55445d8e222afc37087070d7611e4a7385171672115c27b874316b24c142de94030dda155408593b110262004435961322d60c94186860714b221845aa8cef0da6116ea448116867f2afc0a5837716bd080e0a3902684031f741a5414b92024a7435d833f22321d0ca7395df02962c0c56f8aff15fa4c3427b86df0c0653aa0a5c70d0592052c61b8bdb2dd230c20a5c2c90dc21aec1b2930d2262508c441888110f624f449d8bd717aa117422d884f1046202c8c186470c061994b3d86710cde5b0c37f83450402080c194814b0e9e1e92b74c6032d61446619f86bb2232486e5818b0515fa486c98651198e9a0cfc88c8c3f186219a432a814710de08f411f8a2105620a548cc8278ada70d94b90930c867f1c3423c833f0e86500c2aa85750a2e5b4c58192f717b55b4ea0185750aaa1aecb7496d32e27220498656e98d760b24bad864706ca051c97c433f8b7a1c4c35d874d067e2c0c61f86e10592463c5ed84570d260d84aaf8a20aa071c4c32081472ebd463e2b99502867f1d3435d84792d36145cb748adf160a0d9498684f70dbe463c43d913b23060cfcb8e56ff86ca44c2b74c2c92ea61b84b4d85bd0e26557cbaa569b8d7644645828365261a1b6c43d913b2306213431696e9068d446635d8db5859224161b2930d10f6460c9ae490196ba4a7435d975d12022d5cbb18743260a2d62480d75d16722d7435d89010e86500c37696ff0aaa5c4a480d29d08f25d7428b8b3909ee36d422b8abf120a240438986bb0e9a19acb4d86550c8222043f6880b087e1214241961322d6446407983a107be0c9c9338415015602248d8575d957e4a7435d975d16ae539cbb1cb5d16be4874325864f16aa2784bb0c5bb2db15d76bae857528055d763a68b5f2d3621ec89d88530aaa540ab4dcb5d27ea4e4cb5c89e12d362962982c64716721aec5ab860322d64c1443652a38cce4a8abaac4790a2e1aec50097552eb95d7e11e886eaebb288c5008457284d5d6e23c85170e1a4bdc5eb56e3848a529293bc8831102213c405927715fa5b4ea0186ed0aea5c0c56f52778d76180c332916b0bc61bfc56f83bb09e615d493b55df88f2145c2dc8db309ee2f5294ed29d0d7611e42a98db72bbe5b4c22c96e30dc2218c3eb882911025d6c5ae94272dfe1d0c5af575b829a554eaa9834aada711e42a98c03168e0d9487855df88f2154c6dc8dbb0d765d64b7182c92eb61d34b698555235a) (q (ReplayFast.packedGroup 6 0x4a061b2930d028e4a0290dc14b06fa0bbc5818b0524362bb422c85672679486e0a5837905de1d340a586bb08f2554c28b8adf09ee2b7c22b8abf0e260e24581836f24360d9498685bd20e2220443d881d0fda460c11e9683068d554e1778abf05de2c0c0a5836f2d354f5e19293d6aa07116437084f725a536de40586bb0b6e36daa13d0e108a5282e43d862d230644f2177c14b06f21aec0a5836f0dc20bbc505942716be301438682c908b20534611d64d2aa5282e5058d7b18454f260ea93a581de0c02611c14b06f2052c1be8c229b6b1aecbad4c2385de052c1b786bb16be36d461f4a0b9846282c177814b06de1aec1be8b5f0592577cb578a989417052c1bc814b06fa282a6dbd68710c5308e1bc814a94170bbc0a5836f0d762d7c61595c1187d0bbe0a5837905dd11762de93c885df540c177845d02960e1c5054a9383e24d6c206827694171b840a5836f0d764e9454996e32e9254c44468c412d56462c5054a9385921b840a5836f0d76462c0a38bff2ece54c222ec2ef2a061174b3f82c902960dbc611888d188235ec395814b06de54845494c23aa62214c6118db685df540c5ac86e10cce117432f82ef11ce2d1a177c14b06de540c5ac9531111e202c3e1845d0d7659fc52c8325058254cca8f80f505de4c8c5aa567fabbe11729d2c6e102960dbc35d93a5059259fcb57c32506ba03d4b6382ecacff462c54053a594b22d1c160845902924e92b3ec16d178d540e3a3845c985b0c94b09445d8e5611743a64c23867e30b222ec6e108ba0524b66445d82960de422e482b911a1efe3ab933e88bb20ac22e8479168e300c2a9815d06ca051c80f445d8caa1efc5ae845d1852463c2dd8c310cd2540a3dfc72b0dc2052c1b786bb2cfa0b24ba987bf0b7a5a6cb6c8a0112fb115c4be47bf828e0b243898c230b76592c40e87bf047a19a44374c2398460d94870921cacfb1c4c1b78b550b765b6440e89e10522193c9e595e18aaa4ac294ec32501ea0d74176497d86ca1a4a415c14b0b8616dc1b786bb2d5e578494e967d12fa2204415567dae3a2d72af0c14b06de1aecb57929d14b22a5cae0c2c92cfd4a760a585c30dc20dbc35d84792cfa4a748af845d0c965bf49e585bd0aaa578294ec5c30caa1b840a5836f0d7611e4ae092ad253a1174b7e85bd2bc35b64af0529d828a1cac37096b92dfa2d74618929d0cd217fc43795030c4e1abc97156fd8c964cfc90e887b16ae44ec8c182c92de70d94a6256b98e2616f49e48d7105aa0562ae0c7130b861954370814b06de1aec23c916108ba192cb5c863d2de65702b5cc6552db25cfab3ec7130b861b840a5836f0d321a6c40e823d2cfa14fc2aa8731111a31043ab96b9028e5b56164834aacfb052c1c2967cad5f2d1c60197592cff0d940a3864b25f159f634c86970b86195423c815d2c8e35c440e96d902b2093406e830103ea01e403883b901ce5aea9bdc6e109ee15949bd56538cb65352549c14b06de2a4c54c564f85921c2c0a997272aa7594caa955db81ca045aa4ec3632ded509e1be814aa73b1bfc337867106520c9c3d251cfa84e188c314949d23d511765ed814b06de473c22e529d987e1cbc19f8c3088bb11745ed527788ba473e2b488152df936de2b48bd6997f199c8e7497f8c0e576a474c7c305d51a261af86888d1f1b4c34747bf96ae286c164975282971efc4bf8b030e822c1436d814b15da1d1c57f866711cf159c0a496d50e59052e3df897f1606152c0a587bf12fe2c0ca8b88e711d24544b57802b0e822c1436d87470f06570c57f8afb0aaa199cb90872c99774fd40a4970692ff32ec3df8cbf149203d49c988810fda2f1c4bf4cbf8f7e32fc5768cbb02961aec99882d1139e0d4c9de8145110221ec40592310ff615543a194032be22bfc57e967f15bd32fe65d87bf1b6e292465f93929b6f1efc65d814b0d764cc44e793bd197f539c56f86df24ee1d0c57f4cbb8f7e2c1436d8cbb2da22bb265dc7bf02961aec9dc8a4906d603d438e888110f622143f6913b0f1e2f1c56f833f22be2bf40a297150e5d2f1e35d964e8f7f052c9ce87be927b1abc90247bf82961efc3a086bb08f259f4ba78cbb0aa65da4383971f197e4a74440880b102a1efc370814b0d765acc91582bf0aaa218c49e8db712022f1abb4ca21152e03d41b38f62a6db15dca014cbfabe21efa65dc14b0f7e215e2bb922a8f7f052c42b87bf2a0a092438a97688f7f4db4b3e8a9905820c940a588570d7611e4511974f01ea0d9c65f82ed19761efca5b8459180a453434e96dea6db052c42b871526da0924a8297698cc21ca407882a928fe45dabb3c6bb111a5cacbb28bfaa6db052c42b967d2ebe4db2bb2d21508b214ac31795eeaec70ddca98575f8e2a093c32c85bb0c814db63a383770296453415f8479249255cc549936d01ea0d9c7ad575d8ace149ab20c38d2c814e962b393a4a70f16dc9c3933eaeb70c94160836b27b55d3638a881c90af215c0a5824f0e9a0ac414c852302964924b9bd14d2e67022c16c815aa74b4e9429356cd88b2148c1bb96d125325ccc39856c3878e0e7ab57c2d902aa0d4aacec13d0379215eace8856ad433a0c0bb8f6aacfb4ee40a5559d8e9a052c32885bb151f1c549234857951e1d340a582b10caa215a547c14b18062fec2db933f110225f49dc8a8092fb) (ReplayFast.packedGroup 6 0x300c51086571622223c3e182b7059230c461482452dc609e454b81d5064a1af48e5c35d05d530c637083730ca644dc3a58c031442195c588889124f60adc23486b90a8e4eb411e862704f25b640ea85bd2d7e1722588c7130e5e2c446185179a6064ad289bc6530e96300c1b09136980f46245454a9395265d54329833b03de2a4a588c5bd279d2a4e3298a93141e2e92549c6530e96283c5de4a83975e283e1b2929c93ff15b429f49f18d7a547a48dc23f10e12466a98888d18821b84164814d0ace1cd248ac88d18820dcca90469386e61b84164814d0ace283a329d3430e921a4c4ff865306e654c44468c410dc20b240a68a752d560d141a589f306ba08f4154866114d24f9cb718b9c8ca70dcc4ff9531111a310434987490ca6245c48a8919171e246cb5589f115061b3ca2d8a8503e22e42542c3732a62224493d888f0dc20b2438685b70d72525cab4920728a2218c05f8329064e10bc1cc92e895070dcca98888f10164dd49918a6693ff1a4c3a486e113fe0dcc164919714eb05342ac8a0fa2f21cd24ffc6930ca61d1c5ca46938e92194c349814b09f61aec37083732a62223c4058703064a1bfc30185fb111a31043f682c9260a5a1c38696ab14ea1b3c5418659274e554c4ff930f141d2a0e0a587ed180e4c3c28b8bc9269e2f1c0b9970c94eb2a144db8a830cc21b2caa9930f14e91a4e3a487470d2507c68e581f11526092ca89838d26f51a4e37086bb02965a1c32986932cfa2842349c6e10d765a1c27d83730e560b2411f96ab06c21f5c34993c31016115c33486ff17965404588568785921c34b434c23829a308ab43c55908b25d5a9bacb912a66299a329d3430ca529aea2894d9074213cc25549b5a0fa05d474146538e8e1d241b986e12d0e194ca98888f111a202c620865f2dbe152c8b9869b0d9e1b2c0a293ad26ea08f411f89b527ce29acb48c373268f54c44468c412a41194e387837305922e842b08147268e45fc32989f7111a03c462096e8a9b31ae4a6c53238cb20dcc37082c9064a1af41ae96d70f86202c17593232a3d5a1e3a4814b09f64d6c449875b0ac24522b3ec70f2d594d1e1b0823f268e4f0c8fc8667112a4d6c5d049b586e60b244df967d260a54cc4da567daa4226ea611c70d0d7611646114735869618b43198734ab83042c504556381fa01eaa55c3a10965509e2b38528937f0d841ae89bea78f091413c535b8ac245fa89bd34723f222548bf8555256912d6413913709694c962b48bce855709141558294a59318ac296529d8dc21adc4b14c2d88ce1434a6f4a0b879a13c24bec6bb05924a724b1c2c906e6438438d8a0b284d1ea6122829684e301c43d4426984d209c432046898ce219bc3d286fe83df1cac0a586bb0e9607bc1b9897d0d124b24a988963111e202c9518bcf185a2a2a964c37305921b8435d8bcb1832115c8e7496386e61aec95183732a622234620888f10160b249828bcf181a45ac2fd93a712bf5aac50a46898e96257c4b18c190d122a1a4b1c3730d764a8c1b99531111e202c35d8a8b064a547cb3a85fb261e304a4afc37305921b8435d8479264a4c14a98888f111a202c62093c712be258c60696ab142a4e9c0f8935b0cba17ecab186ff064213cc96494ab06021ac4ad584ed09d60e6c2c8859b153e027420b53c786e65704992c37305921d2c37086bb2da630624bec72b03de0dcc164814b0e961c2437086bb29924c944be86672a62223c3f6967d2d0e115c34988630c624f1ab43d71d14f959f61b995c092fb0dcc16487090dc21aec4be8aaf17e20c9422b961310da21ac430913b0c5221324bec37305921b8435d868912fa29e2992c14b0e564c940f753c7acfa21ba992d4c906e60b243a59027264a2fc4333930517ca5d040a38a0910de08f49e355c986ba270a9e3c2a929494c9637086bb26494dee54f92c8a64b0b2492cc3732da5409e1bb927695ff15c49e341ef83de052c3a586bb15fe409c5a98b7716fa2d1432391eb110220549bd50278dc21aec813866724b21164b688b4309ee158c79a888f102a202c8f3961306225b7292ccb5106ee5702813cb4d16ea496459f4aff82961d2c35d8aff06ee2ddc5be864723d622048138b710de2191c35d91eb1102202c37085712d0e0f34a8f86ff0e022994279832129be469c26884e90d36572226ec6d322ca2a7c1d591df09b92bfe0f7929502962bfc5a98b7d02961d2c5bb86bb0c8e47ac43d92312d2222044058883109e116437081492c0a18bc21e9687264a1d9c3808b71061e59eab43c5fb0c064c3c5b84aff8e961b8435d8aff0cce4a8c4738b5095ff2d34b688b7487974a9c1e5802a8def196c57f802a83df052c37b81eea9b70924a6d567f820e593637884eaab831aec95146f78ada4944358914c83df052c3a586bb0dee0ddc5bb8b7d0c8e47ac44087ed0f86202c6da8a650d7653245a2845709ee2f1c8b59613090603bc2fd860706420e845b4830126b6196c0f781eb21a11bde3a586bb29921bdc5bb8b7d168a191c8f588810fda1f0c4058db522d629943038b692437196c36995528def532435d86f724ee4a8c5a146f7a9921d2c37b4aff8762104237bd277167d052e90d82ef0e822c143a38aff0db6199c0a588e715d9052e90d82ef0dee486c177814b06de1d1c57f95312e425d2aaa9c6bb2d45))) (q (ReplayFast.packedGroup 6 0x2a0e0238043098d283e1b8834a93f727ec35d86e103de0c9c3a7870d05924e1c5078bd1181e13dc98687c10cb6220454686d30fda202caa949fb83de0c9c3a786bb0dc21d2448c8c208e9f116422b8bd089bb1d3c99f4327864e13744acc57526ad1f4e32c96a68f4b1d140a542fb8a960bea193ca8313f61aec0f7874b05de13ec3e0832712ce2ada193c6bb12ce27ec32a874b05de13ec541866b03de1b844d689a90f4a290411f8361154231443698147036e1f4c3eb87db101625643ad878f23820ca4193858d02fa02e49d14aa1950607bc4d489ad09f627ec33586bb0dc2051c0db87d30fae1f6c405875b0f1e4704381858d02fa182c3048329150b02e493347a5aea227ec3a582ef150607bc26e81b709f61b8462887a50aaa162441b880b238217fc6038c5c8f4b451415b8655048a1e92541c74713f72a0c542874c8e9f17fc4fd46898e9e1a22542d4c909b92a0eba184dc94eb01cc9a94a3386ca4be2498c6650c0624c226ec4dd142b0df4af844dd83de283c35d84dd0e8e30844b3c36512cd137650781ef09ba30844bec3650d76259e986895f90f6460c3c6c2c906e24d7226ec1ef141e306c3a481ef141e0bbc27d87c1151a25ac4b386e10cbe1e3460786cb0e5207c450b823f06c213748e0938310d91f0635d86e1064a25f43e0870289bb1b2c2dd865f0e1e25ac4b385fb0c065bec2ea8c1503d60ec437894bd23b613723c6c2ef09f61aec37082c90e1a191430394c70e6a53641d0847f10da202c3c68371036e051c4af93f902f1257622c88b1105214ac365862f12b9283e37086bb1417116448c49fba5c247024afc859106e1f5c2c3866f0b1a18b40c3834a9163196436584fb0d761fb440588b092bb13ec22c86bb2bde2452498d4bf238124661b8964e922b1d9c436880711635a7c8e0476595622a8c39ac5b7284a5362349c6f11415194e5c784f916fd118662092150e690aae3689524848313e45c541ef8ca607bc2be8a0f0482257437083730ca607bc5078241111a0aac620895f059229d2120c1ef26b61c4c1558a0f03de194c1b986e10592223c446880b1882118448a823d047e09044fd930523821a4c2ff8a330b7a2072120c2ab141e194c48a823f1162189c11e84610d720b243708373111e1f24120888d18821c4c0f7847924662a140a28693068a572440e86d50b7a1abca7f8a3288c31d94230891585920dcc4468c4127e51a4eb558a3888eb199c33744618e260aac5078653047a08fc51585bb0ca21902155ca0f03de15f432982ab12ba0b2437083730ca607bc5078a1505561a4c35c85b705520914386888f122a202c588886308aa198c9f3847508c229d45cc843f2d3a4702230c245253e198c13c81ed04fa027cb2486d5123208ec27986ff0bf6432c20184608d2729d4606447594ea3062155c1ef26b61a4c1549649048a285450781ef0ca60dcc370888f122a202c3318c0704fa09e404e8aa1265207b423a91c1150624c435c93e70dfe2ef427c82ab171615cc71c447585520914331827d180e59242fd8c2908ea101c8654aa1954229c455485ff23811a4e0f7935b055259240f7857d0ca61cac349854708ea1d32614cc4927ce5942603c7130b7a46b2469c57d0e991a4e16486e106e6223c3e48241112249ec603846908f20aa41228a15141e07bc3298aa111a6198c95a85470d722a1413c93ad155e0c2c3138297083e1a4a603c1ef122a4d6a50aca0f03de194c1b986e105925d44bb08a15162329d45454a15aec2197412282a904f2075450781ef0afa194c1648325142a223c4ae4a158d7a1f0c8e549618e2619024aed29922fd246633193292c921b54122929f04f209f40f6809f013a103420386810bf61bfc27991bb096200ac07e91a9073d11d615b86630e26091494f84750f4b09e40f682aa8ecb07bc2be8653244d0aae33182b704f24a7cb6c82ab070a4762349c681082217eca6944618966112cab1439982820e4a0f7c6530e561a4c33581ef0e9909060228043063d08ee36a84ab095e0ed4ab141ef83de1a4c1b9891883df0dcc3498c31028e285434981ef047611e41b99531111a3104447880b112249ec32986e105921c341a58631048609048c4896112ba5d4460686b9292e55a4903945129b2218c05f8329064e0e641ee87650f4a11843a74a9382e63c4250ac1ef0d260dcca98888d1882194cb559189142908eeb488653180d07be1b98693152607bc618865304762c4435c86bb18512c46329823b06e654c44468c41111e202c44888230cce1b84164870d2eaa24bc495814d0696189c318824304825d444318baf08ca118cab486070e9e4e7211dc2c906e654c44468c410dc22c440a6823a9623308c53841ef95260dcc3498653067607bc5888c318d6e4a8a588c6532d2229c458886b918535d445414b118ca65a44538892b125e095c1b99531111a3104447880b112249ec37082c9048a0aa4a528baf028e525c32295690c0e481ca2894d906960ca419385c9017e0f74120926c95271a4c32986e106762a4c35d918b03dd2a4e1b99531111a31044fd86b706ca32fa4fdd6ab13f51a4e50786928e6b4f7429642ab8e260aac8d685bd23311a4e54986530e6a30dc32991890d26306239acb110e96194c0a6852306e61b84164929722fe2234620873496230dcc32991370e96) (q (ReplayFast.packedGroup 6 0x2cb498285670e322db28b3c08b25712b0e9f08ac2949f199c5274b6187d60f3a4f2c55f27e120e69718b5722ce2dbc91e8b6b036e27945a58547256a20e42aa888d11261d5c3ad933f0b122d8427992c2a47b27945a5854725c62d5c8b38b6f036e27945a584690e264ad491986550aaa4584b608577087e2cf443f808716e21b942128159261246bc06e85890d3248f29bac08b02b1459e3a392e313ca2d2c9198145256a2dac2a48b57036e458441c8577167a224c5b8879922ce2b0a41cc9e5169611a49718b5722c214dc59e857710722dc29adc2b72e2d4c7635b931c94bb0a9411082230e0127969718b570ab605245b689e516e21b6c9a18b6f0d6e4ea24f2cb6d02924b8c5ab81b70a4605742ad935b105a221494c86b727264cfc9de8a5d13ca2d829adc52708be2cf437785790a3a3ffa976d0e923ea4ddc91c882d0d06188497652e38e922dbc3a58b6b0c8e2db435b874516e24b8c983917ca5c71d145b8856725c54d4e0a48ffea6470fdcaf548398aba1b9441c530d8e822dc2984d3130d6e2db2982c74516e14c0e23485410a6d4bde5b692f70e962daa97bc4f70d82115c32391eb11021fb44058485090645aca6c80f5074217ecb3c52e3a3122d2a94fc74916dd27968ae89e4a53b09344b051698db615648b452998e822dba94bc021004a0582936c6950d2e17d414194d4a4374c3c55d454588de151290cc2132b35472e35983ab0a6605828d4c3f1007a0124062815ea2f304dc8dc516585b20d6289cc43f082144de3789670a2374ad42dd8beb099a4b0a474d15706d207744748880a13317ec833d5c720a3210499f44b586ea12d26f3c6af2e0136ce360930c9b470f7cb494d8f82e2419a624c65b2cc530c612995f8803b1c4c40e4017803a005a616c5592611043e030810e97d72fac84c4c298ae230b2611c6512d892fae368917888bb1c4c22e45e98dc617a25f2c6552d752c4632693e29543072ca364a17808a520a504c129243127ee35c92e285c31af417047a38d861e8a4d5c0332af925f62fd85ff0be631724b5c5fb0bfe17cc62b496780e2187a4aec661227124c62ff8c4a92030d741b089c491631bb42f947c1887e108a1a5c36f069515be327949c890f15bc928447f86b62902177c97d05dd0c9e2bb853685df11fc4ae82ef09f60c9c4588457090e1d043e08a7c88ff257417784fb064e11e428b88b108ae116422a84870e822f3c480847f0e7614c41b8820288ff22c422b832708b2121c3a08bcf12ba1154177874317e21c4437082c9067614fc0a2847f17ca16ec369865b12622fac30191c12d9621b43208a09188208f41b0834892631c44376966a88ff22c422b832717e2257417784fb08f2145c24386bb0dc2170c303864529b2531c439847f109e0df4a018beb0c2a1994498920d1eee44bc2f1858303fa50d482849018a6e1cec1b8911a91630c9c23c86e1059222c44ae82ef0a2e13ec48083651b45240635d870d10c65c4a458c8b10b72121c193847912ba0bbc28b84fb1bce1d042a9890117d61bb448ac37d2dd522c624383270d7611e437082c90e1a2184409895d05de145c27d88b10e661d0448a48b18dc2121c38682c90d762184409832712ba0bbc399874111621d0c5f848b18e1a13ec458495d8e8a121a48ac6e105921c3453e83250e0621b44308d8f070a0dc46d94901890e1c3448085550e764bda480c55f1bd522c635d8735122a2f92347c55526a9121e35d89670d1e115c243832703de1d1c5fc468f864e1aec23c82c90e1a240434789ab0a2e4c341b2970d11011a3e4b589011162121c193847903de1b8416487c1156e26ac17785170d1e16dc2dc8c5118ba18349d38a4106c2368a347c6550d761c3443187672d6220a440385fb09060e844ae8c210e2610fc20a89af18ba17fc3478c50935f16f434091db056e54624d5c74b090d25ae3a3848692bb155c0a687fa920322c424383270d7611e40f786e105921c343a585170e8e2fe498683652e162202458c48709f61d3e3a5814a8e67157c9d844878e66115c19381ef090e0bbc27d87c114fe1d3c3f8d5df0e991d9632f94588e671aec37082c90e1a1ccc431971312011cce1938479090e145c17784fb0e9a379c6d187250e4e18bc3f881ef0dc2152c3b288b12d4e20a4399896b0f820d8454681f1142d1d9624382ef09f60c9c23c85170e9a379c2a5862f0b6e1fc40f78765181e48543994901890e0bbc27d86bb03de1b84164870d10c221b438183251202318c55b873518a2245632d86d31229240616486bb0e1a1b843b3880710c221b43f8848705de197c3b286cb2aa51d9627d86bb0dc221b43818325102607bc164870d0eca1b3cb6f895d0e6a2404607495d90da204c0f786e10592306c480c5571202308a3f8c48705de13ec19381ef0dc20b245f987c114fe1d3438686bb09f61cd45f3865928b21fc42a58bd0922b13ec35d886112291fc632c870d029a2572243c3270d7607bc24384570e92259c5fc46f786ca1e32243c4870d760d941b89422890f27ec2a1832708f207bc3708aa109ee2c442db8de70e92165c2d689ab135e3144928950b0f82196c34d86b108ee2adcb0486f722ca07ac3f8848696232a8427b86bb03de1b84164870d10c21d9c43688072c260c943a48c63156e1cd490d8c5095430c9c0f7874917f1) (ReplayFast.packedGroup 6 0x28f49dc8b7922e21b3c3b3843f04061a5c34c91ad147a193432a93b916f21ad434a87d90fb649ec3c788950bf6171c1d08be50822024c2a18c3b036e051c1b0817c912b47e444a87d70f920dd459d872f18b12cee98785f5163e2fd40fe925295af1a6c34a95fb09cd1a361b2814708a61a3497c476795ae2cec60b918b0ece1ad461792a315e930be61793b9169d30be1b98af496771d9c59d8569185d49761b98b00985f4a643b3925d0cce080c8c58b3b0aaa1a6c99f88831046213c93d92510c961ad45ec833f185e17f490485c70cde219405f83a7874e4c54ae552998ece158459d525d9676155434d92510ece158461a4b8396320dcc5c1522786ee4a8a8c5cb3b15ae1b3c60e918b18761a6c2aa9250a38f5394337518b8ac21d9a5b6c4f517e92cee3b3872b0d9e1d343678ad7167630743b38b6d0cce080c4158ad70ece1cb43738af4989b0dd48e34b6d96da2b5c59d8c1696db2db43b34bad8d9e1d325b6c6cf244d2b5e35a86d50d9e1d9c56b8b6d158f4ee45634b6d8ece0ddc3b38b6d0d6a1b543678ad725462e0e9dc8b7296db1ad436a86cf0ece2b5c9dc8b7895af2db48a58ad713324c6a5b6cbc1163e1b9c8c54b658cce48e23b3cc4d175a2d9410186d50d3a1a543b38b831746116499f887b24620df439f85550a4e05140a9835316b51d9e6268b6516da1d9c5b24c4d975a2d9410186d50d3a1a54626837d2dd61cfcaf88b970aaa2e2422f933f10f648c4293814502a60d4c5984c4d975a3134101933f24b321ec9188994989b2eb4101933f110a1d6c5b28695189a5bacaf88bcd229306dc4f24c4d86fa2d925d7c3632b6d2eb65b286cf0d2a2ebc5d64bc98e1a0b2408586eb27011e560858794975f1b3c36a8bc108b21d1461d837d2be22fd427a92a0975b245460e4b838e8a2d925b6c74518012d965b293b916f52d963678c6506ca318435a82030d9e3194322871b10f6460c5a5c78d1641282e9fa81472de9080e369820314162c2a561c5770a7d282e10186d31586302c9dc8b650d6a1b545d68a0b04061b4c34a86e70dd6313c5f18b2b8af24d52561c2030da64ee45b282c916961ad43b38c4f0dce49623b3c69512290d2e1b295b684071b54369876715a62b0c3b386d50da62b4c34a834b17224ee49aa837d0e8a2cac2ba8b9d0a2e2e0c1b8810b09f23f54914820286971b4c3b386d506962b0e5618bb086971a7436a86d30ece2ebc5a586b50d2a2db443d92310d1e0d2a5b6c6d30ece1b545a586b516da47aa1a5c5270a521a4422f86330c4a2e0c8f5887b28a657c48c1834b16552ebe0a281532c422caa5b6c6470e862eaa561c1ef27722caa3b3c76716962b0c5d74b6b8d6a1a6c9804b67a04e293259dc69b17692b0e9dc86d316ce1d9c5a586d30c8e2b0c43d913b189a54c2561cb4b0d6a47aa3b3cac30ece1e9241bc647291d1d9e5a58b6d0aaa1b4c3b38ac31792497441b84fb22922dac41a48378aaa13ec34a8b490aea2cec261883722912db692e8bc909f615f4561876716961b4c36a869b16da2b045a4833f0a2e2cec29f855f021648a47f24b6d8d2a0bbc577833f15c2157c261888116d9497627d8b4b2532156c92e529995862f245a586d325322db6a47864716d94a6627d86b50ab621ec91888810fda116491ec48502ca1fea5e4c4fb179220cc91e855522912f265e48555247b2b0ca718766979348c45a5876715861b4c35a869d0d2a0dec1a987432662051499987fb1102130cb7595f117912b0e3698ac2a23f48a4a654f6f808e01142f4448b806200d42454db3829613ec9504baf975e052a5b7c3c709e12dae3ab8db2967b213c2f145878b12161c09480bd2ae11d9e3b386d315862cf43d24767967a052c3b3836f16961b4c35a93b91ede2dac6d9887b22762dba7b7c72f243a223432387571b661d2c5b14b6f8db61ad4426862d25011d9e5a586d316de2cf40a593b90ecd31361ba837715811d9e5a586d30ece2d9e3a58b66976b15b49284baf8ac206dc9714b3d967a2ebc35a8b4b09f62dc436e86d3158619a42b0872d2626161c447888d085a202c3ab91c123d617ec32193b916ce2ece158868095874ee45614baf96961b4c5b7cb0705de4ee45b54b3d8da62dbc58382ef27722cf25b7c6b5169613ec5b886d316dd2dc636e86470c0653b25b7d3b916db1d0c5b3cb6305de2c22408c6472cf620448f54b4b8da61b3c36a8baf169631325abc1b70ac254325a5cb0d05de4ee45b34b2d8db650bc8be4ac3961e0bbc5b4496f97562eec2ff8bb291d725bc5da47678c8e1ad48f588110dba199430185e3077659ec36985df0cd6185432385b90e0e1ad434d869523d64824441888110f649ec411880b0cde1c0437f80bf07aa13cc27f88eb06260c5c187911f1fb61d9c2c8847d09ce546c7b748eb842a011436982dd1356571c47587689073180c2fe8c4c8a8b15145ab8b6b253d15160db8839165a151427d8b6c8a8b2cf45b885450b1220cc89d8ac2967b2dac94c454596d62dbc98685610ad2159c5ab8b3d0a8a2d2a5b5c839165a1c645ab8b6b16e2158491e8b6d25c71b0427d86db264148f638c81b716ad2dae38c8b570e862dac0db871916ae20e45968647291e22143ad8b6d09f627942c48b3d0aaa4d5a4cac55b13291c6638c8b3d260a1b9441c92f716591c66a648b4b1072)))) (q (q (ReplayFast.packedGroup 6 0x1c623e8c21325411c662a184108b1b0bbc57c428382161322132c283040625f43b385ff0c0e17ec04186d50d2a1634132948d177e306c61c918b110220544b5930f077650ac5f942658ece1c642c6828301061b541328b9b05de4ee45a94265840625f43b385ff0bf6020c36a869504ca2ee45d385f307764cfc440881528564c3c5c642658ece080c4be864b0bfe17ec04186b504261164a47888311021ec43f684830742171432a86990d2e10fc40e8be50d0208f4049826b053e49b41328a348e33080c3b385ff01062c5c36986d50d2a17ec2f984e50e3116363a580830ece080c30386d5177e4ee44ff42838ece080c2ff860701060a0c2c6874b18ad163610187670bfe020c1418c33036e1d9c1018607010617fc1418c570daa2ee44be864b0bf62a146198213291e22143ad85890b1a10b43e84ad78a8a0bbc58b47d18aaa195434c86970fa21a02542c7670406181c04185ff0506315c32a86d5177225f435a94c9089a150c5f6841109ee115c1d084830fda5c12141c5fb0d2a0a0c2f949ff963a0bbc5bb42838ece080c30380830daa1a6c1418bbf13fe06dc5da814a93ff1b543b382030c0e020c1418bbf12fa1a6c3258a85028a14fc4ff85551872084c9a2948e950b1d9c101860701060a0c36a8bbf163a0bbc5bb897d07761a5c542836d1476198c12494d4950b1d9c101860701061b545df897d133e266c325860b0c121ad434d871b1102221440a875b0f1e2b5c0bd817d1872084c0798a850b192b5e92894c90aaa2fcc36f92e6850717ec1414ac7968a0bbc575497d8ece1b5404186cf0da61a54101897d09ca181c63185fb0bfe1c6462e49af96fa0bbc59147198d2e195421f89af17c9131e3a18a4c88a3131c2fd83bb116110a60db931881071d9c34d80830aaa1144214856124a2052a289c6db0a250a0e21f828288a7220c440884f10165c6418992da8853020c2b387670d9e4ee43a793b908a2020c2aa876704061ad4325845316d615842b4837702962cdc214921d0e31114e101864b08a2020c2aa87670db61ad40f783650ac215a41ba814b15ba114c214866915e1144e97f94d888a3020c2b087670d9e1b5456384510ece020c36a851303de159c567451388a2020c36a93b90ace2c9a228c5130ece1b549dc84510bf32ca40f78ad088a34ee436a86b50bf22ae495184508bf31d9c101864b0db61ad434d89ff028a4cfc1b2887b08a6460cb8d45138ece4ee428981ef0106155436a869b24a22b42289c6d506ee2ae2228c74b165d10a6369869b0d2a5a04a6f83cd261e144c28a85f915ae08b400995d30c3e1144053c0a70851098e13380b704c506e60dc817a9223182c486c21d2b8d22563038b2c90571efc436474f96a207bc57b42838caa1a6434a85f5003a0a0c3404689a4624c42109c4fb029503665ba81ef1635020e3b3889518b2052c3a58c590e9e116441582130ece1b6c10186cf0d6a4ee4488890d16ea45f432286670c0e23e4b958b2d1122223c44684ff24f6208c405921528a217243fd8525074608740e2808301b21a223a7c6cf04061d9c62c88950296084c415874f27722dd45a888f909ee53245a1482b84062c54415925a962b1d9c101864b0db61ad458a93ca9edf4ee459f4b1584062c54b824b6ba7722af258ac80b18b21d9c36d8213112a052c34a8b1509860ddc12193b915752c569dc87188f730f1c21142438ae22daa109c7b90ece1b6c101837504264eac943421386ea084c9f6876684271d9c0f78375028e1ee462c8891111a49ec4278c41068e209c8b883450c4e090c10982030ece17fc58a42138ece07bc10182dd0d6a171c2e4803507462c547b7971904265b9258ac6cf15ee27646038b148e9f1d9c62c88950e9d1ee63b3889518b2052c3a587b892ff0d844ec47b984061d9c62c87b909fe23e44bf87668f73080c3b3837503de1ee4a4b8a4c8f731d9c35a82dd04060dd43dc897f83de29323dcc1ef0db645f432286672ad2481c4488221236e02fc4bf87cf0f720a8a62cc2030ece1b6c62c921b06ca452a90dc76718b2080c9dc86d524ee486c5975277905645f290dd3b9112a1b543a58b28a2974a1c43d913b06ea1cc262cc6cf0daa1d9c563d3b9166607bc56c4895a772225247cc6db22fa5034a6c48958ece1b6c10186cf112a4f841bb81ef111e2234405875711f249dc8c591c1168617ec2ff930f0a8923e63b3889527c222343ab81ef04061b3c36a933f166522561018895111a1d5c99f88f90daa1b3c56c48f9912a224c3ad888d0eae223c101918b0ece080c40586db2382182c30486b509f61c0c3f686cf05ba122c47c8586912b1d9c36d925b0e5a1cc431083750ece1b5434a8ac715722254440948e958f1b3c56448958a8a202c26191c10bf6486a3b3c767112a316443b8c590ece158444a8c5904064cfc43d913b27c22b1a62ccc59229628fc94cc6990d2e46b28c5c64b291d452e9dc8c590406225432586b516f60d8c11f95b716411d9e62c8767229630f23b3c8950d6a1d9c8a58a1f16021b9c9dc8b5b06c6258a3b3c767056e19549e9876723161a6434b826d1039462e15b8655278d452e3a58766a1d7156c2b28bd898b31d0c3b34c2f8ab63ffa44ac7670d9e22543a18c64967743ac85948958d9e4ee45bc86d5178222548a58c1c912b1b3c34b8699235a) (q (ReplayFast.packedGroup 6 0x179e2b385e68c13309ca8b84c70916287c54a81f906d2077485945e7898e179c4469215028a47d43fd8c3b26862e8a2f3c8531601158e89d923108be158c9648f34898f131c9dc8a94898f131c61e83771601161e918931a898f2c041b795f117b2131c61d86c30916287c1b4870705821bac085922b271633842bb91571802220422f886289bb45bc61344c796021d041bb8c3c8987040cab99400891724f48a64487810e00aa228c6e716010c463899664838b071438d4203842630f427a8bf683bf003c01d8039060d0716908834883870d94b4241518bf64f12007c1510ece070c0ef84f7001e1d14121814a82a31d9c0e181df09ee115c36f800f04061ad40a881c508a21c1c8c593871102205440594d90622131a228c7670386077c27b84570dbe003c10186cf0d6a1a54b75874306f60e1426e86070c8a5364439886d24f620242e493c90909071636a81df096e003c34d84870a2e1d9c0e1814b04061b4c36786b50d2a0b7424584f72dd615dc3a1837b0c2a1374303855f225d05460a887670386077c0078695038a220434784c2838b080c0e2864b291e070a188c6df0e061bfc1888450838b1d9c0e181df09ee1b7c00782030d9e0714400886b29b21d0c60c41c583be1b3c3b381c3001e1d140a584570e662bda0a8c7670386077c10186cf0d6a0b740e2814b02a2304c245c55f091505460ef81c50ece070c0a582030bfe0542245c4570dbe13dc383864b23164e1c4418881110a49ec3f6881510161d6c1d2848b150613148b596130c160c442c343a385de29320efc00f0e8a077c0e1800f0ece0e8c2f382ef0e862b922f3c3a303be003c3a18f6e8747003c34a83a30bcb15d49aa43a38bca077c9dc820303861d9c0a5918b1102003c35a86950bce1a3c1d145e7801e070c3b385e70e862bca2f3c2ef0e862d322f2c1df001e070c3b386cf27721d0c26ecb1b05de2dd20efc1c3001e1d9c367869503be4ee426e8b2b15d113761778b2b1685077e3b382030386003c35a86070e8a1c12002c21b05461edc3d08763000a077a226c04524310e961d286090b8d0e8e27d84590fda4cfca7c887b246248f20e1c44d07461b5410181c309ba07145d093b9165e2b5499f887b230648c49cc44dd8746003c36a86950e8624545ca444d8e86003a1d1c44d0746070c3b382030c0e192c9dc800f0daa1ad434a94ef16562c92226c44d0746070c3b382030c0e1ad426e882b02f1137634a800f16561b5434c8697235a27ba226c3a303861d9c10186070c96003c36a86b50d2a08fc1b192872b6e2204405817916562b321d1c1c3038a4ee436a86b516524a644f9856f15a10c3e0a993c1059f1a442934083810614b2132d211250d07163a2800e8387003c3a2800f0d2a4d5436786d5001e070c2bb8b9883871b3c36a8555174a003c0e185791715070e36a86cf0a464ee45998767040616dc35a942d09f22f2456c4083905e1e6c0d7400f801e020c36a86cf178a070c1b281c484b3075483341c5a7722cd20e1c2030daa020c367800f178a4a1c43d918315b64ee43c68b3482f31b7c8d040f38cae466a007c6cf001e020c3b380f309ee2fe427f84fd09e607142be8203089a318c32289a9135a099435a869b0d2a15c4a6f84e718ba0eec36e86650bc6212c8fb884f1062216443985c90ce219bc96d821d029f02fc54840f3838a15f4041800f0d9e053c6109295135226b42268c6304ca1d9c10182dd0d6a05240bc80f310e645aca6c8bf90dba2bfc62e40f38c8a16dc93d85c70b920e94079417988b218ac332852b18ba20a457f880b22d62fe2079c82302921164338866f043602fc21987ff0ffa1e843b1876b038606cc0798635090a0ff440794770f2205e2121c4592541053e0a781c5889a2eb20a8c1b722d64d8c4f2414f8d9e020c00782650ece1a6ca64925117f2155422b916b10d620049d88b22801f080c99f876702a21b8400782651102202c8b5844d0d9e053c3a641c3843609640e181de82a3003c440880b02a21d9c17786b504ca1bfc109916b0106071412193b9158d07169dc854482a3099435a800f0ece220440586ff042645ac0a7c08315d62bfc58b400f8406192c13286b5110649ec2e383a32b8e00cc3b38881101645ac43d9231109e1c1c226808305ba1b7426e92db0dfe052c23d9387038a17943158665133e2fcca648571087a306c211852b077605440a9814f0bce003c18782ce8bcb1ad438382030ece22044058265110649ec32586dd0b8e1bfc23d938709fe13cc26e814b25b60e948b58823109e1134041869b0d2a17942f1830f077620343378bf30ae2139a406c7670dba0994441884f0bca220440586b5040649ec96d89112b8e020c16e89ab017e482458e44dd8dba1372226c43f08991ebe0a38348889b020c3678af10ece2a143d783a1089a084c0a5865504ca1ad434c8697082a46bc0db880d0dfe21d43ad95e10b11203636e86df18ba463c5fc47af84ca080c35a87af0c965084a4747af8ece1d2c109814b12d6099404182030d9e1ad41228a412cce211493d880d10e61ebc8e04a8581061b3c5428c2115e309943b382030d6a1d2c3824a858e9611646d987668e0b084c0a5864b291e220c440927b0fda202cae391c10e0a07543458321274a12124bec64b20a2171a4b5c6990d2e2072226c655089a) (ReplayFast.packedGroup 6 0x15542b092b510032e840a58800928f25ac4bc8993128e25262b4856117ad251e4b58979132615a44bc896b128e05548c48b870a863dbc0818a7901ea0dac7b14947932615542b489471292541a4c9c55513422674a8389a917e6264c9dc8ab1177e55cc07a836b149a48a40858f089353532499d499986f2545a4c9c55f231230e24bcc96b16ee25e42a1896b16ee45842b48b3e9323198ca5649798ac22d624b5c37d12d61554915496b92d657c459f496b8abe1d145ac493d8d461cfa296c3fb0a591ef602787bc90e7100c1cd8424909709c41c9480f875e5b0a369c55b0ac2307a041c0830da518b62a5874c8107203c3168b7306f626444c9862d16e6131c60b95ed256a200404195f117de212c58c480f898e305c2bb86d398c221cc40784c7182e18b45b988012772093c556891118be0dac3694911adbe1a741a848d38cc21ca243ad6a121e1203e316837916e520063168b73010615842af8c6128a62fba316c62d101e31842b080828c5b203c630893d101e3184400888d1882234c31684c7182e457c0a2887512d5234e40788d28c5b18b45dd8bef01062444449875b229118b63168c5f1222223462084c7182e203c63094d70cc245c451b462d922222343ab862c9223203c630808317de1574488496bacfa28da469c8d301051e561648794901f203c2638c1712d614fc351935492d7131c2bb8c16909715f425b810b27d248a428b8fe4901f131c60b80830aee2c641be94e717de0dc42af810b12d5131e425874112f2317c4cc8b73098e20b4442880f27260db45569331146d2666263882d110a18b61b2880e898f212c041899916e60dec3168557098d18b6425899916e60dec0a4862d109526664258083029a25e4af8954b17dd25e61be884a922345fc58c487586c24d32425c875010631842ac8801111a48544888c5f0292212a488c87518c2020c2ac8801111a485498d484b8ff64d0c5dd46d398c220048f1880e8a0f597c8ca408381062c62268c7490681020e48883770682212c60b856701062fbc36984d116e62664164850718a619a48c8888d18824dbc438450795fe0d02268c08317de0d042688aff18a513461a0884b182e24442b386692322224442785070bd20eec369834101062fbc2b8891106ee212c60b856706f240ac8a686a50d625d1c26845078682212c60b89110ace093c369808317de15c41bb81fd06f240acb9b829c899703a40ad40838682212c60b814902160d044258c1708be24441bb8567099606bc041879b0c56141a265c3411096305c22f891106ee159c05184cb0a5a20b444988008997042c1a0884b182e117c48886e70ace18ac8c8888f087a2054265491192220d024b5d2291fb11b4e1a0884b0da524f61b98b18922b1c2c22c86c92231212e2a1884a92231d14630487590e63182437c375028e2162425c56d0e8a59bc3a48c611096317c4378aad10e6501c400487386ee2c62437c84b1706003c0a295c313262644400888d0eae21645b9815702aa1d64168802b23ba0e1418181e703d628dc623836d250d21661b28be8909715a48b08bee901f1c7c407871c908b0dc492948318e8a0d02415c1711ced209e0c18efc901f1b0c55686bf188e4e24327915d146d20064298b188da7052460b462d8a4e117c263d5f117dd114633094d686830d0461a8451104d0d063698c3d0cce131c5ad862d143e0d049dd8b0086830d04600845118761984078823d12c118b63698c3d0cce131c5ad823f06c218b2369c4510da51e461f483ce88a3131c5ad836508a2200438f4609ad960df435096ea88a31144323874318690d063048c3b06821d1c61a43418f2230f433384c716b620ac1a0814d10de2c021a0c791187a131c5ad86330682203a415c791187a131c25a8b5a904f1d1c61d480d86ba05349a847918c121b4e3a08c3a8c13131c5ad8791101a2a541af82c30da620b40a9882b10f6460c9e08827068a18cc61e836f0c1214a2415c4c716b61e444068a9506be4e42414c87b0e3d1e4650f8b01098e2d6c0a6864f06c608fc3c8883a901f1b4c4169426901b131c5ad814d06ca1c5c291815d203e154c8ae8c270c961afc38d880190f6460c3c68b008f8316f42dd861a8c5b4f0c5804451898e2d6c61e84510c96309c3278a1f2ea22a541af85bb2db212d46004451898e2d6c1b28c3d098e2d6c92e8c3d098e2d6c228862d160244f43c8d1f9110e1c7a228cc3d0f2221ec89d845110991e46263949916b51d9e1b9947a8da7131c5ad876718760d943698c350ece30ec32394b48ecf1d0461e84c716b649743a08c3d0da630d4449845124051cce323871a8e0b1b9ca6246d586c6193c11f87db110a053438d868706911b4e3a38c3b0e8630f444987db098e2d6c58082c90dce0dccb7946cf848a47c2263c4c724911a3e11c83388c6b08cc0fa45e785ae094c1ac44c786f2131a26ec1f50605131e26386350bce30042458a1f2a2e5b7c9a195df0d962e8cab984dd152918d631a874d12f225dc2f38c0102aa055ca8b802b0ae60f1c3e044c7960218d461e85e71802131c5ec92290ad2042c7ec85311fad18d6af88b010916287c3a08c3b06da131c88f8bd88c135c4437790ea8bcf179c61e85230e8230ec2458a1f06da0dec26390f10aa64ee431a95170916182432d83b72bcd18d600786d10c11))) (q (ReplayFast.packedGroup 6 0x24c24c7c9ed0b762da479a85c103f243ac53249318c7a1abc34c8de706062c0414a42599e6a1abc34c8259131e03c44ed8b011ede0c0c4988acb06b6294a4c7c2591e6a1abc34c82a913b62c047b7830318be24c62dd8b0f1e6a1abc34c8303175109662de8259164624c407c836f2b6524c68cc898e84b3096407c836f1e6a18f42de874712620a548cc8bba84b316ec2de82592b3e2c8a12cc5fb04b12c5e2dd85bd0e96185207cc5bb01f22c3c5ad8b230b7a2c5c59085ff17460acc12cc259131f16ec5878f350c7a1abc31b8699131d2ea693f8a5284b316ec12c8b0e974716f407c8b170b762c3c2ff8b5b164609645d14b5b81f23cd435785bb0c6e16f42e0869901e21d1c3a489db126218545828dc1070e0e245d1872918a636bc6c18d4703ea0c1412f80792b76322c203958c931f09e418189db1752294a114c5bd0b8208a4107498d931e34ba46dc0390b8216fc04580dd0055235e323864b18950a1e31e8295050e37023e6cc4714810a1e2de85c1045a083a07ccf35131a03e46cc828701e2314c6c286af0d323f92143c2870d5e4532143cf350d5e1a641438ce30f9a4e5c18247cd9b3e0a1c6718a65070e35bc3e680bb1a6204c49b9811101c6342c8af8cd28f9b3cd46c28d9f050e338c1c38d6f04422adc2dd8aa30c961afc53287cd0f6e5bdc15147cd9e6a36141c38d6f04424e5c65e812511b6235c2dd87cd0ef22d6c3b183331b5e0f4417787c101ee01d406a811096b7235c55186010ec50a1e6cf8f351b0a1abc2dd85bd0b821a640218317023e35941078293050e4664108822d193a35bc1818daf0162235c5518b5b0c020a926cfcf350b7a170416e8d9f1aca083c149919900ea447e64e91d7223e338c0ca91b91a15447e06d81109b3f3cd46c2832505ba16ec2e0831719c6367c0888075025e07dcad34d9f85ba3cd46c285bb0b7a17042df80db01c6569c685955103ee36bc03c85e11b3e0f3c8af8c1f02a62dea07cc0f90d5e314c8a69099984e2adc1b28a6499a7054c5464c2786d60d745be447f984e2df423f8ab697473cd45d14c539e6a16ec2de85c101e21d1c0fc861512622e8e6e08387177503e64c68f350d5e1a64181911f0b7a1a6479a86af0606466431e85bb0b8203e4580863518a60d941b08a41052a1d241c48a231746334a629c6991e6a1abc18185bb0b8218d458085bd233218f48a6829513da314c3a3874907122d7c4988cd3836e351a07cc5bd0d323cd435783032332075418281df0c7a18dc2e085bf01e207b4154827d23b20d5c14b8085018200ac9cb80f92ba610ec6699099028e2df2669cd0319a60c5c68450998b7618dc1b28b69227a2ddc84c8680a27b16ec5b485fd20cd447e2de91990c7a16ec2e08063009207d488cc2a9052d263eaa28d2a931b16f488c8c5d1e6a1abc34c911f1b0a26344c78fe5860a379c9cb8fe4931f16f451a85bb188a17040fc927f155526362de8f351b0a1abc8a68545131a263c31e85bb0c6e17042df8699055209e413e91991aca0a5c18b808519c600ac9cb80e3060a342c0fb815300ea30548af8114a23f16f4357914d06ca151288cc5bd0d5e16ec0788a35229a1d1c2a2861512620d846d750eb83ba353286fcd851a5e05cca0c953719714146a9b805f01cd3f9667183171ac93dbe31e86af26cd3cd631e8385071a338414a49af935e2f126acc5712a46437a58acd591a7124c658a85bb0b7a020c4988c569be337c41f283e31bb137c6a0e8df09b6737942f08d689ab334ac2f08d46893b192c35f849d267d33862de85c12a3932de2de85bf0ae60f3a659cd59090232ca5dacc7f190a120463542b98c6e18f49a0807b0572432c5da8278995f17146ac4c6196e6351a599cb331af9317e5918a5306be2b2a62ccc5314820d944f64c5386c20db45be4c4796225ca4a594c3d8196573c8ce4bed97da05c40b38cae846f08dc3e04ba38b7616f45d18a2c960316ec2e08b00987734b412d8d30986b54ec13c4c27984e49d2619c63d0c6e0adc13c4c2786d20d8c5324c178b7616f411c83f30c3530066388d2d04ba34a25f7cd291a5e0b8c6984beda00632c25ecc3f90f812eee31b863d04f22eec6c14bc9874212c25ddc6990d5e0c0c6cb8d5f1b5e0b8c12d89c4813300ec3578699060a036c04c4bb5807618f431b827d03da033403d4bad8b7a16fc26b83ce9633127c58c409990aa18dc2df949b0132458a5d4c36924fd2e8e51f85ff14692e0e8ab949513d92dceab28d2896d7568c6984b5b8b7616f455185fd15552cce65b84811ae92c562de8b1496330fc41984b15962a181c2fe8c5a962b16ec2de960b189d2c0611781f495e3351c5d48d2c95cb356c2e28dc895b318dc1f78416959b038c93e4a37946e0d02563d601177d2ab655a80f517852a5655b80f517892a165df8bc30c0e2ec2541c50f09d928de0a58ba6943f0fd493245e9a4b6482c2f449ef82960d024f2c09302fd26b60a5891c93571b6c2ac86bb04261a24a7b49a98d6e2dc24c9c04f009249324bcc18b030a3e324a4c3eb07ea108a4a3c03b2bb120064b58947100225e44a4856917e125263a4894892f320046318bf30abe1d2461c480190025d0c6314801a99225e42b0880092f3155430b8561186d251e4bc896b128e53244c949a18096013c278499d85820c94a6149939326) (q (ReplayFast.packedGroup 6 0x33ca2cac0950b2a1e0452d8c47881a34fa52dc0a3188e34fa3c0c5950146025452d8781188f0ffc21283ff007a1ab435785bb0b7a013c8c084e5254a109c25284e101d9089e31b822695b300f4356807700ea0184037813f15b11e060518ceb084a03443c0813f188d1e060518ceb084a03443c0842a99d700f435086370b7a013c8c092a5082e10f4220841b037a04fc0874a5b814602542de80c90806296c8c084270ae2551c20681bd188f00f4356807700ea018456cc33104761ab434c83b5095e04dcae980fe94b7025420191fc8b2b028c04a8a5b0b2a311c56c8403084d2b6604a86ad0c6e1a646758ad9066212bc20b8c258b5e3092675c0a3012a0ffc2134ce58d7e25f2660cdd5193f327c25d84bd19d5327e6e884c119e1311e2ca80a3012a2f4c21344878096038c2434bd387fe34fa2caca5b012a1ab434c8bd307de0ffc19884af1a7e1654612c0d117fb04fc0de4bd3812a2f4c8fe83e7196e057431e86af17ab0e241a84bd3812a2f4ca0a8d3e97a7296c65880a3012a1ab42dd8699084a1394a7d8ba998e205dc6984b5b8d5a16ec2df869929f6578a52dc09501ba24c42528a5b16b634fc06e8931094a18dc09b91b9082e5824828815907124cc25d1d39709d92d6e06e8931094a37d42cd893b1a7d296e04a80dd1262129469f8a5b026e034421e81bc94b71554051842692630cc403b81008b8f083c6b543d187d62eb204acdc9012a2ea41e88d11012a16445d18dca87a302542c88a5a854f1a84356804b009e13b2097c049277d02561e88cc1054e34dc09b80950b8e04ba153c3d119820a9c49849bd8276200e1fa851e8b8f06f491b80d1018632dc21242a787a233040c081891a220fa464f412f87a233040978bd3054e06dc1a0412f825e371c2e38dc5054e16ec2de8341010618542c28dcd1a6e19b45ad42a7854e16ec2de88030e861852401cdcd025e371c37e8d8b100637241c78bfd1a6d200e6e6812f1b8e0a9c6e287430dfa362c2638585137904be672812f1b91171e3a182a6898f16ec2de8c24854f131c153874d0b7a16ec30a8dcd1b9204bc5ea8dc71a6e1bf41c78d8a854f1d1c6e483d1198218dc6718dc7087e371462383d1198210fc31b84151a16171c2dd85bd054e362cae280652a6e052468847bb81b62152153c3d1198237246718dc7087e37141f08637082a342c33585bd0b7e04b43008d75017e088421c87ff1006207c3dd8bbb054e12dc12b95812d31342e6e483d1198218dc68595bb19c650e403983f501e2007c8ce84149a17373426386371b8e1bf46c5843f071a1a02674d6592339131e263874706820f4466086371b92338c6e3843f1b8a311e2c28ce91a6d131e2e385bb0b7a131c30a8dcd0e9a37245ea8d37188e0e440688d750cda3712097c3d1198257546888d9d025e05a469b4ce587a233046e48ce38936154a63fc2dd2a45171e1e88cc11b9233942a9849b1b8e342c69b85c70b0a37145fec40719c631fa5fdc6790c29171e67285bb0b7a2fec5fe8c030d7e192c2e3933e9a170f44660863719d304dc9b581bc99cb37245ea812f1a6d311e1e88cc1026e560c04a412f87a233040788c4718fe1544a1a812e97ab03c41e88cc119c631fc8288bd499c705d46ce4c47819215448ce801f0fd52f5668881691b39127634c8728812b37246e583d11982311c04a849d2baa371c2c08bd39a6e24ee09b927891b70c543b4449d988e04bc2038c7e825f34440b78d9c812b372c6238ce307a2330435680950a7e0fa464f893b025d0fa602488da825f028c6e583d1198200e421583e9050e556c40281911a6d025667186ad0d42372c6238095093a139c20e8c9f13420f44660803909d60f14097844100f624ee0c8935f1a6d12766e385bb050e370c25d8bd30aa22f6c203893b1402263c0ea849c931f18f431b827e927716ec5e9864b0d7e16f45ea93bd0b8f220c93d85c70bfe0d02143c5bd0b7e1e4204acce31b8e311c6e583d119821a8435685bb0b8256ac2a9840719d20a1c27580f118fe010c4c78121177624ec5e98a0110420254916821103b607d46a94ce3988e0f446608cd387ea56ea623c3d11982311c69b8137197b06f4061842698bf030c0de4c5381b600e40258855010a109a623cdcb1746061c6884bbb8a0a084c2844ba387a2330401c818d032233a464f804b15990f461e88ba30b5637225d1cba30c7a0e249af955905292ea62d58d3697470e441e844878b8216fc01b848696b70e446ba4a5b830e372a1e8cd3702e63672143c3d10d421abc35385bd0d32371c1eb955b050d26f61c78d36931f12dc2de85bf097a13046e38b611b8524c69cb8ce8909b1abc34c83052b7d18062dd85bd05650a1e9558dc284b317fc2fe8082800b16ec8e6804d0c7a1abc2de85c10dce083c670822900d60ddc12c884d06f20d646c382991aa20a1c6b99437159a00cc63e8ce504ba02dc08f89bb137a1804002484d8b7616f42a28a5b0cd22134448888d109e1d5c906928714be1d1c53142598b7a1704107807519c216ec8e68d990526447a07cc0f912620dbc31e863716b60964154827884b303e44988ba304b20dc4532898f064a2dea5d1c0f906de4e6a5b4c049009a0a725adc63d0b7a4664adf8294926303e41b78f350c7a1abc2de869912620a548cc8302926303e41b78f350552) (ReplayFast.packedGroup 6 0x59c0b88ba8878700c4019802f14b631aa1dfcce10cf9000e040812b012a0ffc01e85bb0786141440d84330ffe1fe440f850b0c0a000c1df87e1094a330c018816500ba344c0209561159a32823f0c5bb0b7a505c5cf43bf8b22108a001c7e128be000c1df85ff12da153448f481b896e020404a83ff1b9e12fc676813327ca34540b289831989141604a83ff01021034acb43c38256141440d87d515b202f405d82371b9e35e41e182891b652b662828821142e533c6e7494b812a100c1ff80810b7616f48c084e5096e11e4252840d15b2565c4a54ad9880602542dd840d09ca12941ff80810b0a55e45ad8c82929704ac50b8c8302e23312498c0810256025420183ff0b7616f46f2958d017a24c48c084e5096e11e450b49318102025420183ff1bca02f4ac6812b1be2375c0238931191600bc5484931812a10342014059812a100c56c893100b210346454059812a100c56c893100b2103463c405980b22b644988403012a0f9c201809507fe020437e894b0b0a1034641494b880615341a043e7881a321202cc09508062b64498808107ce0ffc6f885bb09ca10346408c85190631e402386fd0b0a02f402c95ab18d600c454840599902011c64286a10d5a13b463684bf1296016256cc63d0b7618dc2de85c104222b64112821f043235346b1958503e92b6610885bd0b82365c10b820f1ad924c62018ad9010202540b8816719a224c46924ad98806020404a8ad902e2059c65c8d091263129406e893095b32b6404083e7012a100c1ff8df116b62eb466484a5066201dca2281671a312eb604080b5005e02542dd86fd0682059c6888bad08f21294935804719852eb61ff833100ee2ea454880472ac256ac6614ba9998a511468a4ad98102025420183ff15b205c4abc4b5b82e2020256cc081012a100c1ff84a5066201dca228167245d2a9e111821b0442357cac78d96954b08e492044038102100c64381751b4d296e639958f18f1260e25b84bf2a3633b244dc18119e5100e201887990f2020244ccd1d02ca332a43ccccb02e6369a201c095080621e41f495370c17013c2124605807e16ec30585ff0c0a226402e460b807e16ec2de89831136182c02e47bb80961eea3bec77d1a3921e643c8d1c942f0f8421992690a0921e6040877d82d2369a3bdc0bb016a31da3b0c12b023a33c233ec047008a359a26ec7811ba50f9e095832f8252364211bc0bd238503165cf85ff173902660a58a68810302540408237018a030c04c85b10cf9026656c80c300921a8435686af0b7618dc2de8699037a16cc2cf8391071e108c1f3918109ca13ac25784171ab250dc04c8302844f346469286fd1a1103160408237018a025419783ff044d0cbe2d5838f07221a6431e86af0b7618dc2e0832f094a1034198957704fa01e426e432f8d5e1a64182859523ae09ec1978cd08b2b16ec2e0935f03ed0cbe6d7863d0c6e09e4a1b8177191509ee2de8879154e09643038aa4846f03140408595012a08dc653941507fe32946468cab0d5e18dc34c8391071e3274182868119360b94ab74237994e103452d8c69192205bc64e40c5812a020406283f3046e18f406dc3890531031604a83f3046e020431e80490186036c09f9241045a031206dc0950102035406d85bb0b7e578c3568699095e16ac9af809507e61f0206dc0c300920fcc11b85bb0b7e578c31e8637026e12949208417286e08cc13c40d58b7616f45fd40c587120a52040c595012a325404083f3046e305c5e980950b2a3254062808107e61f046978d2d044234ec05f8cb1024a00c42df85bb2bc611e41f98049007a18dc2e0822d046634ac6949539008a036c69e9415082e021401580d501ee1dec3be922d065e422c18b8bad19ad036e0228d2d017e32c401884f307c22d6c69b9218818b16fc2dd80811b0e578a040cbd31a8e2ea4694821f0066012401e85bd0b8234ec1f1827b163234f40628d2d1ae602fc04087a121a6335c06d8855010a3004a8e8d2b18fe4faa040c3e919fa1db469f840d18e20204a3b40c59a76031405c8c4718e103165d48d29051234ac0e080c504f62c6469e8d471a760f8c10f8033009200f42e085bf0ec231c4042802b01b6335c0908a1706320c5c69a83851a5d1d8669580451a8e34ec1f18d29043e00cc6c587610f5a0e3469780931a56351c10f85bb0c6e105c25284e52b562c54a1f8cd69b172c6469e812d024234bc66b823523aa0ed4ad54d87894a34fa13dcd471a760f8c6588c4718e202e413d8d87024a049c69791a91a79361e5d48d29051234ac0e08d47043e00cc01e9003051234ac0248acd19ae285c5f6c319051634d213dcd3b188e31c405c8cb11a8e0f8c5d48d29043e00cc024803d0c7a18dc6968af10d02300413d88ab17da2b3466b811b237d2fb65f68c709b0b34d469482891a560704658863d0d5e1a6466b8319040a34c418483510f3a0ba433d836114852ea65d48d3e9ae734bc6a386fd1ae52ea66a38ba91a5e2f4c2dd85c1282a34f437e8d73109a4dfc1f48d7598e256e46984d738c6e2bc434080829753563c6588d3f081a2ea26a9c23923a934de2dd85c104ae18d46004aa78b7a2a9c43c44c7898e0d02688c54d09c9342e2ce893a8cfb2b640de42b58b7616f433e82b499d708943b14a5b894a50d24bec6bf04b225f23c0cde9097e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127202accf300a7014c02a85b30012015404a8407286e043c040409580a602ac5fe81c1021a0154029800900060e8435686af0b76170434c84ab2ab60a1c6f48dd30f0208249bf8095060637e4abb82371709082602981c100060e8434c86ad0956043402a8009015618dc31e82790d5e1a6410483050b29082609b843b217d0706004840700a904361c78052810335fc0588ca680ab014c00480ab021a070402a808100060e84356863d0d5e18dc02880ed2b3a0e0c38c835102b9070600183a1025f18dc2084055821a014c055800307421ab434c8055096204fc706405580aa043e1c8805280ab04340298009006e02ac35086ad0d5e1a9c2de869900aa0124028943701da03c40978553037a48dc298813f021e057e9558422825f1a8431b85bd0b7e16942c9847308460f3c03c91d8821b014c055863700060e8420881370b5606f2040c38b00ab55d464c80b31af1014e00480590156000c1d086a10d5a18f435785bb0c6e1704040805319fa04bc69d80b3017e32546968049010a0a24028943726fe34ac076841104ae34a4698835700aa54d469e810d046a550c8ea8479075a351c14583ed1a6a34e4276833d063212fc55d410d9a622fbc4c683651485014e02c800900a6043469d40538012016402985bb0b82057a040c00900b2014c2dd85c1010204bc69d815f816602fc64a8d2d07d24dfc1458d8481030204097c059001204362038d3e8103016467e80090c7a1abc69d80b3017e32546968289286e34ac0788d3106ae0a2c69a8319067a2b2202ac0591a520a2469581c10d5e1a6416e830327d61e7415a83811a69014601b85c10b7e04ba004c081016e04340af822f2ab60a1c0048d7719ba02dc6be84bf00b234b405595ad016e000c1d08b332b51002604080ad00b20ef400482290716335c64a8bed1a5500261de8081015a0164004828907163252004c3bd045e02540af955b050e0164028805500a6000c1e1838b1a7a34ac58a8d39072a12fc1e085ed0fee002410443c3877a01641c58cd6877b08bc04a815f2ab60a1c02c8229077a0e4469785bd1a7a351c58a86fd16250ef61148391131908de00185bb196612041098cd1195a17145f1422f845e02020afc08102be08be05c80591a7602dc1c88d7882bf000c1178081016e02b464c841d1aee33740af813f07ea043435086ad083e13c46c08519098211e4ad4422f8722057e04080b7015a016464a8d2d083e107402c809505122c546a38d390092335c1fa80ab00060e8435086ad0b7616f46a184f109822f7c4a18b7302be08bc426813b143d04360408059021a08dc2d785a11a7d08de05c80590b6234ea086c6a10d5a04342b884ea821b043400183a10c6e169c20c410d821a020405c80591a7637742c98422821b020405680b900060e8435685bd0b7e1a64143958119da328c6ec8de50842378425e81991a2a0fa42588cc509022e12040c08119020164638810d18d202c411b410d80b231c420e83c2810331b40408c6b01ae0f9c08681a318d104362608003072a0164638805100aa0ef40d287e518fa1e24149810d18ea0c5c1c18c7887cf020402c8c7119120f9c6348403190602fc63b828918ea17342858593190d17366358c6d00060e8435686af0d3204f409f884d18f22ed42588c73060e0b9c522450b80b231c405581bc880732241f3841f18d10f9e644808118da016463880b30162320c63b83e70a16100c643450b812a322c63586af0d3204f409f955b109a31e41838c850b9a31ca201c05918e202acac143e78166320c644805918e2167400180ab07421ab434c84b7097e321409f83f50a32560c25943c3990602fc11bc39118ed02060408c83017e31dc02c839118e1081609b958281030164638820501020eec2aa842a840b01646388c6d07d231bc0cc80819a16322202cc0b5015e0204acb8c6900b231b420f818d1911016605a808100b2565c04a8c8b015e31a41448c75083a32042f0823700922b341024237800616ec2de803b130217146394205816a02040578c692b2e31bc20f81871911020602c80bd010208dc02482891b4235a410283c31a2a0a2c0c28db0878717042dd937f1aae54dc662867b04ae428a102c0bd0102170402c85bb26fe355c11b82891ad2070404280530f3a0f0c6768205056a0c5c6d883811b190f0e01b84870f76566215ac05306320812040c0af0102101c65340818102101c20f848719e606346fa408180b2025420f8081056a061c69242b58b8201642dd937f083e107404081870512000c6818d011a2651d40e087f70f5a51ca040c0590102348204ac3f7056902060c2828b1b79016605d80bd0ef635e42038d7e800702540019415163221e2001c0950806000c04085bb0b7e1034af184a52b21000e00180590786000c285821907ce01640408ce1196a05c463a450b87ce0204282c97319a10f0e1e185bb0b824dfc6708d6087cf000c02c958f0787338437c400380b20254201808100060f0c2528139288a34640c095ab19e10f0e001809508060f9c001808102e23322001c0030786025420183ff01021614206817119050f0e04080030b0a016404a840307fe55e4252840d02722ea40b38c828007100c04a83ff1be20164498894b077e02040958321012a0ffc0018479066201dc2069597078601743fc84331906) (ReplayFast.packedGroup 6 0x1adc983801103c2193c04b86b723d60ef400880970e5e0dbc033806b00d201b42ef87ef03c21b6c08987091102004c301828d130a248447682b105de0a541278906851b16e401d803d0bf6180c2ec85db0ca2003c478892511920da44ce40139102202c441884f077a004404b872f24b6155403486b70db6004c38086ff10ca21a427983bb09760c4c471811109d1078608981e1051a228a0f0c011012e07849dc828d113a4e4c44087c31b6a227a0f0c097077a0a3428c4097812e0a3445640978022044c49486c1077a025c47a86e712c6242c9dc8379119a00e407a83771eb5025e008836906c623349dc890a8023004419e81e1012e22b20f0c33d03c2004408983bd0e121b6c04b88a3114e1aec1c088a508b20eb444e800f2dda165425482bf04261cd21d6c09711460e044528459077a227c3a48325075914663c088a0867b004401b803b1166091499a4011802226943ce88d5022624b401b803d0a32243c38a824f17ca01ac03688f7132e527c4c596530679146619d85188703197c01b803d0a961062008c01103c2044c4c481e112420e0446183bd00d2019c035806d11da1694192824f06f224444ab874908b20eb64d589ac87034ee42d2401182260ef439580110f4e0eb43d685550f765cd43a483808f771ae41de86db0c9a078401c8037007601ac03687470602165430f83210cce181ca5194c104b6097474047ad877a044c00887a7075a1d241de821311f21eb42cac747277216521d6c6b9007200ec45d800f0e8e577c18084a9124a0eb419088948f4f0044089803900765cec07a87a711bd1eb63a388c88023004446681dd002223340898367125200e401d916c80230ef401c8013002200ec9dc95df0602242c0b0895b06c223d41c28373029a405a3d3c1e112420a34451949f0e8e24923cec79d07791e9602192c08f3b23dc0f793b9121d1e260ee90668ef701a4009877a8f0307bc44f477b879a4bba3b6c55922f915065f2874c877b0ef4089c1132cda150401c8037007a1d342a684ad0b5a104a38cc2c1064a23a237cc6510bb9150601b803d0aa2197c20c451b8b6e49ca201c25f2151044e0088013022605641bf815b29ce100c2be8069007200f4036851f24561504256411386fa100c2be8069007200f403695f10a3e044c23484b10d2a5baa089c03900d215f4036851f00ce06f423c8037036e044c4ad893909f23ce472a816b1ff5044e0098069022600dc01c81b72552210c0a4855b1fe63fec7ff81a1251610847fb84bf2b51100e0348039007a01b43a284030a36588434e86b10962285428f451b880648ac3a2837d00d200e40098011007a01b40ad94e70a62147c256440388061d140348067037a004c008890302b2051c1b28039006e4a12201c4030e8a1d044bd440380d2019c01c8037002601b42be81bd06fa1d044d281b7142a147c089895109f2157c79c8e5520f63e8484b816b03423fec2018eda861f146c319830e8cf706740ca8fa48c0b3b7c0cc8ea08bdf410c174906089671ac425945ed8d2a1a8c25945e98d6212c22a0c37f00d200e401e806d08d21504a7385310a3e588434e84b08b9b3fcc9fd8f98893b3cecb478ffc87870d9c0a69566877b0f0c24e83bc8b43385c79881671e35142e0948f54893b0f0c034801300da142c24e890b0e1a1d0c04188f505921d1429089770e8228544d28113129a1b0441b84570dd613d44408863021633ba24ec7430786142c24e859592120bbc478449d8786142c3d283c30a16127444088370e82146647b82ef121d127628584fb0d76202c28c85950bf6181c2d0849d0e0516962d282ef120e078448745a591da078447b449d901614641be8a150b4a23bc24e88e28b4b00ec01e82ef064a241cb3988b88b4317ec37086df11de4c3c47145958d7647040bc86d90dc22cac47145198dba180c8e0450b91fa1d043a1892d124a10ec43d918311fa24b446f828d271e228a21dc64729310f0e21d83c2893b500c3769702887748ac1bf824f08760d52239c8e5117e0c944ad443b802600442bb815a8807004c1f3c57727f90f0e47d89a7126a4ee446c832500d601a419c803907ce5a347ac83c3007200dc70a806900ce3d44ac181751e5d0f9e47d89a7126a4ee446c832500d601a419c83790072004c088968d1ea6069478343c380725a347ab43bd91f624d44d382ef12250eb648b855912390e0646c88c10ab222fa19ec03b007a196c30e85d8856b084c5b8428d85525922145c5b1206d078636587d2812f09143309340800f02dc12e81e10f4e1e843ef876d1b46001c04b400d8b8a00346d1423780823ad40228fb5051208dc31d828b23320a3413b80c1010a467a146c0451f6a0a2c8cc8fad00823ad41448fbb051a0974a1b8e30851b0a3414580411d6a01147da82931fba22a445582b5116a1cfc37788af23a6180c7f542b5808a011c2f4428d8caa08da145c2370caa3f740228fb50bde3fac0208eb50526500c7ec82891f760a2c336841d1fc10a2e4798377133d08de0208eb5008a3ed467c8cf7051e1902117c02f008255b2114c66d07c60a92104c07100ea55748ce41c181660a32087d405001e5732086c49109421aca055c26b265502562bb92b480ab0c9496b40538a7e154a004c05900a6335c0048ced017e0e4466e40098012101c02a40818c6e)) (q (ReplayFast.packedGroup 6 0x117c36f84f9255d1f8623787e091b34d3c9a189f491ab162c43e871e919b1acc25583a10005232e2fe8b108bc71b7c8fb880b27aa178c25c86fe919303740ad48c789f21762412c2131049230e51b8af916421f4456d48c1849245da45fcf3302ea386245ec3250dc21c0a3e8c4590fa122ee3a080f91173197c54748b78e92288a183c23304720c1a306c60d2e4922d611a823104ed22ce01780b724590f5e09083d7097e2eea396c6db0ab21cb2314c62b0c525cb2438c1ff0ab24c2a429c225121908a611182288f77134ca8d454f8d4a1c4c3dd41ff8ab2224c398855911262d940ff87470a9d188616488708a9f156444993ed110a153a1a2c6910689153e398923910a61a0c31091eb163d13962a784e5256d22be0969570915b03fc01281f29157196c38a8641240a0954624802a915300bc019803500623d1c708840d1e89229e04381588b97172c4c348a58e96020a451c6910691228622c9676908319748aa45cb8c964a1c4208033006a1afc2e54005800a287a3dec0050f7908ee002823a879700141e5489f800a541a0f8c00503e120160028804913b001454f4759800a1d6244bc00522652256002949a90f30014997486b800a4cb2434c0052901219600292a690ab00144654847800a336229ec0050a790af600282bc9087001489a481f800a487a40dc00510a920460028e3880570014015407b800a01ea407c7150e2605723fbd199052d1fce13e824b049205623f7c6ad2956000a3f2c9f10a3221aa229c64b0d724cfc229921c8fc31c44b7c445b8d5a1a8c354869b08b5034e00283f501a51e561b887948fbf15f44d547d38d824a02087c13f021d1b1e05882a2801b087c00643c38d8e0f0a3e2c56b26051136019844c8bf3052c2fc47bb8da2446a2ecc6eb0bb1078635481e0838301040e047b3826206f23d8c6bb275d1eb62b293788f4f1adc40844e38d72138a3d1c3d32bc914b6231852c88e311c4b61479d88e2203a2a7c54f2c391e062bb842a8d9f0df4367477b86fa07723b4c00f23d11c6600787f28613003c1844305801e0c1236bc00f0dad08de02182368ce3003ca254653801e27ea326c6872e61182e38387a28bb735c48da45d988be4b4a2dcc6552e7d169600795d68b2b084c329452b8d924f6a28cc6bd296d13a635e93de89c71b6cab440018242000223ec03529b911ee55a8aad147e5cec62744738cbe53521dec1831d650eb6024860a874b063c0d08f9e8703063c0c58eb486b70fcc1db861a867b54646114307801e0c1a186c13302220454271948886070014991410fa46e147a086c13b021a043a178c6450c8e2c32176c02f015a1d52150c71505a253f2146c07300e21872133c6b70d822e5a131c6b70d86492a0f0c13b0922043a0efc46d2349077615493d082272ec40ee86c70c9a0b0c11f835b02262c443e2883d108e460c3d9834902d6099a089c1131762193412b8bc506762e0c0b1c35b047e0b0c0ee86c70c9a220c440887b0f621f0c8c1826705e205ac1a441138e8e2a1204bc6ab248d0246011816280db003c181406b801e0b54184406984a202a404840678fb647e441688870a56189438f403d870a4d2201dc6c1258e581201cc325010500de17482e71ce900b607a8bc6802b1b942ae94f480270b0428d4011a2ae21048ad4005877a044c00880970d6e0784009800511be07bc47e93b90e3222ea002c0130022078432783bd012e1adc36d802d000a225c00a88dd06c65c24441888124f61ec440583a5006e59b447886670c0e53643809209025a0a8201bc3a5101608fc36d87090586077494d97231b6e098c52e4015800a004c0f08011012e00dc01e93b9116e455c441927b1622181c5f288f0800b0014008836d03c100161de87090022025c36d801303de4a1c441888124f600e401d8db7000a4ee4b368908800b004404b86b7077a1b6c00985b70e124a1c44080390076218c22c888324f636dc0f0801503de095c45c88c908e6093c1bc82b1052a07f4002801c8077025c190801300220ef438486db03c216dc00a86b7006e00f415f830d03be32fc5f288c88073025c0098011077a4a1c440880b0e121b6c0f085b7002a1adc38092db0e06584c2fd803910c60afc01d81df118e4c3c45e403b80d201ac19c800f2dd900e601c803d08fa11ec7ae4015a2ae0da419282c12d91004e0f083bd0022025c35b86db02261c24034803d00d6019c440880b00da0ce4009892111da230c1928369002a1c0a009c06d00ce21ec8c181e1077a025c00981ef2e7a22da009c03b007a004c32d85d8802b1f0c19282c129860bb42408d88802701b4033888110160ef400880970d6e1b6c08985fb0dfe004c27b88df13e222ea009c0671102202c00880970d6e0ef436d85fb0dfe13cc380887b2276220c411801303c2193c0348015051a0c9446e88ef11c6093c1bc860d0de223c4333917d29621554a3391a6851b019c04b83bd00da21ec89d8013116e231c3069763119101b603388811016220c411801103c2193c1de80970d6e1b6c089803b007a01ac03682dd001e4ee414694710bb619442fd861d0e021bfc19084f303be1a94358833d11fa13dc3bd88fe867b04b401681ef11be225c47884fd0cce19c4150c2a10ed10a3649088ed05de241a033c01103c2193c9db8096802700440f0864f012e) (q (ReplayFast.packedGroup 6 0x30043214c6f800609dc63b8d6f1b06240c6a54c6d8116109a634cee118d23e9a635c3eb24c531a60d0908098cf1a643f74c5f831606147c545cda05206047eb40b381661732259c69d09652ea65d48ed897db0fd45f64c49a04a06047e94c4784420854824481b81da206a616c1971fe1305e76081891f0d2fee0c88e9e839f073c0154b698c3a185411996a8874b3abc1d28fd29657010c595498381762da22e6c5cd13063ae40d08f7c976b2ed479b4acd959a2da25f7c181031606348154b7382462dca566c0bf15992fb6af8851e97bf088c10d822117a642c25e3cbd3178d2f762e086b297a70844a9389a6978f087411290aa9777096c3214bb59e5a19b479f476f806617141ef954085db0bb43b7943a975b17845834b2b808e01147d845ef843a089482342e780862caa172c5ef05ca0b9c822491988be24625adc1eb00552cae0208ea0930b0894512450b92a2142a08dcb5b068102d6092812302363e52059c983130a063c0c58e9e815b2cac76680ad1c9102be05780b301692e165c28ed8816702e40598e00816b394c0568ed8815f02d405e80af1c112ea67cf81a321212e161d29078970706240c68ee896e704a408e8f0696e30124060807a96d34164a0f8ee696b7180ca964a298e1e1d3250fca29143e3a4a599cecd1f26068c82e4b2b816a02bc7014b1987f2147a4c0c04908422602516c12314592b669e682a2944f289c7864acd81623b6255dc92123320c22551c6070bfa28c254fc25d0c8523fe12e88fe950b02c405b8e0094bb06440c48fea94b706440c48f12948b06247184a2d824e046c7d04a2b823a04ac7874a298312063c7854a279e42065c7b44a2587ca319a50fc18b1d312866270811694070e4c1be874c93f7195489c49f593ea27ec6a2855b13ea27ec6a285610e261c4438a870f16a630841b28d3293f727ec5018583101e059468b4a0393f61c4c38a816502ba348a4fdc7130e1e15f44fd8de3199e16146f78ce31bed27ee389870f0afa16042c189fb1bb6338c66349fb8b06377a4fac9f51b5a27ec09b880f1405283601a92e89407348c0b68cce87170e2c036937f04de0084aff4a018d521a7c098813f09d527d638987110d521a7c47d89f509d604fc4fdc4270afa317a4fac57d026232f24f1c7110e2615ea4e8c637082926ee72a816f1ff526b672c8fff02de41d24d5c00f05ee1aca4d3c9a71356088c10a90c49357269c85e82192199269e10b822504424302174c2e505d242ba4d2c1350f791b2e36586592c064afa3d6c4f90f591f7e22c87de933b27bc5d0499788b221c2433c5a102ea219a4c6c6f109d9262e7688ff1032a3e5a4c4c16d02de383a2d0ce510b41261e0a38149166d26167c28ff303123afa4c1c983033606140cb8ea0930717340c181811d5119ee302867b0302061c75a4605930619ec30249839d723df40d18ffe93030e7c44e462988b2156431496dc92f70ebc0154977875e12c24b9c54725751b2636493ee860704f4068830292db117c2b285268bc7199430185e28cbb16ec32e8640812f1abc04b4705a30644ec16483730e09058e0b1915692c7119c28784b092b703749ff4005809200124abc11f01ae0b9407b426d84da07260e481f292a3049c095812d1e5d253624985529297022c4a1c08f053124e602783ed1aa524d60f180dd026e46e499888a692635224a7840398072293233dc1830cf524b675d8fed03123e02494c6e50ad24612492cf1d1fe605c471d4921839e083a48fc9cf0216280248ec107251206040c48ec685b74aac16d83ce92370b0c1648a52922f05ac0b38f329227051c0a48b46917f23ec45f8bdd0aca3012488c04d045a01ea487c1b7132a0524b2b882e921b072c0fc490b847e5b52223c17702ea3cf2221c447088601ea362c6c50d922a8a45fc5672dc1100e85c840304b60984739440388063992415c82b2886393a415c82b02e622fa484c2c91235241e73f8f6502e241d247bc37511ed240e13088ff8b8a190a47ec25d1cf5044e53989fd02262cd247bc8f7160923ee2b0855f0ab62f4247bc37116bd23d631d8b6891e700d4019802f1cc123c60a6887085b7009c01482da91df3e3c0c48ec891db295c1608abc91d30a4432043c381ea0f0a451cc41242a05348ac85270c66228a292c6250d0a149246ec6e50ad21cc2321c8dd13c60de432148dd91ba28b451481ef13a123962b08b6491c742cc87182e71eb520ae4158f5a91b306dca86472d86ea15840a992ec8c87190c51588dd145a28a43a38a270cce1d2450c88d9141a1564396888f111a1fb490a934313ea13ec22c950d0ff61aecb4148d98c8628ac3a48a1913a223745168377036e2364ba18a028c87274446e8a2d0c8628643a58a29144e1adc91346438c8628344718a288c87237451689d10dce28a435b83770ac206dc9e5931325c6190c2c589f5085a151c919841703c641f2169c2d303e9238e4e888dd145a07bc4f185590dce1adc616914f23ea280c0a293a113764e4c1b5888123e6202c92d89f12a02289246fc1d10c81237646e8745143123763a08743145628a435b88dd13c64ccc43d91830dee274246ec37b11ba57c450148dd91ba28341bd8741145628a43a18a2709f226a49b68a2491bb0dec3a08a2b14521adc3a19333110221ec442881524621d6c2ad95f11406) (ReplayFast.packedGroup 6 0x19143248642950b33640fd4499950a12640c3818d1f192a167fe8fa30332426a50fce331c4e066472c416181ba05824e8cb5d06ba2a5a4c4c989213d25e65518642817725e459940ad817602b24c1c9832c6e58e24c1c98302ea05cc52d8dfc93073b3c7db890692f32e0cb168fba925b3bc40c48fc6923b0724320481b85ae00aa05dc0bb15091fbe02491af010a206a3c2c1771c791d7e0b5816d1cf90b4e16980e1113912ce79481771c891286331827c893b260c566411b82363e2c76281a12049046e24e811b1d5d12760cd81951fa512460b481651ecd123603280610a3d0ef67cd8c170306060475542ab925a0aac0c181811d450aae76681951f250a16155849c83a71fbc48e83bd2511046e0cb8ef8807b2f1c24692b512f20df4335803d0e8a2f1c65a848d02360fd428f8141026a018467694030e7e0e4ca3586a50d464a4c18280ed23a202cc20e8285051202a40e9897a891b1d1408d83f50a3e05046768bc7196a15dc39d848d02ba0e4c7b796cf229a101420084b2891b046c20f873b0e8a0fd428f81351971046e5e38cb5007a123424d8491023633bc433411b8e8a123409d851f25ea2f1c24d878719661ef458c8491094232d401e87110e761cdc3c28425286e046a246c48d0ebe108c9aa86ed16c248acb234979a45605724abc4690a7d1d7e01e8cb5091a33bc2d04499a07606047f3448d978e32d43a28cb30f0e11e401e87110cd615dc39d873712ae56f4073815d111254a4246869d0d5e03a41688d0302b622ac0f9842500fa31e463581411942125c3af8a1f105605cc247c18b031e3a9a246c48f0932123424b89d10d65123e633848e92af00f465a8b730e7604d463689568b9b25e42e64c6d884202ca5b9c7450f0e32cc3de8cb5007a255e21294370b41124624d8cf90922128409d80dd2372255c909815b05a2022c8d18b610849255e67c815c8eef31b40ad475f990202bc05a82e718d231dc8448b730bde1dc43af80a50eee3a5476889571d4134468478f7102e23a1a684cfa303423b72681d3fd286e0eac680c63700060e8420a4cfda0f23e7c0cb8ff899934364664905a998b33f46628e1302ea3d3267ed0571c9205dc7964cf988d20c9a677d437084d297632f8416931329744c48eb6998f570c9094cc582e205cc7354cad8c761052433ccc510ce39f40b3901e90cf05a4663484d909a219c5da4785893e16ec656878499db16b44de4ceb82ba16825b9d08905ce33ac63b4aa195422dca670d0231ece05ac7404cdd8c6e106266cc2d30609328e651907692f725ec64642d385a60c02667d08f221205d47434cc982ea39c240dc6af0d5a206a64ec24710212f7e0b68ffc97bb22741824bc78e8a145a501c5bd1a8634bc69c8cd71a562c54260831715c500f63a2803c9313063478147ef923a3e3201ec03d0a2d0e665e38bdf2142087c86642aba51a3c940b38e1e807b19ac3f785a309361264246849705561e1c6598a03010e151c1cc85bd0d5e51ac4c4803d02b9280e3f785a319661e1c3358499093612341558407092e02741cc85bd0b7651ac4c4838f071a566457849898d4218f435785bb0e220c145ee82a9233d0e664c487ef0aa20aac2d18cb309361c44a3f827504d6280c3528739061258341cc4a038cd61cfc1c48385140526263f782ab013a168c6598787092e123424c87110e6e1acca3f824713120504a2b851f0f7a01946464989855609ac39d8399996a0e4a155c2ab07321bb49aa439985520e62433c1771ca50e6639d87ef0b460aac97a83988b43219c2d089892d6e3c52155c2a905552a86b0f8e8102e23d9a4a4d6e726910aae65a87ef0b460aac1be839302822522426c17302ea3872155c7ef092e126424d871105560e345508301109a09a2550c66307221cdc39d87111a92481420a8c9d083e55fc05942ab8fde168c335946b19661cdc39d84970556123424c8711196209dc3598aa117ba0b541c9946300ca4a3c3318894996701e4a3447ef8e8a1fbc659813b1293252428f4b1396262b02663c1751c8133168398e5702de3ff2659c71118ce46b25f6d09d20b619b484747ef99662fb434c863700061fbc1d089bd08212fb639d8cb50e2246bc331864104d60e4c0a08c6b17da109265ec15d016532ce39b8711197a12841548cb28237546c655811b036e330e7d1907d032e3ff265eccb5194132e60598cb58b62043a659c277196232b22eec6d10b76127c65685dc8733518c1cc851e84e709ac1398640996318dc31e827c995b04ec8ef944d021932ae84e8e9102ea4452653cf5f02ca406a652d09d222a05cc7bd4ca3a0ae19b48374ca19946328479d4ca3ac7e05d40b98e1e9943363c72b4b73a0ee3cfc0bb8e5a816b2dcc05a4c9d8e2259aa64dc1b70235123e247841291b7047c46d4c998c8a1ae4a6694d8992b19b488a4c919f7a438c18c90c282c72bec55f89cf02c62c0a13ac2752851171685a910d0b8a43da646c02b103e0e7a621d2710da207da172c2e51e563cbc1718f30907320e4b128c4299070fe49074c81806200d40178e1a97bb49c4a278bdc98ff062c0c48ef8816b02d4782811f1e5d31e61fc861f1dca01d46354a318c0e28c263bd06320c241a482189031c952f1e5ef8bc695e319ac2de861515e12c4e2fe8607162531d61a686b2975319b45d44c0198c2)))) (q (q (ReplayFast.packedGroup 6 0x79e1eb8bdf09560f5c19e911321362ccc55183d91666037488981572b864ad4015944503ce01bc6bb4aa38efe55cc12492b52b12256c55143d9a226256c62641e783ce0f643a64c4d82ea3a3a599cd8522252a8e331924f286529f6124935a948b39645228e0a94d73bf47ec818920fd12ae1eb84ab14d614ee29d88be94d70f5c889833d09560f5c4e8903b0932244ca8d94e1148f542418244ab895605724aed09b1b0a05d406e965b1d1d12ae3a6814507ae0cf4255895d133a0d0451b814b174a2ca462689f2933b0d0451b814b0ad22e024aec6571af112ae95983d7867a0f5c25588bb0682052c3a387830aaa4d0c4ce831b173a0de43fa48ed911e202c448927b0c0e194c3588a6a9043291c47644ab867a12ac1eb47f58d72181c333917d165a22441908823295e0e4a255c7470fea0d040a59343165228dc4ce8b81095627ca3fac95d17a50f5e2bd83d70fea1c4c8d788668feb0f5c2bd917508ee045c0e943d7a4520cf45998aa3084229f420f8d37221e41cc7e5910922020f8405e83d70fea208269bd3b90efd2a8e914833d16662a8c1bc8c508eff1dfc1b5836d13712a8e551961b1a1334241b6836513c13426510836116b92a8e071951b154529f64078a7c98a334dc68496bc9667203caaf874c93a327441b2836b14b12c4e0f78aec91ef23dc5af8377157d135626a84249253100432048fb871a01b245ac393116a0ce23bfca2106ce2a5a255c66712510cf619e877f095623ec5ef44ab89562c4c3bf8d81067a256c47d8d8491fb0334599453d8a7a42dc47e90d696674cac2044aa596663502439cfff032e3e92224c9fb154a344a222c44508924752255c4ab0eff0cf42bd46cd8cd61d32255c44f087e1d32228c6a309550cf6228917306791146628833d08a236241c286cd02ae05543bf9517236600ac4398ca08d9b1b346c4d60f19424d0cb184451867a314438984512c620e1465091af03b921ce38991af0cbe21cc2084d85a13605cc7bc4c51867a31446c28d890726428c52e4d8986f21b36b2393432dbe003cab98ca10d9a01cc07349bf937e279c1b38a5e9b0b59f419e49ff93fe020a628c33d2cfa583c589d34319421d94ab94a7da35e022c6c6487fa81e21fa4d7c9b521e126160fb8276867b0cf43a6496780e6259a4b8c9db06e227b2467c37706ea2c4a43fd39f149921a61ba89ea90b357044ec47598cbe0ee420c453d8a7a39bc13090a68a7b097c12d8e6288ff04b44c2433d8e2611fc29e844f237a1d6432a833d082d1d6623f88430a7a113c434914d06f20ac49dc869d12e20e4a29ec47f10860554389853d0eb2353229ec47f083e0bce127837905e511fe389847f087e113c32a84170a7a0cf23e6d1db2a310cf632a85b92db6476c19e887e8a7b14f4389843f0caa105c22791af08fe216485187cc90b31c4c21f8655082e113c8d7847f056e1f3632a84112c8e344c21295e3184621fa29ec6570a791ad64d78c6488ff1c4c2348d850caa45d495a92c3087e105cb048583233a01c4a8c91af0aaa05143a388a72db6344c01280e901ba233c2fd81f5095e0c2414d86b506de0e143e6847f10b20dac4d9c36d13651f3653e8b7d18a21f3455b4a7d9b1206dc44782e5101629f26c6c15901ba32826c5c6b7262d362639893ed0dca2fd253eca7d02f22aca6c3c63b052d3616389955e9b07199c42e44f584ba4112101c203171a13e427a8bc29b03443c83985812225160e88790730b0a4422227c44f1b0216042c19126889f425484d857f211d112e227844b00f5091e123802a9b0344ac2c2912c9afb0374b9c4d798e2614ec29b80eb2e7135de84d817517be039c7474d2b9a562d726b9cedf03423e924ffc9ff177d359e0f782ef177d3556001876f08fa35526b0d02b1eda05ac7424d5f8aa6125c5f24c2b813a25ea5aacc2b16aa07bc57d4d2b9a5630fa6acc65b2bcd354e7f396892075353633a86409a97066c0d08f8c99870fe41fa86808b9b17346614d379a6e062c0c48efa9a6f3f5c0c78eb28e9f30743a78c2087e304ec1f8849f0a4134d600183df07a6375a695c1ef1605346678081832075149638f85250e3934563618a689a2719549934a4785920b0c5234d03804244c2295c2c10a5533e65a6837315e50a76490829c99db143c28895ce90a3191c4284ccf9f82333c7f381891e0132a60ce8ed297f718e420a48ef879a10921e0c7d5078119ee33d8ed71f3a06547fb467b8cf63b0c0c48f888cf7060c0c08eac8c0b19ec30288ef031a2fea64bcca91a8a33fc0ce8c96995332a46918191192532a60c181871951317e8a285529893317c624450b9dda58e2091c1230a1519ee0a2867a92130dc448446c7842a1b1a515c1231455078635181e08d1b0dd434647358d721cd215ac6bb05690c3e2ad830e845302fc11441f1801e07c2667c18d03223aca664c18703223b1a5e9c3410bf228da1cccbd3073132e6af4857a99571b44a484c81acfa50da63cc1ef15dd26464c89436959b2b348194c6d8c760a5260bcfed200219b47fc4bdfa22640ec0b4909a978f2f1c5ef8f3b02d23c925efcbc702e62f7a5e3cf6320e6059480f4b83a1b6445c336910a96e7333c664866d19552d8612d825f1c8d2cce6d481691a3d2b36806866d20792a8e4538ca08beb428c65041cf809e17d41e481ce8c93) (q (ReplayFast.packedGroup 6 0x288c51084531435172e2e589a29c2b38540b781771e31385670a816d1c6d12ce259816d02de388a10fc225043e42b2710cc91062a0c4c7d74e1d894a105270dce1b02ea05a47124e1b9c4e05bc7be4e19994246cc1c94e17820a040c03796109c270e3c650476f85ce3b2c3b78ed48c2318449494dc7a27e371a708c38910cd383e7088e0f1c9538460b481751c6d35666ac81732c5d383e0b78fee87c70f8c1ed816902e63c7a706c26d0df2186a705c6b109d9382615280b701623812701c7151bee562a6fec4fb09621a5c8ed4dc5825a04947b04dbd824a3712347c1390d1d001e836800720ed36768838dbd1b3937deaa8827492a308844a84d5f8e8e357a6f0ce671e9605c48254007a09641140038e4c9bb7195420a4dd5aa6a16826e2c11f1e11368eab9914496df00ac4328b6e9323104c4c89628994f39f46d1901e8c33041403a80770c3a186489b4a9395263f2a4f5c087233a4d0c53a45098dfa5a5a094c1290a1244a41ef912092a308547a447e79baa3fb23d0cdc5194d0f8e1f1908d07ba42121f1c3e107b6421a006c2a325a21edc02287a10fce4104829800d209d04a61f083e28247048c4a88128938737848384033806200cc7a049b3938627ac4d94dd7a0e2375c80e447b9bb63e5a089c47b0426044a5dacc17176a05b46514129a0ca04940948f3887c70f6c1f191248a130f741f2912288670f8421992690a1137c602180411d4d37be80e8e7b02d63d826f2c3e107b643e26f1c04500823b8a653cca720dd3786b77901c944f0d0454c8a4903de29623c2c90d144e05b43c24ddf9e123e0c0b58e2a975b0e3caa185a08b8b171487e90c9175a44326eec8c51a61376e78481711c55375e0b38e7a89eb393427a90569ab33c640b48f2e97f73fc42c2901c85d334045fd91de85c70ba47a182e31ea5243680d8f5f02d639e20e5c90d03963562624cf5f189241ba6eac16d1e59373e73c901b02ce41ba6e6c23303e5372e9e88dc98192371e99582989b8b37140b481731e4137167fc816d1e6d31260b88e7889233124248409981320d020b2d0111ea205948304dc39d2e059475e450987c214226dec5810afe41ba6dbd517252d2db68088b6d21c536d688884bf1f9936ce8108f6502d639fa6d8c4a71b4102ae06580ab28fd368e0b58f629b4304dc965491d9e9a39ac0b590088bab52e4119865b12390fbe1f785d4917b13e445e4d9faae6040c23b91749b3b442c2c290749b031d0c0414b498bf6360235ec6bd1179228e1b088a28e0b1c145a44af395e62d324d9c3651365298e3a38b76938727ac4e18a6293d70d9c1ae836b13d535de92b954a898335dc1b6836b138912ee25d84c11f913646010801f193a040a6c7d61902d205d471a4d8da86e4ac26c4c65b266d31e63728c789b0b02e421940138dd6004a6c0d293107135e635b91ec9aef2adc1b38a40936f0db41b589b69933181c64c458d8b1a307a6a5cb9703de2b3a579c1ef15e531e636d86e715cd05868358e771056059c0b09016907320e4b1349c386ba0d844e14c0b8d4612c2414c6b70dfd1c1663c8c0a897b440c87f84bd1f89146e1b986e705920d9438290e110510b7e40586bd0c8a181c16f851a9a830d9452b4d37829a0d161a296609a2b05340e286250a51327632d8c9c99fb477443c8718838b1c6c43d9231029a14a429386330d22071267bc0fb01d9182e361836b0e36182c43d862f2ca911ae2359364993b0edc36895e69623181c58848cd8d42233221dc88d0eae10ea635c6c11a2914e6029853882c7058c5244c4d8d6e53ac9fb4c49989205a40b68f3e98933ca40b990008923408c2489076980b109409d8c6a96272c4c6024899913234fa5efd5991a612b661108ad88e470d943238722924b47e444394a8922f249448b8e4f02ca3862483ce891ee605c48484447920e111c72c81731c410a1e143842a96772cec87a46138c26433a5e4d0171eb605ac73b4b3b9676408a5b6c19b1dd52cee0cb8fce966739d47a8816b20211c267f881991f2d0f5e38483d720fd2cb61ec8ff3034a3df2516ced1033a3fc2515ca2b145a3ce227dc6990d5a2f240014241848213ec5b64b25a03643b40cb8fc6848309045e04aa3806200bc70b48cd8d321abc35688cc953f08c40f940379c2e00dc72e499d966213e45924999989233f24aec95d1df63f5c0ca902892bb352c76381971d6502463b4809117b921ce00183a119b91ca63948653032e3ad2413d64b048a54fa3fac2331509184e59d90b3153e39da308c6130c2201ea394c19b0ca51c261eb88728ca73bf481581951fb1185e1f989108ac7060467b453b8a760614413453ba056063c76443d787ae2fbc7c781931f0912ae31d868087b306640cf8f9887af06140c08fd88307060c0c08ea6867b1c4c64e954883cf296c74e415582aa000c1d086990c6e1ca44fd874c82ab0cf41eb81e702aa22fc30b899c82ab0cf40f3834102961d1c3c183d7095622ec38486db02aa4d0c5c78b8106362e845ce845f17be45f42db86b90fea181c0a283d882ab0d0445d86db02961d1c3c1884302ae0554ae1861700560c6c5d08b9d05ae45f435c860715a22cb4329832514d112ae5e9861717be257488943d98ac6223c1a68b2d0ca620f4431972f14d1079e0f388bf07ae12ac0f3853b02ae0554ae189990055) (ReplayFast.packedGroup 6 0x378a259c00d21961c4c6fb8c332abd127e2e887e702d205cc78b435b8cf2106c2fb42e9895617ac21242ab8556003438982e90cbe152c4398d9f1afa48ca174c00d0e261d3432a82e92ae6544429880dd119a5ce2174c74d0556548c00692332aee0ba44d983931bba26cc0069233003a2f4c14881b713150ba60069233020a01d415582e885ff308caf142e9908e5b62155c00d05b645cc00682db05d20aac3a642e9a466385a16dc0dd114d0aae155807524660412155cc070e2648cc6cf8103020a101c01380770ae6344c1e787c1144109fe615855284d3033cad641fb9bae26ec0ba81691c7d074615e855282c71a5460540e1903e1b1a060c6630882387420b408581925672006c15d001a15ec4f187410e861cdc39d808503624d7c91b810f07220e3c06080e10226058c0e4c82704ed058e4d9891d194e37bc4f1857b0aaa154c27d81610646187c67086fd0682020c324866d121a235420d92f3107105860e4920103f5038691b8137037a49e407f80c3004e03842de83cf0849038609b80ff26be55dc06989b300ae22b406f81bd018649e491b815d1b4236c400586d10c3e184c5b6849f192a4422069c0df004a352413b800b05fe310a060c085072200342bd873b13c60574ad780c90f661fbc1ad4085801a15ec39d815d010a03043c3848d196612cc26f80b3026a26940698424818302141c6800d0af61cec39b87430e82278c0ae80c110ce16842a984a7094a548c070841f0842105417486630cb603fc4d9828923a250c42fb87ab00d217140b18161036e2fec0cb8f9681c305742d088670926129425380e11366377496591df0d6601dc03a806125fa01a4191943103a2106c20288df12f5074621281cf05b503866a4866301c24b2c8ef86b304d209fc20a806103a2106c64640c1810a00342bd874113c6057406082ab09bf0aa4a1b40c1978e030405542ab801a15ec39d82aa8893278c1394085801a15ec39d815d010a32cc3c383930282147c3de83f5089212ce6ea88668893278c2129437038f198c36781c7278d033637e8082818313ec2a98898810b00342bd873b0e6e278c0ae8393010a219c2d08bad094e129424992cf02724b2c17492cd2a7603544628cb118010216006857b0e76278c0669437010a030441387e8819b00342bd873b07265384006857b0e7632f2006c00d019a2ff406180d10733133c21240cd8af203320e3c827038d0d6e3bd8dc8839b0944aff40cd801a48dc9af83990199044e70a8b32819b00341c88389019a1d1c1ad935f02ba044c93c841f00c2197c387955b0c82057496a92170662073403488648227197c3878a5d0e4a044c37892172d0223bc19894d5039a023443241139a024d0cabb865f0e1e48dc9af861d25aa030c2108641037a59f40e48119051e454c4548b2b089212cc4bc87850a7a08a408988cf1e9d12ce43f89bf179111262598b3a86b732046e540cd801a0e4491b935f0e9a03341ad83998f66138440280c308490d6e9af835b0aa65b021adc4670662344c1ad8be486630f344c642bd97ca1294b6040cd8e9a00341c48391087e03243d995af246e4d7c0ae8c91019a154c15e87ef12b90af66668d1f02da36a2066c4671a2613b41e686c70c3500360ae80cd057a168400693432a850aae0ae84de801b057406682bd0b42268ca9187410e8e1c3c43387270e4a37542248103020a186401280df00ea046415584ed0d420034ac98330801b13b4350870f072623a400642ab8e1e106ca0d84da801b02b49878867084a0ffc5e9820f24e20e6447982ab036e420c0068b61000d137ea9180b28923231460042bd819a05746408449057a0e14aa18bc7080e124215ec4df089203340ae8bc7080e14445e3840d19020af4248c0b309c2109215ecbc70e4a059464087410e8e15541c38425078a0f343658b69057a124404189ff00725234b5a86f50cd2461452f4511acfa033226fc449019a1c3cb568e1688934d0c0664331870e02ca066c15d019a154c26f80cd0aa605745e38e170206041403b84490cc6009c15b89fb1a2610fc19894552bc6173c64882790c7e477a066c0cd02ba219c2d084a517ca112226fc2852a4638442e6449f807229341b88a5e828716841c984a50e761502066c15d019a050c224c5790e990af62488c9b1769050e0a1838d02ba264c15e8bc70272344c224843f13f608e406088ef06b50af60ae858308ce101c68984df192213b449c83c5079a1b1cae2414382ba050c066c5790a1e1444267874d13260af424f80c1019a109224fc99300f61a5c5e3849f13f51a5e203840f1a26109411993c7286d050e2bc874d056205743a685830286344c26fc0cd018201bc038807302ba119c2aa842509be0f3464792cd0c35160e233952309c22f1c27d840729f6109434b91ae82870e4c1b7874d08ce057468985fb0cf219cc64884ed077610841e283cd1552050c2c189131fe2082675e81891f05050e233840d0412050c6fe89110f524672104c40d094e1fdc11687a904111fde30d8e0d0fee0c8a554d099282615141b2835d1551324634f86a109be28868d784249437119cada87bd09d51c0e36d94bb0e0505966ac81648f6f092499547ab9c4232447e18317218d1b1e1db86d10961081e10a86c7040e1eac3db49a38d361aa435186ad08ce59c2229c643139e))) (q (ReplayFast.packedGroup 6 0x9ae13592ac80c7019403187c0844f05741a08913044d0f9606887b308362ff427643d38bd618521dac00f075a5b6c8ed84db078e227219cc71303a10c4e4f1864085e719448e642ed8c7e18ec6be42e98936145a156c52f1299087603484211919059e35580e92e8901f6003807d043a17042de86370b761abc31e835706a255ac15681f903c6428c073960f00e601c430d86810e761d341c289eb2686475c04c827b16d6059c6a342ad843a18f4357800706a218dc03e80f10e760e1c3a68e031a250a769a18e16843b087c10e427393863ce40b48f2284df0dec059421f80fa001c38a821f0192078c3db826f28fe234c1c4950484df001c03e821f03c6198c06487b7010e09bc1bd934901d24712137c74d000e01f410f80c90f6e5d3210fc007117201f4003821f0e9a0dec90290a31096039a10fc0070e2a01f48d782f282cf05cc7ba85851eed048e0918315062638a47bf81671f21048e09183171cd241340b39004843b492400341cb84ee47ec0fb407d800e01f4924418ba2be0742094c3e1237d048e7cc8e2d02ce3e12057c2e90de50296ac8959480fb001c03e86af0c7a09bc1a8407d8246001c1e98007024614c405780a500fa001c14e8655151d02be1c4807d8246001c1e98007024614c413783b5014a0e3403e40a5a7fa025e16c914680fb001c0918531067209bc1da960708f254a444487150e9a1cdc04b952301ba46e4a8884a7094a124c139815b240a01dc08c86b31156072c03e90d5025202bc479821d03161dfc0db82e718ee17bc3b787630ee202920c5cdf1043e1d8c3b880a51d4e3bbc0c5876e843b04a410e877f055a31a40ba85851d190ab684981751d1508766f890e71d023bdc85d821d05d9025e137800702460ce43a68531076a581c8a382ad055e1a7435880e9012e04240ad840b096233b401e43b5800e048c1da83d38e4e2a3a1dac26f000e048c19c85310e2a1d34b038737076a107c9fe82d907560d442518cac876b001c13791fe867314c4a94921311121c5432a8d710056038c075826b05620bf629883930e8e1d0c5f296070af6125c1da83b71a260cc4ae2426b8e2a0d3c40e4123824609ac1c8800707124d7c91b82fd2ebe187c19c8421049e451c14a86a50be6450219cc007071247fa17ec00707121d3417e808b228e15dc26542fd800e0a762cc874c84d7048c1c8826b02464d7c00382f3049e451c21082950d4a2a3c8a086730be509ae1c48123994255cc9a18ca104d609bc06e874d07ce048c6504273aa2e46e4030807500ee55cc06e841f08364d0c4bd92050e9a09546c892f3053a0d42137c379000d09ae0038379056238620c2c6750bb5048ea918c5080b70f4c0c28c2d1f2d00361258640800f003402d9173001a001c158934a80b7016cab99343000e0034389805b01ba55cca8892ad119a4d2c33b973880b7001c1c8800d0aee0034003803300b6048c5e38713056e152c32a89b317be1f3202dc007001a00cc3898531214609bc13582b7071a016c2ba84490cba16f48eb82b304f6329202dc2b70e261d340788272806716842988ca0800f00340198007010a016c8d992332a85016e0038033001a1c4c02d827105fa4cac5e3917313662f7ca3f42fd801a15dc02d800d05fa45cc3a642fd801a00cc38982450cae30d4aaf423980ee01e419c40d39b863b4202dc00d0aee00cc1c28007114e038c006853100b61d346408c5080b7001c019827101ce021c00685310e2610fc02d83a10006557a003c033001a1c4c1c782ab2366550c967813910ce152417e84a5000e1cdc96580d30b7654ec4628cb104723002003c033055646cc1c788672a6a07ecaa184a5001a0bf496780250a9204e41c2874d116a0ce434789b3153e08acb9286132c2e23dc1f28dcf0b0a001a1f2c41f053506160c581851f050f4e8358fc30302405a069c0d3259626cc6ee42ab871e384c95685a0806700342bb803282cb1cec1c940f387a60f746e84033801a00cc8b980f30e99044e53a8bfc8067003438981130066078c9af88a7003647648d64113801a14c4b2380f3006648dc3a693430f061d62079c033246e0aac006871302ca03cc06487b30fde10fc089932b0e26109465b881c832b3bbc7e18195202d044e006816501e600cc06482ab087e1c4c3d987ef246e109465b955e81e71d1c0b2866b00660aac08980f313662474551822107ca243405f84b301861ecc5fe8dbd1bde0f8415280431bbd12ce4d9891d121a02fc0898221154619ac25984df008237146f783e10549137e4d984b3194e247448680bf02260884551866b246e518c56284d3092e36f46f8838917920a940cd83db203112ce74b8e0502d63af21f2c0f302ca00cc155841f136649e409f8def022648dc9af88051b7a24741108aa30cd637c433c8ce107ca38220b2c00d0e2600cc0b281e3114e006c9af91d92abd0596006853102ca195420b4165806648dc9af880502ca003429887471366107c155838910ea3bcc0d08fca82cb0034019935f0e26211caaf4033855600340198531194200341558033114e006c04385310ae6055428b878718ce46c2019c2ab0b4200cc00682ab024718b45e34033887e0aac5e387470cd600342b982ab0e2612cca1b89b3093a10940b2849f0f422f7c1109233081a344c2ea85170066048c6f2926723a6) (q (ReplayFast.packedGroup 6 0x17415241e583ca07b402886a10d5a18dc1598cc328c60aec1f2868085774d7c3e042b383ca07b402885bb0b7a1854152805d196203245fe405d8d5e16ec2e0805d03f107b60f680510d5e16ec31b85c105660c140b28681054a07e415cc40719610ace02881e503da18dc0a082b319860a941ed953b04620ae2159c74d0e761abc31e8351255a0872152c6af056509c61bd92ac83db079402886af07f21f04183807c82cb05943a641e583ca014415241e580a21abc13881e501e207b402886af07b60ace184807c83db01440f682a58d5e0e3c138c30500f907b62de85bb0c2a1d1c0f2c4fb00a2581c10e40518b4e168c028415f8b7616f4475827080bb0f6c18240518b5601442c8805d020b1274057405d814a0146028859118a6164402895370afa000c01a86a10d5a18f435786a70b7618dc2de85c10d32002415284eb19de0174159937f071a01b4ac282970896153408280772556330450182bb031a33c466f850919f50176028859119de18f431b827900ba07b4ac78257054a0024a9b83b50672556414b82fe80bb16ec2e081f70a9a5692028c051090e0872028c1e5076a15f400180350c7a1abc2dd86370b7a1704004805102be0acc9bf90a30612095c1c691d72b0a0cbc14b844b00ba1fe424f866b087235a42268d56893f09ec24f415f8d5a1a842c884eb0d5e1a9c2dd85bd0b821a6458b84a3060a129c0fb807902bd129e35783050c6e1a048eb827b093e36ba251c051162e021c35780ed06120f6c1c293490a860572076c63d2a7603b224fcd4702e63342138c5bb0b7a25ba076c271233d014635686af01da01442c88426893b0fa421344978b5249e224acdab08bb000c2dd8dfb1912240c6ae444b8896089410c8d628897365c10b8d6c889318f431b827900060e842dd8da71afe37e46ad8ae51775111612d825f18e5102e6948c611876190a198c98f000616ec19843f1800616ec63d8d4f11fe36ba1f3cda50b0236aa1f1c0591a5a02dc63843db80060e8431b85c1046243421e2c0591a7602fc69640f381e6000a197cd4f089a3592152c76105490be617c832f1a790ed600183db07ba37620f2c1e515350d6e9af81f4867335bc68281691a590cc66948d3118e2240c6a3431398a61a8435685bd0b7e13acac0842284ff09fc69e42ff800600d49688c4704421ba217ec77d1a7d0be6096812b1a5d0aee6a185631a410a9669e812119ad0a5e022804319b509fe64281751b4908765ef95992b0d02be4628d74806700cc03e800f015e1c549cb830d0ed102be019804b00fa087413982970e1e18e438989e3154a02bc26984e1087e103421282bb237650dc994827e852f01f40078033061a4e5c18282d5143208741398bc7235e101c212427381c6229a10ec21d272e168210ed2ad272e3282019c743006503161a0814b0189080e101905f08fe4152101c9a70549028600d8061020100ce10e80a1006602be38787130aa62a92019c03305fa1d1c05082970aa615cc14b803300fa02842068655080e46bc10e85550626344caaf80b3265601bc8d784250a2e1274007874705fe19ac1b78385015e474c10195cd04e628ac24f87a1138600c44a883e305490a5e019821d235e074a050c03300fa0a5c17c80a113c6101c15dc6a90196003c15b82bb286e54642128ced078a53ec07e8c3c85f30a5c019807d01421a7c35486ab13c6264c2038d13081a0cc419a833705f22dc42108a8285f31aa400788ef084a133c1e294fb0c360be437c43318f3a0c1403680fb01fa126c119833109da0f144a3861b01362d6a0c2c0232b01028603e8339001e00cc8d78297080e557c050805f013610943ce818486730874919857a85ff010c0208df105ce05a474f4297843a00cc552829705fb032c15b80a0852f0874552807d043a00cc65c91af001e10fcaaf80a100e20ed431d8425052e136c1e68920843b0874120d3b900f90876019808700fa203c95681592c8e46bc16d801b17ba062e1c28c50830b227426d41559d2a05dc700414382ba51048ee41398bc22512019c2b1006601f4007874702aa219c0a1839328ba04e43a181850aa6040432a8713004e006c8ef844b082a062c37982ff1a250616019815510ce1d1c0c5807d0066050c1c982f502aa003c3a38867055a278c35981430e8601f4379818502aa219c01984a501f6090425586812a56521c47a821c848301f40aa87430066219c0c286f3094a03ec33985eb062610940468049049a32320c2c15510ce00cc3a3818b02aa219c01987470672050c03e803307261d0c17a945d02aa003c3a38867055a1acc0c2804d0889050e0aa803310ce01f40078747028619542a9843f082a0fc40fd87130e860dbc2aa824105ee0bf422e84950956207217ec14302aa219c3a386550aa610fc20a80330aaa0dbc3a183f103f65b6410142ab84262672120c74710be062c101c2ab040651941208c790e620af61b691e328110aae1a0814b146e2e9418d8d8a84d709ac23f86fd0b9509ae882847d21f5050e0aa838510ce1d1c0a14155806605541c982bd2c6106161ad86f282ab01f49dc826b0066037440781850e8605742b980dd02b2022c1d68c0502a900ce03e85a1194200cc32a826b1b6e0aac15b838d2c821da40b342ab9942168413583930e8e581c019880f0556222417e88791039) (ReplayFast.packedGroup 6 0x364a028c04700060e844fd805c809b011c00183a10c6e52b201fc0471a7e016402886a7008e029405088cd091a12dc031804f1a6a012c004804d007e011c001803519e635ac6e98df9023a08641ca85e107821d52052c05900c20194028804718ce14840524059818a01440238003074234fc02c847918ce04bc66e89bd2a6e347444d84b7008e000c1e895a91ba501660238d3f00b2031402880030742145c53a9385096e033403d83f5025d0336001804717b237e41ef80350b7a170408c813b028204d46658d9319e6035c11287a5062e171a062c0030742011c66e80510b7a1a9c46685bb019a0314aab8d3f1bd2016409585811bea106c6e980d50902332ca9b80470ef90356023800302be11f433f82231afd033605780471bf102be02380030742035409740a5854e018c027804d0096011c2de8df91ad6374c26e813880a301442d6804700a234fc2cb8df508460f440c68cf280a31d2c02e8051008e1ab48c3405d8b7a16ec30a86a7008e23340018de91bf2332c240815e80a3011c6d38d3f05fa05d44ad8c86808f014402e804700c2017c0de405d808e014402e8063009e013402586a10d5a16ec2de89a1091a33044a7893f128225142ff94791629017602e8407008e02bc298888880bb0eb40234051808e012402785910855011e0528391019a0294023805101e22c0402e8407092a2c041988387032603b202ec0a500a203c4580805d0d5e03cc036829d1a0103ce1c680a481db000c2dd8dc118fa35444818d9880a302940238051056203ca066c601014b017402880cd026e49e406680a501e201740f28d00819b02943a380a501e203e420380ed019a0174023805100060e8431b85c1020a059486880750aa25114057416580060e842dd8c0118de0f9c0b29478820b131c6a38c8b02ea36ba07cc0ed019a017402380510c6e1a04abd84c71a8e36bc0f681752a6e322a076c05d008e014435086ad05d256ec1f58a9d09e10336ad080a580ba0144066813724f2029468040cd814a0f8c02e804700a2000c01a83a10d421ab431e86af0d4e16ec31b85bd0b821a64066827d01da563c86881f9239a01e410882dd2b760be49cb84eb052e4aac07c8d35193e1d543ea8105050e1e8c1f482a481f3000c01a8dfb1b2a28946f640ed814a18f431b827d019a017402380510d421abc2dd82b318de12541f884450c8603e439f837b070a3424036953501d903e6052863d0c6e09f42dd8c6f07e211143218047092a017402885bd0e9a1a0466980ed08a60d02076c00328f2160465740cd81da0296028805d2b5e014402e86ad008e1a84a9b853f19c6101c31b957b014a1a043a6873f06f60e1411340a5808e0c4c02ec0a50722029402380510b7603340788203043a017463783f1088a117435780f100ba0c241c7874123ae03e42b089b8843b568406642038c6e03c435785bb0b82101c0f1838f060a07e48eb95a10d0209ec6d78cd102da3492066c0a50c7a16ec31b80cd04fa080c02e8c6f07e21abc02e83090c7a2f544d94203819a03b606a8d00819b029402380510d4218dc20380cd0d0214743a640cd814a011c31e86af0b7618dc2de8615071e0c14aa880cc814b0294076820321460872101c051008e03b407882b701e71a846f9874c81db029407985bb0d5e03b4182820300ba03c418580510c6e101c34086cf0e99080e07980ed0d5e0c1415991d70c6e101c340827b0a0903b6079804700a21a8431b80ed00ba03c420386810e9a0e1439f40ed8d5e0c2410e808701d903ce05280d5008e16ec2de80f30466186c1f6842281e716f42dd8615008e18f431b80cd84f23632023c0470722080c02380cd00a218f435785bb0b8201f4135806d26fe02bc0798351255903ce13880f284d70e34023420380a201f406680470d5e16ec2e082bb015e4dfc47d40cd808e014435785bb0b8201f4052937f0611011e028807d008e03c402880cd071e1abc2dd85c106b601b20f2c13701924d0c6744165888a080a066c04700a2079406684070e8202bc079c41b19a61a843568531174615ea066c05103ca011c07980f1019a56ec09d849b2baa01cc67480ae819b18dc340816505fe18dc34085bb1a8e34bc69e8af10199059631b86810c7a563c1c282b303da0fa414c40f3ab42011e0b2804700a20e3c135863700060e8431e86af0b8209f49af90d101e509ae02380512b5e0792101c5bb0b7a190c12c8a31145d05960f2804700a216ec1c7863d0d5e18dc2e095af04fa18d4079c06d00f9011e0f280510c6e011c17495bb19c615d4661874c808f18dc0238051060e0594340841b01e619ac17c81e5000600d41d086af0b76170403e82dd00da0ae40fa84071bce08441f180af04fe19f4b0383e921be080c23c8a0904d50c1e02381e500a216ecac782b3060e106c20383bf18de2a9c31e863704f216ec63783f10566016400183a1092209fc0ba96070256322c23c8d54860f079402886370d020bfe0f682bbaa6e3402159c63d0c6e09e400183a10b76102a0f6d1e12a9a131a023c05101aa0ed41e281ed05f216f42dd86150cd6000c01a86af0b8201f403686350466095c30d91d907da0ce41528047237e08843748d2e854b0e5c69c41ed81aa340431e81e52b1e16ec2de95c507da18dc13c80d52d3107960f2805101e21d1c2dd85bd0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0xc320f0c00303c10436001810c85a7000c18842cd8006590a165c00323950b1e0019670858b000c6b842bb80065b6215cc00312c10076001801c856f000caaf42b3800646f2005c00300150a1e001881c844b000c38c421d8006476a10bc0030755084600189228407000ca4441f9800646ba0e7c0032915071600191ac8387000c8ef41b580061332081c0030c81030600186b2805b1d140164097949a540c041402d8182040c04b802d0a862bfc3a5874f1832304c60e81b5111e202c1018af6836b306460e86db24060ddc57b41038182159c0a48097005a12dc2a1857d038605742b88fff207240d43a581b3036a040c44692150ff6285a081c56715fe040a0e1c0c1012e00b42a6874b0ace05242be8aff2772040c448888f111a208c40592152eba1fec29486850d1624bc4958bc1176e29c45de86252cea180cb15847506560cb437f80bf2c29040e9f0925b163e45f462a40a9844a020a04fc9e50829025e06085430a9a1d2c04f82670206150c016859106f2109c61892b701520f1c04b802a8207040c112828682a321044fb41038c8e07e2060c0c10a9a00b435a8c650a8630840a4874b18c615345e286bb0a86308459186e127722adc19282c12eca21b4b3a89f12a023172060c54d056e00b42a1874b02a2220c41180c11736307c60d864712d225942be8aff182a199430189a90f4e58ac33784ff02050306060802c829f0d940e24103842a13f40a740d587760842060c54d056e1d2c0a8887b24620524060960507fa0fec31288810fda228422c880b110649ec2a1929515fe03540818083133e315c5638ab127aa121424482c50c9a0b1c27e83a8820721ec918960507f618ac31286330ff611648c188831046213c081848b0386073c555880d0a89070e5bd880d1569040e442878f11021fb44418823109e49ec26081c3042e073c55581030d922c440bf83a11b12311210bc8850f1e22043f6888324f6316c55a8aad11961b240bf8c4f074236220e1ca3f039e28d206ac54d0e9603549dc89fe81ab2bfc2a682b70e96054443d923102920304b0283fb0c5618943fd91831106208c42793b903860db406a8ad7039f180c4d482112c5619bc05f952e8387000c2a1815d0292153415b874b02a2220c4278591256e0eec0e181f1235a0aa430a8d171a4e19b468341c3947e084451a4151a77a47b48f593931476235c0f88ab081830adc2be8933126e2f0c5df864723da220c440882310162bfc5dc86650c0626a43d396752c5619bc1f0812d042e053a016c5910afa150c94a854d0e9600b4060815117322f3c60e8c1908ae13dc372856922fa23e46f582bb111d05460a4815117e20874315885c82a3052433381cf1b061b6c4738b8a8183027c0608083172a2d9c5e540c184ce0ae4913856915b9027e13581e5010500b694a809f056e03045cd8bd1183e306c27b86df23da22043f6880b0f6200b48b594d907422a342fd93c5181d03060608083177e2fcca818b1c8183052415b91ed110221ec3f6880b246225b45fb8b8d08b203042418485074203d453f81c329b220a40a88be681830adc8f6887b246205244b68bf70182070e3708aea8183052415b91ed10f648c44b68bf7171a13f4b0283fd07f618bc22c895312aa0acc442878f110649ec4408863018205745a2836503860b3416581930ea23fe40be87fd1b0903060018bf7151e4ee432d80c105be2f9a15dcc0d0fda202c170865b2aa6003c54542b9a3da21ec89d917d149e2f3204fc09f18422fe42ec8b22856f1adc3608bc283cb05240f242b382921fec4b68b8c854f199c3348c54854b0dc4b7f429d910a1c8a14bc0030e221ce463a428781062bd45a7843b0ecd00a61b2836d13d1008e01180291021098e0d2847a818b031441541398272098a13fcc1b0aca2fca13dc3650d1a1a0c343897484f30ddca3d42718292051c5a8426b8ace1b6c98e426397f21594610422796f20d8451e422595e6306a10ec1490ace249a10cc6f71499084636e811c8407180c4f893b9151507e6333868d244e2af20f6d22715b9079e4a5815a83cb159c42841cf97ea360c632416581ba4ff20afc0030e2a1c64965415583ce58d209cc567264904be56a8d67165d0476332955482330464b1d8191031a3ac208cceff212d04160459484818b03142234103955603d45dc40d38322034a07cc387198a2a84336884d189103ce13191ec81e306940c98f9e81db1c240c3818d1f05035e081957308ee14fa028c3d700a22cb45f78f8481ab2d2c5bd40c58326069c06240cda5b246341c940c582aa3b42060ca732bfa2ad2057c1931659029605280af033e064c0d38eb8815f029429d8fff03363b7a052c0a5015e32a47f940af830e064475f40a58a7641fa04fcc652c7a2f12040c43d1321018e0a2872880bb576c2d24059813e0302028c18707b101361648a0e808f0b4c182403f8afa209201ac5f5178d002635281ce800700fc028813f009a011c31b80af1bf20e4400192790d01000e01f83910012011c6bf80590006319a004c0470101000e00183df007e011c01a86a10b7616f43a68839071e0e246c98db90e7e369caa387bb06d60024679956111b50166089803e80a3011c6f486a7119a00fc001803507421abc2dd8cdd015e37e402895772b560b740048cf3008611fc1c584492b1e) (q (ReplayFast.packedGroup 6 0x227a0f8c01903e108b600c95b08423006444b411d80322252080c01910f1028600c886a80f7006442140658032207a030c019102100ae00c802a80bf006403d404f801e1c4437782e90422154a025c6b70c8e47ac4418823109e1b743328603238e0472024c14d10f648c48c1834480370534167401980c2017c027801b00320124025844d037a0194050878102b609ba050c0650e2a017c05087b706720eb2050c3ad00c2017c22681bd2a7a264c00d80490096028405988890a6232843f880fe8143113402f953d00c206f400d804900960284116831707fe0ef42d0810108f2151cad484b70af50c5e70880a1889a017ca9e80650e2a01840de801b111214d4298834f0ae6328418b810110061e7a032c01b00320564030805f089a06f4024804b016654f439d844d13260184032874d00fa0e14aef93430af60284290842b06091136a9e8591089a006c00c8049009611440ad81d288a315b4a9e444d8b3e54f2225c1a11f1d1116379822488870634769442b809e012c3528e0a845b013c024804b0cf504d6074881b02b1029e36d94d12a610016221930f07f2485c11686f12d021114349813500f6029c2228693026a4c3c90b822d000a10aa222d30f08ce4374222842288931b846264445a61e19e4354930f242e50c432d842b051e040a221d30f07f2485c11686f12d02145422180a700f50d8e007889d01810d0e11f8363124a0d0a21dc8010aae2d321dac65b2be90ece8c083ff08450cb60c88e9685f7195c3898003065909162c983b4815f02bc53083b324a903ce0a4896c815f03cc55984d101e62acc91d80af1512054c0798ab306ea265c9a18a6e81e70d9407941ab8e22091408140f3815e2a2407984b502a62ad46c080af15120d0438b866b29521d3443d92312306552c1a28a7b06de57c2079c0af15121d1425a8ab4815f10ec53780af068211140d58833229229ec0799743156503ce0798ab5088a02bc1a081ab10f610ec537871710ee4fd43a68a6105662702079c445035621ec21d82fb01e62aca17dc0af068210ec5378445035620cc8a482fb14f511160578341087629bc38983b311a215842af8ab514f645848af95f10dde0b14081885506de08f453081590fa6085c3928ab283571e4c3ae8ab5244602bc21d81ab106a1d5c079c0f31b0106ae1a081b700fa29bc8a4858914f613cc23786ef228a13ac0a2810703560dbcb7540af88761d24559844510f64914057875c888b03cc45240af8ad213bc057443ba31201f495a40af91a215841a080af230d10e60cf81991f85102e80881991f790e965c28c7f074910260a3835d20410fee1c48ff087eb1dcca1d43f1818656b21f5cfcd030241d21f4cfff204205cc0ba8f271c864e5c0fc860487cf4d849b986ef04050f161e284d926e10f96098939702220b5418243e38d2a11421efc0e326c10806a1a80dd011646240ad41658a6205920ffc14d11e207fc3458691105a4564319862b04010dce1b986e703fe20b48ac86330c561f7431043db986e13e404143d988c2204a18ec31d0df613121ebc10b072d0f1610191ee86bf0d040a58098869749248a682a9063f0de44a584ca822f080c08b431b80fa5cd204cc35f06962e9418f8099174e29a418d8b29049e00745d0949310f644ec13c8ad086bf0d2c5d28099174e0c6c594824f0e2a2e3c0a4856710a20a1c5d0434b863e02645d3831b16522b441bb8a692ebe0d045ce832509c6465a04cc31b16520dfc18f8741174a1d0c5d0809915a10c7e18d93b916510c6e19d8bd3063e2e041eb834115a20dc4164831b0e822e9435b8a32863f0f644f98ad106821b841b882c9078a2e841af8a690e1a12dc085803d0e820d2c5d2805d0c621adc1be97510d9e3f545ce81fd0c0e0c7c7ed87c723a6218425c8fd086971d045d28ad106360d0435b834a87b30d04568831b047e1d045d286b7175d0f5e0a281532de22e3a1e2d1430e560cec5e9435f86be2e943a08747174e0d045d08375268d0d7e1ec831b292a21ec89d835f174e0dd41eb435f8636525443d918311021f241af83d907b60f144f943db86fa539c5c086cf03fa211456843d985860b7418d8b8f02a60f645d28c6b06be4be41b88ad087b32e3c3a08ba706ba12d21ebc72f173e0cfc46e8b80813302641a086b707ae4b84a4943d78682052c04c807d064a500cb3a8b9e87a300342da42cf86ca464c11f86d5069220b416743c5858608fc3d743c1905a1d6c40b954b0b1206048f3424ba586177465540af8b5602ba113c6b109260c12014c029044d091e1258246877f051c0a48b52876b163c006422b84560a5213fc27f0ace15a45e540af8b460032028c3d7015e01421d5c7b900550ea64208a78872f1b849eb439582a61b04161835f0e3600ec43d86332bed0e2e6a58b2686b704bc04143518ace4d4a099c13323920d4a006c74900190cf625e84bb1b69098eb238022805b20ac1318446801b169c01640038006003210fc003043d0ce6001840882cf000c0b3416180060582176c00305d900ce00180328157000c055433180064b2a197c00319f90cb6001833c8657000c4d54317800624a2189c00325390c4600187cc861b000c47e430b80063532183c0032e710bfe00188e885fb000cac94275800609d217cc00312610ba600187e085c3000c45542df8006) (ReplayFast.packedGroup 6 0x387a049cf251c8203bc0498177194d09a62ce903a845b38bc72081971d0504ae00c914c817b04ac05e8a17029610ca0c2c7111451008636883b72526490c11680210d5212c41fc82e917ca10fc6c6943704d210948ce84cf03090ba6949822d0da20edc01086a90962320c1914021804201dc03792930cb61b441db95150c3a09b65f2932b050d008632d86d1076e5454949832306221054174826d193a0a1c010828d23390ba61db865b25261b44a8a82e906230fdc220805e85d30edc32d8415286e4a4c17483ed08490ba61db865b082a0c8c0f5822d0da25454921805f01360384134c65b082a50dc1da878707323632116c2690cb61b441db951524860c8c249849b045a2f9421f8d8d286e0ba421283cb115a026c0f591bb05ee00ac1e389e301821cdc379422d8cb61b441db9515252608b432d83b725260c8c20a82e9051a50dc4a3842485d301bc07e8d91233909a632d86d1076e5454949841113f608b61fb861c836308cc2e9888b28a905fe061820482d743cc7e181a31ddd05a604989ae814b4e5cad780b2810b029403e817f27420174042814716722afc0858fc302de05b40b48e2d1e1656bc7cc40858362405c04281f91c7605d40bb8ff307e23c72042c0a500fa05fc02e800f06be02cc087816b2b5e021418286b1247e1034258416b814a01f40bf805d1f0a02cc80b8e3b02ee3c74134900b04be1dd448f40a586be0ba41888395014a4d7c91b8131045a35840b583691e3905ae0ce8e9902d6381a0d8c7150e2606c21cac2e9072a245c105d35f246e04c41059360872b07e495a871503610c4614e8395062236fc0fc8d60872b3c7468781f906d338ec0bb9016862306647858ce702d607e471642e9a72e0144ad680c3053b194c0cac195033a066475441959d7e068c7c2417f86be285403e934302fe0654019874c832b4e5c9d095af2b5a030c0ca87751a1105fe03e835f08ce28540bf829d018656743d98bfd060a1a9421084ec82ff28540bf829d86be00cc9a1874c82ff0d7c03e934302fd09661c783048363244c687417f942a4e8447b817f17920774684417f801e119c91b935f05d253ea04fc95f15d900ee1bd832e802711dc01540078a4600ec0a4815d013e001c00985531a3e0712003c747000d027e3a5800680771c54003803b04920a1a01dc8bb000e1d2c009c0070b86148c2a985b8802311347b14007802612240038b77002600ec00884590b6e1c2cb3e89ed16f62c4441e85191595004e01d8007002211640bf8b7716fa19140d880130cc6309c07a92eb25f6243c44283a116be1e3c21e809e80272df422c870b13da455c3c488810bf617f42a2930f1596004c5a241b18a460efa0bfc715038a00ec2e180110d8a05fc22c85b70e1606c451f8c6516420da4390878929d217ec12c930f17ed06c622c85b70e16181c3f289db0f122c8a0bfc4590b6e1c2c51d8c630106455c44084e9163900ee0038a65091200ec54c8ab100222adc92c88368077001c532801100761c540e29255138a197c65d8ab680772ad455885c30aaa159453f84e515fe2adc0258aaa800f001c0088901007605fc07a83c3121e22da0bfc03b0022054c3a48a990ab606dc01f80ae8077001c48080110676148c0ae8153053a0c44226901e800f0cec291815d0022001c01d8ab118c6192c1ca403b80220cec291815d000e0a7418890990cc6054c22c85c30d8a00ec55b8a95058612443c5880702fe05ec2428093036213cc0069644892348c48c1965d0bad00ee32281530b861b1438d803b10f618cc8c1891b0f5d0a7619d9099132a243c4168ac7053a2a52188ca99187230fc3228394800f054c19d80110e9228dc003855b036e40841ae803f156900465398011166a0c445e2835d0e8e2efc56d878d0fae202ca998bc28623004459a8a730c964bac43d91830dee2b6a008ca7309161c542448bc513fa192c975814900221e2443d83a10bf648c44b68b8d261e2ee42fe8bbf0caa2f941888d1284b3096462d448d88da0b6406044898cbe4952243d3b9150d120e2b3856117fd10ee21d8b3e8903285459f447d8a8e458223dc35d2505047604e811c88eb03d422c814910e23c9c1b795ab2aee014222ec1f9080e109c477857a88a7085c453438b89f244ba133c9dd139207bc4fc41e78716079c5cd837f17321d0c1338b948717079c229437f8e822e6c0f3c1e707150c963e4879683cf4ee40f38b9b05070dfc10fc24f06aa48ac3a2821e83cf2b3c1bb81e7172a4ee41bc9249229a299c90980190506021c0458b990eea1b0c4db8cbe83cf079c16c914c83cf0de492482b103cd0a0e53387472ebe2e5c5ca8b91064a138a133ca150c8e099c5cb91eb1102202c40a809916fe165436f855f02f226a42fd8b9311622b3c1dd828288a71d145cd4005879a0012228c37927720aa40ee844f83f20722226c5910b4e16ac2d183d0802f48cc0ab8017003110ae00788ec826b145c2274019803204d21b1c01906c50bee00c82fa848b006412243d180320f42123c019048d0eae00c83aa84c70064131400d80320032011c01900450c0e00c830281c3006407043cb803218421dec01916dd0cbe00c832e8123006404843ad80322f72023c019008d0ce600c8c8c862f00644bd42e180320b82174c0192c4508ee00c823a859f00641e5426f8032))) (q (ReplayFast.packedGroup 6 0x88c3a48341036e1d1c04187410e1e15ec25b81ef1fe208c47fc842f023e320417e8e33082a363c60b825f289209dc4eb89e914260dcc51f411f82ba0d040db82231ff2047c1b48424823f3ae47be80b3070a0e1c7f78fed023e088419987cf045e0704719840d1fe908c636981b7085a0ffc203841b083e162c7fa85a11fee3ae441a88332b5656a490a913b1c361fec0d088e5183d07be3a087490af6072c05787650cbe12240ae87470e1e0e441c4923726be0e3c0f783ff01a249e4238820502060c14a1e830083df1c3c0f782310c3a0f0c90b828f11dd08c695f930f081a0ec403483ad02fe4b520f7c61f261e4b540e2817f19b1072e3a483410e820b7403e81ef0912088c0ae86d320420d745bd9343039507be3a482dd0635072e0ae8223015e1cac369902106ba2cc423a8b4e807b00f451140e981d2072a01ec341139e07bc4f0401586224aea008c01104622c32008c0111582005457d827b10ee2c3a008c01115de09ec587931b105a2214a05834b0c85004601e801116120db41598642807b005457d8717007a2b8413e8ad327b221ec89d827f04a62c3a13fc46f0dde15d4a7386d705a60a5ca844253807a2b842b0925b04a509f601e847d15c100f61188b0d007a09ec587855d0dca2c2c35b9313085109ee0088743161108c60088747161100f657d801580221d2c584401184620044587801526ae00f200ac011161e2c2c00a8afb0cd60df4118935528061bbc583861515c2180c2af838a84630044587873b0aaa2c2c3a08b0d0d6e0bc400a8afb2be215dc5708aef0dbe13e48f583c1110900560088745161d004600a823100222b043338b0d05e209ea118c667002a2c34178827b27722b0200acb0b0cce1d2457d801509122b0200ac561036e1b6c8c283750c8607fc3308aef29ae5434569401180222bec525801509122c3200ac5610cce191c361836b29ea00540f286e304622b82129c33f160d00465258011111a1d5c3a4949316190046008874916190046525836b2926293c43d8ae124624c6c57787c50ad62b4c6d180f5002108c6583833f15dd086e339810283133c440c48e9a840f0cdc19a805e839703740358231060906fe12a8253067106d6112826306c506ce182876919b203a43288306832b06540d281a7033e3a7a0c5c1a7034a3aca0bacec703463e320abd11d03463bea05bc25d12e102869dc8249014202dcb8b827d1182055c3a681550d4a0d5c8bc84c32a220f8c20083d082bf200413f40a1a772055c05b82492e2e2304a6d8277098602848dc80750e9a072c98195888143130ca3e8357014207dc34e807502bd055e124971702ae02dc460838922f64d243a68155198e03a42d982e90eed055e1249717016e23046508155889a1d3205bc37b129102c6b1a8a5b1d2606340aa407faa2e340a03dc245006501b69ca807c802f33d400b81f91c5e3f2c03681771e2101b603d8cf5002e07e47178fcb00fe05d47d1401780da02c49e88016816301b41c88c5080db0e1c245801780f63ee47e5801704be38bc073806f03c63e8c54993b92371005e03d81571f9601b47d181b31f9601ec0ab806d031601ec0ab8fcb002e01b603f95ff016e3c4200bcfa31f7e01ec7598fb901623f2c67a8a9302ea38bc073807300e201bca5091b9107e4acc125801705ba003c036832b03ea47340df95171f66081c39e85df15b233d4379861b036a3fa437e8fe2820b037416d87f2816f05dc717407fa2f203740828fcb07223ee4759807f04363efa03fc3891fae3acc49a8e2f1f96097c05b8221054601fc7ef8d0b034e3f9a03fc7b50ed601fc759421b87223ee4058884907063eac49a821b04b638bc1fa82a28423084411241ed8116006209cc42b03da04e2215c749117d07b65e8842b04fe2f3435b81ec88571d2c45f430d861a4aea125c4690e26153c32d824a88231b6c215917c861b0c3420c43f982a6156c9fb83e7a32621ec918830e810b23dc04240bd8b0a02f2183c80f060d07fe2ac81fe86e715641b943d58e220f9a156c24505590f2e1229606878f1c5424643c38e1e11ca002c00529bd0e9e1b28d1487331c2c31443958d6226021b4c4e10af50c6618c836512fd0c664e3836d15910a2e1ef828a85d34d248bd915100310b8e34e85e885170d4c16c936084d30b8c471422d801e1c4c0e78a46844705240a38b4e842b04847e69021032e43ca090c439202e06947c1410d821a0d941b08a38821b279c1b68b7481ff057415d81e281272ecc3a64001800250dc049917b03f21c443898d1f1b760ba41df40df80f2143c11d4093800207e41c48aa48003219c1c48069045a088c806809310ce04848039029272e3e3418c82151c8202dc06181372b5a0a5412680012066037c3f580ff0056003c2cf85b124be108a06fd3971f1a037c08f838f2025037e06f8027008600bc68f826904520f841ea903d206e40c4a23810c800316bc20e8001206d09a605b857d008600bc54881a504d240ca111c39110cd048614480c32b5a3904145802f272e3e3406181372b5a403405b85b3206615f4021812107c2088c488861707da0da48164223a066403481e8acd044610da000c00120610da681884bf074d08b6433838901264e5c1b4822d02de065c87843699c5e05bc7e542e98292051c1bb8abc8127024c653875f02de) (q (ReplayFast.packedGroup 6 0x1c4419a83650aaa2b9c1b886f723f2221c15d8341042e4a1c5f1964b140e0dd650592b517110aee5a0843f0273051c19a872b10ee0dd41a08441027246245c492c50576281a220c86f066910fe3a28bf6887b2fdca378ae6887348543ab8524886f4b7c8b292dc88671a94b59442fa67e339444195a9167910ae16a8cf68837156c61c4007abaa001a1f4cd2307d110360d18442828705740a180dd0ed110269cb8c5083a74e5c0e943eba67e47b45f04363a9f60c22053c0ed07d64082009c71300260d8a003c007014d070600381c08127001c0494155800e0552200c00718bd0fd60038c588633001c18c4271800e09c2027c007009d0f6e00383da8053001c01440d9800e0362153c007054d074600381d0855b001c15643e3800e42621eec00710710f460038b48879b001c4d943cb800e13021e1c0070a710f060038d2a877f001c42c4399800e21a21c5c0071a110dfe0039368821b001c0864369800e1dfa1a8c00707950d2e00389d080a7001c0294349800e4c7a19fc00715d10cde0038a3c866b001c5fa4333800e2de2194c007186d0c860038c028637001c5a14309800e154a179c00718390bc60038b5085d3001c55742d3800e2c0a15fc007152d0ace0038b5c8557001c5ed42a3800e2c7a14ec00717e10a5e0038b1a851f001c631427f800e290213ec00716e909ee0038c1884f3001c5284267800e2ada130c0071515097e0038a388303001c5de414d943e06040c3814c830338c40c08e4284bb0b64015425b978e114c65040cd87ee0332129c0070d99092e914845b0a7d0466752847f023108de38d887b2276293c13c8ae68463113481d41f18002074a025c1f1139e10f400389d9049627540f889cf0462272c1298571009508c600389d90496275411b888d0eae524c11889b127720c6211bc23713b6092c52789d484a70f342b88422849707c43a589ce846f07c43a289ce83e307c44ea8743046d07c600389d9046e092c2bc81f1067e012e4e9804b13ad07c611b824b2be20e242bc89cd0292514c0f8423793b615840038253139a276c4ec8237111a224c3ab875b036e498499f842d0c8625cc4e492e313ad08de11b89cb04a627344ed925b067e274a129c00713b2276c12d887b267e190c3968253138d096e003858713b1094e32d9254846f12dc11b424b800e272c3a189d513b2157c4eb86b7085221f48f64237800e276411b86b713ad08de00389d913b6272c2ae86e5262610a44eb4231a8124fdc4eb422f8a8e092a111c223045e39b412d8e5e845f098412f90a4844742cc867825d1ced0876b258984800f1d2400341c38386574406042178abe156c5e6411f823e2f1a106c247265507fe3ed810b0abe051c0db94a6801300242f941f182ba06e20f7c1490371078603e81b720e904e62b4856702710186012801f042e01820edc149258e25b20e5c37903b9070606c8c6280cf1c7438f86850d0e189c03383488333439439d90e280c7018c14e844b1d9105060cc819d1d6504be22d860482271a0486582f31b0d03be003874c81ab050458c40a78936078429c8ce2807f08340154007a686029c03e97350226001c24485f9036e1584053807d02ba00fc3338b5701de079c0a4902b07120d4201fc4890226001c2fc81b70ac200fc0f3821301aa162201fc113000e12242fc81b70ac21cac0a4803f0e8e04ba077c37706ea2ae206ac0070ac220cc89d93e10e8e2932053d3b92686577c089800706be1d1c395870f014e0dfc1ad85590eda22340e2826711462ae407782ab06ee07fc3b688930f32224442785590cce05240db81d9035a10b405188ef084a03542a240ef8cce06dc8b440a78226001c1af8747001e1b6c395870f0d76084c0e581db015207043339531014e1964381888f0bf60c84b4592bf01de08741d883ac83b7044c003835f0426072c3a38cf90ac2199c46c41cb8d761b6c2ac839908b21f7c15f868906420c14403966883831cac05485130e0905360c68e24825b109c3c88780800f1d049a18749000e04b408981cb000e04b40a6835f0382148c45d81130f0607c403e815d1186156c177840914e505360a681c083ab156c810414d86be148c45d81d513fa05341b0815d2bba06dc1fd901683ab044c17785231185072e5d882ef002107069a181cb038216320e5c37f1af62ec2096c8bb025a07045a9412d91761d245af811326861f4459a4007917604b43a0874914c622ec0e08b530e16044c5af800726862cd410984592d4a0752003cb5f16a60efc003807d0aa205742ad903a825b1d043a388bb025a4d0c4ff41b9836e30ba096d343038259f40968007001e12a41af8113039606e20eac6070d72470439a8c9910da0afc0ea88092cd20c220dcc14d000e1914303870d0d7216dc49b89fd15b608fc1b082c90dc220ec3ec87d70fb649ec40588630f1e51442e4870129b2118c1ee81d503b60c841948301141a03bc0dc41cb85de230a0e0d5df0e920c6a096c58d03cd047e2d084070f41044e0e580af2bbe072c057874906821d043a3870f0912088c0ae86d326861d9408f902107d20e4491b935f02260e3c8079039202a088409683330f9e070481a83ff080e20148178e43046e0f7445941c186821b4c0ae8223010610c43368ad9207e097c30e845d1c85047e0e580af0eca197c9a1848902ba) (ReplayFast.packedGroup 6 0x1f4053401fa34603ba00dd243002a0edc94983230cb61b4403b83f70c1e1054010801b030a0cc200dc69f04e90056191804f002a153400d8493030a0caa00dc01f22ba0054086854d0a8e013494985fb000a01940449437084e155404d8bff16b2006c50e409b800a020c35b93f7110221ec405923102f22f2c1d38b3e81130edcb4a4065802a4a4c1fb842d0a9a151c00f804d076e196c36880650962518c06a830502ce047a032c015252610b42a3804f003e196c36886a9059a089c181811e802b0c8c0f59293076e196c00a8cab095a1aa4032841901125354641401586464a4c11980fd0029013e8ae83b70cb61a7c186804f0d461a9400f915d076e4a4c086809b0a9a45741db92930cb61b4407791a3076a0a341fb932b1c39026e36c85fb000a058c2798c4d0105013e34f865b0205007e38a92930cb6013c00f85eb044a0404081401f809a4a4c1db86d10136009c00f83c701f646ec1d685ed0a9a035204dc65b076e013c38a81bf29a9013e168832303d64a4c11983b70c3a320c1fb83ed23765a540df8317010e0d5a026c04d009e45741508020809f01342338323252608cc1db86d1013612c402786a50de2187403b88ad237209241ab404f88ce1b4438a804e81371c54233832325261b4464186f1009f0f1c06082d705c1013694983230da20edc026804f09e60dfc04185fb000a1124526404f88ce4bc425881550e221bbc0e1404d809a4af42338323252608cc1db86d10c3a0a344b180df05ee013c077404d809a0c8c0f58467252608cc1db865b0de253f4195822f05aa1b1c1678ced26d6026c675404da57a0612002c00501460a3caf8804c81471cac05180ee800b028c002827d06f603ba002c0a30652001413d8149052e013419d837302ba0a3c377857901b314740dc40a38e8a0a3c04180d90e8a0a3c0518377052d028e14b8745051e028c221888d242a223c40587c9009a15c4041800504f605243fd8181257a119c286814127720ba20a0c9f1072e59fc1ee40a3800a09ec2b3855b051e1d141944005809a0504002804d0ac228541474005809a15cc0a6828f009a11bc00282a722be051452694c906ee46441948893036e1e640d680a3084e10b40ec414d942a01320a0d4c90651013614b829d02820a3c3a283290abe053413e804d010505b6aed92292c4105360a0828f0e8a0ca414e814d0aee09ec22f83db254105360a0922b051d05061bb829d0ad2020c0a082e907ae1f2444784428283020c9dc80d8809b2934164833b053a13e40a081c104f6051c08586eb009a13241dd814d04be08fc3ca80a30f0105361b8810b0ef61b3c05181fd035e0c94422404d8abe0dc40858813103231043cd87cb009a242c0d78845047a097c05181fd223105061b8855f08be1eb40a983d8825705040958ef5031e43ca0a0d06b1da2069c83a412b83261f8a01bc2e5006e05c4196406190ce55cc01a402380c204c40de80c30712008c0ba911d1e02066c81d40618712018205ac00112b9018601180010281014e8788f6b02da40a2011c401061209bc029869b0d521a8c17c806100460e4405a80c9029608541e6838f045902d6200830904de014c34d86a90d46073c17c806100461ac41c8959d060a04ac20380b50297091c250412b80a61ac434d86a90d46073cace830508020be4184806100460534095866302950536207820d0205052e0119237082a0ee415e812b84de02d61e6821481430e2410a407f83f2029c2d08051a72e028403f8051029602840fc807f089a071405a812b029902d61e6836906f606dc05a89ac829b02840fc807f0296113400381fb272e07141c581b7029a26b40b7857f1ff2077e20282fe82570b441ab863b05fd01fe0a5808b01ba23240ac853300fe10741ff839f025501fe0a580a103be080403f808b01ba05640b28393236658c4252839d0671080604580dd02b24954229867702a9077e04580dd02b20d348a6414b814207e4433808b01ba331c095815881430fc410085ab000101160fc8ca102aa01140fc8ca1011611341d58155056208a41a0814b0132077c048836901420d2a114c1f919420554045844d0756111c114876914fa02d2114c08b2c8e0eb415b80b58ac20f2a022c2b1072607e45518cc501160a4c1bc82911bc24ae410d830b008a02d455082291891059604580dd02ca48ac0ac409181220a040da43ab80fa14c4048439d80560eac1e4839d0889114e219873e889702cc9568c5088872d949f680828883101415c441b8906106c60d424d88661cfc9d0807c8413093412880128307262c0c1820882af055c7eb443f905e221c292422d92ae08b221ec579084d05d60ba8ec7033e3bea0bac1a7033a40a20a0cd53028205d21bac3751ffa3b740ce909a86eb332468c43358cc61284994809d066904763319329023a00aa19ac02b01f60eb215ec2470cb908de2198236857719ac0aa4169a19e05a48518e76846f01f439f42178aee24f456141d98ac2076209cc44d2cdd01b611b8139042e0aec5fb843300da488215dc335042e0d0409c872b091610f415e8a06846f0de409c421782721d145fb83350916281c1b6864f049e1c5419a828724aa020c32d82370d7e2f8a09ccb41042e04e45fb87110576071450342bb82722fdc19a801b179a15dc573837106e9085e5a0813917ee)))) (q (q (ReplayFast.packedGroup 6 0x1e3456f414182660d2c00a8a150292019432394a910f648c4079852716721a140a741338ab6148c0ae814902660dac04b4133802a04cc032855b087220d4930842d087e1e6c0db8149022652a443d923101e62954af89359087904ce00a83cd009b198c0d54015829200542b3804d263643a441693e1110a4e4c52141138ab60f9ca54401587c6148c0ae8149002a2d7c2ad809780fa408200ac3e3012e2a642ad801506e2294a04bc3e3029201f404b83f911ee11ec8fc88872725025e291815d029207541a0405980b256b2040c03326be025c5fe823a8013020400440558cd60152066c66b0199000e0898002824f086c001410d9bb6000a084c1b3000501ee03d8002820f09b4001410385f6000a080c2b1000503ee0e8800281f319ac1e940338066000a07bcdc7000503d633583d081df363400140e18956000a00ec01d0005037e335896681b3357c00140d58616000a05cd35b000502be68980028153183400140a38cd657ca04ec66b0519026e15b800281330a1c0014097aa1e000a04ac66b0c39020e33c8002810319cc00140778cae000a033c655000501963a1800280bf1d2c001405d8d6e1b0c0574055807203ba01dc2d704b900e61bd8039071a087c1bd843324564e841088142807300ec1bd8745245609341c7874500721da403e403b86f610cc01d873e809f191c0ed403b80761c541c982df0d3a04ca01dc04f08661cfc059874518a20d4401d807c809f1d14219873f049a10cc2bb93fd01d6089403e4039a2f200eca1a401582a60052004c6a50011008611a822a803f0694206401788da10aa00ad193068e189c2834005871203e2001c0030072013c010887b2462001400b80f317e600545df80551852315c2b8801f0a9a02041d0897c80ab005c02780390006008443d9231000a0524442878f0eb622043e1888324f6267c4cd8523002a30e420d81b724c214b4294852702f605f42c483e1017210d400f83fd0d0a1a4423281270ffe499c3bc875310a603dc0eb82ea8007013c002800301064fdc43d9231067625ac1bd87450866005c0a4852708aa089411b4003809e005c00a800500be0174597805500061afc0ed848080bf005c027803900422ddc43d9231230621fc69b405d802e054c027800500ce21ec918918312da0d14187836f0e8a57c45eb4055800a192c001404f800a0d94027800506da0dac01c801500aa28ec4fb803b0691015601c805505062ac202ac249002e00e4291801526724b949988bbf24260e1c1c28334809f005c0a480390a4605745bb804f10f648c40798b3f0e8a1bbc2bc80d916b1013e00a8b2f000a4cfc001404d8292159c9da4039949a1b9c1bb80170ace4e340024021800a4a1c00f400380062d8a00fc015177e000c6254017809a03bc00b8095009a03bc00b804d17fe00e45e58083149a001435b801f0042220440588bd150e00ec5a6804f0ade2842027c083000a01345ff86b700722f2c526801f004222044058017117a2a1c01d8b4d0f921b3c0fe8844807710cc01d401f800a005c02a8b4d08660dec197801e809b013402787450151013e002804d067600e400b8a4d0e8a306c0af93e1000622343df8c08809b462400bc015009a005c3a2835a802f00540f3833b1002013401c8b87010629343a28bbf02160ddc9f0888f0f920e5c536854300ba005a026c005002a026401c8b87149a01345978371009d013600a8039170e0264041855f009a22143ad8428809f07fc37b4039809e514c52680830dc2001401c805f150e0dac00a81e708ce306c1bb8021110221ec3e4880b22760e5c35e87310e5e041c27985552c9a304202fd3b9009f00e45a6804f00ab0d94002404f8072008443d918300722d3410c8004809b00540029393267e502c5368151175500e64ac94c901dd008600a81e7000a4a1c0018c088037157c2144015802a15f400d80ee803f0dac543401b81060e8c00f86ef0bca006c00a857d0426090c5a6401f8036005400f83a30875007e00d8a4d002a1b841778b3f021606dc912401b949a001400a837b2be2114c2aa885700362f2c9dc805514f1006e00a857d042611e41bd95f10a2e114c084810b02da3f8a00ac01b002a007c52690270105006e00a801b00720cec0af801f0a06008201cc015003e0014526851b149a005443f801b000a007c360815f167e115c3738005239e4f2c9be864f0c96279cba88b628043006c00286c1277a28141f593930751007e00f8c1b0036025c5f9401f80362fcc4f7801f0042293402e810b089a005a010cab113de11e4002836b01ea150c6cf8f62803f006c5f9800516ee0a94526401b93de532400a801b015227bca64801b0e2a007c2288a10803f27bca648487000a4fd444087c306da293401c852a8037005423c801b000a020c13589fe803711645268015000a020c9d9801b0ace05249dc8ab106d60b0401c860b0c46245200dc71508b2001499e8cbb08a228ea00ac74513dd000e921801506464a4c1198021009a2fac921801b06464a4c119865b0da207a402780770c3a122c00f827500060384a318cea803f1aa4355801e809f0c8c0f49243252608cc1db865b16320c44070809d0829006e9498323046601345f59243002a0084245815d003500860c2816080370054a919293064608cc00d924300b2122c02f837f026e) (q (ReplayFast.packedGroup 6 0x1dc9248003002e0e241c7806301860fc40fc8bfd060a0c0417183af01120474542407f80fe181402e869f0d521c4404189f5083a13c445f81b71a89020e924805d12260fa466a818d19fd01fe03f860480ef017401183090931017602e853f08de116a02ec95700461814389807e803f017400f8ea903223e62015c02b0006030c037811500c603440678071053654ac03b4063832a018a03bc57b0626109415c820f0be20f24104402b818603442f3835306aa0b6431d8255005610941cd936a80af0284535405187be45949b0403f96be2c142b78a22806346ac1e4803e8023123c028400380060e24008401582ae062c78081a11fcd004600180f500060e4400a880f00220f342278011079a000c1c893d0805b500caf8812c8023000c00a83df002a0574001838f0722591c681880f005a11349af92370062147403294032be21a5436c812d079e083c65a81f903920cf463687ab15c601b4051833f0022199415a8603085d00c6001838f002a0e44016844d26be340c407803122f243cc0b581f9039207cc1118269137215844e24031800600541c8802d089a4d7c681880f11ee03fc4a5821d02b207cc02b8031034a158471580b71f5100c6001935f072200546818145028600c41cc8970805b057429b847726ea250c0ac40038006005403b8005079a0aa40168015000601dc00283cd101e071a016c015000600b40ae8083072646cc05382530576461a041c015000601dc00282a9079901de03b801502ba14c404182a90069020e001801502ba14c406e9375081101de00a815d0a62000c40783932366384c13981f9089500b6022802c80a353cc7cb402d80ca000c00a880f000a0f341f1807702020b1408292b900be0d2c0db856120fe111c0fc8d72800b203c095937522ce07e406e802c80070014001404580be01f201bcca5006e2fb40b98188806f015c651866d1259001600a815d0a6a14c48c3807c80070054407800304e607e406b8cce8007000c1c380152c8e340c4078045000a109c65084470106113401b8dcd0ce20144047801905961ce41294037994211341c2838704ee0f3401b809f036e158427a837d1389011600a880f26ea03741c2837d0089027e04f82be80a309dc32e954e800b005468195232372142c03a83cd2e1e0412001c387002a340c4078003017e0f3402880eb016209dc00291b905da01d432e81f681630b6c13980bb016226240b98ba881d700540ae80ed114e101c075853681db02fc1e6838701da0054b2380dd029503b605f8ca1088e11341a5856106fa0f8a028c0bf0006005440781f900a232840ef8004817f000c00a880f017e4dd40fc80dd19421134069c37d04a502fe00180150a16548c1398005002a142ca9180a702ba14dc95c808f0881000e1c38015101e02fca919167257209cc96f808f088e035405c805f00ca0f340019461006e367451340bf870e005440780bf079a01dc08280d3016205dc0b98ccf2c66035e203842681a701dc17f40bf901e142c9ba838500ca037402240a782ba203c34d86a30a66096a050c3811ae5017600f8193034e3a8200ac0a1002a02fc02e8d0d030e34ca02ec0a101da00540539523017e035c02e81f901a503b62aa80be81af02842d080a12a46005407680bf814200540909523014e060c08181b701ae091405f4103814200540909523014e060c69981f90206219a090c0a1002a2f1c22681e101af028406b814700fa0fa2081c44d00f902fe4338aa503f102861c480f5002a02848108dad21e608540cd9523017e3bd2050c015014206740d38389202d028607a8015020604c40504103802a040c75e80c31a1a07e41c481bd02421134a918ca6820700540cf838902423bbc6cd952303f22f2205fc1f91b65005605f801501eb167c03e4015879a005402f8103069604a4097855b1a46026a05fc01500ca005402f834b07c6158403e80bf02520fa200ac015024a04bc07a8745069601f40f740f5802a049409483cd026603d41a54133802a049409783e30ace04a41f4824510ce2f1c55281f903a503d60db8cff0389005600a9233026601f4011401582660d2c097855b002a04a4129923726be01f401183892806025407a903e82671d142cf950b07c604a40978567046104be0978d4104c104be1b5835d05e104a60a3814904e20dac52b4125817e15b403e40d7813e0aca05fc9570e26035c05f83c3228a010409740bf81ae025e2268bc680bb03b45169523008307e42d040318266027c0db80971a0605041c7917907224d7c03e90db21ca3d941108031024a050c129805d0e3a21ec44287930eb601049308589017e04a20a1c25703c607cc2014141a0ea14c48394041808601040d44133813e00540ae813314ae1b0c0a08b530ac21c7443d913b27c22af20a0c1b7012e157c59b83fb2be104ce00a813310424d748fc888700ba1c72099c09f002a0dbc1b881330abe0504af88adc8283027c43b801515f104ce0ae8096813f0d0402e807d0266027c50a834b0e0e0df4a0180650e66220443d91830f1a292456f8afd0586178a099c015168e01f4099409f813e05043618143058623dc482414396be501c9f08abe828329644378a98813f027c2aa8133a56a0d7a04fc34b002a2d1c540809f2725005600a8133142a0d2c0a0856514ee2ce49c9887b2306) (ReplayFast.packedGroup 6 0x40401981b707260004013880f05b603749ba939700820b9c0568ccf005e50e4093803a807f26641d2803f101e05740fc937501ba34442988906807f03c4031403d8e762c92012c35f004a00f42bb835f004a00f450a8341007e0b4c15982ab00ae0c8201fca1502ba244c35b803f168e2ce4079882d110a47b4032403f942a0d9439d901706e22b7c576804f00c900f695a8046804b0d041e0802516be00f41358b46807b00945af834107820d7c0018469256a151c117855516aa192c2088080804b0d041e086b706be0d94129802506de00f43899233256a051404d855517d200fa01ec34107820d94589804927ed00961a083c106ca0d7c47b8085028e203c0ae822f004a09945aa403b82322622012c3410782216c04d803c800f0044012800704a601ea003c011085a0094003401d8122021c0458982800f00c41318003000e14cc2a387130576019c00e809305da094418392b9006e007c0fc810d28aa01aa01bc385012100c61bc8008804b0e240548003072200942a380110e2600c4298802b040a567418082bb015e07140d881068063151c00394350152591c0018391006200d61c783ac8063252c00340258ae602a40018547004a001ca1a83df28220962012c13f0a8e48dc2904011885a15dc2138031002215dc2138031084600e43898ac3064e340cb23808b000607e49ba8019004a003c06e91a307660f3c65680790c12083cb208739052900c62bb80390e261bbc8af846f01160092008c577256a1a8c0088533000100462bb835f0a3a0272004c01100720024129810080134ee400440158066007a004c031004248d400a808b2a2e0e4c1278295229a4954a8e82d9001100560188011246a0e4c96f8014806300849dc8011008a027a010c0550023113491a801100960a7c1c882a9055e039c4da8168802b01f400f4011a7720dbc00a839105524534924869d006200448a88531214601fc030803b006a04ec2354011802a040401c8253006249248a682d90b3600449fe8424802300c49dc8015055200841c88101006e00e42108011079607944db403186de0054924914d072200c401d810100720aec6634021802a040401c802104a500c6043808b0145008600a939705520e442268034802b093c1b7914d24920b64034802100ee11340ad80870116028c0288014804301a48a682d90d4a0dbca8b92492772093c38a808302b6027c1c980a1004210dc11c8030813f49248a682d90e2a093ca8b80830d4a00e4028935f246e094c018c29501aa108c1de80308107022c14c406986de0904025d14d05b249241278083053100de01b80b7013e02a401c93b901620dbc2458571009600041b39213016500de8a6803706de02a404f80b72e664ee41278715000245ec2f38359286e091434e86a505b20a140348421062e0b1a01bc0a9049e0dbc01b80390396012c05493b9016248a41b38010816f0dbc054809f249200e49dc80b10916484c0258367048202ce8a681ed025502a604f80a88163099c1bb82788097012c1bb827e81530e448a6831f2491028e00f93970189027e04f80a1807201dc129409f849e007204ed2b3026900de1ac95db0165009e1a782ec8017009c06e859b0106009c122800b16e60de416d400b804e0914407807702ba256c1a684170826196c21283f309aa03e40054027848a32842cd802706f2229a013c3851942021c40781f9004e038c01b83ad00060d3c24580e701be594c04e408380ee4ff203fc0352372219a03bc7450ada5324125805f02720aec8c386b108ee01dc8a6937480ef15b421385b3199d018e7e9818d20f101767de90110816065c0cc400d82ba003202bc56502a6117c36f82c91232042c1b884610f8e204c18e404d809a00e40ae85790001013602680570072017403189e91062054c1b2811280c7017402b806d01e64794a05405d9426015c01c8b4f15ea0b241b8834280af0134179803906660cdc3a28a15068201b40a982a31aee2422023c15d00010106b198a45031a06446ff40238046336200fc01f00ad00960da80028047003c054801d07620822000c023004a001c031844d000100960068023004a0a2c0014025801a0e3c1f24023871200360068023154900360038041001a00941ba4041804a001c2d18374804b00949cb8007089a1262012c02303f20a12011c44d000f017404f8309010601fc0128003004601dc00393970082003c10192dd022e0444233929100ea1b1c1d78046813f001c03b8023272e0a140fc83748107008c04183750d4601fc0128003001e008c03b939700ba0d8c2d0408380ee008c0039397008101fe0128003001e01dc00383c4804b00e42458253004601dc9cb80ef0b41008e03b802307120a2a011c077000e008c098820b26be000c1c881150222009407294fd041e0a6c1c183e4800f1c54354800300fe001c0448022800f325c03f871500ba10740038d451a4606dc489400780fe10b438886a90d3e017445f84e7154a001c08f407f8e221c5403b805d13ea244c6918d17117e12dc213842309ae346c10580bd19fd01de02e80772492000c03f935f01061a7c3548711011227d44898cd51a46068c45f8c931402030c50d4089801e49e461280fd09620ffc257408380fe49240018077010649e461280fd027a0c1491f83ff05c5020e03f839126be))) (q (ReplayFast.packedGroup 5 0x2405c81088003002402f80070012026c00040078e2a000c355800f000e0962000c0110002001c2d0800d00120e3c18286ab01310046004810100260324a1b8389001203da000c00100120112006c011000201f40068013039a001c004838f071201943b48017194e014c1fa83770631005e0038011000201f4009838f060a1ac4352830100120e2400681cd0202005c919801900ea008c55d829b083e02341ca81b101c100660048065071215cc01581bc802f0024080830901b202bc36387f480230044009c00900be003a006c63f0389001e006844d001a0024000807b001a04dc24b800102fe56bc9cb80090712046c00380fa8023167c000400f801200cc000400da72e07c41c480b48017017c004c00d0016003c004800d089a4e5c0f8400f801e00c40ae400f80ee0032004c00d0012002e2cf8389004200ea004c00b001a00bc0058009001a113424580e71941002e04b800c801300340dd800d089a3284006844d01922f1c039807100de2dc406580c92392003c006844d199e00340058008801f00bc006c0d3001e003412995f100da00e4012855f07224d7c91b8003071e004435287370dda0c1404a83f11276004c5c14011801e094cb75804c801f003400b8391071e094c01c8003001e0b7401295f100220f540878001042e0174023801909f2140405a8227011200f4218898720123e0c110804300360c5480b401b91c222ba00cd01d1f92065c87740178032094c00680390006003c1ea8011042e011c00b838f2be2043c1c880b5044e047402c89768033094c0068019002300e4b23815d002215dc01640198002094c01c802500320d941b68d79110a1d6c00d857913bd006612980190aee094c01c8319004a0bc4af888c706350066129800d0072000c00783d50632051c1b883611f0a15e41df401383ba00a2008c0a90006022c06183f100325674182400d84a6003403e800f00821c4401c92ad0e6e1cec00885a103f202ac02482df072500469568711001e4e5c156805b009203040fc82f51c1e0e4c17e82890246198c18c400d80aa0004129800d26aa0df437792290091003612993550dda1a941be80130082459c0458003001a591c681937502ca0044b20803f018e003c1d680e900d60334a8e820703ea31b41f740138082094c045871100060034b238d0302ca0aa42998013075a00dc376951d24dd01060258041194203749cb8253007205749ba8577199d0106025880f03f2094c01c82db04e6010439b8cce809700041298aa510ce2f1c39d81f901490126225801e808f0c2405a40418006003c12d403b800200be03b815c804f000c16e8253004a) (q (ReplayFast.packedGroup 2 0x36a001c0012c8e000c0ac80dd006900160058031000a001c1c28026800f00c4000800501ba4dd49cb800b00120052002c00b001200cc0188005000e000c000880f014e0e1400e40058062002c01280010062001c407801f03f2002404d8447000a15841fa4007800200c495c808f239201d413992df0006) (ReplayFast.packedGroup 0 0xc4004800100ca0012000c00100120404001808f0116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39324 : (runProg 6 (evenMask 217) (s39324,get4 s39324 0) p39324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h91 h94 h96 h102 h103 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s39324 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,Z7305,(R u1 Z5 1)⟩,⟨Z926,Z5158,Z926,Z926⟩,⟨(R u102 Z1962 102),(R Z5820 u124 124),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2669,Z6716,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z180 1),Z3876,Z7459,(R u1 Z180 1)⟩,⟨(R Z1128 u94 94),Z5390,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z6002,Z2151,Z2151⟩,⟨(R Z2908 u119 119),(R Z6846 u94 94),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R Z488 u78 78),Z4393,(R (R Z7750 u46 46) u94 94),(R Z488 u78 78)⟩,⟨(R Z1335 u94 94),(R (R Z5491 u91 91) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2259,Z6238,Z2259,Z2259⟩,⟨(R Z3074 u64 64),(R Z7031 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4674,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1637 96),Z5754,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2461,Z6482,Z2461,Z2461⟩,⟨Z3422,Z7176,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7359 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5176,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2021 103),Z5837,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2721 53),Z6745,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4134,Z7501,(R Z275 u78 78)⟩,⟨Z1198,Z5406,Z1198,Z1198⟩,⟨Z2178,Z6074,Z2178,Z2178⟩,⟨(R u121 Z2936 121),Z6902,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4566,Z7803,(R u4 Z555 4)⟩,⟨Z1394,(R (R Z5507 u91 91) u124 124),Z1394,Z1394⟩,⟨(R Z2294 u124 124),Z6282,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3183 u46 46),Z7062,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z722 15),Z4720,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1712,Z5770,Z1712,Z1712⟩,⟨Z2491,(R Z6546 u94 94),Z2491,Z2491⟩,⟨Z3491,Z7197,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,Z7398,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z5192,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5853,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u119 119),(R Z6775 u46 46),(R (R u117 (R Z2752 u101 101) 117) u119 119),(R (R u117 (R Z2752 u101 101) 117) u119 119)⟩⟩,⟨⟨(R u68 Z361 68),Z4286,Z7576,(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z5425 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z6924,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4600,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1455,(R Z5556 u124 124),Z1455,Z1455⟩,⟨Z2375,(R Z6336 u46 46),Z2375,Z2375⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7085 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5085 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5786 u124 124),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,Z7245,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,(R Z7434 u94 94),(R u68 Z161 68)⟩,⟨Z1093,(R Z5337 u124 124),Z1093,Z1093⟩,⟨(R u57 Z2099 57),(R Z5870 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2788 117),Z6798,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4333 u91 91),Z7662,(R u65 Z422 65)⟩,⟨Z1291,(R Z5475 u91 91),Z1291,Z1291⟩,⟨Z2233,(R Z6193 u94 94),Z2233,Z2233⟩,⟨(R u57 Z3003 57),Z6944,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4643,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u14 Z1508 14),Z5572,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2411 15),Z6402,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3352,(R Z7132 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z887,Z5108,Z887,Z887⟩,⟨(R u4 Z1836 4),Z5803,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z6662,Z2623,Z2623⟩,⟨Z3620,Z7280,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7333 u94 94),(R u1 Z15 1)⟩,⟨Z941,Z5163,Z941,Z941⟩,⟨(R u102 Z1966 102),Z5824,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2680,Z6725,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z207 65),Z3880,Z7466,(R u65 Z207 65)⟩,⟨(R u87 Z1161 87),(R Z5394 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2161 u46 46),Z6018,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2920 57),Z6871,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4406,(R (R Z7755 u46 46) u94 94),(R u15 Z499 15)⟩,⟨(R Z1339 u94 94),(R Z5495 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2267,Z6250,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7043 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4682 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5758 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6501,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3430,Z7181,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R Z7366 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z5180 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u103 Z2028 103) u119 119),Z5841,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u53 Z2726 53),Z6751,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u103 (R u87 Z323 87) 103),Z4171,Z7509,(R u103 (R u87 Z323 87) 103)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5410,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2182,Z6092,Z2182,Z2182⟩,⟨(R u121 Z2940 121),Z6908,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4578 u124 124),Z7835,(R u4 Z563 4)⟩,⟨Z1404,Z5544,Z1404,Z1404⟩,⟨(R Z2319 u46 46),Z6294,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3209 u94 94),Z7066,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4729,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1735 u38 38),Z5774,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2495,(R (R Z6556 u46 46) u94 94),Z2495,Z2495⟩,⟨Z3498,(R Z7205 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,Z7412,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5320 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2066 103),Z5858,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2757 53),Z6781,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4298,(R Z7591 u94 94),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R Z5429 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R u57 Z2956 57),Z6929,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4608,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1472,Z5560,Z1472,Z1472⟩,⟨Z2380,Z6350,Z2380,Z2380⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7096,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5092 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1803 103),Z5790,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2582,(R Z6614 u46 46),Z2582,Z2582⟩,⟨Z3575,(R Z7252 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,Z7442,(R u68 Z165 68)⟩,⟨Z1103,Z5375,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z5954,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2817 53),Z6809,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4344 u91 91),Z7702,(R u65 Z430 65)⟩,⟨Z1305,(R Z5479 u91 91),Z1305,Z1305⟩,⟨Z2237,Z6202,Z2237,Z2237⟩,⟨(R u57 Z3014 57),Z6979,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4647,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1518,Z5576,Z1518,Z1518⟩,⟨(R u15 Z2420 15),Z6426,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨Z897,(R Z5112 u124 124),Z897,Z897⟩,⟨(R u68 Z1851 68),Z5807,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,(R Z6674 u46 46),Z2639,Z2639⟩,⟨Z3637,(R Z7288 u46 46),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7343 u94 94),(R u65 Z20 65)⟩,⟨Z970,Z5168,Z970,Z970⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5828,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2704,Z6734,Z2704,Z2704⟩⟩,⟨⟨(R Z225 u101 101),Z3884,Z7476,(R Z225 u101 101)⟩,⟨(R u87 Z1169 87),Z5398,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2166,Z6038,Z2166,Z2166⟩,⟨(R u57 Z2928 57),(R Z6879 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4415,(R Z7760 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨Z1344,(R Z5499 u91 91),Z1344,Z1344⟩,⟨Z2272,Z6262,Z2272,Z2272⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7049 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4710 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5762,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2483 128),Z6514,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3458,Z7189,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R Z7379 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5184 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2050,Z5845,Z2050,Z2050⟩,⟨(R u53 Z2732 53),Z6761,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4181,Z7520,(R u4 Z340 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5414,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2186,Z6110,Z2186,Z2186⟩,⟨(R u121 Z2944 121),Z6912,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4584,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1418,(R Z5548 u124 124),Z1418,Z1418⟩,⟨Z2325,(R Z6310 u94 94),Z2325,Z2325⟩,⟨(R Z3234 u64 64),(R Z7072 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R Z5073 u91 91),Z758,Z758⟩,⟨(R u102 Z1744 102),Z5778,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u128 Z2499 128),Z6578,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3531,Z7220,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3806,Z7418,(R u4 Z152 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5325 u91 91),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2073,Z5862,Z2073,Z2073⟩,⟨(R u117 Z2780 117),Z6785,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4304 u124 124),(R Z7644 u94 94),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R Z5466 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z6162,Z2221,Z2221⟩,⟨(R u121 Z2980 121),(R Z6936 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4614,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1495 u94 94),Z5564,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2391 102),Z6366,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3319,(R Z7118 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R Z5096 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5795,Z1818,Z1818⟩,⟨Z2601,Z6634,Z2601,Z2601⟩,⟨Z3586,Z7258,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R Z7448 u94 94),(R u68 Z169 68)⟩,⟨Z1115,Z5380,Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z5970,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),(R Z6825 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4354 u91 91),(R (R Z7737 u46 46) u94 94),(R u14 Z447 14)⟩,⟨Z1313,(R Z5483 u91 91),Z1313,Z1313⟩,⟨Z2241,Z6214,Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R Z6995 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4655,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u15 Z1565 15),Z5580,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u103 Z2432 103),(R Z6456 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3385,(R Z7159 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z908,Z5149,Z908,Z908⟩,⟨(R u68 Z1859 68),Z5812,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,Z6682,Z2659,Z2659⟩,⟨Z3644,(R Z7297 u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R Z7354 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z5172,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5833,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2715,Z6739,Z2715,Z2715⟩⟩,⟨⟨Z257,Z3950,Z7481,Z257⟩,⟨(R (R u87 Z1179 87) u119 119),Z5402,(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2174,Z6054,Z2174,Z2174⟩,⟨(R u121 Z2932 121),Z6892,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,Z4559,Z7782,Z546⟩,⟨Z1358,(R (R Z5503 u91 91) u124 124),Z1358,Z1358⟩,⟨Z2290,Z6274,Z2290,Z2290⟩,⟨(R (R Z3179 u46 46) u64 64),Z7057,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4715,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u1 Z1668 1),Z5766,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2487,(R Z6534 u94 94),Z2487,Z2487⟩,⟨Z3465,Z7193,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,Z7389,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z5188,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2056 u38 38),Z5849,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2739 117),(R Z6769 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4258,(R Z7528 u94 94),(R u4 Z347 4)⟩,⟨Z1224,(R Z5421 u91 91),Z1224,Z1224⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨(R u57 Z2948 57),Z6917,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4590,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5552,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨(R u128 Z3244 128),Z7077,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u14 Z773 14),Z5081,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1762,Z5782,Z1762,Z1762⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6586 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3548,(R Z7234 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,Z7428,(R u4 Z156 4)⟩,⟨Z1077,Z5333,Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5866 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2784 117),Z6790,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4310,(R (R Z7648 u46 46) u94 94),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R Z5471 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6176,Z2225,Z2225⟩,⟨Z2999,Z6940,Z2999,Z2999⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4628,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1499,Z5568,Z1499,Z1499⟩,⟨Z2404,Z6382,Z2404,Z2404⟩,⟨Z3333,Z7125,Z3333,Z3333⟩⟩,⟨⟨Z869,(R Z5100 u91 91),Z869,Z869⟩,⟨(R u4 Z1828 4),(R Z5799 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,Z6654,Z2609,Z2609⟩,⟨Z3594,Z7262,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3868,Z7455,(R u68 Z173 68)⟩,⟨(R Z1124 u94 94),Z5386,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z5986,Z2136,Z2136⟩,⟨(R u128 Z2902 128),(R Z6842 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z469,(R Z4363 u91 91),(R Z7743 u94 94),Z469⟩,⟨Z1328,(R Z5487 u91 91),Z1328,Z1328⟩,⟨Z2248,Z6224,Z2248,Z2248⟩,⟨Z3067,Z7003,Z3067,Z3067⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z4664 u124 124),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5584 u124 124),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u103 Z2444 103),Z6470,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3415,(R Z7167 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z915,(R Z5154 u124 124),Z915,Z915⟩,⟨(R u68 Z1864 68),Z5816,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2665 u119 119),(R Z6694 u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3651,Z7301,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,Z7321,(R u1 Z7 1)⟩,⟨Z932,Z5159,Z932,Z932⟩,⟨(R u102 Z1963 102),Z5821,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2671,Z6719,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z193 1),Z3877,Z7461,(R u1 Z193 1)⟩,⟨(R u87 Z1156 87),Z5391,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2157 u46 46),Z6006,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6852 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4394,(R Z7751 u94 94),(R Z491 u78 78)⟩,⟨(R Z1336 u94 94),(R Z5492 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2261,Z6242,Z2261,Z2261⟩,⟨(R Z3075 u64 64),Z7034,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4676,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1638 96),Z5755,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2463,Z6486,Z2463,Z2463⟩,⟨Z3424,(R Z7178 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R Z7360 u94 94),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5177,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u119 119),Z5838,(R (R u103 (R Z2024 u101 101) 103) u119 119),(R (R u103 (R Z2024 u101 101) 103) u119 119)⟩,⟨(R u53 Z2722 53),Z6746,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z4150,(R Z7502 u94 94),Z281⟩,⟨(R (R Z1203 u23 23) u32 32),Z5407,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2179,Z6078,Z2179,Z2179⟩,⟨(R u121 Z2937 121),Z6905,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4573,Z7806,(R u4 Z557 4)⟩,⟨Z1396,(R Z5508 u91 91),Z1396,Z1396⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨(R (R Z3184 u46 46) u64 64),Z7063,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4721 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1720,(R Z5771 u124 124),Z1720,Z1720⟩,⟨(R u128 Z2492 128),(R Z6549 u94 94),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3493,(R Z7198 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,Z7400,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5313 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2061 103),Z5855,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2753,Z6776,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z4290,(R Z7578 u94 94),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z5426 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6142,Z2210,Z2210⟩,⟨(R u57 Z2953 57),Z6925,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z595,Z4602,Z595,Z595⟩,⟨Z1469,Z5557,Z1469,Z1469⟩,⟨(R u102 Z2376 102),Z6338,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7086,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u1 Z817 1),Z5086,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u39 39),(R Z5787 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3566,(R Z7248 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,Z7436,(R u68 Z162 68)⟩,⟨Z1098,Z5338,Z1098,Z1098⟩,⟨(R u57 Z2100 57),Z5871,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6801,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u91 91),(R Z7688 u94 94),(R u65 Z424 65)⟩,⟨Z1299,(R Z5476 u91 91),Z1299,Z1299⟩,⟨Z2234,(R Z6194 u94 94),Z2234,Z2234⟩,⟨(R u57 Z3010 57),(R Z6961 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4644,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1509,Z5573,Z1509,Z1509⟩,⟨Z2413,Z6406,Z2413,Z2413⟩,⟨Z3353,(R (R Z7133 u46 46) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z888,Z5109,Z888,Z888⟩,⟨(R u4 Z1837 4),(R Z5804 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z6664,Z2634,Z2634⟩,⟨Z3632,(R Z7283 u46 46),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z7334,(R u1 Z16 1)⟩,⟨(R Z942 u23 23),Z5165,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u102 Z1967 102),(R Z5825 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2681,Z6728,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3881,Z7472,(R u65 Z212 65)⟩,⟨(R u87 Z1163 87),Z5395,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2162 u46 46),Z6022,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2921 57),Z6872,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4410 u124 124),(R Z7756 u94 94),(R u15 Z512 15)⟩,⟨(R Z1340 u94 94),(R (R Z5496 u91 91) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2268,(R Z6254 u94 94),Z2268,Z2268⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7044,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4686,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1649 96),Z5759,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6502,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3451,Z7182,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,Z7367,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5181,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u119 119),Z5842,(R (R u103 (R Z2029 u101 101) 103) u119 119),(R (R u103 (R Z2029 u101 101) 103) u119 119)⟩,⟨(R u53 Z2728 53),(R Z6754 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,Z4175,Z7510,Z334⟩,⟨(R u87 Z1212 87),Z5411,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2183,Z6094,Z2183,Z2183⟩,⟨(R u121 Z2941 121),Z6909,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4581,(R Z7837 u46 46),(R u4 Z564 4)⟩,⟨Z1409,Z5545,Z1409,Z1409⟩,⟨(R Z2320 u46 46),Z6298,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,Z7068,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),Z4730,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1736,Z5775,Z1736,Z1736⟩,⟨(R u128 Z2496 128),(R Z6558 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3501,(R Z7211 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R Z7413 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5321 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z2068 102),Z5859,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2758 53),Z6782,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4301 u124 124),(R Z7633 u94 94),(R u68 Z372 68)⟩,⟨(R u57 Z1253 57),(R Z5430 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,(R Z6154 u46 46),Z2215,Z2215⟩,⟨(R u121 Z2977 121),Z6932,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4609 u124 124),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1473,Z5561,Z1473,Z1473⟩,⟨(R u102 Z2382 102),Z6354,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7097 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5093 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5792,Z1805,Z1805⟩,⟨Z2585,Z6618,Z2585,Z2585⟩,⟨Z3579,(R (R Z7253 u46 46) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3858,(R Z7444 u94 94),(R u68 Z166 68)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z5958,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2859,(R Z6819 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),(R Z4345 u91 91),(R Z7733 u94 94),(R u65 Z431 65)⟩,⟨Z1310,(R Z5480 u91 91),Z1310,Z1310⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨(R u57 Z3015 57),(R Z6982 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4648,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u14 Z1519 14),Z5577,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2428,(R Z6434 u46 46),Z2428,Z2428⟩,⟨Z3373,(R Z7141 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z899,Z5113,Z899,Z899⟩,⟨(R u68 Z1853 68),Z5809,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,Z6677,Z2647,Z2647⟩,⟨Z3639,Z7290,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7349 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z5169 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5830,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2705,Z6736,Z2705,Z2705⟩⟩,⟨⟨Z228,Z3885,Z7477,Z228⟩,⟨(R u87 Z1172 87),Z5399,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2169,Z6040,Z2169,Z2169⟩,⟨(R u57 Z2929 57),Z6884,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4418,(R (R Z7763 u46 46) u94 94),(R Z543 u91 91)⟩,⟨Z1346,(R (R Z5500 u91 91) u124 124),Z1346,Z1346⟩,⟨Z2273,Z6266,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7050,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4712 u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5763,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2484,(R Z6518 u46 46),Z2484,Z2484⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,(R Z7384 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z5185,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5846,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u53 Z2735 53),Z6764,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4182,(R Z7522 u94 94),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),(R Z5415 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R u121 Z2945 121),(R Z6913 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4585,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z5549,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2328,(R Z6312 u94 94),Z2328,Z2328⟩,⟨(R Z3235 u64 64),Z7073,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5074,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1746,Z5779,Z1746,Z1746⟩,⟨(R u128 Z2500 128),Z6581,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3534,(R Z7223 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,Z7421,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z5326 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2076,(R Z5863 u124 124),Z2076,Z2076⟩,⟨(R u117 Z2781 117),Z6787,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4305,(R Z7645 u94 94),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R Z5467 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6170,Z2222,Z2222⟩,⟨(R u121 Z2981 121),Z6937,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4617,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1496 u94 94),Z5565,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2397 u78 78),Z6370,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3321,Z7119,Z3321,Z3321⟩⟩,⟨⟨Z859,(R Z5097 u91 91),Z859,Z859⟩,⟨(R u4 Z1822 4),Z5796,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,(R Z6638 u46 46),Z2602,Z2602⟩,⟨Z3589,Z7259,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3862,(R (R Z7449 u46 46) u94 94),(R u68 Z170 68)⟩,⟨Z1118,Z5381,Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z5974,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2896 128),Z6826,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4355 u91 91),(R Z7738 u94 94),(R u14 Z453 14)⟩,⟨Z1316,(R Z5484 u91 91),Z1316,Z1316⟩,⟨Z2242,(R Z6218 u46 46),Z2242,Z2242⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z6997 u46 46) u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u14 Z664 14),Z4657,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1566,(R Z5581 u124 124),Z1566,Z1566⟩,⟨(R u103 Z2438 103),Z6458,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3388,Z7160,Z3388,Z3388⟩⟩,⟨⟨Z911,Z5150,Z911,Z911⟩,⟨(R u68 Z1860 68),Z5813,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2660 u119 119),(R Z6689 u46 46),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3645,Z7298,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R Z7356 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z5173,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2008 103),Z5834,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2716 u124 124),Z6740,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u102 Z258 102),Z3954,(R Z7483 u46 46),(R u102 Z258 102)⟩,⟨(R (R u87 Z1180 87) u119 119),Z5403,(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2175,Z6058,Z2175,Z2175⟩,⟨(R u121 Z2933 121),(R Z6897 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4560,(R Z7787 u46 46),(R u4 Z548 4)⟩,⟨Z1363,(R Z5504 u91 91),Z1363,Z1363⟩,⟨(R Z2291 u124 124),Z6276,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3180 u64 64),(R Z7058 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4717,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1689 65),Z5767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2488 128),(R Z6536 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3467,Z7194,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R Z7392 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,Z5189,Z1018,Z1018⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z5850 u124 124),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u117 Z2741 117),Z6770,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4274,(R Z7529 u94 94),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),(R Z5422 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2194,(R Z6129 u94 94),Z2194,Z2194⟩,⟨(R u57 Z2949 57),Z6920,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4593,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨(R Z2345 u101 101),Z6326,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u128 Z3247 128),(R Z7078 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u96 Z804 96),Z5082,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,(R Z5783 u124 124),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6588 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,Z7235,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R Z7430 u46 46),(R u4 Z157 4)⟩,⟨Z1087,Z5334,Z1087,Z1087⟩,⟨(R u57 Z2091 57),(R Z5867 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6791,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4311,(R Z7649 u94 94),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R Z5472 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2226,Z6182,Z2226,Z2226⟩,⟨(R u57 Z3000 57),Z6941,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4638 u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1505,(R Z5569 u124 124),Z1505,Z1505⟩,⟨(R u15 Z2405 15),(R Z6386 u46 46),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3337,(R Z7128 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z877,(R Z5101 u91 91),Z877,Z877⟩,⟨(R u4 Z1831 4),Z5800,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,Z6656,Z2610,Z2610⟩,⟨Z3595,Z7263,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3873,Z7456,(R u68 Z174 68)⟩,⟨Z1125,(R Z5387 u124 124),Z1125,Z1125⟩,⟨Z2138,(R Z5990 u94 94),Z2138,Z2138⟩,⟨(R u128 Z2903 128),(R Z6843 u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z476,(R Z4366 u91 91),(R Z7746 u94 94),Z476⟩,⟨Z1329,(R Z5488 u91 91),Z1329,Z1329⟩,⟨Z2254,Z6226,Z2254,Z2254⟩,⟨Z3068,(R Z7005 u46 46),Z3068,Z3068⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4666,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1583 96),(R Z5585 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2450 u79 79),Z6473,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3417,(R Z7168 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z916,Z5155,Z916,Z916⟩,⟨(R u53 Z1888 53),Z5817,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2666,Z6702,Z2666,Z2666⟩,⟨Z3689,Z7302,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3696,Z7323,(R u1 Z10 1)⟩,⟨(R Z938 u23 23),Z5161,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1964 102),Z5822,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2675,(R Z6721 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z202 65),Z3878,Z7462,(R u65 Z202 65)⟩,⟨(R u87 Z1158 87),Z5392,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2159 u46 46),Z6010,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2917 57),Z6853,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4395,(R Z7752 u94 94),(R Z492 u78 78)⟩,⟨(R Z1337 u94 94),(R Z5493 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2264,Z6246,Z2264,Z2264⟩,⟨(R Z3078 u64 64),Z7038,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4678,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5756,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2472,(R Z6494 u94 94),Z2472,Z2472⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7364,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5178,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u119 119),Z5839,(R (R u103 (R Z2026 u101 101) 103) u119 119),(R (R u103 (R Z2026 u101 101) 103) u119 119)⟩,⟨(R u53 Z2724 53),Z6748,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z304 u23 23) u39 39),Z4158,Z7503,(R (R Z304 u23 23) u39 39)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5408,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2180,Z6082,Z2180,Z2180⟩,⟨(R u121 Z2938 121),Z6906,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4574,Z7810,(R u4 Z560 4)⟩,⟨Z1398,Z5542,Z1398,Z1398⟩,⟨(R Z2316 u46 46),Z6286,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3196 128),(R Z7064 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4722 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1726,Z5772,Z1726,Z1726⟩,⟨Z2493,(R Z6550 u94 94),Z2493,Z2493⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R Z7401 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5317 u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u103 Z2062 103),Z5856,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2754 53),Z6777,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4291,Z7586,(R u68 Z366 68)⟩,⟨(R u57 Z1244 57),(R Z5427 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨(R u57 Z2954 57),Z6926,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨Z1470,Z5558,Z1470,Z1470⟩,⟨Z2377,Z6340,Z2377,Z2377⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7087,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u1 Z819 1),Z5087,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z1796 103),Z5788,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2576,Z6606,Z2576,Z2576⟩,⟨Z3568,(R Z7250 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3840,Z7439,(R u68 Z163 68)⟩,⟨Z1099,Z5339,Z1099,Z1099⟩,⟨(R u57 Z2102 57),(R Z5872 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z6803,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4338 u91 91),(R Z7694 u94 94),(R u65 Z427 65)⟩,⟨Z1300,(R Z5477 u91 91),Z1300,Z1300⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨(R u57 Z3011 57),(R Z6972 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4645,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u14 Z1510 14),(R Z5574 u124 124),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u15 Z2414 15),(R Z6410 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3355,(R Z7134 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z890,Z5110,Z890,Z890⟩,⟨(R u4 Z1838 4),Z5805,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,⟨Z3633,Z7284,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R Z7339 u46 46),(R u1 Z17 1)⟩,⟨(R u87 Z956 87),Z5166,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u102 Z1968 102),Z5826,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2693,Z6732,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3882,Z7474,(R u65 Z213 65)⟩,⟨(R u87 Z1166 87),Z5396,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2163,Z6030,Z2163,Z2163⟩,⟨(R u57 Z2922 57),Z6876,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4413,(R Z7757 u94 94),Z517⟩,⟨Z1342,(R Z5497 u91 91),Z1342,Z1342⟩,⟨Z2269,(R Z6256 u94 94),Z2269,Z2269⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7047,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4706,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5760,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6510,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3452,(R Z7184 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7373 u46 46),Z35⟩,⟨(R u68 Z1006 68),Z5182,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨(R u53 Z2729 53),Z6755,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4178 u124 124),(R Z7512 u94 94),(R u4 Z335 4)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5412 u124 124),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2184,Z6102,Z2184,Z2184⟩,⟨(R u121 Z2942 121),Z6910,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4582,(R Z7843 u46 46),(R u4 Z566 4)⟩,⟨Z1410,Z5546,Z1410,Z1410⟩,⟨Z2321,Z6302,Z2321,Z2321⟩,⟨(R Z3232 u64 64),Z7070,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4731,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1738 u38 38),(R Z5776 u124 124),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u128 Z2497 128),(R Z6560 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3505,Z7212,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,Z7414,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5323 u91 91),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u102 Z2070 102),(R Z5860 u124 124),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2760 53),(R Z6783 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4302 u124 124),Z7641,(R u68 Z373 68)⟩,⟨(R u57 Z1254 57),(R Z5464 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2216,(R Z6156 u46 46),Z2216,Z2216⟩,⟨(R u121 Z2978 121),Z6934,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4610 u124 124),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1485,Z5562,Z1485,Z1485⟩,⟨(R u102 Z2385 102),Z6358,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7108 u94 94),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5094 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1808 103),(R Z5793 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2599,Z6622,Z2599,Z2599⟩,⟨Z3583,(R Z7254 u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3859,(R Z7445 u94 94),(R u68 Z167 68)⟩,⟨Z1108,Z5378,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z5962,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z6820,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4346 u91 91),(R Z7735 u94 94),Z436⟩,⟨Z1311,(R Z5481 u91 91),Z1311,Z1311⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z6989,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4649,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1520 14),(R Z5578 u124 124),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u103 Z2429 103),Z6442,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3375,Z7142,Z3375,Z3375⟩⟩,⟨⟨Z901,Z5114,Z901,Z901⟩,⟨(R u68 Z1854 68),Z5810,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,Z6678,Z2648,Z2648⟩,⟨Z3641,Z7295,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7350,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z5170,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5831,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R Z2713 u124 124),Z6737,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u14 Z242 14),Z3886,(R Z7479 u46 46),(R u14 Z242 14)⟩,⟨(R (R u87 Z1177 87) u119 119),(R Z5400 u124 124),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2171,Z6042,Z2171,Z2171⟩,⟨(R u121 Z2930 121),Z6886,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4557,(R (R Z7764 u46 46) u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨Z1347,(R Z5501 u91 91),Z1347,Z1347⟩,⟨Z2275,Z6270,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7053,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4713,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),Z5764,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6522,Z2485,Z2485⟩,⟨Z3462,Z7191,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,Z7385,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z5186,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5847 u124 124),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u53 Z2736 53),Z6767,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4187,(R Z7525 u94 94),(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),(R Z5416 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2188,Z6118,Z2188,Z2188⟩,⟨Z2946,Z6914,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),Z4586,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1431 96),Z5550,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2334,Z6314,Z2334,Z2334⟩,⟨Z3237,Z7074,Z3237,Z3237⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z5078,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u102 Z1749 102),(R Z5780 u124 124),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2502,Z6582,Z2502,Z2502⟩,⟨Z3546,Z7224,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,Z7423,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z5331,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6788,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z387,Z4306,(R Z7646 u94 94),Z387⟩,⟨(R u121 Z1271 121),(R Z5469 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6172,Z2223,Z2223⟩,⟨(R u121 Z2982 121),Z6938,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z644,Z4619,Z644,Z644⟩,⟨(R Z1497 u94 94),Z5566,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z6374,Z2401,Z2401⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩,⟨⟨Z864,(R Z5098 u91 91),Z864,Z864⟩,⟨(R u4 Z1825 4),Z5797,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z6642,Z2607,Z2607⟩,⟨Z3591,Z7260,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3863,(R Z7450 u94 94),(R u68 Z171 68)⟩,⟨Z1121,Z5382,Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z5978,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2899 128),(R Z6829 u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4358 u91 91) u124 124),(R Z7739 u94 94),(R u14 Z459 14)⟩,⟨Z1317,(R (R Z5485 u91 91) u124 124),Z1317,Z1317⟩,⟨Z2243,(R Z6220 u46 46),Z2243,Z2243⟩,⟨Z3061,(R Z6998 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u14 Z666 14),Z4659,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u15 Z1569 15),Z5582,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2439,Z6462,Z2439,Z2439⟩,⟨Z3412,Z7161,Z3412,Z3412⟩⟩,⟨⟨Z913,Z5151,Z913,Z913⟩,⟨(R u68 Z1862 68),(R Z5814 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2661 u119 119),(R Z6690 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3647,Z7299,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R Z7357 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z5174,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2010 103),(R Z5835 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2717 u124 124),Z6742,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u102 Z264 102),Z4126,(R Z7484 u46 46),(R u102 Z264 102)⟩,⟨(R (R u87 Z1181 87) u119 119),Z5404,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2176,(R Z6062 u94 94),Z2176,Z2176⟩,⟨(R u121 Z2934 121),Z6898,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4562,(R Z7791 u46 46),(R u4 Z551 4)⟩,⟨Z1364,(R Z5505 u91 91),Z1364,Z1364⟩,⟨(R Z2292 u124 124),(R Z6278 u46 46),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7059,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4718,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1700 65),Z5768,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R Z6538 u94 94),Z2489,Z2489⟩,⟨Z3488,Z7195,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R Z7393 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5190 u124 124),Z1023,Z1023⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z5851 u124 124),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u117 Z2748 117),Z6773,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4278,Z7567,(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),(R Z5423 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2196,(R Z6130 u94 94),Z2196,Z2196⟩,⟨(R u57 Z2950 57),(R Z6922 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4595,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,Z5554,Z1450,Z1450⟩,⟨(R Z2346 u101 101),Z6330,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3256,Z7079,Z3256,Z3256⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5083,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1787 u39 39),Z5784,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6590,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3559,(R Z7238 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,Z7431,(R u4 Z158 4)⟩,⟨Z1088,Z5335,Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z5868,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2786 117),(R Z6796 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4314 u91 91),(R Z7650 u94 94),(R u65 Z418 65)⟩,⟨Z1288,(R Z5473 u91 91),Z1288,Z1288⟩,⟨Z2230,Z6186,Z2230,Z2230⟩,⟨(R u57 Z3001 57),(R Z6942 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4641,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u14 Z1506 14),Z5570,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2407,Z6390,Z2407,Z2407⟩,⟨Z3341,(R Z7129 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z882,Z5105,Z882,Z882⟩,⟨(R u4 Z1833 4),Z5801,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,(R Z6658 u46 46),Z2611,Z2611⟩,⟨Z3596,Z7275,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z175,Z3874,(R Z7457 u46 46),Z175⟩,⟨(R Z1126 u94 94),Z5388,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨Z2904,(R (R Z6844 u46 46) u94 94),Z2904,Z2904⟩⟩,⟨⟨Z482,Z4382,(R Z7748 u94 94),Z482⟩,⟨Z1330,(R Z5489 u91 91),Z1330,Z1330⟩,⟨Z2256,Z6234,Z2256,Z2256⟩,⟨Z3072,Z7006,Z3072,Z3072⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4669,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5586,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2454,Z6474,Z2454,Z2454⟩,⟨Z3418,Z7173,Z3418,Z3418⟩⟩,⟨⟨Z917,Z5156,Z917,Z917⟩,⟨(R u53 Z1891 53),Z5818,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2667,Z6713,Z2667,Z2667⟩,⟨Z3690,(R Z7303 u46 46),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z7328 u46 46),(R u1 Z14 1)⟩,⟨(R Z940 u23 23),(R Z5162 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1965 102),Z5823,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2677,Z6722,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z206 65),Z3879,Z7463,(R u65 Z206 65)⟩,⟨(R u87 Z1160 87),Z5393,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2160,(R Z6014 u46 46),Z2160,Z2160⟩,⟨(R u57 Z2918 57),(R Z6870 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4398,(R Z7754 u94 94),Z493⟩,⟨Z1338,(R Z5494 u91 91),Z1338,Z1338⟩,⟨Z2266,Z6248,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7042,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4681 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5757,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6498,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3428,Z7180,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7365,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5179,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u119 119),(R Z5840 u124 124),(R (R u103 (R Z2027 u101 101) 103) u119 119),(R (R u103 (R Z2027 u101 101) 103) u119 119)⟩,⟨(R u53 Z2725 53),Z6749,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u103 (R u87 Z317 87) 103),Z4166,Z7507,(R u103 (R u87 Z317 87) 103)⟩,⟨(R Z1208 u32 32),(R Z5409 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2181,(R Z6086 u46 46),Z2181,Z2181⟩,⟨(R u121 Z2939 121),(R Z6907 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4575,(R Z7833 u46 46),(R u4 Z561 4)⟩,⟨Z1403,Z5543,Z1403,Z1403⟩,⟨(R Z2318 u46 46),Z6288,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3198 128),Z7065,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4726 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1734 u38 38),Z5773,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u128 Z2494 128),(R (R Z6554 u46 46) u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3496,Z7200,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,Z7409,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5319 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2065 103),(R Z5857 u124 124),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2755 53),Z6779,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4294,(R Z7588 u94 94),(R u68 Z367 68)⟩,⟨(R u57 Z1245 57),(R (R Z5428 u91 91) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,Z6148,Z2213,Z2213⟩,⟨(R u57 Z2955 57),(R Z6928 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4606,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1471,Z5559,Z1471,Z1471⟩,⟨(R u102 Z2379 102),Z6342,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7091 u46 46),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5088 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1802 103),Z5789,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2581,Z6610,Z2581,Z2581⟩,⟨Z3574,(R Z7251 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3841,Z7441,(R u68 Z164 68)⟩,⟨Z1101,Z5374,Z1101,Z1101⟩,⟨(R u121 Z2112 121),Z5895,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2808 53),(R Z6808 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4342 u91 91),(R Z7695 u94 94),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z5478 u91 91) u124 124),Z1302,Z1302⟩,⟨Z2236,Z6200,Z2236,Z2236⟩,⟨(R u57 Z3012 57),Z6976,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4646,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u14 Z1517 14),Z5575,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2417 15),Z6422,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3357,(R Z7135 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z895,Z5111,Z895,Z895⟩,⟨(R u68 Z1848 68),Z5806,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2637,(R Z6673 u46 46),Z2637,Z2637⟩,⟨Z3635,(R Z7287 u46 46),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z7340,(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z5167,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1970 102),Z5827,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2695,Z6733,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z218 65),Z3883,(R Z7475 u46 46),(R u65 Z218 65)⟩,⟨(R u87 Z1167 87),Z5397,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨(R u57 Z2927 57),(R Z6878 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,Z4414,(R (R Z7759 u46 46) u94 94),Z523⟩,⟨Z1343,(R Z5498 u91 91),Z1343,Z1343⟩,⟨Z2270,Z6260,Z2270,Z2270⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7048,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4708,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5761,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2481,Z6513,Z2481,Z2481⟩,⟨Z3456,Z7185,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3741,Z7374,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5183,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2047,(R Z5844 u124 124),Z2047,Z2047⟩,⟨(R u53 Z2731 53),(R Z6760 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4179 u124 124),Z7513,(R u4 Z339 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5413,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2185,Z6106,Z2185,Z2185⟩,⟨(R u121 Z2943 121),Z6911,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4583,Z7846,(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),Z5547,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2322,Z6306,Z2322,Z2322⟩,⟨(R Z3233 u64 64),Z7071,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4732,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1743 102),Z5777,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2498,(R Z6562 u94 94),Z2498,Z2498⟩,⟨Z3506,(R Z7217 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,Z7415,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5324 u91 91) u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u102 Z2072 102),(R Z5861 u124 124),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2762 53),Z6784,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4303 u124 124),(R Z7643 u94 94),(R u68 Z377 68)⟩,⟨Z1256,(R Z5465 u91 91),Z1256,Z1256⟩,⟨Z2220,Z6160,Z2220,Z2220⟩,⟨(R u121 Z2979 121),Z6935,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4612 u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1487,(R Z5563 u124 124),Z1487,Z1487⟩,⟨(R u102 Z2388 102),(R Z6362 u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3317,Z7109,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),(R Z5095 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z5794,Z1815,Z1815⟩,⟨Z2600,Z6630,Z2600,Z2600⟩,⟨Z3585,(R Z7255 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3860,(R Z7447 u94 94),(R u68 Z168 68)⟩,⟨Z1114,(R Z5379 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5966,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),Z6824,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z440,(R Z4350 u91 91),(R Z7736 u94 94),Z440⟩,⟨Z1312,(R Z5482 u91 91),Z1312,Z1312⟩,⟨Z2240,Z6213,Z2240,Z2240⟩,⟨(R u121 Z3037 121),(R Z6992 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4651,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨Z2430,(R Z6454 u94 94),Z2430,Z2430⟩,⟨Z3382,Z7143,Z3382,Z3382⟩⟩,⟨⟨Z905,Z5148,Z905,Z905⟩,⟨(R u68 Z1857 68),(R Z5811 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,Z6680,Z2649,Z2649⟩,⟨Z3642,Z7296,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7353 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z5171,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5832 u124 124),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R Z2714 u124 124),(R Z6738 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z251 u38 38),(R Z3915 u91 91),Z7480,(R Z251 u38 38)⟩,⟨(R (R u87 Z1178 87) u119 119),Z5401,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2173,Z6044,Z2173,Z2173⟩,⟨(R u121 Z2931 121),(R Z6891 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4558,(R Z7766 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨Z1349,(R Z5502 u91 91),Z1349,Z1349⟩,⟨(R Z2289 u124 124),Z6272,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3158,Z7056,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z717 15),Z4714,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u1 Z1666 1),(R Z5765 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2486 128),Z6526,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3463,(R Z7192 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3760,(R Z7388 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5187 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2055 u39 39),Z5848,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2738 117),Z6768,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4254 u91 91),(R Z7526 u94 94),(R u4 Z346 4)⟩,⟨(R u96 Z1223 96),Z5417,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6915,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4587,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1432 96),Z5551,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2342 u101 101),Z6318,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u128 Z3243 128),Z7076,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5080,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u102 Z1755 102),Z5781,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6585 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,(R Z7228 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,(R Z7424 u94 94),(R u4 Z155 4)⟩,⟨Z1076,Z5332,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z5865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2783 117),(R Z6789 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4309,(R Z7647 u94 94),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5470 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R Z2998 u124 124),Z6939,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z645,Z4626,Z645,Z645⟩,⟨(R Z1498 u94 94),Z5567,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2402,Z6378,Z2402,Z2402⟩,⟨Z3331,(R Z7124 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z866,(R (R Z5099 u91 91) u124 124),Z866,Z866⟩,⟨(R u4 Z1827 4),Z5798,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z6646,Z2608,Z2608⟩,⟨Z3593,(R Z7261 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3866,(R Z7451 u94 94),(R u68 Z172 68)⟩,⟨(R Z1123 u94 94),Z5383,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z5982,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),(R Z6839 u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z464,(R Z4362 u91 91),(R Z7742 u94 94),Z464⟩,⟨Z1322,(R Z5486 u91 91),Z1322,Z1322⟩,⟨Z2245,Z6222,Z2245,Z2245⟩,⟨Z3062,(R Z6999 u94 94),Z3062,Z3062⟩⟩,⟨⟨(R u14 Z669 14),(R Z4662 u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u15 Z1572 15),Z5583,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u103 Z2441 103),Z6466,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩,⟨⟨Z914,Z5153,Z914,Z914⟩,⟨(R u68 Z1863 68),(R Z5815 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2662 u119 119),(R Z6692 u46 46),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3649,Z7300,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3727,(R (R Z7358 u46 46) u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5175 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2012 103),(R Z5836 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2718 u124 124),(R Z6744 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4130 u91 91),Z7486,(R u102 Z270 102)⟩,⟨Z1182,(R Z5405 u124 124),Z1182,Z1182⟩,⟨Z2177,Z6070,Z2177,Z2177⟩,⟨(R u121 Z2935 121),Z6901,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4565,(R Z7792 u46 46),(R u4 Z554 4)⟩,⟨Z1367,(R (R Z5506 u91 91) u124 124),Z1367,Z1367⟩,⟨(R Z2293 u124 124),(R Z6280 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7060,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4719,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1706 u101 101),Z5769,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u128 Z2490 128),(R Z6542 u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3489,Z7196,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z7395,Z88⟩,⟨(R u53 Z1032 53),(R Z5191 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5852,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u117 Z2750 117),Z6774,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4282,(R Z7568 u94 94),(R u4 Z353 4)⟩,⟨Z1235,(R Z5424 u91 91),Z1235,Z1235⟩,⟨Z2198,(R Z6131 u94 94),Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6923,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4596,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1453,Z5555,Z1453,Z1453⟩,⟨(R Z2347 u101 101),(R Z6334 u46 46),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R Z3263 u119 119),Z7080,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z811,Z5084,Z811,Z811⟩,⟨(R Z1788 u39 39),Z5785,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6592,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R Z7244 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,Z7432,(R u68 Z160 68)⟩,⟨Z1090,Z5336,Z1090,Z1090⟩,⟨(R u57 Z2095 57),(R Z5869 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6797,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4330 u91 91),Z7657,(R u65 Z421 65)⟩,⟨Z1290,(R Z5474 u91 91),Z1290,Z1290⟩,⟨Z2232,Z6190,Z2232,Z2232⟩,⟨(R u57 Z3002 57),Z6943,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4642,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1507,Z5571,Z1507,Z1507⟩,⟨(R u15 Z2408 15),Z6394,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3351,(R Z7131 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z885,Z5106,Z885,Z885⟩,⟨(R u4 Z1834 4),Z5802,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z6660 u46 46),Z2613,Z2613⟩,⟨Z3613,(R Z7279 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3875,Z7458,(R u1 Z176 1)⟩,⟨(R Z1127 u94 94),Z5389,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,Z5998,Z2145,Z2145⟩,⟨(R u128 Z2905 128),(R Z6845 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4386,(R Z7749 u94 94),(R Z487 u78 78)⟩,⟨Z1334,(R Z5490 u91 91),Z1334,Z1334⟩,⟨Z2258,Z6236,Z2258,Z2258⟩,⟨(R Z3073 u64 64),Z7028,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4671,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u87 Z1594 87),Z5753,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2459,(R Z6478 u46 46),Z2459,Z2459⟩,⟨Z3420,Z7175,Z3420,Z3420⟩⟩,⟨⟨Z919,Z5157,Z919,Z919⟩,⟨(R u102 Z1961 102),Z5819,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2668,Z6714,Z2668,Z2668⟩,⟨Z3691,Z7304,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39324 ok39324)
