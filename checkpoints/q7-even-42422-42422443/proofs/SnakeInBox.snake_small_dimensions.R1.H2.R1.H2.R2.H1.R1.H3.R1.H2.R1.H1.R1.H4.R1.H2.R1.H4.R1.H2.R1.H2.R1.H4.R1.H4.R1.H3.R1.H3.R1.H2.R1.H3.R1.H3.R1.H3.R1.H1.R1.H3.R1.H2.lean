import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s38723 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 120956346138646) (lf 90117)) (node (lf 125906229469349) (lf 1080983766396960858) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 9150593969139103825978) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 1022439175163199568) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1646745) (lf 3473785) (lf 8117423164328507850784) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 7896044227642150830124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1531274456747098180) (lf 9371972933313251541088) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 8523735087) (lf 107761535320076) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 119855693643822) (lf 127554489745446) (lf 10403111059)) (node (lf 134702591025317) (lf 15033172014) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765570287955624935450) (lf 1022407285433204758) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16577781975) (lf 8560117990604973473806) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747853) (lf 139646432886791) (lf 8191327250706466537534) (lf 10805747853)) (node (lf 4228341807) (lf 9371972909123995729972) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961617) (lf 124805710315558) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 8560172037099036901396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3277145) (lf 7010555466210603302938) (lf 1335431)) (node (lf 92370185240710) (lf 1035953267681312868) (lf 92370185240710) (lf 92370185240710)) (node (lf 14832722061) (lf 126458467762266) (lf 14832722061) (lf 14832722061)) (node (lf 9150634525732254580904) (lf 1044959923018727518) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 9060073477) (lf 8191327234213792120864) (lf 1155085)) (node (lf 26941189316623) (lf 8265105209906579554348) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 1022408384273760268) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587536) (lf 5682272792713718054926) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838921751) (lf 139646432821253) (lf 8191345257408394657840) (lf 5838921751)) (node (lf 30239992635415) (lf 1080987063388209198) (lf 30239992635415) (lf 30239992635415)) (node (lf 794717) (lf 10067140630) (lf 794717) (lf 794717)) (node (lf 1121531563521802424) (lf 8191327224318187470862) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228128783) (lf 1116994970222804997) (lf 127556637229126) (lf 4228128783)) (node (lf 12752126112) (lf 15301640246) (lf 12752126112) (lf 12752126112)) (node (lf 1859747) (lf 1130525564072607792) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 8559982887014198624278) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3391845) (lf 8191345245313766752282) (lf 1351813)) (node (lf 11342766245) (lf 1144046255204073479) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192777) (lf 139654083887216) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056429) (lf 81373255860236) (lf 2056429) (lf 2056429))) (node (node (lf 9597698182) (lf 981879282806915077) (lf 8117396144929766834212) (lf 9597698182)) (node (lf 132503030833321) (lf 8855464070661142249516) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 1022407284896333838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007219) (lf 7969687072256372719630) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 1035926879268028468) (lf 122058139484216) (lf 5972959257)) (node (lf 12416622745) (lf 1035926877187260468) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1022407286104293408) (lf 123710025195735) (lf 123710025195735)) (node (lf 1720444884563509310) (lf 6493974571253223391252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6509830169) (lf 16107217008) (lf 6509830169) (lf 6509830169)) (node (lf 15369576645) (lf 1026943867054456886) (lf 15369576645) (lf 15369576645)) (node (lf 9003074083391570215076) (lf 16845832248) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 90170020102166) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598041) (lf 3375473) (lf 7674638256163890004000) (lf 598041)) (node (lf 12550774955) (lf 98967589650476) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 7584194605) (lf 7010510422517748121612) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 98959536537605) (lf 101166210285606) (lf 10805715085)) (node (lf 12550824083) (lf 117653515976750) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 1022405086275698708) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 6493992582353198022670) (lf 2023543) (lf 2023543))) (node (node (lf 3959644171) (lf 117656804573238) (lf 13959299132) (lf 3959644171)) (node (lf 105015911276699) (lf 8265105214304626065460) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 1022408385884373028) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 91269397528596) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1035945570965700694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 126456320278586) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 990896378270679102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 990874387568099350) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 6493974574551758274586) (lf 155659)) (node (lf 8412526037914533249156) (lf 1144034161180262490) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 9371972912422530613306) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 16846028880) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 3391869) (lf 7674728328156437577760) (lf 1006739467)) (node (lf 97318390243469) (lf 8855274919476792344620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456746983444) (lf 9371981942711529554020) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 139654084813030) (lf 118756651761676) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 14161240211) (lf 123154362794030) (lf 990888681219260464) (lf 14161240211)) (node (lf 1098979476296319140) (lf 16643981358) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350171) (lf 828744801452490774) (lf 122610379350171) (lf 122610379350171)) (node (lf 1693419988264484920) (lf 1044913185855340558) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 87971266199692) (lf 12483354682) (lf 127556100358206) (lf 87971266199692)) (node (lf 69823216672815) (lf 9150666023434607001652) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764496) (lf 1130512369261789222) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227927) (lf 118757188632596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3391835) (lf 855768595756974106) (lf 1597579)) (node (lf 126455045701766) (lf 1117018060839911524) (lf 126455045701766) (lf 126455045701766)) (node (lf 14832771213) (lf 125359358771296) (lf 14832771213) (lf 14832771213)) (node (lf 893027) (lf 16846225512) (lf 893027) (lf 893027))) (node (node (lf 1206988890464952324) (lf 119855827861509) (lf 8560289137286418513952) (lf 1206988890464952324)) (node (lf 91277957943850287122169870) (lf 9371909854331165917228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 1022421578413490188) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367650955440) (lf 6789077437138304417806) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963853893275631750) (lf 98964972421172) (lf 127555160834096) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 1117018059967332398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843421) (lf 1022407285701640218) (lf 1843421) (lf 1843421)) (node (lf 2089211) (lf 8560289127390813863950) (lf 2089211) (lf 2089211))) (node (node (lf 4228079639) (lf 14362001413) (lf 8191345275000580702288) (lf 4228079639)) (node (lf 13356277955) (lf 17046683702) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422340206628) (lf 124806918275128) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391789) (lf 720658407778156566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3539301) (lf 127553684439066) (lf 188423)) (node (lf 11879653541) (lf 1144050653854679160) (lf 11879653541) (lf 11879653541)) (node (lf 12396716473473078722576) (lf 8855419057754612645974) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056431) (lf 7231799293808627335180) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 1008900883457245228) (lf 999889283538452516) (lf 3288473615)) (node (lf 16174686353) (lf 9372026947921477763116) (lf 16174686353) (lf 16174686353)) (node (lf 6510288983) (lf 1022425976594284558) (lf 6510288983) (lf 6510288983)) (node (lf 2023603) (lf 6125039686479826386958) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 1116991671687872519) (lf 972881979022753852) (lf 12416393367)) (node (lf 16711622825) (lf 8043618184630142189620) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 124805307662368) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140204310257855) (lf 8191075026037589147668) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319057) (lf 16643981319) (lf 1319057) (lf 1319057)) (node (lf 12027664485213765386246) (lf 1035953265466703926) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798886) (lf 124808529051708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 8117315072439892623382) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 3482023) (lf 7231952427191074488352) (lf 1187975)) (node (lf 837764100167843978) (lf 8412526040109193527340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569923) (lf 8855446081551400173658) (lf 14698569923) (lf 14698569923)) (node (lf 16175177957) (lf 8117360102938608271372) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 3624255493) (lf 990883183661121574) (lf 14027071633)) (node (lf 33538930286629) (lf 136347495350318) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930377) (lf 1022418280415428628) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147447) (lf 7010510423617259749390) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 123151745204231) (lf 999920069864292412) (lf 14698111123)) (node (lf 1126004372998013082) (lf 8265123228703135580212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 1022421580024102948) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 7231952420594004721684) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 1080981567373705302) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 8043744288718243676218) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 1022425980218163268) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277117) (lf 8117423158830949711894) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 7969714100451206758426) (lf 548883)) (node (lf 30239724216359) (lf 1035951068658057312) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663115) (lf 119861129461846) (lf 1663115) (lf 1663115)) (node (lf 132506789388457) (lf 1044959922616074328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3506557) (lf 8560181050895361425440) (lf 9597722763)) (node (lf 792728653582860428) (lf 119858310889516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 9372063008604333998182) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992432) (lf 122055186694156) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 126452897726510) (lf 8191210149419573297200) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 1008926169741606958) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675162) (lf 1022425977131155478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 8191210130727875624974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120957017686156) (lf 1008908580038639674) (lf 120959433146436) (lf 120957017686156)) (node (lf 17047216314) (lf 981886979388424246) (lf 17047216314) (lf 17047216314)) (node (lf 1013430876934635680) (lf 1130525563401519142) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211553) (lf 5903651740395191353366) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 8191210137324945391642) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1144039658738401380) (lf 3825541159) (lf 3825541159)) (node (lf 15906611341) (lf 139653010145376) (lf 15906611341) (lf 15906611341)) (node (lf 909387) (lf 6124958620587021942796) (lf 909387) (lf 909387))) (node (node (lf 11611021453) (lf 94566925844524) (lf 7010510435711887654948) (lf 11611021453)) (node (lf 26941189365777) (lf 8855419034664868462636) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609976631447) (lf 1044959917515800588) (lf 122609976631447) (lf 122609976631447)) (node (lf 974899) (lf 7969669057857863204878) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 12080685108) (lf 7969876246530466807864) (lf 1677910037)) (node (lf 66524279136297) (lf 1144040757645852718) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510338139) (lf 124804905009178) (lf 6510338139) (lf 6510338139)) (node (lf 25502253148) (lf 6051207677487115059220) (lf 25502253148) (lf 25502253148))) (node (node (lf 6375858203) (lf 14630838362) (lf 8191345279398627213400) (lf 6375858203)) (node (lf 14161633475) (lf 1080981565829988406) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 1022425979412856888) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408175) (lf 7969714098252183502870) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3457383) (lf 6789149504627947126816) (lf 1237127)) (node (lf 15637815465) (lf 11543101484) (lf 15637815465) (lf 15637815465)) (node (lf 15101206673) (lf 8486511197877514797142) (lf 15101206673) (lf 15101206673)) (node (lf 1859755) (lf 82472767504396) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 1035922481221517356) (lf 120957285662756) (lf 5435957261)) (node (lf 3959857203) (lf 12080021550) (lf 3959857203) (lf 3959857203)) (node (lf 6510288969) (lf 1022438071222370318) (lf 6510288969) (lf 6510288969)) (node (lf 1859795) (lf 7010483402019495477262) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 1144013270459334708) (lf 12751192124) (lf 14563877013)) (node (lf 34638710399003) (lf 9371783757939645825076) (lf 34638710399003) (lf 34638710399003)) (node (lf 139653010940118) (lf 1022435873407041568) (lf 139653010940118) (lf 139653010940118)) (node (lf 1148555360443547838) (lf 7231862348601457147924) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 1117019159478976566) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 124809334456380) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211577) (lf 8117360108436166410262) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187973) (lf 3473779) (lf 8560118000500578123808) (lf 1187973)) (node (lf 33538393350157) (lf 837764092583657516) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973368901) (lf 8855464095949909688410) (lf 5973368901) (lf 5973368901)) (node (lf 15906676909) (lf 7969822179145682452492) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 102263507337262) (lf 8191210143922015158310) (lf 1543675923)) (node (lf 11363464596172608782372) (lf 981886979388424238) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1117015867454570648) (lf 1022431474555158548) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986798679) (lf 792711603769704462) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 125353386082358) (lf 15570108476) (lf 120409073868947)) (node (lf 4094124085) (lf 9371927873127721943092) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738332016672) (lf 1022435873675477028) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244301) (lf 855765297222090772) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 1144031962157006934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 9150548933142830039098) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 1022435875957178438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 8191246163922941165590) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 87971265249306) (lf 1335429)) (node (lf 56628540203047) (lf 1117015861950873696) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771275) (lf 136353804124246) (lf 14832771275) (lf 14832771275)) (node (lf 136905372803241) (lf 1044959922884509788) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 3408255) (lf 8191291205416773091360) (lf 13624270987)) (node (lf 1062944631225090188) (lf 131952938975276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 1022399588180606988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507191877809) (lf 6124985643284297842702) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 131950455947310) (lf 8560181059691454447664) (lf 810731505810817156)) (node (lf 34638441930775) (lf 1117012562409111598) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 990874388038123542) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 108861181181966) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375612443) (lf 1026922978682372154) (lf 118760544075846) (lf 6375612443)) (node (lf 12416589985) (lf 1144016568389681206) (lf 12416589985) (lf 12416589985)) (node (lf 811043) (lf 124806381404208) (lf 811043) (lf 811043)) (node (lf 3227941) (lf 7674539171474529533974) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3440993) (lf 8191291202118238208026) (lf 303109)) (node (lf 7046766629) (lf 1144040758115811430) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472298791052) (lf 131956831289446) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 614443) (lf 7969633027961332547596) (lf 614443) (lf 614443))) (node (node (lf 9961448974183116652550) (lf 94566925910060) (lf 8117360116132747804708) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 8855446056262632734764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116066455) (lf 1022399588314824718) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023669) (lf 82472901722126) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 1008905281637974068) (lf 8117540271112959230008) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 837768490630168628) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451415) (lf 1022435873004388378) (lf 69825364451415) (lf 69825364451415)) (node (lf 208914457788476) (lf 82473304375316) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 6375858191) (lf 15301927012) (lf 122060555403356) (lf 6375858191)) (node (lf 6778593349) (lf 1026940568519524406) (lf 6778593349) (lf 6778593349)) (node (lf 9003074085041039229124) (lf 1022439173552586808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 87970996813846) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335877) (lf 3228009) (lf 8560036935707285307424) (lf 335877)) (node (lf 3154485291) (lf 1116987273641312300) (lf 3154485291) (lf 3154485291)) (node (lf 1080987069898621072) (lf 8855464093750886432854) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9224444023323630321834) (lf 6125057699778824273932) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 1116987274514333740) (lf 8191147093527231856678) (lf 9731956877)) (node (lf 12550840499) (lf 1080962874132037678) (lf 12550840499) (lf 12550840499)) (node (lf 8120901657) (lf 15234875406) (lf 8120901657) (lf 8120901657)) (node (lf 16712114405) (lf 8191075022739054264334) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576596) (lf 1089590) (lf 13153894460) (lf 7969822190145161576596)) (node (lf 11584834534455803985946) (lf 131953475846196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332690051153) (lf 1044959918857977888) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260675) (lf 747678906030800916) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 117660227125306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 1859644) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 7969822184643240591382) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253521) (lf 3375481) (lf 999887084515196960) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1026915279751790636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6241853509) (lf 9372026973210245202010) (lf 6241853509) (lf 6241853509)) (node (lf 8523751535) (lf 9395732492) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 1105966) (lf 118758396592166) (lf 10134659219)) (node (lf 101716973740197) (lf 1116994970222805038) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 15234924564) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 8191147080333092323342) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832378011) (lf 136347495350277) (lf 7969930293024530235454) (lf 14832378011)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 15235055652) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162383) (lf 999880487445430292) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565667) (lf 1026940570734198874) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 8855419042361449857082) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 15235334214) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211591) (lf 114359276273686) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 8560289131788860375062) (lf 548869)) (node (lf 125906229502117) (lf 1117012562409111557) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 9371954898024021098554) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 1044959922079203408) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1646761) (lf 3187075) (lf 8191210140623480274976) (lf 1646761)) (node (lf 97318390292645) (lf 8043618180232095678508) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531274456747098132) (lf 8855473106447699329120) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 16175194343) (lf 7969885229540465754124) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 119852807602183) (lf 828759092486406192) (lf 12013723795)) (node (lf 134702591025301) (lf 15301640238) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765561280206010400794) (lf 1022408384944848918) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2039929) (lf 101164599672846) (lf 2039929) (lf 2039929))) (node (node (lf 14832378005) (lf 139647037456438) (lf 118760007204926) (lf 14832378005)) (node (lf 69823216705583) (lf 8855473082258443518004) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 1022421580158320678) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293461) (lf 107762072190996) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3293529) (lf 8191147086930162090010) (lf 1597575)) (node (lf 1035920284480454790) (lf 1080989262411497477) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832771269) (lf 131956025983066) (lf 14832771269) (lf 14832771269)) (node (lf 9150666052579047833768) (lf 15235530846) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887652990688889487364) (lf 9060139013) (lf 118757993938976) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 8412679162496524402732) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 1022413881831981068) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587504) (lf 5903633721598635327502) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517546404981246148614) (lf 139646903238702) (lf 8560280138883256778800) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1144037459110920238) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 15234940950) (lf 15101305051) (lf 15101305051)) (node (lf 9187586568371679461560) (lf 118756785979406) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375612431) (lf 1116994971095728186) (lf 8117540284307098763344) (lf 6375612431)) (node (lf 104465954111648) (lf 15435874358) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876069) (lf 1044959919931719728) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 84672461881366) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3424613) (lf 120956614574106) (lf 1613957)) (node (lf 11879653543) (lf 1144046255808168048) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192721) (lf 139654620758136) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941707) (lf 5903633720499123699724) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 981879285692973100) (lf 101166076067876) (lf 1187857)) (node (lf 11879686289) (lf 9371972904725949218860) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 1022408384407977998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 8117261024846317568014) (lf 2056439) (lf 2056439))) (node (node (lf 5973155865) (lf 1035926879402246196) (lf 127555697705016) (lf 5973155865)) (node (lf 16711622837) (lf 1144013269854765108) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 1022408385615937568) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884026638398) (lf 6789122476433113088020) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1297089471455625232) (lf 16107233392) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 1035951066443415606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 104460248924220) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 747680005542428694) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3408241) (lf 8191147090228696973344) (lf 598057)) (node (lf 11611234443) (lf 7896017206044386557996) (lf 11611234443) (lf 11611234443)) (node (lf 14698602707) (lf 9372026971011221946454) (lf 14698602707) (lf 14698602707)) (node (lf 893029) (lf 7231871351402665394188) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 98964972404782) (lf 855775192826740774) (lf 11879456909)) (node (lf 837768498751226002) (lf 119852807667758) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709622509721) (lf 1022407285298987028) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523817079) (lf 738668408241160206) (lf 8523817079) (lf 8523817079))) (node (node (lf 6107127819) (lf 119855693643830) (lf 990910671452045372) (lf 6107127819)) (node (lf 105015911211163) (lf 8486466143189543338036) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555800657) (lf 1022413883442593828) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178761) (lf 6789194534027151147028) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1035945568885194759) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 131953878499386) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 12751495230) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 999881586957058070) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 720660606801412122) (lf 286731)) (node (lf 8412526040113556504708) (lf 1026943867054456839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107521091) (lf 8855473085556978401338) (lf 6107521091) (lf 6107521091)) (node (lf 136904835915945) (lf 990910671921840216) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812045835) (lf 3416479) (lf 8191237162221244547104) (lf 1812045835)) (node (lf 130304007577765) (lf 9150422824656682041388) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 9372026978707803340900) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 8191345237617185357836) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 125353251864622) (lf 999895880608219184) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 17046683694) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066907) (lf 1022418280549646358) (lf 122610245066907) (lf 122610245066907)) (node (lf 1693419988264353848) (lf 9529950222) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 120957017735316) (lf 963872580610506757) (lf 108864805060676) (lf 120957017735316)) (node (lf 8523341879) (lf 9372026952319524274228) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764448) (lf 1022431475763118118) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277079) (lf 120956211920916) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3440987) (lf 999883785980313626) (lf 1335443)) (node (lf 1384489) (lf 1117018059967332359) (lf 1384489) (lf 1384489)) (node (lf 15906513037) (lf 126458870415456) (lf 15906513037) (lf 15906513037)) (node (lf 893003) (lf 5534662810227242549260) (lf 893003) (lf 893003))) (node (node (lf 11610988683) (lf 131950455947269) (lf 122056528871456) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 8265123224305089069100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804250415303) (lf 1022431474018287628) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085497268139327664) (lf 675618013457858574) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117657945956486) (lf 98965106638900) (lf 990893079265771576) (lf 117657945956486)) (node (lf 93696104730988573316399126) (lf 1144039658134208558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 1022408385213284378) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 122055320911886) (lf 2056411) (lf 2056411))) (node (node (lf 6375563287) (lf 14362402902) (lf 120960238452816) (lf 6375563287)) (node (lf 14161584323) (lf 981902372551442486) (lf 14161584323) (lf 14161584323)) (node (lf 13134568224772871192612) (lf 1022421581366280248) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457325) (lf 7010483406417541988374) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3359079) (lf 6789140497428692369440) (lf 319495)) (node (lf 12416524453) (lf 810742494416715820) (lf 12416524453) (lf 12416524453)) (node (lf 15101206729) (lf 9150566962934502342742) (lf 15101206729) (lf 15101206729)) (node (lf 1958091) (lf 7969669056758351577100) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 1008900883591462956) (lf 11006345252) (lf 5435957263)) (node (lf 1080961228892078224) (lf 9372062976718496792620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120901719) (lf 1130512367651176462) (lf 8120901719) (lf 8120901719)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 1144013269854748677) (lf 990896377800671292) (lf 14563877015)) (node (lf 16711622809) (lf 8264979113515059462196) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373654) (lf 1022424878290599968) (lf 123160269373654) (lf 123160269373654)) (node (lf 140203773386943) (lf 87970862596116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1843361) (lf 16644104312) (lf 1843361) (lf 1843361)) (node (lf 12027736542807803314182) (lf 1080989262411497526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563297027211302) (lf 118753900298300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 8191102048734865047574) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253511) (lf 3359091) (lf 7969822190140798730272) (lf 1253511)) (node (lf 1417261) (lf 8486313016404165951532) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 1974509) (lf 8191147079233580695564) (lf 1974509) (lf 1974509))) (node (node (lf 14027202705) (lf 8925921326) (lf 11140562982) (lf 14027202705)) (node (lf 33538930286613) (lf 139646432886830) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930329) (lf 124804502355988) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800679) (lf 8117315068041846112270) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 123154362794038) (lf 1044956066809086012) (lf 12550627467)) (node (lf 1126002723126591642) (lf 8412697181293080428596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 1022424878559035428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 7969822183543728963604) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 1117010364392734806) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 15235317828) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309885) (lf 8191210135125922136086) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 8117288053041151606810) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 1080987064797626464) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504387) (lf 123159664394326) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899593) (lf 14496325720) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403029131) (lf 3539325) (lf 108862389141536) (lf 10403029131)) (node (lf 1062946280693907620) (lf 123156845821996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 9372063014101892137072) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510795824) (lf 127552744914956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 131948911902725) (lf 104465416306736) (lf 10268876947)) (node (lf 31339772796967) (lf 1026940568519524398) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1022431474689376278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775325369) (lf 104463134605326) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214813719) (lf 1008908580172857402) (lf 122058944790596) (lf 2214813719)) (node (lf 12819308721) (lf 1008908577555300406) (lf 12819308721) (lf 12819308721)) (node (lf 827491) (lf 1044959919260631078) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 6493947550754970746902) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3318163) (lf 104463939911706) (lf 1089541)) (node (lf 7046766631) (lf 1080990363332509798) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472298791108) (lf 131956697071716) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 909355) (lf 6493893502061884063756) (lf 909355) (lf 909355))) (node (node (lf 1187981) (lf 94567060062252) (lf 91270471270436) (lf 1187981)) (node (lf 62125695688749) (lf 9371927868729675431980) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 15234859020) (lf 118211661586583) (lf 118211661586583)) (node (lf 811059) (lf 8117243010447808053262) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 963869282075574277) (lf 8117450199120411656248) (lf 2214797335)) (node (lf 66524279136281) (lf 1117024657037197358) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825498701911) (lf 1022421579353014298) (lf 69825498701911) (lf 69825498701911)) (node (lf 25502253116) (lf 6124994653782087483412) (lf 25502253116) (lf 25502253116))) (node (node (lf 4228046863) (lf 15033491552) (lf 120960775323736) (lf 4228046863)) (node (lf 8338874188302428700867) (lf 1117010363385823286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1130512370469748792) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440943) (lf 8117288050842128351254) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1368199) (lf 3506535) (lf 7010510433512864399392) (lf 1368199)) (node (lf 15637881001) (lf 981879282806931500) (lf 15637881001) (lf 15637881001)) (node (lf 16174948497) (lf 8855446079352376918102) (lf 16174948497) (lf 16174948497)) (node (lf 2056395) (lf 84671790792716) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 1035922481355735084) (lf 122056797306916) (lf 3288604689)) (node (lf 3557187619) (lf 963869282075574318) (lf 3557187619) (lf 3557187619)) (node (lf 8120967257) (lf 1130525561790906382) (lf 8120967257) (lf 8120967257)) (node (lf 1859763) (lf 7674566188674247294990) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 102263507337270) (lf 972885277557686332) (lf 12416458905)) (node (lf 33539064487963) (lf 119858847760436) (lf 33539064487963) (lf 33539064487963)) (node (lf 139652943790294) (lf 990879885596262432) (lf 139652943790294) (lf 139652943790294)) (node (lf 1148555359906676926) (lf 8117306064141126238228) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1144040757645852726) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 124809468690492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227961) (lf 8191147084731138834454) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253509) (lf 3506547) (lf 101165807632416) (lf 1253509)) (node (lf 33538124849165) (lf 11543167020) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973368853) (lf 9371972930014716657754) (lf 5973368853) (lf 5973368853)) (node (lf 1941677) (lf 8117396131735627300876) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 102263641554990) (lf 104464745218086) (lf 1812111379)) (node (lf 11363464596172608782356) (lf 1008908577555300398) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1117012018962432152) (lf 1022435872601735188) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986798647) (lf 7010555459613533536270) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 126452763508790) (lf 107764890763326) (lf 981886983751221386)) (node (lf 4094124077) (lf 8412724202890844700724) (lf 4094124077) (lf 4094124077)) (node (lf 12986944727638820388896) (lf 1022438072698765348) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260685) (lf 882786895388966932) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414894044026257412) (lf 1008926172224684122) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047159881) (lf 9371909862027747311674) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 1022438074980466758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 108861718052886) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 738675005310926874) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1144037459580928096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027415693) (lf 139652339056726) (lf 14027415693) (lf 14027415693)) (node (lf 9150666052579048063176) (lf 14764761180) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3441023) (lf 8560226086891635212320) (lf 11476885643)) (node (lf 1062946280693858444) (lf 136350985551916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511405016791359471638) (lf 1022401787203895308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856689) (lf 8191020979543525720078) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 136347495284741) (lf 108863462883376) (lf 1237015)) (node (lf 31339772698647) (lf 1144034160575987758) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321755) (lf 1022438071759241238) (lf 6510321755) (lf 6510321755)) (node (lf 136904835801273) (lf 7969930266636251168782) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214780943) (lf 1035930177802911802) (lf 8191345269503022563398) (lf 2214780943)) (node (lf 104465954111648) (lf 14362001462) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876195) (lf 1022424879364341808) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 7969687076654419230742) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3490145) (lf 114359544709146) (lf 565253)) (node (lf 3825606697) (lf 1144040758250029158) (lf 3825606697) (lf 3825606697)) (node (lf 1062970471896088716) (lf 136354877866086) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13355938164704931299370) (lf 8117206980551277395980) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 79174434898054) (lf 837764097616855084) (lf 8191147092427720228900) (lf 79174434898054)) (node (lf 11216124826914795094032) (lf 9150593961442522431532) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 1130485979371716622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056437) (lf 5903651735997144842254) (lf 2056437) (lf 2056437))) (node (node (lf 3825410069) (lf 1026919680013271092) (lf 118759604551736) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 12080037940) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376087639) (lf 1022438072027676698) (lf 6376087639) (lf 6376087639)) (node (lf 2089087) (lf 84672327663636) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844508694) (lf 15435874309) (lf 127558113624156) (lf 10551960982613844508694)) (node (lf 11953940559313576148996) (lf 1035947767908483126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229092) (lf 1130525564609478712) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 6125057705276382412822) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3309929) (lf 91270202834976) (lf 335889)) (node (lf 3959791659) (lf 1144008871808188460) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 9371972927815693402198) (lf 1728595) (lf 1728595)) (node (lf 1941613) (lf 738667308729532428) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 1144008871808172037) (lf 96768163708966) (lf 10805715087)) (node (lf 12148170915) (lf 1144013269854748718) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 16845488142) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114357) (lf 8560009904213916385294) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1105974) (lf 999907975236206652) (lf 1269787)) (node (lf 11584825526706189451290) (lf 136351522422836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690051105) (lf 10738229280) (lf 53332690051105) (lf 53332690051105)) (node (lf 3416479) (lf 7010510426915794632724) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 1008923973335646294) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575462789254) (lf 119859250413626) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076843046387410583718) (lf 2056252) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 8191183113528157863958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384593) (lf 3408249) (lf 10737909792) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 1035922479140749356) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6241853461) (lf 9372063002007264231514) (lf 6241853461) (lf 6241853461)) (node (lf 7584210991) (lf 104463000387596) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 117653515911173) (lf 8191345251910836518950) (lf 10403094675)) (node (lf 101716973740181) (lf 1144016568389681198) (lf 101716973740181) (lf 101716973740181)) (node (lf 52233044189259) (lf 16845537300) (lf 52233044189259) (lf 52233044189259)) (node (lf 16712130775) (lf 96766553096206) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094669) (lf 136348368306230) (lf 8191291221909447508030) (lf 10403094669)) (node (lf 34638576148527) (lf 8486529193584326639668) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179345) (lf 16845668388) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 9932603412) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 1026940570868416602) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 9371927876426256826426) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 16845946950) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227975) (lf 8191327228716233981974) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 122055857782806) (lf 90119)) (node (lf 6641602578041397330052) (lf 1117012563281772634) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 8486529196882861523002) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 13959454800) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 104464342564896) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257321074708) (lf 9371981940512506298464) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17114734831) (lf 114358605185036) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 119855827861550) (lf 101166881374256) (lf 14161207443)) (node (lf 134702322458773) (lf 15435874350) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765570287405265141786) (lf 1130494776001740822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 66527500640313) (lf 990869989521588238) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832377997) (lf 12482723845) (lf 120959030493246) (lf 14832377997)) (node (lf 8523341883) (lf 9150620987438333214772) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 1022424878693253158) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326229) (lf 108861583835156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3342681) (lf 96767358402586) (lf 1204363)) (node (lf 1035920284480454790) (lf 1080989263820882020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906513093) (lf 136354072559706) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052578913616040) (lf 16846143582) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1206973497100812292) (lf 8925921287) (lf 8191345248612301635616) (lf 1206973497100812292)) (node (lf 34637770711055) (lf 8855401020266358947884) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110881991) (lf 1022418279878557708) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 6124994650483552600078) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83573018345606) (lf 139646432821255) (lf 120958090969136) (lf 83573018345606)) (node (lf 93696104730989123407855654) (lf 1035953265466703918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305051) (lf 16845553686) (lf 15101305051) (lf 15101305051)) (node (lf 1121531562716496056) (lf 8191345238716696985614) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375858209) (lf 1144016568860000314) (lf 8191327260602071187536) (lf 6375858209)) (node (lf 12349472928) (lf 16107044918) (lf 12349472928) (lf 12349472928)) (node (lf 57731139018789) (lf 15235153968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 6493974572352735019030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3457381) (lf 8560289133987883630618) (lf 1105927)) (node (lf 12416524455) (lf 1144050653250650117) (lf 12416524455) (lf 12416524455)) (node (lf 1513262256791027728) (lf 8265123247394833252438) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1941675) (lf 6051207673089068548108) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 981879282806915079) (lf 855774093315112996) (lf 1140973581)) (node (lf 16174686381) (lf 9150620983040286703660) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 1022413881966198798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 8191048001141289992206) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 1080962875541815348) (lf 882809985133166652) (lf 10268893333)) (node (lf 136901614280873) (lf 102266661453876) (lf 136901614280873) (lf 136901614280873)) (node (lf 140202833862871) (lf 1022413883174158368) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884494345342271550) (lf 720657308266528788) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1319065) (lf 16643981317) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1080987063388209206) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 124807320944700) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 7010510428015306260502) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 96767761055776) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 8043591158634331406380) (lf 12550758563) (lf 12550758563)) (node (lf 14430134467) (lf 8412724223781565628506) (lf 14430134467) (lf 14430134467)) (node (lf 7315693613) (lf 7969741114352389636108) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 98959536537607) (lf 882796790993616934) (lf 14026940557)) (node (lf 1482805) (lf 123151745204270) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 1022408384810631188) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 8560027918612425900046) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 119855827861558) (lf 999917870841004092) (lf 6107389979)) (node (lf 1126004372998078634) (lf 8855401024664405458996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800609) (lf 1022418281489170468) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 792714902304587796) (lf 3211529) (lf 3211529))) (node (node (lf 29140078338083) (lf 1035945571099918422) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286983) (lf 136351925076026) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 15235268670) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195197) (lf 10066821142) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 7010483408616565243930) (lf 548875)) (node (lf 8412526040113757855876) (lf 1026943869403299936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663171) (lf 9372026955618059157562) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 1022438076188426328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3441021) (lf 8560172043696106668064) (lf 5033271307)) (node (lf 130304007577741) (lf 9371783753541599313964) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587207) (lf 9372063007504822370404) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129454063665) (lf 8560280119092047478796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 125353386082350) (lf 11811651632) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1008923970718318638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 124804636573718) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543862660726840) (lf 7969849201842958352398) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120957017735308) (lf 981886982274367546) (lf 114362363281476) (lf 120957017735308)) (node (lf 8523341871) (lf 12482723894) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976714698912) (lf 1022435873809694758) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490079) (lf 122055723565076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3473755) (lf 10335256602) (lf 1597587)) (node (lf 2751782949) (lf 1144039658134208517) (lf 2751782949) (lf 2751782949)) (node (lf 14832672909) (lf 131956428636256) (lf 14832672909) (lf 14832672909)) (node (lf 892971) (lf 5903597691702104670220) (lf 892971) (lf 892971))) (node (node (lf 1155211) (lf 136348502523909) (lf 127554087092256) (lf 1155211)) (node (lf 91277957943849737030778894) (lf 8412697176895033917484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 1022435872064864268) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 7010438366023221690382) (lf 974947) (lf 974947))) (node (node (lf 117657878806662) (lf 837768495663366196) (lf 12348522552) (lf 117657878806662)) (node (lf 1515577) (lf 1080990361923141678) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 1022413882771505178) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056379) (lf 127552879132686) (lf 2056379) (lf 2056379))) (node (node (lf 4228079631) (lf 14630469637) (lf 122059750096976) (lf 4228079631)) (node (lf 13624729795) (lf 1008923970718318646) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 882806688678707256) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 7231844335302459260950) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3408231) (lf 738678303845810208) (lf 581639)) (node (lf 15637749925) (lf 94561624244268) (lf 15637749925) (lf 15637749925)) (node (lf 16174948553) (lf 9371927891819419615318) (lf 16174948553) (lf 16174948553)) (node (lf 1958059) (lf 8117243009348296425484) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 1026915281966759980) (lf 104464611000356) (lf 2214731789)) (node (lf 1466419) (lf 98959670804526) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1022431474152505358) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056403) (lf 6789122473134578204686) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 1144013270325116980) (lf 999903577189630012) (lf 10805780629)) (node (lf 1116994424494424216) (lf 8412553066105004310580) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1144037465621479638) (lf 1022425977802244128) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1148555360443678942) (lf 6493992585651732906004) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813465) (lf 17046683653) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1117018059967332406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 124809065988156) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522871) (lf 91269531746326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384583) (lf 3391859) (lf 8117396142730743578656) (lf 1384583)) (node (lf 33538393350181) (lf 9150395803058917769260) (lf 33538393350181) (lf 33538393350181)) (node (lf 981902380672499858) (lf 9371954915616207143002) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177901) (lf 96766418878476) (lf 16175177901) (lf 16175177901))) (node (node (lf 7674638256168252850316) (lf 9060139054) (lf 7231979452087373643814) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 12482723886) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454570696) (lf 1022421578950361108) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523800663) (lf 8191102044336818536462) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 125351036895237) (lf 14764703804) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 8486484157588052852788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517664) (lf 1022425978070679588) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326217) (lf 8117396136133673811988) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 1144031961552699397) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 8412679170193105797178) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 16845930564) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 104463671476246) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 8191075029336124031002) (lf 1138821)) (node (lf 56628540153895) (lf 1080987064931844192) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504331) (lf 125358687682646) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899561) (lf 15235481688) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 3359103) (lf 7969930276531855818784) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 1022395190134030348) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312604388730732592) (lf 5534689832924518449166) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925139) (lf 131950321729582) (lf 8117450194722365145136) (lf 12147925139)) (node (lf 31339772796951) (lf 1035947767908483118) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224362949183415074970) (lf 972859989528608790) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238745) (lf 107761669537806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214813711) (lf 1026922976333217797) (lf 127556503011396) (lf 2214813711)) (node (lf 12819308705) (lf 1026922976333217846) (lf 12819308705) (lf 12819308705)) (node (lf 843875) (lf 15235072038) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 693636810013884438) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106501) (lf 3375457) (lf 107762474844186) (lf 106501)) (node (lf 3288670245) (lf 1117019160351539302) (lf 3288670245) (lf 3288670245)) (node (lf 990906280788394124) (lf 136354743648356) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 811083) (lf 639588116927201292) (lf 811083) (lf 811083))) (node (node (lf 1417357) (lf 810742499852582956) (lf 6789194542823244169252) (lf 1417357)) (node (lf 62125695688745) (lf 8412724198492798189612) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 16845471756) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 8191029986742780477454) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 981883683739484212) (lf 108863999754296) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 1144046255204073518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338135) (lf 1022425977399590938) (lf 6510338135) (lf 6510338135)) (node (lf 25502122044) (lf 6789077440436839301140) (lf 25502122044) (lf 25502122044))) (node (node (lf 6375530511) (lf 15301640197) (lf 122060286967896) (lf 6375530511)) (node (lf 1613893) (lf 1144031961552699446) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022431476971077688) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 8191075027137100775446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3539303) (lf 7231871362397781671968) (lf 1630343)) (node (lf 8560118009301034123428) (lf 1008900880973807660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132506252353737) (lf 9371954913417183887446) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056363) (lf 8191075021639542636556) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 1080958477495304236) (lf 127554355527716) (lf 5436088337)) (node (lf 3959873587) (lf 981883680853491758) (lf 3959873587) (lf 3959873587)) (node (lf 6510288921) (lf 1044959917650018318) (lf 6510288921) (lf 6510288921)) (node (lf 1728691) (lf 7969714093854136991758) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 102263641554998) (lf 990899676335603772) (lf 14563942553)) (node (lf 11584834534455804051498) (lf 123157382692916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1843297) (lf 1022438072430329888) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 90169885884436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 981902372551442437) (lf 11208532131) (lf 11208532131)) (node (lf 963880284776317062) (lf 1144046255204073526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394310) (lf 127558583386172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 96767089967126) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384581) (lf 3539315) (lf 855771894291857440) (lf 1384581)) (node (lf 59927477723173) (lf 981879282806997036) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241804357) (lf 8855473103149164445786) (lf 6241804357) (lf 6241804357)) (node (lf 1957999) (lf 101164465455116) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 376837) (lf 108862791794726) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 1026922976333217838) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9150593986187843141784) (lf 1022438071625023508) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7986667575) (lf 7674638246268285353998) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797013) (lf 126452897726518) (lf 8191246185913173721150) (lf 10805797013)) (node (lf 4094074925) (lf 8486511179185817124916) (lf 4094074925) (lf 4094074925)) (node (lf 123710025212121) (lf 1022439172210409508) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293453) (lf 972858889278554132) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414894044227608580) (lf 1008926172358901850) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512069) (lf 8265123232001670463546) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 1022439174492110918) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 7969930271034297679894) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 90170288537626) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1144037459715145824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 123159932829786) (lf 14832722117) (lf 14832722117)) (node (lf 9150666052579048063144) (lf 15235514460) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624369291) (lf 3473791) (lf 114359947362336) (lf 13624369291)) (node (lf 26941189349415) (lf 139649520484396) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038389123694614) (lf 1022405085738827788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057660081) (lf 8559955861018387841038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691192343) (lf 136348368306222) (lf 114361021104176) (lf 3691192343)) (node (lf 65424767508519) (lf 1026943867054456878) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321755) (lf 1022439171270885398) (lf 6510321755) (lf 6510321755)) (node (lf 1121531563521933528) (lf 8191291195521168441358) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4228128791) (lf 1035930177937129530) (lf 120959567364166) (lf 4228128791)) (node (lf 12752191664) (lf 14630469686) (lf 12752191664) (lf 12752191664)) (node (lf 1892579) (lf 1130512369932877872) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 8117261029244364079126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3514795) (lf 8191327230915257237530) (lf 1155205)) (node (lf 7046832169) (lf 1144046255204073477) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472298741900) (lf 139653412798566) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1958125) (lf 8190993956846249820172) (lf 1958125) (lf 1958125))) (node (node (lf 79174434898054) (lf 11543814188) (lf 96768029491236) (lf 79174434898054)) (node (lf 11216124826914660876304) (lf 9371954890327439704108) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007267) (lf 6493947546356924235790) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 1026919677798285319) (lf 8191345261806441168952) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 981883680853508148) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604059) (lf 15234973722) (lf 8523604059) (lf 8523604059)) (node (lf 1720444884563640414) (lf 6051252713483388846100) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10551960982613441822734) (lf 15436144742) (lf 127558247841886) (lf 10551960982613441822734)) (node (lf 13490495683) (lf 1117012562409111606) (lf 13490495683) (lf 13490495683)) (node (lf 8707908163813707907236) (lf 1044959920468590648) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375413) (lf 6789140491931134230550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3457387) (lf 6789194540624220913696) (lf 598033)) (node (lf 3959808043) (lf 810742494550982700) (lf 3959808043) (lf 3959808043)) (node (lf 712787) (lf 8855473100950141190230) (lf 712787) (lf 712787)) (node (lf 7584194661) (lf 8191093036038052151308) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 1144008872278605868) (lf 828753594928267302) (lf 11879456911)) (node (lf 12148170899) (lf 102258474139694) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297584074776) (lf 1022399588717477908) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 87970459942926) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959644179) (lf 117653515976709) (lf 13288128572) (lf 3959644179)) (node (lf 11584834533905444192282) (lf 139650057355316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690018385) (lf 15235022880) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 7231871355800711905300) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 1026938369496236037) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575395639430) (lf 123157785346106) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 972881979761164350) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 101165136543766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646737) (lf 3424633) (lf 7674701306558673305632) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1144008871808253996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973254165) (lf 8486529217773582450784) (lf 5973254165) (lf 5973254165)) (node (lf 8523735143) (lf 7969876222341210996748) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 117656670355502) (lf 120957419880486) (lf 12013707411)) (node (lf 99517816152213) (lf 14362001454) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287955625001034) (lf 1022401787874983958) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17114783975) (lf 8117396132835138928654) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328853) (lf 139646432886789) (lf 114361960628286) (lf 14832328853)) (node (lf 4228341815) (lf 8855464075059188760628) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 1022413883576811558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 104463537258516) (lf 3195157) (lf 3195157))) (node (node (lf 99517413531813) (lf 1035947770123173978) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 8412724206189379584058) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 1022435876628267088) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260743) (lf 118757322850326) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 127553416003606) (lf 155655)) (node (lf 8412490009117514285188) (lf 1144034161046044762) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 8855464078357723643962) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 15235416144) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3375485) (lf 7305793446681575456800) (lf 1138699)) (node (lf 95119232770189) (lf 8412553061706957799468) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531274456344330260) (lf 9372026976508780085344) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 17114718439) (lf 8560262104693537964044) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 123154228576302) (lf 882802288551755824) (lf 12013756563)) (node (lf 828761849185206420) (lf 16107044910) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350227) (lf 1130500273559961622) (lf 122610379350227) (lf 122610379350227)) (node (lf 1693419988264484952) (lf 999877188910546958) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14832279693) (lf 12483338298) (lf 122058542137406) (lf 14832279693)) (node (lf 4228309039) (lf 9371981916323250487348) (lf 4228309039) (lf 4228309039)) (node (lf 123709622460577) (lf 1022425978204897318) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 114359142055956) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3359067) (lf 101165404979226) (lf 1335435)) (node (lf 126455112851590) (lf 1080989263955099748) (lf 126455112851590) (lf 126455112851590)) (node (lf 14027366541) (lf 139652607492186) (lf 14027366541) (lf 14027366541)) (node (lf 909421) (lf 15571116136) (lf 909421) (lf 909421))) (node (node (lf 1206988890263601156) (lf 1105925) (lf 120957017227296) (lf 1206988890263601156)) (node (lf 91277957943850287122169894) (lf 9150548925446248644652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653084887) (lf 124803965485068) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919390896) (lf 6493929531958414721038) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963853893275631750) (lf 139647037456430) (lf 122057602613296) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 1080989262411497518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810651) (lf 1022405086678351898) (lf 1810651) (lf 1810651)) (node (lf 1121530463204868280) (lf 120955809267726) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812127759) (lf 1144016568994218042) (lf 118761215164496) (lf 1812127759)) (node (lf 4765294659) (lf 16643981366) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206660) (lf 16845766704) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375405) (lf 6789122477532624715798) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3506533) (lf 122056126218266) (lf 122887)) (node (lf 15637749927) (lf 1144050653720461432) (lf 15637749927) (lf 15637749927)) (node (lf 1513271052884049936) (lf 8412697199984778100822) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1958115) (lf 6124994649384040972300) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 981879285827190828) (lf 990882084149493796) (lf 2214731791)) (node (lf 16174686377) (lf 9371981911925203976236) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1022418280012775438) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 84671925010446) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 1116991672560844852) (lf 936853181466918972) (lf 10805780631)) (node (lf 136901614280857) (lf 7896044232040197341236) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202699612375) (lf 1022418281220735008) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204310388927) (lf 7674566191972782178324) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15100813465) (lf 16644087928) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 1144037459110920246) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 124807857881148) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 7969741119849947774998) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1106053) (lf 3457393) (lf 828750296393383968) (lf 1106053)) (node (lf 12550758539) (lf 8264952087519248678956) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (node (lf 892973) (lf 91268860657676) (lf 892973) (lf 892973))) (node (node (lf 11879587985) (lf 98965106622510) (lf 972868784883204134) (lf 11879587985)) (node (lf 33538930286643) (lf 126450682740782) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043033) (lf 1022413882368851988) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 90169483231246) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 123154228576310) (lf 14496235580) (lf 12550627475)) (node (lf 1126004372998078618) (lf 9371909858729212428340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 124805576097828) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227913) (lf 96766955749396) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 1080981567239487574) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028807) (lf 139650460008506) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 16845881406) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244349) (lf 7969849206241004863510) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 7674566195271317061658) (lf 286739)) (node (lf 1368103) (lf 1035951068523839584) (lf 1368103) (lf 1368103)) (node (lf 1794251) (lf 9372062984415078187066) (lf 1794251) (lf 1794251)) (node (lf 132506789388489) (lf 1022439175700070488) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812062219) (lf 3473789) (lf 107762877497376) (lf 1812062219)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 9372026979807314968678) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992464) (lf 120955675049996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556974613) (lf 126452763508782) (lf 8117423173124600873008) (lf 3556974613)) (node (lf 1098977826827436180) (lf 1080981565829988398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 855766399216762902) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1693419987324829752) (lf 8117423154432903200782) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 120956615032972) (lf 1008908577555300357) (lf 118760409858116) (lf 120956615032972)) (node (lf 17114325179) (lf 963872580610506806) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976446263456) (lf 1022438072832983078) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522847) (lf 127553281785876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597603) (lf 3490139) (lf 7969849208440028119066) (lf 1597603)) (node (lf 3288670247) (lf 1144039658604183652) (lf 3288670247) (lf 3288670247)) (node (lf 15906414733) (lf 136354475212896) (lf 15906414733) (lf 15906414733)) (node (lf 909411) (lf 6051171644292049518604) (lf 909411) (lf 909411))) (node (node (lf 11610988683) (lf 139647037456389) (lf 747687702123823140) (lf 11610988683)) (node (lf 1450033) (lf 8486484153190006341676) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 1022439170599796748) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 7305586271203111387150) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 12080021509) (lf 104465953177656) (lf 1253401)) (node (lf 66524279136309) (lf 1117019159478976558) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 1022418280818081818) (lf 69825498701915) (lf 69825498701915)) (node (lf 7315628093) (lf 5903633724897170210836) (lf 7315628093) (lf 7315628093))) (node (node (lf 6375563279) (lf 14630821978) (lf 127557308317776) (lf 6375563279)) (node (lf 14161600707) (lf 1035945568885194806) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 1022424879901212728) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359023) (lf 7674566193072293806102) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3424615) (lf 90170691190816) (lf 1171591)) (node (lf 12416589993) (lf 837764092583591980) (lf 12416589993) (lf 12416589993)) (node (lf 16175079633) (lf 8412724221582542372950) (lf 16175079633) (lf 16175079633)) (node (lf 1859787) (lf 8191029985643268849676) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 1026915282100977708) (lf 118758262374436) (lf 3288473613)) (node (lf 3691421747) (lf 837768490630152238) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 1022435872199081998) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056371) (lf 720654009731645454) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 1144013269854748679) (lf 1044939574134423612) (lf 12416393365)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 139653010940122) (lf 1022431475360464928) (lf 139653010940122) (lf 139653010940122)) (node (lf 1148555360443678910) (lf 738671706776043540) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15100813457) (lf 17046741118) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 1144039658134208566) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777063) (lf 120952923586620) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178809) (lf 7010555464011580047382) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3424627) (lf 8191183119025716002848) (lf 1646727)) (node (lf 26941055082509) (lf 9371756731943835041836) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241853523) (lf 8486529214475047567450) (lf 6241853523) (lf 6241853523)) (node (lf 1941733) (lf 7231952416195958210572) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 102258474074117) (lf 8117423167627042734118) (lf 1204243)) (node (lf 33538661720085) (lf 963872580610506798) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 1022425976996937748) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800631) (lf 91268994875406) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 125353251864630) (lf 14898937916) (lf 14698373275)) (node (lf 33539064504365) (lf 8855419039062914973748) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738600452128) (lf 1022431475628900388) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195149) (lf 101165002326036) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 1144031962022789206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 8855401027962940342330) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 1022431477910601798) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 8560009910810986151962) (lf 1204357)) (node (lf 30239724199971) (lf 1117015861816655968) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027415749) (lf 131955757547606) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803273) (lf 16846094424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3383707) (lf 8117504229121800667168) (lf 11476787339)) (node (lf 1062946280693907596) (lf 126455380754476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151174) (lf 1022398488668962828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 5903624714399380570126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147957909) (lf 131948911902727) (lf 107763951239216) (lf 12147957909)) (node (lf 34638441930791) (lf 1080983764853276718) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 1022435872735952918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 8191246159524894654478) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228128795) (lf 1026922978548154426) (lf 114362497499206) (lf 4228128795)) (node (lf 12819243169) (lf 1116994970222805046) (lf 12819243169) (lf 12819243169)) (node (lf 811075) (lf 16845684774) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 7010456384819777716246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3408225) (lf 7969930273233320935450) (lf 172037)) (node (lf 3825541157) (lf 1117019160485757030) (lf 3825541157) (lf 3825541157)) (node (lf 1062963874826322060) (lf 139653278580836) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 811051) (lf 7231763265011608305676) (lf 811051) (lf 811051))) (node (node (lf 3154255887) (lf 810742499986800684) (lf 792723698397610020) (lf 3154255887)) (node (lf 62125695688721) (lf 8486511174787770613804) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653068439) (lf 1022398488803180558) (lf 135804653068439) (lf 135804653068439)) (node (lf 1666396739890462770) (lf 8559964868217642598414) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972893719) (lf 1008905279020367877) (lf 114361557975096) (lf 5972893719)) (node (lf 11511308765289750364184) (lf 1144050653250650158) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8523620447) (lf 1022431474957811738) (lf 8523620447) (lf 8523620447)) (node (lf 208914457788476) (lf 8191029990041315360788) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 6375858199) (lf 15301910628) (lf 127557845188696) (lf 6375858199)) (node (lf 6778560579) (lf 1008926169741606966) (lf 6778560579) (lf 6778560579)) (node (lf 134705543946405) (lf 1022435875017654328) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522863) (lf 8560009908611962896406) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598023) (lf 3211625) (lf 7969741125347505913888) (lf 598023)) (node (lf 1400875) (lf 1080958476085477420) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 8486529212276024311894) (lf 132506252353681) (lf 132506252353681)) (node (lf 1663147) (lf 87970325725196) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 1116987273641295877) (lf 8117360117232259432486) (lf 5436219409)) (node (lf 3959840787) (lf 1008905279020367918) (lf 3959840787) (lf 3959840787)) (node (lf 8120901705) (lf 9530269710) (lf 8120901705) (lf 8120901705)) (node (lf 9224480056518695862450) (lf 8117288046444081840142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 442373) (lf 999906875724562492) (lf 14564139161)) (node (lf 11584834534455804051482) (lf 126455917625396) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690051161) (lf 1022439171941974048) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227907) (lf 6789149498030877360148) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 981902375437156438) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 1144050653250650166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 811068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 828744798835245078) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646725) (lf 3252619) (lf 990879885126238240) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 1008900880973873196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5570600981) (lf 9371981937213971415130) (lf 5570600981) (lf 5570600981)) (node (lf 7584211047) (lf 999876089398919180) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 1089582) (lf 114360350015526) (lf 1812127763)) (node (lf 11363464594523139899412) (lf 1080966172666970158) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1117015867454455960) (lf 1044959918052671508) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114800375) (lf 8117360104038119899150) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805797005) (lf 131950321729590) (lf 108864402407486) (lf 10805797005)) (node (lf 1423171021246464044) (lf 8855446060660679245876) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025212113) (lf 1044959919126413348) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326221) (lf 990873288056471572) (lf 3326221) (lf 3326221))) (node (node (lf 99517413499043) (lf 1026940568519524357) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 8412697184591615311930) (lf 14027399367) (lf 14027399367)) (node (lf 108807456308923179341512744) (lf 1044959921408114758) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162439) (lf 8191291199919214952470) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 91269800181786) (lf 1204359)) (node (lf 127004935774371) (lf 1035953267547095140) (lf 127004935774371) (lf 127004935774371)) (node (lf 13624713357) (lf 125358956118106) (lf 13624713357) (lf 13624713357)) (node (lf 8855486620552901755048) (lf 16846127196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 8117540257918819696672) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 8043744281021662281772) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110882003) (lf 1022407284762116108) (lf 122610110882003) (lf 122610110882003)) (node (lf 132506789224625) (lf 81373390077966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838675991) (lf 136348502523950) (lf 118759067680816) (lf 5838675991)) (node (lf 34638307680295) (lf 1035951066443415598) (lf 34638307680295) (lf 34638307680295)) (node (lf 761947) (lf 1044959918186889238) (lf 761947) (lf 761947)) (node (lf 1121531563521933496) (lf 114358739402766) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375612439) (lf 1080966174076698682) (lf 122059079008326) (lf 6375612439)) (node (lf 12752191648) (lf 15033172022) (lf 12752191648) (lf 12752191648)) (node (lf 1859779) (lf 1022435874480783408) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 8191048005539336503318) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3375461) (lf 118757591285786) (lf 1220741)) (node (lf 7046897705) (lf 1144046255673950320) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 136355548954736) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 78074720927756) (lf 1941731) (lf 1941731))) (node (node (lf 9664848006) (lf 11543830572) (lf 828752495416639524) (lf 9664848006)) (node (lf 11879686313) (lf 8486529189186280128556) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571222) (lf 1022405085873045518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007251) (lf 7010456380421731205134) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 1026919680147488820) (lf 120958627840056) (lf 3825475609)) (node (lf 12416622761) (lf 1008905279020384308) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 16845586458) (lf 8523604055) (lf 8523604055)) (node (lf 1720444884563640382) (lf 6125039689778361270292) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 1144034160575987766) (lf 15369543875) (lf 15369543875)) (node (lf 9003056068993060733092) (lf 15235219512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 738672806287671318) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335897) (lf 3285391) (lf 7010555469509138186272) (lf 335897)) (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 745555) (lf 9150621006130030886998) (lf 745555) (lf 745555)) (node (lf 925805) (lf 90169349013516) (lf 925805) (lf 925805))) (node (node (lf 14026940559) (lf 1144008872412823596) (lf 8117396146029278461990) (lf 14026940559)) (node (lf 12550824099) (lf 442414) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509769) (lf 1022401787740766228) (lf 123709622509769) (lf 123709622509769)) (node (lf 136355885383860) (lf 6125057700878335901710) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 6107127827) (lf 117656670355510) (lf 990906273405468732) (lf 6107127827)) (node (lf 105015911276715) (lf 8043744285419708792884) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 16845635616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 8117315071340380995604) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1026938369496236039) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 125356808634426) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1022435875420307518) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 855766396733718550) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384601) (lf 3449251) (lf 7969849211738563002400) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 102266124582956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6241689621) (lf 8855464099248444571744) (lf 6241689621) (lf 6241689621)) (node (lf 7449927727) (lf 8560172032700990390284) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 117656804573230) (lf 122056931524646) (lf 14161191059)) (node (lf 101716973625493) (lf 14630469678) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765570287955625000986) (lf 1022405086409916438) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17114783959) (lf 8191183109130111352846) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832328845) (lf 139646903238710) (lf 8117540274411494113342) (lf 14832328845)) (node (lf 69823216705591) (lf 9150611980239078457396) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 1022418281623388198) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 7305793440084505690132) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 1080983766262743130) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 8855446063959214129210) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 1022438075651555408) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342663) (lf 8191345243114743496726) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aec30b86a11333100c38e493f8d9e26643968ddb059224fa4ccc6cf262e1954324872d0d4e376c49f80e5052e0d0c4cc9313169926661b88a68927f0d0c49f9211132e0dc449d493f93320dc449f48cf81d20212367d3170d861aec38f86190c2e376c46783710d9d233e324872d1332265c984931901091b3e36786550d7629a4467830aa6331a9c07483a4919f0dcc01f9319119e021497b81c907494c6632a82c5074a060414b4a69927e24ec1b9808525ee29a40588296a62f1b3c361872d0d764c543068ddb06961c846e0815502a20c2c67d82eb169a0e941b982c514d14c5636186bb0e3a055c38f531386ea2a1a988cd3f03263492987c3b509014c3629c8c14a617202424153099332265c97b530780ca07bc3cb8764a6034c043b3530588924c0e40f930190ee200a3ccc8770f314bfe5178a3101094bf606f8084a5f7055c04252f989c212fa97bc2c9058e02121acc25b06e60d6297ad2c90a2a1964235846904c64bce12f8030a5e30b8416f928ca5df0b540b291f509fe1f8e3f187ef10614bb639486fd0d0e1d3a975c37f10754b1e37a92c686cb0d943a7481790fe205a974c157049e4b9e0758084a5cb1fbc3f152e38f964b864348850a5bf13248da526786fe499a96ec2d506fa0d5296dc8950fb21cfc96cc6b106a94b5e41b856ca5ab480c44352d388c214b427e52d182ca14c428052cf911620da966c16f23a54b2e375867d0e794b2632786d10a294b1e090832aa50b20a494252c5815a027a961c0dd01794b062008084a52314a42a751c3887e177c350436b8e5a47041b591c305be0b8494847698ed201928e0c72d0cae099413391c0a57f1e4c3e9c8770fa51f5e41987d6a57b118424c52bb8ba2188295cc66b0d410d96364836490bb19e439e463b90ba18ea95bc6850e994ad637f874ca51f1cb436a82df05c24a3c28b52b38e5a14940b785130a22195c36a836c8eb71d6c44452b18a5202d40e5818c8ec31d844438732a55f20a44139284a53f4a7c40b52ad8ce64772955c26123b9209e4138761110e1cc2954c897104d4a1628084ff0c624a12953c6850ea54a960908fea90771bbc3a04829912a22643b0875b110e20a4952475d8eba20ea928c06524a20cf2952c501254718ac39844f1820204b21b4c72d06d113b62648498898713b404084f0897b130c36384bca5431a0437783890e7d4a7e43f889aa53b1cc43db929b8dd619f439f52998b2a172a94bc247048216ea111c59d0b42088a417c75d105d4a56396836aa5131cb49445293911620a2948c415251f104c018528d88221034018528b8ce649a2944c16706d54a1e427889aa50b1abc39e52838b3e168401852818d2249fe444888b10c549f68e388608f5f198493786910f5e225c430527b8ce648d293cc6790e7d49de0ee8228a4eb166c33892348f6f497444a475f8ebe1eda939c7b3109f21fc427527184ba0a9a937c25905660a9a936c64d0c7a0a4a935c64d0c920d9292cc74524b20a9a934c0b50531499e16a8354a4cb097416a835ca4c7052c09252618c9a18f48ee525f904e497644b8886a4b721a43da52598f6a21a444e4127818202fc0128079024d495e07c8118a4ab014c110525386760194928c7d50ed3217c3b4524f87520f5a2e7c0530b9e088a188c041048207541044307860e1b04188524d80a6090c110524b88c6144207ec0ff01fa1b5a02cc05b00b2022c051524985b20d92923c6c90daa12ea922c49f094e1b5a921c1090a1611b2920c03f029e0212915c5d107f648aa91fc1d5040e081436e830aa47b0754103523b80aa48ea91cc3730fb5426e91a86590e5605ca848c24304820a4a846d239211a0fa484d5087a10e42441f0908ca10f0f9c1f69086a4770eb41ea523987e20fb4844523787ea0fdc21952358e5a098432c522b80a648aa919c053048a02127a2c17b1e8900060058001046e07b2918c50d0cb148be2078658a45b22143dc522b844a00bc1ec522987ee1162913c05507f60212912d0ad0d1a4272911c39320c948862ce87290dfa1b5a90fc175061d48761ca839922251e5e4428796a433090490c521b872a43ca90cc05303aa0892006c0530486089a002c00d000a000403283c90ec61fde44187f6a42f112c0425215904e1d844438738a4271f643f087610eba221c41785010c561ce2908c34906960212907c6ef07161d12906c4050109482e9048739110e1d843ec886b06aa18dc35b52098c5218b435b8355240f21bc43f87dca40b01e42775203912e1f62900c2d50dde0d748ffd1e90e7d46fe8df8516a3a71cb48e951e18b2619948f051fd85b20c3a8fdc59b0b71477e39591dea3f30d0c18551f787fe1c728fac16506b947ce8e38834a3e304840dd51ef877e00c28f2c1c503fa02128edc66706ea1cca3edd1e50ec2221c8ed87db0eb647b644c91eb8e86189c39951e99132479e44587daa3cb1f6444a83570d621d028f1c2d106a947860f585aaa3bf103c28a51dd816a0a5a8edc3590c5a1cca8ecc72d06c9475e41388290ec21d6c443889923ab1cc4313873ca3a709841b451d18e6218ac8e651cf82ca097427f86b506b9473622f851f09f9472e1d483f50db20f0a8e4c16506b1471e44b8894a38b199c39851c38a2a1b541b551c18a2a46fe234846b0061187612e825b14b1186e30d80830c39) (ReplayFast.packedGroup 6 0x4972019c66706f2010c36580330e06254c4b788a511d6097416891e30b2607ac3ec8897107e1e9c3de85a90b5609e417882f7047a0fb415888958276494a428c03d0082211498f88b4908b0de43e1c5cb007a010498f80430d9622c445d88cd23c6198c3b047c18d7e128c39045cba65e019c03a801904424cb4020803d267a010c36585cb267621443e087c306ea238c4a689410712086485882731cc11f0e01f80411162237445a88d10712086485882ef1eb51f0603380750032088401e8041008623f448386ef0f82238c49d89410d0209641c48593043243b48588e610b4a09bc2e49273054d1f060338075003208843e0890b112a287a3e0c66703d60b3c377806700ea006411080410f6a1f04178831721651f062c987c10f8621a43f78845112621d42d5873908ea1ada483c04112462534517933f147123f645888dd11a222561c4821921c52146020803d267a25bc49488eb1172198c0f5825906ea214413c88eb00ce01d400c822100821ed414f90b290a31eb43f787c99126476a3dac0412199172e0338075003201cc110932d008200f499e80430d9601c400b801506f20e3c05d81252682256437785cb0f6a0dd447189410d02096410c87c91f763b7c72c81b504e249623e4c2590d0209b413992591c8e06d471847b5802a01c403380bb007e010445888b511a2086485982e905de3d5c74c8f33072a066c79f45cb80861b2c03a801900ce010401e933d04424cb41c7934106f2172c485893b119a287c12c82cf0432476c34086ef111e2234443886910fe225c3da87c9112a0ab49a1832a8b97010c36580750032019c0398041007a4cf4110932d071e4d043778017024a0de433185cb11fa238c4a08681043242bc4288869111e1cca428c2590b2600f402187b510a20a9c2e4826f0b4a398a47ec6ef06f2010416781eb215e23f44878681120e1bec9a389e0920f198c2c992f92692225c43588950d6e1d1422d852b0a7e241a97cc5930d7e368444b886b112a1adc3a2845d0a56241e29b89e125f2283a47ec2cf0dde0de4020867d0432241c37d88fd268f04847df49078cc6164c9a39349112e21ac44a86b70e8a116c295853f120d4d262c9883f0f7a16a417885df065a1c7a9a3c5930d7e368444b886b112a1adc3a2845d0a56241e29b88fd25f2241a6d0c6630b2620fc3de88870b560bdc23f87388b97198c3778379265a010445888b511a21a0410c90af0e660b3c2c9888f111a21a443f88510f92172c2e48325078a177c2d282ed1b414d163318732a68706d43a2534180ce01d400c82210082248c4a68a2f12fe237451c8375267f07ac10c90aea65b1674996533d858a098414a533b8dee36ca99cc593107e1e9c2d482790bbe0abc3515337a17e3efc18d90aea66b1f043d5c8690f554cce8658f7b05da44b2998c03d0086113c21e532f807e010436d91fca3c709748f1532d8c061be4683532b841e4ca615782a6a64f180c96dc6830d454976399925d25b54c9601f803d002e00540c881890a1205ca3b0c7610fb1128625086d6a6470b8c36b532184ba0dec1aa531f858a0a6a98ec03f00824c0298cc03f008247f298ac2f1108a21a43e05309843242ca980c343060d48b632686a6a40f496c3ef4f81a40e1ada7bfc5a51c4d3d761168d929997332c0324dbb80ca332c0544db38d0a1d3a6d0c03f00863d747bf85c51f0136763428d7b889e1a82683c6830bad22f637d84e10e391b2e2cd86d90c1a16e2324c649007a010436586551a0e1a7c14a88bd007a01046bd4d9190d221126bdcda71af609bc65a4d078c9200f40218653086d1d9e43b876700c929a6980806491db210c43f888c8d87052404246498d9623b468386490d4e29a439587290d861aec16492f724221c8427384eb26291e1e44187869b1313ac04246cf82a61b3a683cd070e3636446c4486d911621b435b4d918d9a014402a86c3098226ac70b84931bf536260288d249a0f01444ad8d251a0e0c6c6e04d0780a6365a47fcd250636365a476c6cb14d2114c36186bb11da1c8434f92111c2e369c36686c300a2013c02980551a4a336c6cb8dfb09820a8424988fe8efb22143be476f8ede48b415e4d0586e22a12669ca6f06e22a32665c9430ec932ee3c981c291db114c38d869f0c324c64275857b09c24c249138051009e34144768d0719760a8447c48ed809e23b4665931b19a523b66828d89263636ec4768da09b1336744768db29a0b014c0288d051b12364498dc49513554c6698c804f00a601446e08da71a4a336c6cb88ed86360a8447653198e561ca404284e7262b15247128729262a4c5e98b852d0a5e306a98bcc310a72304a98ac72b183a1cac3948c27262714cc608530989d638a622b80849bdb21fc3e4486f90fe21bc35b481f90ee207a3bcc8830ef12d3697087de933b20044a1c8850edd24fe0aa86cf81ce0212365c6cf14d2192435186a10d9601040218e291af616946f648d386e60dc445a46cb81d61aec361871f049e4c5439486cb0c921cb40429233004201542eb8343058a0e4c49f8b4d133a28ec4a1897511a607ac1b8837f21892d367148d970b8a37ea367ca690d961b0c32486bb262e1b3c30686a30d4216e438f85bb049e03ac0218085004224fe1278343058a0812367ca690c921b3c49f824f0c321a8a534c6c30c92)) (q (ReplayFast.packedGroup 6 0x19bc8fd537d9086177c383537b86861c929bcd0a32126124c7dc53778e621d6c40a45b98c2616e29bac1cb0b214dce33783c123f54dc64368898a6df11e439c536d865a0c229b5c82f10d54da63ad887aa6cf04049b2c14902494d8e0ab84f6a6c3073c908535f84a6187a9aec5e30e114d6e1309294a5af474496b53598a3a134c8e8887b0e154d5e94991cca6ab118426591cd092e205c4155353812a03023ddd0ad21461c1483942bb8eca1eec15d52f98c964be29a8cfed0926460a9a7c6670e714d362948590a697149c21951d1a5261d6c8e8478782461e1c3ac52438df601fc273872524861c829a4c523268f103c2875343812a4a5a9a0c09501794cfe37b874ca67b131c392533b8a4e46ca99cc0df017d4cc6269851b0ad54cbe0ca856ea63f129427a53098eba15aa97cc5250a1d4bd676e819d1d714bbe124820ca59f094430f52c985860afc04252c3a552473295bc3710e724b548f152b582020492937c4d30e0d0af63b287bb05794996231850ea4871b6430f523f84ba0d72911c493200d480606e80bea39f147c8e851bfa1f217148cc4f4587520f62799c86f105613fa6ddc4cb0e0d234601a8dba912f1cac97a488b8702473a442c25b1e6502ee02780ba9107166c468487f86fa4bba3d7c2b30f5d21f639591be90ef010491f45b98b3616e21b2c72906c921d61bf92008f831b1c3e048738cda4c7a438c66d26791b3e12786ce90d319ec937412780a2049a433c37b24c9217e0bb8f4490b3127c921484b872a488a2d3c5930b4d044601b81108b8f16542e341f3807207ca0f7c03903dd07c601c81f083db00e40f643bb80760eea053c035014d028e01a80a2814b00d405240a9806a02a2091c049024502e602380b8843b012c10e421b8096086a0fac03903e90f2e02683ca879b01341e643c9809a0f222e4c5950b911ea644587a89017222c4054841911621023b5c8970ed520f644b884a9027225c40947c5912e1f12009c85f00251fce42f87f28f47217c3d1479b90be1e6a3b9c85f0ee5201642f88048ffb217c3fe475790ee1d5a3fdc87710b11fc643b87f08f4321dc3d0478990ee1e223bfc8770efd1fbe43b87fa8f9b1fbc3e647ad8fde1eb23c7c7ef0f1d206e41e881a902320f4408478d907a1e3231dc8690c75216e4348866908721fc43e47bf90fe1efa406c87f10191fd643f88428fdb1fb43fa48258fda2092403c7ed100d1ffe3f687fe906720cc42d47eb90661faa3ddc8330f751e9641987a48f3b20cc3ce47e5910a1f923cfc8830f3d1ade43a86b690d721cc35b476d90e21ada3b5c86b0d6d01963b680648ecb1dac03247638eca01923acc76300c9004e3ac80128eaf1d5c00952ab83c616aa2d4c5930b5116ae2c985aa9b1301546c448458b3e2112931c05124c54a9e394933a9b671ca46d95297809e4b0a683c59d1a0d49de33992aaa4af19ac998524f8e524a9a925c729256d492639492b4a47b014c93b45cf8486173a915c24124a947de2cd9296a39700fc92b50ed80aa493a278c05109e142ce395924aa1631cb492450af848248f27ddc2472455089602982248453014c11443d980aa0f621eec05507b90f5e02a83d687ab01541ea43db80aa0f6a3a8c7290ea11d3e394874e8ea71ca43a9474d8e521d323aac7290ea9089e0298226840f010410345138e56144a288c72b0a210db6396836c8a2f1cac28b450f8e56143a28ac72b0a2907862d081e08767167c1d940c1809e03022eec59d0bb904a60288128825b0144096412b80a204aa05fc04f017d02f602780bc823300fc08c412580a204922ddc59b0b7516fe2cd85be8bb716742ed45d98b3a17622ebc59d0bad17562ce85d4840b0104102420d80820832104c0410411082e020820a8787010c1e143678e5a0d9a2dec59b0b7917062cd85c08f8701043e146cb8cd21b2a7abc72b2591088e02982229e7f010c8e54f3386e6059490991c89cbf09c41368e5e9dbf048458740bb8176025c04c86589d33407c82d81951ddd398e880868d21ed3986796819520913966328826704ca1b5c232c46508ce00c2723d07b22c215a48b34e318ca2193c04f92829b130eb41eb49e18d7a1b1438e499b8db2183438e49078cca07ac13c48fd8dd61d12468c5a10ca2082414a48a59e260a8487945b98db247dc2dc47278df612fc35f87208e4b1c9435c872691131c5c38a815890a31f642c8484587f20ffc1d947d989d236223e1c06d004208223dad0131f66069c76b45cba38e20fa019c03f00824c0401940678b2a19fc37988d0806719242e580430d962144019933b00ce238c49d892d129a198c12e82b080cf1924019933b0b96214402186cb00ce199c3da890b132e28bc12c82b187060ac23dac6490b962144019806703d64cec3e188f112460e143da47c38c924cec3e18381071a26923e1c04103d64332033c03d0082019c47e4221a59e2222033c5cb0f860e0445240339262010c36589b70c92172c4288033108a0b3c1bc81eb00ce23c412d83550fb2225c6d040678c92172c4288033108a07ac00c866700ce01d41108379007a010c12c890723c61f6444b888726721ce432585190875241e0f5932d00824c244cd48fda63e22c2468c2190b91229601e8041263e22ea428c03d00824c7c469892d06ea22ea019c5cb10a200cc49442b18d02) (q (ReplayFast.packedGroup 6 0x53163b880a2a98716d41e154c1896a0f52a5fc009014952f61d48f450bfe0f0a359d471014902e604480b881b3024406c80bc8d5b1ab435994bb8e7e47a41aa54b9852e0a64a5bc24904114a069408730a96b0c2c187824b040d502e28e852f281552ce2908734a583010c96054b18a524ebaa57c5210a3e319aa56c8430e1152ae313873ea9531dac43c54a791da169a830c0c9018e4182a52c0d501963b2a7a8c037007600e47a854a387de380aa50cdf11b1a1714708549f8a4e1532a4ec6670e65526e9b48734a93314a42194f4587ea3d12a4bc843113552560e981eca9270a2410354918cc6199c551548f808600f421b548d8dde50fa416c5271059522e37d872d05b21b6c94a86510dad0b4e360929483cb0b4c0f282f6a91311742415487828e04aaa42c0db017d520e3408744a903069c768547f8f7e0bcaa3ec75d0ad951ee11c8768a8f30e3ca3a547788ba50a2a3ac36706d21b24326874ea8e713242b654718ee61e02a37c6e30e8151b60808128a8d70b3c1935469913e2244a33c7430c4e1cc2a32c6e3287d518ea2f8ba4a4b31a0492c546183d616a2a2fc38b10755176167886ea8b70e343a05459870a1d0c3a086330d620d72a2bc37123c55156372886ea8a70e0412e91f4a8a318b439c544f819a02a2a26c16506b5512e0f582f0a893198c3338ac0a88f117c27f544585b2396485854438b460eea963c219258d51063e686b6905b20b4611543f8e621edc3a0543d86e24faaa1dc041007e0c1aa1cce59252920b64168ba50dde475aa1bc4e12861508638086d6a82719bc9d5c6dd23f520b64168c40a5bf1b649d54f338c6a13f2605c6672825295e2ef80669017202c40a482d94ae20b4a108519174a4ecc5998f3318161bcc96f542194ae49ae1c787538ea21d4c364926aa0a71bdc3a8482d94ae20b4829536b812200c2829c52920a54b7e22f936b17c5414e9f693b30a322e94829942125bd508e97288930e614b7e261845f26d62ffc96f8beea7db0e3ca118752a0a74ecc37f8751071e2e9428c905317c53cce0b293f31e6520b652b8ba50dee1b6c1a193b30ea21c7c1c785290bbe146422f93ed286e1f7c416940317c550de9708c390de6019c9b58af6a86b1be42ee54338cfa504444d920ea7431b649d054318df65092a17c7010bb9324e37786e9192550b6167941094af14a452b542b8dee5092a14c121284f132c24c4b3385aa2ccaa12c6db06861c82a11c64d2161508637986f518b9507e0a28124a83b0b6494a4a5794ae153aa0dc2030b754a1e9438066a8331c042eb54178de6086403392e3a5c60c92a0ac2ad034e0caaa09c3750e7150462ca86f310dd503e39686fb0db60d0c16c8e59061605f494a540d85b20d9aa05c8290e81502618a886ea80f099c1b454058bbe175aa01c37d05aa05941ae863925a150060908fe6a7ff096c1b992dca7fb210c385536b82ca0b549b553fb8326065c7f353f98c521cc29fbc7e70efe04429fac76b110d295e52b8c22a47b020c03f84f69dd308648794a5794ae4bb428c8ba51dd2414e9f9816505aa3cce596845f0b2a1bcc7994ee994ae2c1c5d28ee9185a2f8c2a586ff0e9e19341b48179073e0cb461f8fc58dd24d62774d2ed0dee1d3c3268be3174a0e1c1b491d902f2059c9a9923d073e0d2c0928c390432414c7e2819b1dd1295e52b8c22a7e34df424c44ed82421bd422e84ec96670b3c5a74a57871e14645d293ed14ae2f8c16a816527e62ccc374845f26d721fc27f863726d54fb65ff93f31641295e1c78379174a295c9f6816517c54fb628c921327da2f8a52bc38f0e961d241bc8a5702ca4e3a8fcc6db23f14e3e1c78be29dbf195c14b4a578a322e945f1888506e23b7c28c938f27e600fc0c1891914ae2b6436d8343022e0e9438f8721080e4b2276fc45f09fe21fc415825d102e3b7c9f88b0ea71f1ca49f98a5715b21b6c1a183070e3e1c841268203080e4e3c30f53f384ba117c43f53f18dea132495e53ef82421bd495e53ed85aa0d5a9f5d21306ad4fa60a5812aa7cf091411353e58d721b04935874ea7c709948ec53e184064a2a9efc2d906154f761c783669ff73fec0cd8f20a7b7051c09253d98efa1d8a9ebc20327ab19c42e053d380f213da9e8c66f07854f3e20793aea79b05bc9e353cb898e0cb438553c984c247629e3c40f0a4e14529e2c2d90dad4f0e5348446a78322649dfc75b0e614ef63318730a777025c06053b984c242c28ebc45f23ad4ede0a98084a7571be49d553b5a3aa15b29d9c6fd0d0e1d329d7c673016a10e28ebc51f23a2475c27e8899275d4ec61a1871ea53f4a7c24c51d5906e20d43ad91c723a94ebe318873ca75b177c1e285d4a75717fc8fb539f84c205bc94a51f78baa176c31e91f7273d4ea63db8732a74f076410253a582de0daa9d1c81111214e8637c85ff0e3a1c7c2638349092e0f142ea85db0c7a4e7e92a81d50b754e6e168837127354e761d483d4a7371ccc96a8356a6fb206c43553558dce4d5426591cd078a20ac9be85d4a7331a1c37e83f9272f101c2ea53958d0e1bf42ee85d5048e18929c9c3d5005e49529c8c1931fd903b60bf80eca71f167425292450baa17740ee938d848e4952413c663104d4e2e4488730a71311f47c653878fda01929c2c3f907f61c729c1c44b26e94e0641e8878a6ff) (ReplayFast.packedGroup 6 0x571aae4ce030ad238426becd7d1b4608bc6c94d7d847a08cc6be4e019c0235446ab855d1a9d3806ae48dfd0abe3802ae4c5690ac2383a678ccf30ad233c293ec65d24f92e262f08b88ab8f166c2d095a0ab8b570c63e85ef1905570e2f185e718fd352e2d28d4aab83034c15e55bf8d8a1b442ce859f07ae1302adece271c2a1c146df55bbab7615a42b38e0cab7737fc2b28dfcab7318e428155b78b3616841268208ab6b14b423084feab67166c2cf83c2910701c403d80e501d6220a419c8330ec956c670a8e070ad23572160c2c104a61a8aad7c31b19fd56b66bb8cf705da36f2ad5c40329f21162ad4c3fd0785569e2cd859d00de01b430f4daf9aca16946d755a58c2e1a824ccc6c50d7a10144cc53858d8a1af49c255a387f21c72ad0c24b0411567e39d9317183934766fa8e0f09263472acec59b0b3a564e040807f0c3d5426202869f299703ac22c541b82da05a401852bb8cf21b8c39f4fbb8dba506a5f4c5390a5e2faa515cbe90a662fd2188c04906223ae24efc1dd05c524f633891fa8b6f052ca6544b387f213ca188c4b3009a3c6418884ad1e4624f44ef8e9f14563c5479f83a912921b742d885b71e5928ae4ef8e9f009a3c6418884ad141711f479149df927a013478c8311095a3c8c259804b1dde472c18283030db61b747738f0312923c544ef8f2d048e4aea4efc7050b4a28aa4a4c3a9078524f60268f19062212b479184b51e5612cc0258eef07a20fec1fb83f524323cb478f8f151dce15742d2847d08f23a7c79391cb03061b742c78a0a86230c44040812a86230c44791804d1e32012c7778fbb1e5a24f409481451d3e11f49ce8f14927b12cc01680f91d3e24f42db86dd0786174a2dbc4b300963bbca848f030e0a252423e82ed1e2a3b9c2db83c2927b013478c8f3f0ba711f478a4311809a3c640258eef1f763cb4259814b07f204a427980f90db63cfc38c86d91d3e3c5478183111dce0bb42d2893c8967012c777804d1e32336c66c84b3029612b41fc8129005a50d42e983d8897350d409244b380963bbc0268f1919b633644ef84b309721b5ca1a81dd2b26089403f8124ab27013478c8cd919b612e4a1a8f2300963bbc2e895931e5a272438293651e05566e3be811093bf012c777804d1e32277c2e98cd919b6565ea1a812c93bf3c8c0258eef009a3c647a28f152b2e48647dd8ee70b7e3cb42d289df099628aaaccc3af07b9565e7dd959702921c92acbc1291f7600ac3929595848a0892ac9c5d10ba61c728e5c145239556460ea8204ab1f090c12885daab1b0824188824d0bad4f8e16f93e2ab1717749c685d4ab13170412691faab0f19bc1df85c0ab0b19cc14c55838dee5592885c0e901d60e82864ce77219209bc885558181c603ac21b43bd8cd611341de8436aaff05bc293836aa3e7134c37191f30ad955f606d9340aaf71a7434c8658aaf314dc5805577881e148c289528f8daa4a3a43ec65704ca099c43e5575a7fa226aab9c38f249d55c690880850c321c92ab7c6ef0e7d55b6125820caad71c04a2255698d06180c35055678a3a134c96b46aba5ee1aa6355863d0d5135ee3358d7aa3831b54283850b23820db2ab2c38f0e9d558e39893690e0d55862e38707078a131c25d555f8a8e1d52aaec1490255556e41e8886aab301e4092528f8a2e10549474cbb8ece32eaaabc5ef0e0d55562f78708a713464c9c491b4a167150485947b98a824d2215cc0cf0572028c4a187b8aa6754cc383555385ba03f418755518e7e18cc1aa44738f7e210c43782f308e61c2aaa7c70910862192aa6c5fd0d061a82aa5c685249155262a1874caa8f09341065545859e1daaaa1c5ff0e4555060b284feaa7f096c1aa553d8bbe0abc348527d8cf21b8c2f7927d0e7d47c61c591f0a6db227444d8d91108616a438481e326d954ee3648308aa5754ac44e5539840619c414948419082218aa56d4ad113554de2f785a92a661c22a9ac5ef0b4d54ce420887aaa63471c39f552f85ba0454185552d86fe4542a95c85b0d2154a63638722aa4f09849f0552586e21cca8f9d1f30e794aae1da92aaaa4717148dd552182de547e23193c6a83719c4a0d54458e5a511293ed27d0d1d547629087308f9b019c10c88550f9a0caaa8bd51724c554662909518aa3718640198084aa33147c555551782060414a8ac7150e221b5aa89c2ed03d954460949435820a040c36b443d8c7a192c21b44358c3e50d43124431887a190c21a44218862108432c550f80220eeaa86c2df04ca4a52a85c111066a1f5c3c15509829209141a6542f898613dc03f942f0c45541e32286570871541617f8118aa0719a431055018dba1702a7fc6870ea953f62b491b48eef1fb43bb54fb8c4601fc27a54f980f213d2a7bd1bf236d53d60728458a9e7149c9e754f187f60f6aa77c63d0c9610e2553c4d309922a9aa76c15509e94c1e34691bc8bd300e42f485e1260d53ae041807b08b153a638d8622a503197c94054e787ce1d9aa72c121290e3ff2a71c33f0735538620d842b0cb1537e11b8039009204d43b454dd8b5a0f0aa6dd2e10ed953661358206a9af041c36b54d583b20822a69c58109dd5346126802b01fa0c142d98208a99f16d4312479d80c2017403181ed0f3a1e0c3ba94cd8222002405154cb895a04a2a64c7990ee202a2a63c79d0ee9)))) (q (q (ReplayFast.packedGroup 6 0x54ae33c865d257617bca9556f184b2241ab77c6f70e9d5bb62f18066add714949d256e98bde5aaa3dcc4630f7152e633994b8adcf18f435c874eadcb14ac3a6554faa9e1a42b71c3892d56525c95d56e186ea096415991db120e5b7e3d68892a7534ea439f4e2988aa38a2b6ec65f0dc64aec2f7889d113622646c888430eb616a438482e90e654b8e379821925c65b62b6dd52525aa515ab6cc5e100cd54fe168836f2a7d5b3e157832d07395aae19786e90e114a6612896aa8bd7165494c45e98bd617a2a17c407285d546e30b951aa8731cb4a1c53c18cbe4f02b4ec65f2d9d029e11680a6ac0f08ccb034303829e0c0a001c04d00054b5e28d92d6aa1704eca8554298dea50a272cc72d1cb147fe37791fe97d30fccb4e4a2b97d228aaa7dc40729f51f3637987cc8d5b18bc35654778dea51da921c08124851ebe33d87ae90ef090443b56d385aa5b4ab68c6872da155be33c956ead470944b51569980825a62467c051119d59e61279678850304ec14055df845a577a160c66d0581544e11b9512a9d3094ca7454bd880252f2416c52b10595a7e29b945ea3a3147c8e8535d8dca4d72b1ac24d2d3d58560aa9614815f10440575619828a5862a67c24d299d579612996348ba3091c2e85495845a52521dec40d0779220e31f8882aa6b1974a9a554d8c7e5792a82c14f2a095306334954ca94b0fdca6040b9818a02e2a49c249292541860659060a893035ca5249498cbe512242cc3ab10b10c46023831087eb0fd44a456d787fe56caa7fc6fd29fd4f5e36e93d6adab0fdc6c446498c821922915c1d5245543b61fa90eca15f010485751ff86fe47fc93356d384b60dfc1aa56d18dfa562a77fc19b033e3bfa9e0d3c12add5a2e16e968aa5134a349789288ad9f4ea4ab752f3816a166c2078897087619640b4816d077e4bcab66d2e511261cd2b65c6f724955b263079372ad8f1b74101928b2b0e098c12f803105ba045418756c5881e149c28956c384c25b061c78364ad7f0b1493b54bb8c4e18b4a5d56bd880e13da97dc24f25f55aee1248204ad73101434f96b784a21892b5ac86d0f8e0c92b59d65707855ac61f780d70eb15abe20184f2ad5b0fdc1ed56aba5ee188ab54c049026e1d9a9d5c2052756081ab53c1d303dd5a9636c85baad471a6c14582ca8eef018c02d80a90eee0eeab50c0df26815a7e2da8208ad3b08fcb4dc1430ecd5a6685795910dba4dcab4bc66d0d495a569ca861aad27008c1e1569182aa03a4960568f8df61312afbc2512bed027604e809b0cb13aae0d18eaaad1b03ac128869f05955a2e16d8030ad1303940c8417182e200c2467c147119d5a1e37f8db2a78b1cb49e25235a6b648d4b42c16b02ce4a0ab41c0dd01755a0635f86c70e411f0625e86fb0f8212eab3fc59f0b3a1b4436284bb2cfb0fdc1eb567b983614ec613567984960a42a7cc07d29f159de33d82a8aceb1a1c58256738a2614542318550ace30b648fc566f8c061c928f8c53f23e159b61c09148acd74f4421c56699b2216aab33c4630a8e143a8f8d45f23e21e3444f56658cd6094434f92c10865598e32f9524815f02bc131809eacc3097443a48218ed2208426e565f81aa32eab2ec9432c4d596e33485baa9af0424a6b56598112031405256578cde16eab2ac2870cb1594e01d83e90ed159461fc8084ac9f1c4c38c80fcac9b013465d563b805a58eab14c08b2c51592e1fc8155094a15f42775649a9ce591e3b880a4ac8b022c0689643999658a2b20c2ed067958fe3c187d7067958f62c194c782aa13da14dc407298d0a461488645053558ee25683d4ac7300b4a6154c782aa531ab1bc02b24a958d60ab871b069917462e88224ac670fec1eb563188020f0ab17c205127a0822b16c1570e36101c279559b87f60f523fcd59b0ff158ae1ff84eeac530344052562781160292b12c3e30791588e1298084ac43036c05e561f8c1a19a4351561d87f20f52b0dc7910385586607c8128ac2f094c1d256158806161c27a54e7809a539ab09c017003e0212b08c1d905c50c0600a801d01090be618082f90dad53364a194cca53321b442692988607046417d83030dad5836254960ca9871004a61559184825642b07c089014558360a5946ca98f00f40708084814f029ca639494850303cc176811084ef09dc3168280a99f1004a67560b829612a409456098eca1f5c19a560780960f9c2e287650f4a0872b02c07f0106580e1e1802d02315806017802b0786020408c55ff8202498aafec3db07ba01f401480bca40b01f490247fd845a074c0f840038ffa1da400183c8abf71164afcc66b08754e761fa939cabef03ac90655f5844a57ce01380bcabe333942e28ceeabdf124c68f5091a1220892af6ce110abe3882af5c095250557a669c85691a6d579632895e4abcf15a46db4ce9abaa35946d482ef19d1579614c94b7052d578e670813d1aa1578606880a8aba70bac09d81109ebb166c2ce8b7f96f62dfc2f38b7c9aef574c7ae8d76801f003c0f655df85de5252aeec141027233caaedc041007a0a62aecc7690e0a1f5419e55d78116028aa5bc59b0b4252da5c4c15109ed2e165c48b84abab575467582e919c5575617582ed1acd574e11c82331ac135ae01d80391ad5574606680d51955573e3b387630ee253363be94ccab9b1e0408855cb85fe) (q (ReplayFast.packedGroup 6 0xdc4265966cb09b2d84c178b0cb0975494c208a669b97117426586e71b9621bac24c8430dca179ca2a846f0e0d611e5bb8b21308b0e04b6658438a4e5c0ac20c37329395b361b896ccb07f0b449fa9524b07b497cbd5583b8cba18eac1cc0f32a1560de901944caf03197c398888d10865e046155835831606440498172ae53147ca8c8c6516225b845b45727840a5c9cb94583397ea2c44c178b68b0635c9cbe78084b05f0e04b6d582d82e60622c15c0d9031160a64a487309077226c41d5827acce192cbf05825a2ce45c4382912cb047192cc0c58218a8e552ac0fc6ff0dad0d6696a8358b03b287450d8030b03714aca1f581988c6151c28b58178cae1452c0ac041007e0c3ac09d78d0fb9557e37f955eb0235e3444651919f1646cc23e9190b01f21bc9498f32b01b14e48eb580b8d021cfac04d0a31ffa064c81f58078a7e304ac02c6811601600e2f7953508f21c1aa98d531110d55463ee889b2aa11ab631b86acb00330c429e8c1cad9b5b348f157ff9e16068c83d57fda2ce456423e8f7aaff72af429e8aaaaff32fd460186e32fef14f48eb57f58112031405157f387fe13dabf8c0b503195fbe04e8172afdb05bca0657eb881e149cb3357e98dfe151c3a857e7a1465f96791819b1ff95f8e2658aa0afc3151c92457dfa2de3c2c0da8fe4afbb5b1c63257db8a4e29dc4b5896725e62f02a47c077008600f403895fb291d5f667878fe90336420291ac2d904c248d494581f725110c86190886eafaf5cbcac557d5aece10eaaa2c6e92a895f4e34385d4afa31b9ca548dbaaf9f010c02085c0af9b06ac193530f901a210c387870b0bbe1abc98791faaf9711ac9e3542788ba509abe4c1d505295f1e2078438af8b053c08c57c3881e52c2be0c70708f2169aa2ac59528a95efe26597bd9b765eeebd38480802704440098780af7343b41fa85fd1f755d7e21c975f08755ede32786d6af2b0b54bca57b587e62082bd9c6fb0db60b6472c941caf635a2c36b57af88ba5dbabcac45d2f295eb62d283baaf57147ca23572b8a3e5caab8dc6d92e3554a635f9528af530fc43b357a78bbe0ed48fd57a58fae1dd2bd1c3eb10415e8656185e1158d5e7e37c85d48557012c02382aaaf3b1b043648722af3719bcb525799834e3c923d0c7a104395e5e237870aaf2b1bd490557938e0e11c4a9a579180a601542ee574d8cee5d32bc7cfbb180d5e3637482cf08e55e2e10c8868933b267422257898cee179c37285c8a16714940b790b2af0f2b547dd8b12af0b03cc0885783806e00ec243480390061fc41dd57818bce1b94384576f8b2a5dba991c02d005e4c8abbfc41508265a2c01881f706115df636e96c8aef704541835779816a541c956487790ee0c1abbbc4630dad5dd601783bf2e355dce1e184309b771b9c6dd5771810201fc31246958bde1c1c4408d9110b654d434a83b5087e10ca420d53510821a3a281c7dd0a0618d443757198bae5c642ee576f8de221ba939c2a724e61722a02d25b10b60a9c348820f2809576e29480b51ed6576abb6c6870dfa175abb5c0fb02315da6415883110de4b9431b835cacd30ed4b3451338a865c1a7b5c1c7022e5d4a77fcf6b1dfe44caaedc6730c9a53bcac295db03fa485a76dd0a91db606d47db57678c86195c14c576581b20632b90d72102e55d8e020803d05215d860b980fb032155de2a19576a84f1b9ca13575f88960f0abaec02d02e55d6ea6b8172a45f19ac917545d8dd25172bacc7011a0d5d5e831900903563e92baac1f7053144c60bd82ff052141be7d881b51da93f6e7678fa9036a41e27b5d13308f611fc8984ecd9dae3ecc0da90a49d573b347558fe29d9b067c0cd8f069d533aa47664f6983fa0c1a77fcf6908f23daa766d06f1f4e06d47664ea99dfe3f6c0d18ea8aea714a4ba8c0b50321390e7978f49036a3a5a716ce551c5a06d4721574f83463a9ab92c2192e495d362f38690a51f21f49479294ae3b177c217c6dd2e39107e20f842f0cb15ad62ca86f304325ad2ba5c85b0d2554de32e9536ae9319742f795352e8f21043485745a6ca049408b830aae8718f4ba0c64b08655cfe1ff83c2ae7b19ec34850778df2175a782cf0520ee066c7f0571d8cde47ecb8e85baae7701944038444ae731b642ff9656ae6f1b9c265870aae6b0644b99c15102315cc62f79138ae5f01541e98030a72f13cc2599396ae5b10fc2184861907a218289cc5e7191144ce89c8f6d08fa44cab95c45f0a050ec61d8846cae53188c2dd5589ab12188c8fd5727ae36020c20082050b755c9637286770bce17249c08708ae4710c421c804325195c86014846cae3f21f4947836cae3b07ec8f7571b8b825624102571987f61892b8bc2c50cda1a9ab7bc25d05aa08643e5c325054e496c3e5532b8d061a949958d06ad9f43341398e7aaa771ae4a9d552baa565b3cb7b57159b22216c2d4826d0d215c4e2ef8690ae234d4c0608097812e4a52b87c1951e155c36aae812b028a0c2ab85c6630b515c262929707ae0a506c288851308d61054018570588d2104c2875703881e02d4339843aae0300c402a96d0875f00bc1d796d0adff0b649ad521788a2485ab7ec11503155beeb7d86d50a1d5bee289850f0d7e11a418481f728355be639992d525b95bde2f794ada95a4aeab7ad50d26b6081ab79c2530c49) (ReplayFast.packedGroup 6 0x14fca3b42c1858231466288bdc99072234443886f25523cca628c37d07022b925e2c37b16452f061c58b92969b479c3ad945106a92ad64338b4d00cd0b061608bdc94374efc43d486b86ea4ea2160c2c110d5283e334985a8583372c5e28703141e130cb3486e90582378c8c184cb18a63154ab78a1d113611bc43742c1956a1a0c50d866d058a6174b8b839d2ec61a8c0e281c9080a0b042ef85fd010a28344ed85932fa12ad6b348a1b058a0e7438184c32306132c58693e71dd2314250dc70309866214bf19182941f372c5e28bc11bba283c64185192e064f3c1fe910b08b1283e50787011bba62146f186e908c62ae455e956f0cbe619450e889b11322ad4421886f0eb611bcc25985723061c1c36e84a50bbe47da507cddd0dd2482c8a883711436283c641c5272309287633c93c0941f378c50e8c83141e28445ba952b2d8e31f250ed29b1136210c437984908de28545098b770e0e5b1cae14a1b8e06286c50e8c87190a2de42f391892d8e186a905d88515722af455b956f0cbe226cc24929c9bbb377434187012f22482c33682c530ba5c5c1ce9763241a1a8a905d88515253776c4284631bba0b14c2e839d222607249f380bf114a2c025e0cdcb178a259c4b58bc70dc6621453b915106e22cfc5e08dcb178e2f14c428a7722a20dc459f8de50dc6118c39592a324160b14c2e918517860e740c2870105f221ca6e5cbc5272a1c0cbf484c325da460cc428dcb09961a1455082c52e2e0e748899339161a4f9c45253958e065fa4aaa517f82b6547a6eecabd156e4a6c9e3889902b6479c4338a549b9762146e58ddd22fe149c38194ff0a8e4e528bfd8851b965fac2938703098645fc2658c5318a2197c2f38731111e4b840338b0ca91f151cc2b4ddd9572197c398888f25c2523c55b94ff0a56151c6ee548f8bce019c52a53958dfa1a1cbc8872b081e19ccb8193cf291e4bcc9ca4ddd8e06130c6ee8aa09b971464c308a93016a5c0c9e78dcb07fa116407480eb03220e6c898818ca4171b8c905929d167e0dc4a5d52a3858a146495698050c9a4a8c39f4bc58d620b54168896712d62cfcbed97e9178e45441b98a772a5a2f065e2952b2d8e2f02a96c2d52fb65fa45e3915106a640cc1b98a772a5a61740bc9184afb70b54b34c7032aab130cc298bacaa5b0b541688b3f0d6214649058bc30d064a8c39f868115c94a8e335872b113a22646c8875b308229dcbed9703016a198c951520b92d6259c94d889d113236443ad984114ee02d4b6388731782078c2f1970a90d72f746f1987f0dd25554c42886b2a5a117c28f920b30ea0dc450d8b792fba2af2a96c86b2aaa61fc3748c6d2cd254b463483710cf22da4c4593c090d75554c428de330fe1ba4c40845f0a3e21ac437882f111a473c295924f311a61f2c40d87f13ea27cc55598810cda0b14c2e8685073a1a8c353920d838a0724160920cb0ff55545c98bb708be147c4b589671bc6621453b915106e22cfcb638bc1277a223443794550dc62f0c9768bc6aaab61fcc478b9305a22cfc28f896b12ce1ac48c2915106e60d4c53b903325265b1c0bc887b178261741cf8bc5065a5552adcd5b906b9623e5fa82d5176d61be0c6815b10e95fe6975986f113618bc43757ddb0ea21bc50e888d277a5b1c6405669aff21ba45fa8c6d310a2aacb348b69065e0dc4aa88dc32f1959a6b3497dd0e62221c8e3873f0d022c42beec9f313ea198cbee56698cda0b144f989f50a324ab405a96c7300a195c4398c650e7e10ec0f186632cd22272bfcc2d52ff161f622f920b06e22ddc32f8731111a221ca2a92a930fa2dd2c46c45f310a623432f8731111a221c43794552552164cc3e8c7d156e283c50896c6b11b117c55c988d111a221ca2a92a930fa320ac46ca13142a4ef4b638c7eb10361fc3748bf518d2197cc408b69065e0dc4a9298119b866042c40d885155631a432f89f313ea622c398888f111a3644421988110de5f74bc9c5ef2f25622ec428aab13e627d4c4096c731063194c44c46f310f11d4a99588584b60dccc2092d506a954ce2f795332a69620e32f89f313ea1db4437886d1b22223443d984115565b1c63285ef2f8162064f989f50b26370c63283732d8e2aaac3fc2d517b961f622f94ff0a565502c3dd1e906b961e629e8504b0ef0864bc4450586fa0b5422f81652ed2141431c86351f0247d2c3ac86d10de226444694aab0e7476caa288869bbb0b54265845d0dd20df4a148ddd26f95da61be82d502ca5da2c38c6e310b961be39e980f9136603c44c57d188ba5f42c36c59d0c36389abdfc45d2f7d5e9e421880d09125e9c38357bd8ed6202443c97bcb0d70e3439f5869870a54fa985c45d09961dac985586790de20ac27e58658bde164c371889d11363644421979310dd618e901883eb0c3557c3259666b0b717f435151c982ca147c8e487e125ca20bc449985ab0bf152c3a8585d858a0e82c2dc7390c565caac2cc64d052d615e2939346b0ab19a48fd54aba9561cc2c29c4cb230561461df83b2b09f08fca85566d8cda0a5a955d2f3058a4982158c37304b6199c15852a3a55621ca949d2930eb64a8cb95539587fa4e749ca53ad8dce132c22e88171086125c9d68dba9b9759b432f984d1b962234a928b549b971c0c2618b5506e20b446e5566d8e06130c5bb8c531642))) (q (ReplayFast.packedGroup 6 0x27ce63f8b1d0ea7197ca119452890f14145ee82d5090e1ba4634865f30660b041bc9885155627d44f996c718ca164c44b9889310514162438b7317ba1ba47c087530a0a14ec6094c458a7614123a9c70309860b541608379188a62142658121155653947fe82c50ea53e0634292490a56141460e466d8cda0b143519717080a02d4229917310e647941d24dc38a3e2106c3a86290c5e54c4398483b9b9614fc40b883a890f121c6e18b7310824bc2629c32f06e25494b7c888d0c6e5e3244bc65f0e624fd4447888d1b22210cbc94841912e197c381840f0a4e599c261884123de6132420c703081e149cb3384c32e060ed402193af087e47bc4ed8b0d2d8e19ec62785ef1081225e381840f0a4e599c2619703008619cc37482c116422854629845d099604847c096c50e96225a978cb730e06103c293966725e1498693092f2a84319e4b4e4dc385820de424386e90e06370c261942105aa621452a8aa11572117426581210cbe60bc5338f81278e1afc36a970d1ff93e0616a815b09e2219c68a8f80a8431c0c978c4c317d647be26581211ffa378609684f12f95370e231948f16e51a562f79714890f1a54243866d058a2dcc3428c678d460b1429380b5255a5c0c439825f2c692dce1c882c08d5b0dc43564a578a4e5fc234ac2c10e061a542434753aaba0e9234ac527058a19b420793af016a4ab4b8183fd10e6193412f83912f72080c0fe96d10c421a8a243c2c106f22f74549846d85aa6212160c2c1173d0c8631e8a568583319c16083210ea50d9632f873086430b0419093b918ce4f243648db308da4f8c17091d302d6121c34a82c127921b246d991d306ca05e41cf832d2f0220b21b2d277058619cc05a93c90d9236cc1b2864b14af53bc21d83fd08b10d961308364929301ac08c46958a3e52bc5b48b11284231a2243c2610d0e152cbeb8041251511b616092cd064311b419082c10e06121c34a866f27c60da41b3864d04ce1b0436482e123dd1a560ad846d0642319c34a845f0a3e4a4c426894914ae197c398888d110e4aa4bd5972b0a5618d4a7f945d30ee2dd252bcb77157261cc1ba83871b85252622f8ad714aa476cc3988870c6a4aa4b954695aaa20c845b48aab16220cbc8ed8375070e6042243d55108da0c841608c670dd2121c1b483670c8a193432b82cd0d921a543aa852b08be295c6419828890f056c63384870a5653fc52b9829111e223444392e110864aa44a4845f2e5618d4a2e8ad716ea5bb45b9494996d225246344a578a3e5ca46344487ab16121cc14888d110e210c95497ab16d22526b748c64890f1ba428f951916d2319419781eb2a6d11b61608c672ae65a1ca3c816f0a950c8624382c12fda50340ad89491bc20b64c0a81672162099c32b864518ce4f8c374955508be2c0428f92930f62213443d92f109e20c840be93df065a5cdc38489db2e390c8616082d918ce1ba4381846d244208a452b91c5111a0e1c190446d88da008c1df83af085e10cc2029588a5e30b64c0a90b104ce19349f186ff2fae511452b92f1142a0e1c4345555b02a27d45558c691622197c018842f056619ec1df85df2502553c28c832d087605ec185448785825fb4a06815b129237849f1955502fa05ec16093e302b62524aaa810d2162195c328864518ce541c21d83fd076a0f0c1d593c50dfe121a8fbc24f2481121e8fb86e90d2a147cc1493a3090d55569ef91fd067e081a34acc690d2a2c426f0c2c12fda319cab996870a950c866f08fe9064243ba4a4c2c12162193463386e90d721b746d987550a56570cac586570c8a555434ac67b155631944a482b30bde5d2494084790a321a52ae1d5551621562e63495558a3e60f4c14552b80f20b2a8f7d7cf2eea47ba8b9c341067e4bdc04284530d4d319ea9586e918ce117c28f82c12aaa2de416793f519020cbc9f18b232b16056c0b581672526607443d8387077e46148b9870b02fa11f47be558b8cde4f8c8e9836906ce099c36082e12eea60729fac59327ea4ef2aaac51f08be13e49dc940d157a056c8e288872552600427f51efa3de5e44018552b98ce500637497f6a5e32844484c219121147be33797cf2e4e5dd4036803098cf1ba416093e325e2554463689f513e6319c5b4832f16220e24a9691511bc6226c1ba884328ba2aac38584712792474c8b982e102d647ba633c9f313ea1ba416082d9281a42c436e8b1102d6059ca96889d11364b8440b8dcb188a396421787010bbe019c63352f1858255446368c65280254ac97882d918d22da41c596dca8ff51fc4464a5791962adc52b842ea8031c0c26182c12aa231b46328c4523ee164c265940116d20cbcaa288792e6d5006622940d162213c41c49400aaa30b040b783670daa4f32a96c38930154bc616086d5279a19ac16082d9059a1ba46328b690b260cbc978866318ce178c9ae888110f636443ad886d0b4e11d439852f185824f8c36486832f220b8436a86d30e5a4f344f992f10cb2562c133972eaa574f8c37491d906ce1934133816f02ce31b44f98c6516220e2c340873f113a4b84b768c670e025f5aa28c4cb2f7950861979724a72b1b8cc3c52a388c65082356c32f06fe0b5437195510d5a5e32906c37f05aa143c28a852b02b661ec3a0520bb0ca4aea8fbc45f08ba3112799c89b0e8937763fb96249b97) (q (ReplayFast.packedGroup 6 0x4ffc55990af310a0c1c1bc811725ee0e6a9ffc0b5245621ca9cac46f1b9e4c862b981cb05aa0d3c1be98852fc62aca987c6e908be4c3a6e7c51f08be11d6374850288df15cc6e78c790cbe2824503846f0b2631cc990888724064e52237c5731b9e31e432f8a09140e1ba416a942f295611bc23a953318e64c8444688871086480c385832f16e24ffca5453219412281ca929841264152ae32f8a09140e21b43b5887b107e221cc01952530824c8463954a9ad8e2acaa17c5731b9e31e432f8731110e480c37482d5112e31cc5048a07272b4ffc629932195665b1c5b84dcf8dd2117c6e782c1261f146c28147ed8fda1e14088450386fa140a975d2eb1915373e2948dcea5570b549904dcf8a3e4aac16a845f0dd2373a955c51f2556117c2b986e905aa0dc41b992eb0cbe1cc4446888710de4aa431a81652e554bae5218a3f17165b1c5644dcf9b9e1dac4438734a557147c16a86e90ae630dc22f93f4a41b1dac43d88092f7649ba8f9c5932952555a63fc5452a95295e12e8354918f134c2b546ad8cf21a3a2b9c8c70a4e1ba41bf88c70a32499c2b992eb06e25f74356920d0c5a196c31386630e7e21d444d815b14ae4e5436e84d32f4e1c1c08685df23f610b40c481bf0a6e47ca52bd7cd1559231e35686e9118e103c290837f05aa295a463c5732fba1ab42aa837f0dd24aac337942f0dba5f3ca8c9267241a18b431388750e7e056c44d94ab118e134c98797a70e0e0cb408685df2a5e31fc0c754ab8d5a15cc37497dd241a189c3169812a41b0dfc906542fa5d60dc4bee9395af9a2992955c5732fba4aac31686270cc621d40b28aaca5571ba41bf86ad2fba15cc906d8111521295e420845b241a143c316981a8ae71ab41bf86e93016295c28c92670ae63eec2ef926e8ae7295c2938572a4cf21ec43c875b238e52aa2b9c2d506fe1ba452b85191082601497583710d5a02d4955952d2aaa226c44f8ded10861d74bfc8b6f058a21cc269845d255a48ac383864d0bbe499cb4b8219087e0cac0c98572a5575ef456a4a57a72a602cc0292eb06e21ab42aa86e90e0602d4b81804314ae3eec10196c7251621cc02980550c9a50bc26985212365295e20780b525560974aaa920d02b611ac0c78a57303b053408c52abae06010c395867115b2239c9555395b01660149758371272a19c405a8b530dba080cbe7887314025b1ac09c16510e9602e374837f0d5a604c331981d0a32602ac0ed8130d5a1ba4331837f303a4f3cb8183fd07865c142958521287d60761bf8663303a54b444c875b2a396076c088afeb0274e54c098527183d604e9ca86ad0dd2134c29082d506fe210422d80b5302650fc8ea856d0c5a189c0df986eb02714acc2b8c1eb02314bc28e943eb01714dca1f58058d5a0dfc2908a1caa7b02d40c741ef83de0bd2a9ccfbb2a7a54e2bfcc1652aa91ab69ca834f0d595f8e1c8985cafbb0dcc97557db8c9610eabe6c6e92f795f2e157832d2db95ef616a851b0a5e117cbfc579789e65d06335844f080e0ffcba08d7aab730d04adc54bb868238a2978c5190b214bae3748de2a4cf2d7cbac8b6c9bc70b541bf94bb0e66499c97846ad8d5a51ac3dc81cb0a4a0dfc16a86e90e065ef4be5832d2f720e4c2958de3230a4bac44d88432f2e21babe5c1cb0e7656e2bdec1cb0e765c9abdcd76902ae162abc9c6430c961a8abc6c07b00f20d32a98c52326925da42c586bf0daa54c2bc0c1cb073d5dd60e583a0aed3162cb57858cae5f0a0c14586589ed305d47b48084ae53072cb93c39107415c761c8839cad631a4434796b10e0d1ab63568bdaadbb072c1d247c5a49a0e92356c7c50d5a2d4ab34c0fb2e65599e22786a8ab171a0c2ec47c5ab1651acb33946b03960b541bf98850e761ba4adc8391065a0d0419f9085074261743e282af118e230446188c514a61c2c714868104ba135c26c917d0f9603541088cba8f8b0dfc43c91c70e7e18cc3e2566783960b541bf988515622c5c340825d10ea056c29497f0a9b71654a6d8066acc31814380868307a21752b12c5292b87113c2c647c586fe0b5443d887923ce471c3e2835d2f9a4baaadcc391073d562ea35837f0cbe1ba40e595b90bbe0dfc16a920b2b163eec60f55b9a576227442d8679295a1a4419682af0749275e4eb89d9188e5b1c54f558b86fe0b54c428a90ab13056caaac6812cc120ee1c5883aaaa302b42088438a91f19bc946948f006154c61a081510615523e1df8432a8d70b045cf52938eb64a4c1a98734a8470cbca3552f3b0465f8296ec32f18a618b4314981325b94bc6a5d93a89b87117c6e15267910e18cc90192668f5f179c10c87aea547043418351f584b20acc13d51e58b3a4a8a507c53d28b5121e3418a0f0bfa1c049268d068583479424382c1071e30c28f2d40123c947be50e8c68a3cb121c1608c1d071e45ce0b78f81881e149cb394949803e252266bc6850cd9140e16a81652ed2140cadc4c7f815a10ba633c2c5255a19343364b73820604b24f9c66b058a19b463345058a0a0d523a9c37327fe141696a8738890f121c22f850517ba0b5416086e906f2147c3a993f513e60de45b98397058602fc63f865f0e622234641886f1ab6068c66b4c7f94262854b63984696e702d4956829104ae080cc23865f284647d23a9c51f05aa621455c875314a9) (ReplayFast.packedGroup 6 0xb041e8845d0dd20b546a983d113c6275c23a8519077a1c0c16a81cb15a655dc2a1985702b64eccb1297690daa1b1c03f807300d61d443a6822722660de432681e1310a18dc2ca8b568c6f132c22e89d70dd20b54be886b70c6e4b940fc886714952b4e23a851f13ae2d4a1e8c9e313ae11d41de851f25ba1ba416a8b5f0396150c9d993492c4a2d8c569845b07a22d924f1c9e308ba1ba416a8c771aa70cbcb9b887b0eb621b4314952498ef275c5bdc57316b9278e4eb83bd0ae64b745b349d793ae0b06160852108e9275e38183bd08ea146463b852b13ae132c22e83bd0dd20b545bd49d785aa0ef423a89e3069e1c0c28c81cb18ee4c942a1851f0e5227641be9885153e275c63396c72bb602d433997531892063408a85ef02e661b404e4c7783961634bb497b92c4a114403f8f6b18b70b2c1d249e388ea278c9ca4b7b8242316a4f1c573077a11d463b834f0e06072c28c8b7b264a278c0e582d5069e27c41be988515525c0c9e78f6b07fa485c1c892c929c531de23a851f077a15cc37482d527a631342658c77264231e263bc51f140e2824a5594151bae31cc1b994a898b751dc40a886d1c264fa46904b7b839654c24f1c1210e06072c22e83bd0dd20b54a988de10a5634849be947688eb2dec4f1845b08ea0ef438189e905822df626184d326752dee4f1845d08be0ef46084b6ba456595a4f7c1db045127a62a198568c6f27bc31b49e784920e924f1c3bd0dd21c0c4f489e70c521cc4446880d102e210cbc184810e161c1c1f683330662278c44b8e131c36130c2c185810aaa2daa4f1c6e90c521cc444688430e160cc4199870707da165423a83bd0e06384c70d84c30aea160c2c085552766356c70289e32cbd279e4f48c770dd20b5423a83bd10de21b43b587dd111a205443d88090e621c2c38384830c5a177c5be82c1261621bc44687310cbe196c8e293f513ce1a1435182c529222dec5314b7d821a0cb416a81cb073e0de41ae815b0a52062a5b5cd5b2cbe38124f4c2d50dd20ef423a84c70996134ca358b6b27ea21bc436888d10f61cd48e2873106e2197c0e589e70d0a35ec2ef8709065a0e9434f934c93cf31644f489e7154a5b1c5b24b7b8cd2354a4f7c5e70bc62df231bcb7b23e62e0a23ac573077a11d422e93d308b618dc16a98570a4e0df4c428aa9279e113c2a844758c6e19ac1de86e90e060b5497589ef18b61554261930f08ea149c705447598ee15cc23a86290c6a54744468887101a210c95497bf25a64ffa23ac5730dd20b54a2886dd08ea2dc2987c63725d627bc62d930f0a4e4dd2987c5730dd20b549fa930f18e54dd638183bd0aaa130c37482d51c17382c4368815261714d4a144c5b877a1ba438182d528d6113c29481cb236646ac70d90a72e8213cc06a97d1261604e40ab814b03860fc401b913f20021e4c19880490ecd27be2b983bd0c6e4bac16a86e913de27c49fa8c7718b62d9cb6391c315514bae26384d328d648362278c538a524dd231bc573077a314c9e986370582134c38184c32675354e36e84d310da4832629c703077a18dc26182c10ae61ba416a8c5310de22349fa92ea98a7134c7094897809a012424d475386fa0d7231bc1cb285e14941de85730dd20b546f0863708ba318c4f789f10cbe225c3a98c5318b62aa4b638b668c6f15cc37482d527ea4bac446888710de480c31b8d531a32526e16a837d03260d729ffc6dd16e14bae3988735238a197c1b892eaa7a7117c22e8c4c96d714a470d4aaf96d64ef21dec3bd2fd62aba4f9c2c5255a19344f952dd86e24b729cac521058149860e295b8a3bb5d8c395852724c1470e33387529b9f17f42de4cd788f23e0a5b5c5e327292c5603e93d2955f0ef455782c1069e14841be852707224612557c7b90779140e1bd8ada877b0b541de86ff1b9e140c63f82c109a6148463b8db306f2621463f82c12a9614ac29086850dd219ac50093bd155e2a4416280b50522080c5a94aaf93f627e45b58cd715592806269888d1122210c3ae926f238615aa281c3bd1b9e1bfc16a85030a321484a35854503964ecc3a687510b1a162c31e864d0cea0de421f840309c66214500865f27fe2c544fe8aaf2db6576c5b64a01940227fc55892c923b95056c4391f2a7ff179cc2488650d1d140e1de8dcf0dfe1ba416a85030582134c63b93ff0cbe225c398888f111a221c92d8ded1086480c93785df0bce526c34385d7041e54b41bd825d0cf65054433552daf0e1d4c529549b85aa2c546378b6d06f63eecc428aaea7ff373c6115395a6d249ba9c0d3bd2ab65bb2923c6e90bce61dc9c0926e8d4b02d41484503877a373c37f86e905aa15149d992490ea2193433a8379310a140c32f88970e62223c44692e110b6210c35285e730ee5aac5898a532a722b52352c65f155e31bc629953916d9140e16a988514022c5c55896cd2bb62dba156c75f055912e639486ff0dae1314923814b097111be28f850287a3179ca6d43bda72a0b0429093950582134c2b9846f1b9e282450382d518ee2dc4335837d310a2acc16280b52d8e4ab443983d10c9a195c0fe81c9038a021422683bd0d4a58c421b4c778dd20cbc1b8949b0e150f469ca82c109a615cc2378dcf1412281c37482d518e64ef4446884324de1c2c2ef85e3065a0cbc63b8b710d061c04bac85d507a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb61dd946b1402151429581c10d0e1b7460a86b926aa4eb4315888d0e61102e1dd946b1402150c2a2852b03821a1c36e87ed069e28041dd946b0a86151429581c10d0e1b7435e86bb0d72147c62393ad111a610420547ed869e1af435d86b90fda0594a23882b105e4eb444891c513c62a8a3f6c34f0d7a1aec35c8c47275a22348e2840b93c62ab21ddc6dd0382280450d83bb08161fc43f648038cbe54723f6c8030fd91fc62058a010a42155436d854716f91fb629584d30a421a1c35c8bf70a8e2fb49d68839111a15ac8e2843f29e62a1a205c3bb14361b7435f985729650eee50081c12766134c172852b2ace102c44392a90775102e36e81c11402286c29584d30a42474441b856b087e559c22f868705ca54748e291cf0cbe20ac406848302721fc41608bcb2e2e29e21ddc52108be47448e797ab09fa20dc446840b0ad62034240848307d203cc09c87ed0775286ea968a018dba30da1aed22b03fa5c6216bc4d3111a221c406884324060d7435a86b105ae120c937984f0e150d661ac9840936f1a6c32c4971abb648d214ec52b30ad084e33f86e50b2a147c22f865f0bce54c4a9987312502286c025821309b2223c446829d25c2216c31d880d1086171c347840b2f063774b5847af82ea0e6a244c037007612220e0c1c10dc65fdc4b886dd183e1afc9e641c19606070436e8c8912e22f3c10c8a31145e1b043d78ac3273e31cc28f953118ce322a3d7c97103821b74360826b0cce26dc63987af001a08a49f388772a1a05d41d249b783821b7464486e512e22f3c5188a2f1606588c0b796eb274a14aca0e946b0a321914326951d248e28023d7cb030cce070436e8c8912e226dc5e7821906f230cca0e86450c9a31bca3581cb04321b745188a2f0d7a1aec3d78e9919165a0c5ab4c6f8a3e1b94a8e92470a6228065008c8a9867147c333815b21fa14a4a358abfaa3a14c4c1e49b792e2070458186dd27c62afc11489b7179e301610c838721e526de581897127c608a455f89b712e22afc37286dd2fda5fdc5dc4abf92e2070458186dd19121b8c340838d27722afc39f88990eb64714bf6851f18dd25c636e953912e21b745ef49b787123ba24b8c6dd12e20704a5d497196060b04602950f0dba0e0c94d88990eb661044b8946b0a42134ca9989b692e3072c4b7897114f20e8415f8f6b242e53ca602c6dd29661b745ef86dd1606070460294bb07064dda602c51f08be322460286e30d020e0c42092930e7d26de54a89b71372319c619550f83820e42a3bd5db13c54dde3728dc325364a4e949889883831b7435c81c10e9e0e3c5d082c117bd07060e0946b0dba1934a8785430e9642c49bb851f29654dde326950f0e9642c40e0946b0a8a14ac34286dd17962e8432f937728ed543e36e86850c962c0c35f93ed1796543ca9c953104322e82a87c5190a3e143ca59cbf710070b045dc466d8ada15ac09f80d52c11070636e81c10582200c5e486e5069e14845e5896f12e21a14a5991c50cda29e2a59c6b90d0a1d34295947d8a4219ac500480383820b0426985210dba54cc5e441c189a614840e088032a6651f45f0480389a6148436e86b9100651f636e86b9071e42c46d993b90c9a60a43aa88910a5651f2401c4d30a42200c2958b9525ae15b45fb88390a8e205ca3b41c189a614842aa86dd0db61afc0e094b32a5a2fdc2a384c3236614249e354b38d7252cca9993dd17c152ce36e86b910064f761c790b10c9a1d52401d24b180d070629884d30a420b9436091d1106e4cc406a81c10fe2221c40192a92a665eac5f0815b27b91fc622f8521296647148e7837710561f9c406877f0fe2120c240811107d2543a401c45f111a221c40692a9090247341f484470816200ab11c6c10d7e05bc94a86570a2d587e29480b50ce618daadcc6852a914be635f86b90a864be4aa45477858251dc5f6555b8a46477a949c51f25252c0e36e8b02aaab221c8e383850e8154e65e482c117c154ce372865f0bce558a5e5cc0705822f2aa98c65f2f12556c398552d871e4f92a39c89d113636444219472a9d319742f79490a9772f3c1608c08a95719ec58554a98f361fa2a48c6912e92219423c88432aad16e636c86850dee16e2419c8330bf551ce3719802a8c3068479353b58a42134c37193b4a8a30fe41ec542f8a6a51ca9c5c2c525594ba6162966c8b7319a4306961f133616e435092e90e3d4a1604e975a905320a49428743105e189c9c55429812a05caa0ad07b032a4ffe06c8f0aa7a71014b1153cf9e56066c80253958a664df6376885ca6eb14bc8eb533b859e21b2992c7432643474444c53158486076c92a4a1b8cbe147c50d8dbaa61f04ac09286fb28694c2e88f8f6708fa445a96ec2e106d94b4e22f8480a4c32aa43dc8ab2a45f5c2c47693bc8b1319ac2c451f38b3661b28f2c3ed2f5944ce395922e9c371cac8f24e138cca5182705c40729d10ef619f83bc9c0b1994a3081eb2629356e33586a29aa7178c6454c778a8618f43218b63aa921b1c2874b57874a1a9c19f94ba95a7117c28f8c830e7218a4315886f10564732237c45f08dd278e0e58529016a19ccba9818d01f65fba35bc6fd2fa518de2278439086253bc20696311af5162622786a688eb072c22792612f2e16421e8c44f0a5258942c481c72f2d0ef612683068583) (q (ReplayFast.packedGroup 6 0xc140e087b91ed20ed433185a71b2222046dd8c610dca4bac3834f698cd6113c291c40f0a4610ca622cc0117f5305632b843290ef0eec620429d83820c142f783bb1882378c622829d0776309c18286e90382198c2f185df07761b0435e86b928d611d422f851f058254744468887101a210c95484830e1604341968c3d17ce1a0c6838c1510ed378e1dd8ba8988b177c6f18c4507760c140e085ef18813056b7f8c1524f5378e0e083050bc60eec61e429d860a07041dd85e3187a0eec18281c10bde1ae42ef829d0baa1a0c35f8ddc853b0c140e085ef07761afc14e8ddda79a1b7660682c117a90a7636e83f5081e19ac9a5843f089e070433183050d7e51ac23a85212a3a22443ae829d0ad531ce33185ef0cf6126c15994909027103c43d88790eb6204c9de85190a1e14aca1381211732260c4bf957e98df4da43994bab8a42134c55d888d101a1224448875d1086223c6c8866324de169cb85870f0d5e1ba41dc8237090619b4003950a893717bc33d82b325010f1624d85df078a1ada1ddc3050d7e0eec2958bab0a6e4d24a354c6b973a15cc5ed4bab877614f45d54c018a3e4ef25d5cb9d15fe0c141dd853728d6070433186e32542227444d88991b224b84421875b2dda4ef4a3997c118d630824afc27f019e09e2481c5f3046e5c2a3a0c3b5293111d6269946a87770c140e083bb0cc61b8c2f192cb113a226c44c8d9110861d6cbe093bc87770c1423a83bb28d61afc6378c0118de070418286e317561d04331943f113a364444d88432f82177ca398475077651ac4af87b90d7e31144818bee92bf0c1437187411136210c40b81c10cc650fca39851923ae11d42c986b912bd31be18286e3077651ac8eb8bab0382198ca1f874128e6227444d884318423644be08c6b8bbe3114611495f89161174a1397372812257a622c6831af52eae18286e31756226c6354bab860a1b8c8eb8475077651ac0e086b918de22643ad93bd0a3251cc1c68c4517560e2c3dc8ae297570e2c4afcba50d065e449d68bab171e257c9d24c6f860a1b8c635c73d0d02311e1c58ade988b0e2c5734c0197c2240e292890296af1ee45f7490382de605ca0e447588ea0c14371890303811b6e09f81c3257e0cd223ac385060a0eeca35847516ae0c142b986e30382198ca1f874128e62e9223ac3050dc61d040e08663287e51cc28c837323ae15cc1dd946b174a0c142b98a75069e1cec36d8474940319cc2194903aaaa4d121ddc5211802280418284d30dc60704172866315764dd4a1f91d5111a0de41c6880d10865fb4244926f0e16240c1dd4c438dc661c4a4b9556980330040e04a0183822804600d45f11321d6c55d4a01940222643ad8c0094030c143718741070a2e324e3c38517950c1618281c10cc62804a8e8887238e1b6c4e38a010a6e0c12619c7b70e8530060e08abb8cc654724b8c4c929110c1636d830512e128661b98de2860b1b6c1828c2f0db61afc50c852b269214f46124a198db6271e5848681241e2e9a182c8990eb6070436d93bd0a32271c50c8a170a3e31ac9d283051802610455d49c7838222643ad93bd0a3e1b6c4e38c2488eb1ee423a4c1f8a3e47344179468982b056c204972a97971d0c3a0863325b12df623e8f7096af1b74b0f4b13871e36ca581c44f26992b0637a8c44955b11742648480954714940e5858c950f17849404a798d7a1aec41c9476938f22643ad86db1396271cb758be530820c1454d4a318dda6032517c6790e85280636d897192e21afc5008c2f13d2309428f89cb0d7a1aec517838f17ca2e9c8e19477153528be36d86b912e2280461786bf13d230943a8874f25da15143268c3b183242c43788be508de2e9a50dc259056659da110c221285d28060e089710db61b0435c89cb138e14849de88872552480c5008a1b17ca42c41b3864d02b61d5429597ab2afe309250dc1c10db614849de88872552286c612845f0a62550250dc6db0a42271c4e58305174e470c54d4a018a421afc1c78be516122e9c433940302b64f1c61249e388ba13244f149fb84b60dccb7c49f98a4e152a4f1c2d502421bd49f849718db6310a39fd83d2a390c1605a86bf0d7a1aec35c9843278e53cc18283fd05f20d0439f48278a3e209a0e0c6db03821b7461a488b8dde5fda3f8c6ef1bc51146954920311150c1629380b529e6610c1fe845103220c1408b873fa5920a42228c1c503923da21ddc23f09a614842b583f10cd9070658183bb0dc61144a35937509a614840e086dd0d721a043f892670e7e49bc44e8899113e177c92d875b0eba54748e2862d0cb6197c29b856b087e4cac56094f318e11fc61c683ba88a30eec3718451110e471c581868130d51fb6bfb8b1288a3070436e86b90fda11443f886dd17be1b74160984114f11146be198431ed6112c228804307ea0f0c01195db010a177412385d48fdb1fc436e89710fda2fdcc208aac92e31fc41dd86e32fee1b744fd95db0d7a1aec4f147f187761b8c36e86c10fe24e7cbfb89f913f620e633989708fe31b7435f87ed279a307a3f6c51f238a2a521ddc1c114020eec9d9440b87f6093431243bb877651ac35c81c114021a1c36e854308161fb428f956517ed1fb62058a01077651ac2a185450a561ae40e086872f221b743f68c4717ee27e49d6888d238a1cc4556865b2469) (ReplayFast.packedGroup 6 0x55229a5c6170c320212995c463268d4be637d84f6a5d701ac03784eea40f1bfc2319206a5b317845f052b38d0e1bf4bc84e619cc242b28eac6032f3d16de1fc963b0b6d28fe1229254942b2f8c50a91d5216628fa903c05100aa13124e0c9c3138200c251fca3f0a6e30b28eaca1517c628fc521c53f182d28fe2958a43147e481a8e7c06717c1084e36c85ff042528565f1838f17c628540b791cea0fb157483e4a15942a14d460b4a15a56614ac5098a1523a94ace29592b2a57f0e14a2d91e9247d4ae6247849320094a8e18d821ca52703e4a0f526780aa5942930c18d303a063a923c0e301d6541a91ac38b071a2ba2903c16f251d47560b7971ea39f6064325955ea2c70524a365155a2aa3ddc23e916285af07dc16b51538cfe0a9a7bac24f059521ae333886a9ee30dfcbca4de38a865c226eec0bd2682501a6ddc1951e2135eea4383a287b30fdc1ec4c7385a21412630c6ed0a7e1d1220ac0f50e56193c20a97b08a2f1cacbdb851693f7199c4fd4c4d88be21ba622c59330753006056843a975716742cd8620816302c41484ba3a57e070a5b5c3732da52d5e1bf956e94f3197c39949af881e145a1d6c5dd0bae0eb4acd42a786f64aac10c9207054d225e126820690fb0b7c132836c8ff33f940cd8f0a8e1f0efc21d44978d0a5b02205c09300610f2e3959776878b03d4020803f06190c5607a82d9302a55aa182d317184d0b5e0fd90af0bba102c2eb429d8ac245e2109c6fd0d0e2dac2eb41c1a5aa295a07ac2e503820c1410986e708ba132c14e86630a3e30049fa888f111a364440688171086311424084830e161c1c1db80f50276178c22e853b092e1fe41e5429d862a084c14e86bf13d20c14a3581c105ca0b5a18ac87d03820c1410984cb053a11743738593078a223440b884310de0c545ce43c58382198c182951d0e1e51aa18ac6e70e161c1c18a83c490fb0c1410981c105ca21f4a3582d78a6a0b5a43ecc21060a084c37384cb0382178c383887b0eb61c3e4d889af0e1e29e45ed9841152119b653a8373172117ce7ba847f22a5122676a81b31f610c4e342854b0e990b5e22e86e70996198c55d852127ea223c44688911b22203440b88430eba31142448897093236ecb9b85f3062a19b2109c3050382084ca358abb111a210c23a82d70dd2555c1608c4d053a1ae4189854727ba60845f1431386260c140e0821328d62aec446884308ea0b5c374955705820a7435c8c2316262f6a16bc2d7171a0c4c626829d10fa151c5ce487d853a1ae49ee431383820c14109946b15762234172831285af0704182821328d62aec44682e505ae0c4e2988baa85af0c4c1c081c1060a084ca358abb189a0c4c14e82e505ae056c9798b9c84270a74626854527661ae49ee8c7f06260c140e08b571af60b0443e8213174521f643e83051af60b040e08313189a0a7463f86b90a8a4f749d98b5718c2258c4b28c7314f229d26bdc1c1060a0c4c626829d18fe1ae42a293dd27662d5c3a686750d7e2f841098d7b13d22e426bdc6e527025c94be594e896af2e941608b5705822f845fc851f2701318637286e91775313638786af06092abe7818fdd033641ca357cbd905822e6a189c29d060a1ae41898db30d5e2b84160838f15dd1abe14e86b924960c140e086af0dd22b7a357cc7f28d61a14295947d15750c4e5838313053a1abc35f8c4c8d5f0c140e085ef0d5d0c4e14e86b9060a2abca3581c11802223428f845f06261d342a28afc8627210cb3a8adf28aa54c4189935c955f0704600888d060a0a7417286b9155e59d4b728baa989b27a457f42d784ba148416b4c45877217c42d34c3d8d0a4ae25d5c51b09a6117c40684810772120c600956723a2221c09c883725524cc4a2380d501e604443c08805088e17bc5d54a6982ca513435a84fe9413078c3524a078ce65f52481cd912e1521f697c829c90ef0d8c43e481382de51e2387d52d0539136616286a887770b041b98a7c853b1c3c14e83bb060a070435f866309b25474600946b10ee378c16089030f72204c9e68bf29027204c6dd49038dd2198ca8e946b180228245038c4510722acc6398b1a90ef0eec18286bf1bba31e226cc30509b21ba46f144d98382198c14e888f1b22169c1dc970b00720c14446884310b60eecbe087070e1249bc26c890310ee30f4940868f01ae11144e88a68987b30f443bc70f10ed30f61dd94aa955f1b942908aae8feb0c1c3a0c1d704d11c3e182870f0e820ed47b481c1053a1aba3a0c29d060a07043a0946b0cc6529ca8e47418e1e113c3dc84f9053a0eec18281c10d7e198c2d387f51b22223444093451b764f34a798bf306e64982387c70f0cae1934335829d07760c140e087411412198c61e85a70fea364444688812a3a4ef46dd946b0a3231342278d7b08721624059966509c6071c5814c3d8e1e195c335829d060a07041da86af089e52623a0c70f0cae19ac14e83050382198c3578c01089e223c6c887410b4d1c3e335829d07760c140e086c10d7e1af435d86b90e1e309c600888f111a221c9708843255236ec60d8c612e565eac20486310a5619643418c3d0dca5582630c15b02ca4a545f3470f8d7a0a7418281c122661a0c63086af88ea51ac331951d0a42223c4468d91101a210cb85926f0e1e078c357832d2546120a630c29d0776))) (q (ReplayFast.packedGroup 6 0xbc46ca42a783d20d3cb8e86bd0d8a07a44f8871f0e42101c524825d069e1674369859b055e4b3c162967706122b0c33f8cd3054d2b0e2cd859d19122b1c4a88b8693e316744f8859d0b4208a46ca4a498b3a16841148d950d8a1af40f485df0e3e16744f8c2c119190bc65f0821915f507a60f48e271b0607a432386510b3618fc2ce8dc91c0a0bc43518d53191e2f541a182192b8e358414989f085e338146e4832d0ca21b4c2ce82af0726476452482f1191e2f5460688df8de619fc1bd96f685e3093c5618157069a1b4c328839323b20abc31f81e9065a191c2cd86a1058a0b24019840325ee4bfc46f966505e129261278ac302ae07a432386d30b3618fc2ce86bd068660546a986a10592100c97b8a4925fd38166e48ac302ae07a432386d30c7e1af4702824f22720d0cc0a8d530d420b242018927010944e61278ac302ae0d3459a863f158607a432386a1059200cc2018927242138166e4863f03d2191c3518b349b931a2c6489139068637242d0859b0692082432886d30b3a38141c991d91bb20dc496c8c089c0b194431f8293294e38141ba8d98a70b3654b728de49c0b0acca534c918b3616745988b350bc22caa561c1e90d8a1af438e8ac31c0932366488bd704322cda561c5a10b3607a431f86470d460b1c16282070da619441c991d90d7a1a84362871d1af2389c5618dd904e632cc6468427134d38166a98e269c0757c467b4dc59b8a37ba6cfcd9f1a99354e89c859b0b3a30fc6a98c8e9bd337a41f983f11bf937a6a518e109b8b380c2e28d8a9b3f350c2e28d589ad735ac7134d838b3a1684aca4c8da9763232410c493104135b66f485a51ad935ae6ca85c51bf128ee4c18a3b0432249a673c5a51ae1269e7138deb0b4a35e2441cd4b1ab11f2e6738d9e88af11f467c41e983d21f2c1a195b70b36167422b935f2b4e194431f82931106269a4f8cc8b29122e2a441c077063f1944369956083d3115cad3950f04a6567496087cb068656dc6b5859b0b3a4d7c9c2840507be220c2aa871b0e06168411286510da60e4c1cc91d913e20c7c6c68d8b1b0e35846c18d431b0201340a080d51b3607a4281c50316a107a61b88c0903d232ea6cdcb4306e22e6218fc6d30ca247642cd859d00960c7c5e78bd316862e6432e82d106e2359c6e3822d1b350c7e2cd859d1b8a322410a865f063d371632e8dc5042a0c7a6e2c6d30ca247642ce8b8717c20dc46e2837b16610c7e0258555063e37bc6f88d4d0282597a18fc2190da619448ec831f15f60dc456d431f8096371418f8d9a93e3166c2ce8c8f1482322c5ea8b8b166630341b886631b02371c10a8d9a88af1f2c31f845713a60d2c164951a88af1f2c30b871b0b3a168412982252966115c2ce8051130628ec49395bf043227c46c68d030926361a22bc7cb0696220c323863f0d4e115ca8d48838f961c6c2ce85a104a608942cd8e0506860d2cadb96c12d6210149af96d311065be46f248838b362cac49188831af15be62cd859d080a4d7c34f96e5853e3692b69c59d0b42094c1128d94ad831b4c2cd859d190a32045918bc716f208646c18d6106f607ac60193c9157938163e585df065a19442cd863f06860e4cadb82932d825b4c6408bc716f22af416783751c095b4e3e583432b6e0e541a5871b0b3a168412982250b365b4cad88d951af2101410c935f1656248c44156d38b362f3c3e586510c7e0d0c1c995b716860a4c6bc81eb14f95b062cd859d19122e1c99a8ac6ad631f2c1a195b70e361944369863f2b620e648ec8293134f334c6ec488395b6249c0f595711106296a1ddcacb07762a323e5c59d0b36186c12994270c42101c19686470ca21b4c31f97170d4e0abc1cc83932b6247649a68c2f157a32146018b23178e1b9416a825b0cfe08641bd87ca92a3384cc31953e85e3254417889a6ad2f101cab2568584a6509aab2c25117552b0e2cd859d2aca2b0ab3bc59b0b425242b36cd4504da3522669ccd32ccb0dd41b98b50acaf191c31f86a6a8ff56cc294947eaca3248c493968498df31bc3844cbd99fa32f40cd8d26ac7716742d082c7044958ce36286bd0e41589634f83a4ac4735fc2e28db09b0b35842d28d84ac3f14242a755eb8a4e52aaab5c70524a5559656585e3158d292651d85e314915586b4292949a97352c6a04dc98b3616746e4555f85da542aaaac6d30d7a0c2aaa4c039046e32ea600c64f0c7e3002a55c5a10b3e52aaaa0c2ed1ae154e633d8677166137265c085e1170d366e6e48dcd0aaa16446a4851901aa050439c8821111a1234bb74ce799ce11f46cd55319af236941378cb2aa5b091c111550f8b361674a74c07d00f6187aa59c59d0b3e58ca89cc59d227152aea0d8f56a94f166c2ce97a0a27344e42f785e1192144e62cd859d22723232a4cc68d1b4952461248206a91307ac564533583d635e2178c2d104b607ac483933505e151fe327863f07fa10e2055d52f01564a0aa3ec5e323e551de3908407259d51ce08095eaa8d3101c30f544d85d60bb48635445962a50be2018458a84f10145d5541f8c8a1934351540981ea6054a2254078a8a1d42a01c4031c5213da97ec40325f94fd6a358c2e8f531ea43d853f1a14e46ac2b091b8a75b429c8d9856923554e0633885ff2d494dde2b38565234d4da623a870aa6bb51fc39c53558dee) (q (ReplayFast.packedGroup 6 0x166c1fa964d1bed02566f58bd30846025411185e5019a00d469a8de925b259346d840958446179406680350d8a1af43918d351bd62f4c2cd8c5f19e233cc1fa8df129ce1dc404a4cf18e0a333e2948c2e98bf088c2f280a10d8a1af43918d351bd62f4c2118de925b2317c382947f185d317e62f8df08447179469a8deb17a6108c6f4859b2b92333c67882231b6e317c1fa8df098bf08fc2f280cd006a37ac02694e70ee200d43b1877d0b361684ad98083014a2344004826b0222081caa042238bca37ac5e984232b92333c67880cd006a1b1435e87231a6a010c368859d0ad236d4382823f1a7237d46f794e70ee213246ff95b3199a01bc0419473044613046e28c5e9beb4b646f54d398bca37ac5e98423019a1674af49489011600d4b244ccf8bca033401a8d351bd62f4c211859b07ea05f4af4808b014a1dc466794e71be215a46f74ccf9bea08fcaf34095814a59640458ccf012a34e27aecc9f2b9632926fac23f047236d4ae58d6e8f4701443d14bd39bd6166c2cf963117a5371e1f28cba97a737ac9898bd29b5705040998d1697a717940df85910bca56ec323863f17a5361e026804b1b0d34c66988df297a7278461786a117a6389a69ac1411a2304fc6db4b859c2257bc6fb4ac79afe2b1c6d54b838b3a3d745c289f10bde2e0a671c0cf11a117962f28ce31ab933be129924099c7521466c4b858b3a2e147ae4cdf809e4bda54bc6c50c8e0e5c3a742b9845e09c415082b88bcb37ac2ce8ce30bca43b46a645e59bd64c4c6f58d7326d6526432786d10ca21b4c2cd859d25b237dc6778cdf030a05dc05a85151a6a371c94a8bdf0bca2f841b98a9697bf2a541b98bde8bcb00dc1f880cb008e17842f293c3026204f46888df1035e37d42be933499bf4b6466f8df6a9471dcc0514cdfa9320fc40658cdea9331674a44d0ed1bdd338e6f58ce329114dae0c0818326d552269898e069bff11ec6ff842d2cb232aaa3ec6c50b36167435e844f0b0e186c9af87209ba3166c2ce8dd0a8db0f94b4d531387fa56ca6e8c69f259d338e6718d5c9ae7166c2cf963099c74c4c6718dea9a6338342498d1a9a530dcc39c4ce3887e0f8c0658d7319bf1b4c9b581790ca24a5429381832dae166c2d0859f2b6658c40418d31040e34a466f8c9719d6338c1398a9102ca29fa698c6510da61af4aa692ad07320c2a694c037008e166c2d082071a5234c46538dcd1baa359c04780a5027a08e46654d298d7a1b4c1878651252a51dc67482ef1a5206b41ca8d689ae7193c32886d30b36168435e8177030a060494a8dd119ea4ebca5a859b0b42082ca3e8d72a62710fc6f58519262635749b581770302337ca3695b2a8fb0bbca3bcb4506e62982a36c3ff08f634e29c2c68b0c3d4dae327863f08714c4e2909312a66b12a42a553138a321b44327815b0a2a10fc32886d31bb24a54989851f17b54c4e0b28373183a52c454852d98b3a43b268ece272932381a248d3132b3d123e68e92d9091e124468852d99be2125468b527f828e51b2205c0510202102a89cc6c50da2014402a84c09c0b2f4c6174dc9809e4daa6d4c4031711360620184f497a7166c2ce95c48f4703e4941433b826a0c6c5e9833b0f461f5204ac04f01290f662ce859f07b1354e23a84dc881716842cf803d081534be04580cf014534ae0bc843a9a1b094c38d942699fb012c11987629923002c0514c8f8da61af418594b6991309cca4a4bd384620c6c10d4bcf8c8e18fcb1d952d0d4527c62f185e1187d07a64f88193032a32e2055c0ab03d22f3c1be838715f52f3e05583790ca21b4c8ec4b318d2249fc53c4ac78646342a4c1c6c50d7a1c7c3908151269507a659880ab06f216742d08229270a2baa055c0ab17a62b1c36286bd03d21c7c39084071306166c5e786510da618fc2ce83a502aa3234644861e991b191c31f86a701d2546a563cbd30b3602ac5e781e90c8e1944369863f0d7a2b1c35186a7284e32261268293061229f499a8b4297a702ac598c97f130607a436286d30b36168435e8b310e3e1c8456182510c2e0b141648085040e05441848ce916852cc635e859b03d21b4c2d08dd9158e0b141638a7d040e0dd41848b42958f16745e9859b179e51f45eb4ac38d8a166c2ce86bd28ee1c7a524c59d0b42090c1124a3b9476351a4f8ccff034e32fa04ac03f0b42167c04a80fb0061249e0b285310a3a4faa178c2d5054f096c28240ab854e0bc405581e90da61af44f88d0d124e4a4c1854927924e2b6a4f8c1e91b5216742d0831b13e1249e2ce85a1124e27c61148d80924f07a46d482e50b36168418d8d0d124e049403f814504125752493c2e503d236a42cd859d0b42167c07c95d52b6e08246ea80830b8a0f5c6e340ab81560a9c32886d315b60dc457d9651252902ae1538927015607a436983c5063e2bea3d7cd031a3e171468840ab8d7a07a43698309015659dc185834f13e20e443d749f183d21b4c35e830b252607a42ce86bd0da60c2490c8a49015605940f486d3078a0dccaf58ab281571af40f486d30612078c328863f13e202ac14b4a499a5633f418d8d2e81571b4c1e286bd015527c62cd859d055e0b145958b351922198ca9c89f0947756bc6a149f1ae8e5c2a178c59d16620a9e2ce85a10452365415382190b3a28e451d831e854f0a9c2ce85a10452) (ReplayFast.packedGroup 6 0x221c8e392a112525b844b74945807a01041309584926b1b8c38549158d06475246ac37324b90bc6178895885e719a44ff42f180860bc41798915126a30fc2b992a1133e2264670875b128a476cc2188d4926b0bcc48a803f007a4a8444c875b198a4ef455d8519179a284a438c03f00824c0446942f38dde24d4019891d0ae623c448e8073007a0104021807510e222c4670834d11c6476c1ba832f111a0bcc9fe49ff8082010c6e7493580660bc449a92a111321d6c4988cdf0cce4714a8e851924ae4fd249ad2a111321d6c3778073008601d417291db00660d3449a984311b124d644d8843007e010c197870b098e11d42928efe85e300f402082f113fe00cc6728901126a28149508573113226343ad887123b6230a672c8f70dde0e246e182cf126127fe17886ef122a27fc4a28389059e370a670c0f526310bc698e8cdf0cce33842b982f10a3e2812670c0f50dde00fc020981523fa0b34478898d0712370a66fc0f5007e00f40208cdd0ae647f445d8873133d337601e8041187e21cc46c4cb9859e32e2664c67907164f02663c03f007a072c2928190998b289436c8bd2938f480c8e38537138d00ce335803298af03d49d84a198dde2862476c0410086315a178c37f06e60bc2239cc0b11da4782179c7bf065e0b3c23982f308fa36b2661c16f12691e1e0248786998307ac9174cbf8bce287a637c2ef05da31ba65cc59310dd32de13890ba8e6f197c39b4a69a5a218e45344cb1835e069c7da4ca59db206ac7514c9ba0960bbc8334c99a01a52047d54c578db24f5243fc51b10fd2f4e33797ce97a3198c33388cc979b072c0c84bc992fe291c16089a4854f199c1534b8588ea54ca563c53f135528ee29e89b0933b2674b2c4099813203024b9c68d07e20aea4a0c0cb2ca51ebe37994da8e470cbc7e243c5994200141e2872319fe06140c08d1b08fe3372391c3c50e4632840c08d5c8e470f1465080050e4605dc0bf8ce108fe3552391c3c519421b44369810b0f5e28ec36886d302161c8c1e2803d0c9e061428a8941019603245c2858712e60f245248ac7034e34ea563c005076a1674a578c0125060154701847f000925ce0d38d2c9283061400287af196e11fc6684723878a25044b98ac7030a00143918cf308fe38325c2c1a71a6d1c8e002872308f233d2563cca1147707a46934973800a32840bb8d5108fa33824a0c3c501861b4436987af2682042a3e5cd510e4633823d7c03d0b42167c6e4472388fa00122c2c3b50f950f166508005076a326406783c50b0a351465881830f9516162c283c512760f6464c80c51942030c00283b50b3616741e4872314920e6467f8cbf1aa235646cf8d4d0926315c6a593412b960622391c58507920f1449d83d91932031465080c30d8a167435e87231492250456389731a2e347c68587af14752b1e36286bd0e462b1c6a3497394921b141e486bd0e4624ec1ec89732b7a166c2ce8bcd17a22ecc5e98b84958f16746a88d591b3e28ee3828bd092e7323c52486c507921af4391893b07b21674ade8bd117665284249848f194a33224a0ca4914762504691831b1b2925065248397158d24ee36286d1193613022c2cc9901a2381a1e2cc9901a2381c2c28c99019e0314061840319ca05541e28cc5009e1164a63893b002a02f249dc6470c7e4d2c35143c599ca161464c80c50bca0e644a083c914921ebc1e28cb919aa33242e28cc2878b2924369859b008200fc1e2897317a6588caea893a92e71b4c1e2803f0082364cad68dbd063624a24a0c3c908061b4c2cd859d14920e645e48cb9008200fc50f83c512e62504ad68005076a16946c28daf0636340265cc04f02aa100c49f8cdf29d52f26002859b0b3a32e466a8cc3198e0c6c4ba8bc912e6169449f8249198133966508d5c8b0b32846678005076a193c31f843b0b0a3572667c005076a3336327863f086d326e1fb95be993332646508c9d000a0ed4327863f199a34ac64d4ccd8186069c05f8c94996300141da8cab8c9e18fc21d4ca5809e00fc00283b50d8a193c368857f030657eca5584031949328665080cd018e325499c95d09943031c06c8cd897a700141da8d6d0b8a36122f2c59d0b3e59f21e4c4051ba1088e1d383c8812b0f8c3b4405f87ce1da2002cdeb2dae37ac6b98095000a017c70882331b06363202fcdeb17a610b400282230466333404a8deb17a6108c2f28ca11b1615a402f4ca19b06025202fc05f00b608ac2cd85a11b0633946508d772b8e081c172826b199d088e666800500be016c11580951bd62f4c21185e50b361684ae48cf71956571c10382e504d6088c6588ccfa99a586a666c005012a572c655cd831aed001670a8deb17a6108c2f281bf2b620012652c4c10a95325eb2e8762800b2f4c6f584231bd202546fa8c5f0bca05041968deb0846010cad9806f085a574464b876300ca250c40384451bde32acb138d37014a59640028ccd092651cc6894c97806e00e401a8f5d192d317e6c18d86844737ac2168bd2812b37ac5e98223012a317c2168cb098bf37ac5e98223012a1b1435e87230bca108c2168cad195632943828569199d088e328859b0c7e16742d0822b044608fc11c82331aca35fc8488206844708ac2ce85a11b7a08c41128d92812b088c2f28d351bd62f4c2118de9012a179406680351bd6)))) (q (q (ReplayFast.packedGroup 6 0x5c524c8c66f23b918de33586368643192c190498d81ea5c324c3c48b29c925fe37194ac92f703d4aa94977802a101c128893e92eb03c4088409581aa02524b7c96f210a42ac0dc8edc92df25bc8c381a11e5525be0d281a31e25259e3ad91e705a25494316835492c74b2ca2f897492b34004793819b214d254e80081a71e4d25360ca8eb2928f1c04bc845cbb0e2172ca9a49019202274a498c6b90d7e1302496c19b0add2406496890113120e14207967329e6056c1ac88be925b2404207816f2ce524a602a805108c61bec2604923828204fc385491d80aa0144231968e921f06840ce8eb49217158c84c490193a6153c51d89b3237214744d847b790061edc9ca4171802a09940b8430d81ea0c3247bc4a927d123c60a48125025612dca1a40178cd62454996859d0c924c9cab48017262a48ecabd46078c0e4b6a476c2711a5d23ae00a921091c700549e947fd83a61ff42f1821c91bb0fa401d80d5027e1d8a46cc035018a1d62469c151023203d4a8283ff09e658b438996b307560c0a466c03511771d9c45cc7712cb11d8603e807b0c451c3600a86c70e3a5a0412993b68d8709cc053465b819a589a2dec2a3054243ba282cef71dd60a7c78744718cc209641598278861303d418442f38192033c71d42f1807251ea03bc47527ea13245f8407585220a5c0eb820880e7005490b93ae80e3005404292fb04a21c7a020c01501d657dc97d871e807f19a430696a4807b005402886c28067147c90a972a803700a420895512b5210ea00cc0f507260c1c185824903b2081a00bc66b0d06113430286a0802b005407a8017059a605200bc0330cc6006400d801711d6097449182f1002e25fc00c803f06e600f445c4017802e0b0400c403d802a03d4c0a86c9007a0104bb1839300871d3c31e864d0531005e00d8019007e0cb400b80330cc60bc4523891d12f609741bd850506e6236466e976325c60e4c9768a348037006400a8017003603d417898150daa2f2428f8521008625644eb8cc71409010e4b189e912cd006600c80430066198c00d851f2a3a26346638990808700649de80328033006c4a9801713461ba447882f1134a00fc19680750032495401986630b26223c4468d9125c2210c43796ed17c25db42ef85a708e21c3201fd43b002900ce00d8033002a265c07a8bd280670054178807300e200fc01e80190082010c03a80770b7a00cc9eb92ff2ec649544b7830710e60abc1bd832d06865bcc512976d0cf60bcc50f40338b7a005402080430066196ca8088cd06e61d844b7465b802a03d432d8bd31199196e0198015263a0dcc2de801900ea495432d88631176234c3b0c7612555234e4b7866912ed22ee00a80f505e201cc038807500ee1a2c33d82b30d2222ec2ef92ff14525db4480465b8eb61cca2dec01501ea2f4c4854033802a0104021865b2a022f4200dcce10029005e98e801591a624c401f8041002e238c97680330b7a23b400a890f0cbe006c48e86e51f1e31bc86a45bd8082010c2df96e70b790056019801900ea234c47192ed044a23dc00a403391a6238c97680330032010c03a80770c3e188c46e96ef0c7a5c6a47bd189054a4402476c8d311c64bb400b80331202006c51a85e11451006e47188d30066006a00ac01500e202f4498803f00823b9474e82ef1e11238e47188d3071e005c47b893108ee261a471c8d3071e005c49888eb10e2254a00dc071007a010c03b90532dde18f4325843d087615dc22c40178066006400a80170036270246ec041008601d403b88ed0ce2188c2de48d385e2273a45ac657086d22c615996f090e3197cc1744778cbe0decb6d42f38de65bda019c033007a01044398073002e006403a8871128e23641ba9255069a25ec16782f3145207ac092933685e7247401f8041008619a417985bd146a177c379821929b6439423b8f5890e300f4020887300e601d4438834d125222d447182f1129a00f402088b111a624b41c783872d9d22c603a801924aa01cc00b912d21d60c6c0928fe490e301d403988b1069a27fc03a8073069a21c446e49ff807e00f400b8015198e072c1cf8189071e05ca46ec07300ee13dc23a9166916300f4020887305e222c446e492387021412458c2f106ea248c03980710032010403a807724aa25fc1a6832f217e43740f5821925fe0bcc51c4871916221c24acd46b142d251612e9152920332fc2f785e3146523262a283d4918742f47368273221922ee02080432f9e16fc32d9712916300fc02082e905d63d52438c03f0082430c1778f6e85e30bc4461887111620ac415988c912a522c643888c311e2286447548719186010c43888f111d622c416a86ef06fe370cc21890090e3230c178865f0082010c438895311720e0cb6d86731252540407a9815263a25bc166920b12f521c61788679007a01041c488c92d3a0abc14888bb0ae621c446c48c985e2197c33c803d00864a841c4889d143a216c28c972d0d25230e17889450cbe19e467088c3119223ac47186ef06ea0e2c9d448c985e21a2c4a28ce111860acc0388075059619e401f8041008623244ac8f65220e19bc2de847f133f177c94048c985e2251467088c30cf200f400b837512520e249e085190a3e330c93048c385e219e445888b9116a1bbc1c482cf1b864f044618cc70a4223224acc2f1293a) (q (ReplayFast.packedGroup 6 0x27de1c38381071a2e624f6cafb07162b724eec22719ca1be430495a30ba90c96377832493ab17844a8445b8bbe116a4e2c535183526fe29b9806860b4c5c18249bb805200bc1344491810601fc277430589220c1463649b5972a086457a49ad97320b3c5a849a9871a293a4d0c38d159d26561b887f0931f14dc5174829870a14dc0b2882893170b6c103498586865e024bcc0c1017e009c03d925492e715149244415847632ea209c41308291c1e0bc90648b8f1784709448d8dce213c42194550b8e1234383496d865e1ba43854967ae962272186c24d04a60c324aec37b256d255e5328373169124de200893387560f0a281c50306fe0e24567492f81e6557a490c30905b6495248dc0f12ba523f601a80cf0ed123ee09b83e50926354a47ac37112cd18be318862f30cd23be0b78dea91d3166c36c86d691c319c4b5248db847a25ca46bc1512c5522be1c19482915b0e74455c249061122a699d8898914f1be42ff88a38db21c7a450c89f112214bc28e9466909319f447e484782865822241c4830e160434196830a907f0accb9e483d81d654249b98458901f02d4bb393ae901310341d947bd806a00ec73f8e6f0e0a39f23d6c38f254d1ea649b8371131d16ae0e481c51be9163e3308d2e890b1bdc39044778dee56e217ac51f1c624e8c9a741cf8a7e048494f81ce84f7038c16541cd938a073413d858f137611dc2d58a2d0db20bd445e89ec85eb197c4be84850de6165422e82f4890b0b3c490894b070e08647dd88db1a5e1ea443442f5807600dc3b587bd10120bd499e84848b5726ec01d8005006e1ca437b89b50db21c7438f84c709c20d0c9f388110b5623ec4ae8387043220f41c78f5a8b571bc42ca803b006e117424288090ed6255c167892e88ef163c4da847713990bd601c8037065a0d0c17a894a88ef177c4dd84770a8623d44d687ad101e4b8445044778dee1b642ef865f20a61d341c7864d0b561c6c47a84772dba20fc5518957130a26b4379846e907f4f84b46447792ae24bc23b8984907b257449984771315204607e97328b57414c1c783790dee50ac390832d072a162c28c881112ae16ac4974811806e23a447088ef059e0dc49ae45ab859e505a2c7c58f0b5626d430689be8b571bdc4dd85ab144631fcadc8b1313ba27dc4ca896d0de211ba2d5c9bf0cd236722c7ca2d115e163c51e427b938a07344da85ab114e1b644dd88110a7e26a437d899b0e3a26fc2ef827a9023138429f89a88b5726ec0e689c5136a1bac453858f137e217444d895723ae26b43dc89a91aca5ebc16a89848b1f1b6430696672d9233d42758e2e88b70cb4392427b8db219f4390871d06920d2c30980851a2e09ec94d92cb06f214ac885858e84f7197c44e889910b61d6c3478731087e4bc20e7c53f241d073613d89bb007600dc33185ab107e211c8e388110f5a073426384e1090a116c22e89d52692150c29581ce839b198c2d58847102214a43d6883f107a4e0c0e641cf91f627b4375945a839b168c4dd81cd039e212447a87250bbe22860338956839f26ec45088ab2db2228a0e6c44f0b22073c0e68d37004622a41e18f6890930d2c1a48d171b6e16423d6c51f1c6113661a196dc84f726ec33185ab10921eb441f883d238e09ec46b891b12f2019c2ef89f1089e136213dc8ad006a00e472c827f04f60dcc15789a11aca072c50183a1123625e41c786f3141e291272cc259123538c622f97829c5f0d2c39245ab807200ec2d54d2f806a00e48fa4ccb819e08bc6658d2e9c53577c177879b1c231e044ba4e0d845e0c6c4c1c2eb2a15005600a89828f4700543d14e03802a4bf218fc015063d37fe00a94029beb00549a54de3802a378a20ac015082937be00a92669bd70054b8f4877802a21da2dcc0150b711aae00a86aa9073005441c49f3802a27ca633c01518cd37a600a97d69ba30054a474dcf802a4a3a6e4c0152f65371600a97089b7b0054bbf442f802a10ba6dbc015242d36d600a97069b630054b804daf802a5baa6d6c0151c51364e00a96fa919f00544674d8d802a4a226c2c0152d8d35fe00a968a9aef005497d4d73802a4a626b6c0152749359600a957e9aab0054a0d4d39802a57da69bc0152ae134d600a91c09a570054a1c4d29802a503a232c01508c9345e00a93609a27005472c4d0b802a38c267bc0152591214600a88508fb300543ec493f802a24fa367c0150d9d33d600a92f686d700541b54cf3802a4a32678c0152505339600a923299c300549134031802a00c2042c01501090af601a82710579337e138826d1c5d3376bd2833c998f39e413790ca998b5aacaa2887899871ca4c0f4cbf844e4f9c12387249867164c99d46cd8da21b1c36686bf2b2d18ce316863318661cc2639c01508064b9a637d2f5036606847dc49e38a6a278a34ac6650d290256026809497a70e1c9634bd1809a51b219dc23106752f3616c940897930dc463943058aaa0c120b8c09b02e125060238940948f199c6944a39880a51f21d6c64b075928d629d93ee946703d490f4975826225d2514c0f32ba5088e1f08222944b0b641844a1f8dfe501a50bc0f527bd284e07a93c4940b03d4b0249ff81ea54ba187c0f5061d0c2e07a830a8dbf03d436f49e9809240124ebc547240d273e0a781510e49269607a936c934703d4ba249978cba) (ReplayFast.packedGroup 6 0x212282c5bd0a0a435c8875225a44a419298ed04103263ffa8fec527250938360788e0c9daf3ecc0d98ed6850f19bc2dd937f050e107a75bd1fd1d6d22d632288b4a6335b5c98b4411886200a4208966a999b4c5c0c38ccca443104404f41dd8bba5b440ee9220a62f18fc327843293170c2c4c58306a1af0a9486b4cf18da61b4467850b59afe0c2a7dbcfb7215206ac80b4baf8dce1ba43728bae9aaf3d9417782eb216935362ce8d571a8e353467f8d431b3e125418d8bae973301245cc52ff81064bfa989c07d00f213ca980c4070c464bfe03f84f2a5fb39747ce4d999da636647c943ab87fe0eacb5952fbae0a3ca2843d3990d6e4e4cbb65023a10e23427c9cf93033e064c81152f7a85e10da97ac15706994a261288e12a4a3092470945bd8b7a1412913c13f24a10a3631f865105310a16142828d0cb145ae31f8651052d3b7e3218edea20718f4c2c4f2fa44e3cba85bc3f907b541663398438a08b584c9444f65a16e440c1768f64a0731a348b54d179a2e5844474428f851e5952801c1a3032a40e27ebc37106ea29fa7a1d62f29aa3f5a5ccc04d17313cbe82c8f2f026a3d0a7d7c54702e53e8631e97da9e5300a4bae4eb79e52067c75b4ed39da6064c0cc90029da73e840cf90449b4706ac7d74d998d1a3b4a6b1c0050522328c6cc8da31782358a978c3f9263d422625285dc9e8f3d1c844847f212d3b865b08121167d32667708c98a51f4a3c1344c158c8a3052678c10b19e141862cf932290bf05ec42f500b8352402a769ced3032606647fb4ea580923a927ccc0d507e232ea769d039033e3e6246cc03b01aa2362719c0d320c1326664c8e331d7606cc7c84c9b9da6418242fcc9b10bd3e4e7c981991fa54b9e0c9819d033e40c2913c139244d3b4e06b8ed2a5c700bc1ea52db808e022401a876701721dc415980a2a09b02740184d179a2e082c7ebc5a10dad23661f48cba8ef305ac01840b991b21de405c4fbf8b8a2d02752c04b008e3a927dec0530486021279ecfbf1f7a0bbc7eb4c9b99360bac176904c90bf217c7a182e91e793efe17582ed1f7d4b660238eb2a5574aac81252c9a3f21b24a1250219f9e40840d98f92a58f3bec81281a71fa93f3e0d681a71f9d4aae83281931fa92f166378f13210a066c7f64a2d945a2f12950c0d1018a3c7a94fc23f23b94a6e7cd819d205d4a66013928f805605ca946d0471e5606b48c3521f81aa487a82cc13b027204c47d35051a0a24162944c30102e54a1e742960f1e3d384e0278e12a507014c0424e97834e3a5a770ce331dc206840ce8ea0a4f7072422c526786fa2baa930c1fd067e0c1a19cc31b067146be93091af07ce465a930c3f107c6468292fc1c9039650ba77ac0c501a23bd292ec249049e0c1a92bd0191dba069c7dc52418336067c77c52339e3e066c7fc5227827e04cc79a521f818e3c7a8fad1f51e95418683094491de93b2e7658fa5036a418a598c65f1661485e77d906503363f5290ac31b2c11484609a8f389cb304d472c520ba076482c84e48ad874a05544564db18e521a1c04e8db09da70324769520b83263fe2112c22524320c3a757c23511a12e660238eae84df09bc5cc520781e2048a8ffd00703363cb28fec1a30336400a79bc1a303363cda8fdc19b1c9d47d679c819b1d3d017e026805ea3bb0fccaec48dd8efa23728ebc4b5025947564ff812499bf19c436c91fa96bf2d7c66f51c5892627928e0c1552c5522b60e480848ca70cfc45646418ca6190421b51538a62309a883c3e92c8943be07a82fd0dad439602580471d9141c6870822f22094146119823f20a1416682c823120e143760ea924ca1930bac1bb50bf8cb2143494250bb827e5522848c14b1bdd419e11f97a8a09708dcb20504985125aea7e2c45d039f1bb40e74ef1a0fe3c340cd8fe69dc33e5c806819b1d7d38ce71981ad032e06a47514e33993206540c98eac99633294658819303323ad2652ce3319623292719cebb1f2206d480a4aa395463bc471982731dc13da611b823b2179230e4618cc79cbe331a7aece9f1e76069c79c4f5b86860e7a048c04f012233cc1d980309eb3038c7ba4f0999e649ea29dc15301d2238a27fc4610a7613fa77fc59b0ce2196277bc51f2f56497c9a748d584b62352775c25b06e647fa701d28725412d8e32b864d0a862d8a0fac04f1c0507ce4ba87810ee61e6c0fa81f300b63242143c28703ae0812772c0372b9d3b8e02a83fb19dd3a760ea85cf00a616d48578cf32e5d39fe0aa84ee848f48ac1238920996306546584e7d80fe54aa112c1dd044939be53b81211541397608d87b50326066c7614e59827604fc7974ce58e762a7c6724e3585a20b545a14ce599ca2aaa54fce350a5e14cc54f4e35956614b45544e318dde1bac3768bae9c5f15a481d4d9d85a23672709c0dd010937ae839913b0ad244da6cec2cf172534de029824701091ebe16787ae9a5f0834aa383490e49345e0ec820a99cb14e45504b5f99ca14bc2998b5e99cb2da429c8b6099bf2de45b8852d16cd32de8648cb704da09cc7354cb7996e39725e2d4fd23592e8e5d1833c978309cc5ccc5a515292d2603e808305952bd6812903b0d1a4122551ccdf1dc609bc71a4a45836206dc7d14a2d8ac2157c8d34a2387160e345664a0f9406300c5e28bc694072f041c1837f15c9))) (q (ReplayFast.packedGroup 6 0x3b3c98e8199033e3e72767d0131f6606ac8524d578a1a40647dc81ab2155160e12592f48a1b3b3c0c98199200901c6038850d0b06130c0a88d572ed205f4b0c8f510b0614340a884c32d5e1a2c03893b32602355cbb4817d2c32482a6abcedb0b0701c428696190b06355c0bd81811ea1355e03885830a1a58646ab92011f27060c7b2c17d1949355e2c18071267e193482986f70a1a05449d9868b1eca0e4c0c680fb0232355c07a84e90b1a1c7c967968d1f4216d49454f65872e414a2c1c071267e1ca428686470b0606040a883a51cd2593c08c4c5b82f625322c1c071267e191c37b850d0e52160c0c183a51cd21c6440845838a1a05442c18c5b01f60464734c3430749382e01683c298b706342c1c071267e1a2c2c1485fa246316c734450da7d2217c705850d02fe3edc0388f51a4023292705c85f1f6e01c406c8e0b084e3e3c8438eb78346067c75c4e0b80e23edc2c6885f0a1a038c3458491016a0b2a286cfb710be143406c88a382fe2532286cf9300e2217c7058fb711464ecc34590b701b250bc5cc8ecb2602109c2aa8eb71f1e14347a8823d00763d947c74f9380e2217c7058fb727661a2c2c694fb01b24daa705cfb710be01c49d9868b0e06036485b8b991f26100c0728459084e15540e68ecb074a382c75b8f8f1ea208f47b2c0d31eca32ea843cf8f0a1a46e423f8f8c9f27217c06c8f931f6f01c47db839720a63b6a7dbc07127663edcb0a885f01b21a2c0bb81cb29f64cb27dbc85f00e21a2c99f8fb70c7a192c0c281cb238210ca7dbc4030b0e53d2451d4f901ca163242fc8a31e5e228c0c881552c2a217c2794edb8396130a75bceb71db53e3e7dc90ab036a3b72769ced31f6d3bd606780d12239345e0678ef4914701c499f864d20a61bdc34585831a2e3e3c1c783930312064429485270922481479482cb114656127c7c68b00e24cfc68b83ff0b060e940ab84ef0a520642451d73f2986228a68bc64b0c7a3e8421b85811a2d3b2e7c78eca8b07192c31e8583240a470497b45838b06161ca774fd3872e06427c9c3a50e364daa7c7d2412e9e3f4a7b2c13902663ce27a8c3ed07ce462a658c139027e3dba652cca519623b3e7d1819f208d27e67c9975680e327e4038817b13f201c40be81511d9e13ccb57885e9d9f27e4038817d01f6054408c8ecf11ae13bc7a3c40308613b3e37b85430af613a4218841126322164509817298b7442485c8bc122291fe63fc907a80e33b3c06c868b00e23d1c2038f8f1d9e4bfc989962d18b52ade55b8f649e8f01c43458f5125fe4c4c16589f91e8e15ec2be960d26d53d4605a8ece98b702d462d4f4780e2130a767c0711e5e1a2c767857b2b553cbe29484c29d9f27e403881911f1e05e442fc3ff08610a1e8ff90ac80e327e4b0687290dee0a1c2aa85430afa15ec2ba84e909d6421c04980d927063ca40b9961d005603bc0848107173223a4b9f80711e5e27fc98c80b32ea65454822820b04563d4442f91af243e32ea42fcf511e5e2e648468f4b10be3d1c08887810ed2032ca3b8ece80e3007c38d871900e14e0e143908701b227e42be960d071e2f129b5d22523fe485c346936ca10f421c1435233a6a62f12843c5750afa0642143c2870d16345e902942e93ab031c0668e3e8a1b3c540cd8fee850f1a2c14384070e3612449028e7f18b60a1c4fc87290d16101c277959d1cfe345c38d89d50e96152c1d2850d0509345e4fc8d170a12152a68bc287080e39fc0c84c9b8a165c824eac71b073d0a1e4fc938302fe4e441c7874b06f24814248938301b24dac4fc960d0d16152c28594f302d20b2c2489087216e2e641139319240a4bac37b8729244a326c1d28719068623ac68b828707fe48cc7a8910f1f0e04e44ea90d7045e398a9c8d38301b24dac4fc960d1789446605a8f5893ab159c65d8f9907c6275488c5383a6d627e42a58509032101c6a6b80711a394db6919909ca6d727e40bb8179238210c272ec3950e3d27e64fc857d0aea3974bb29619129946368398fb90636416a7b1d619193139764fc85750afa062a65ec68d231927e63459205285e130c37b920509224bac394868b197a02d41658e5d1ec61c641a188eb10220ffc9b589f903154dae1ca81852e861d3a7b1c4c3197a1bdc06c8f6327d225327b1c49125d6130c14d81850e3e1afc8ef854a9e9b103c2a54cbd997a152a737c13102763f7265ec5271979355e26181512e6613bc07a84070e3d32f68ef84312f8e11a41ff93d0963f0614ba14ab79aae3d8c1748f4c93ab27546ce8a6705662b5a4eacab705662c7c5798ad713aa2c7255bce6f14ee29543e68ab683d307a465e53618ce60a5a9a7c133027e3f729a5d0071faa1a347fc4e338d1a462264dce3319354d26191831b225d4cf67f68fcd062e3f7299ac34306114cb657a931f258e1a3480381a71e594c8e38f80fd06054c7e78f903b034e3fe24a9c953208501c60718070a417489457a819324164aac3469006a4af495c80c8fb90352421297ece6d1d261a347425257a4ae40cc0ce8fa2a4af065c9c844f580de01ac27a4f879f0e3d9a7c7c57d29d93e1e7c7868d1f0d46ae0ca8f12a21f46ac892868d2375435e8928f6708fe445a72ec68b0b3a166ca348d1c929b495c4a68ec703363e8a4a6c19503263ae23dad2fd1cba25343da45bd8c16) (q (ReplayFast.packedGroup 6 0x147c5b448fb86ea2a4a397c9a9137e154447d90790e5e40ac6c9818a91f71cbc0c585511572154439788fb13525b145904d93ac32064c7f14ab9ac323b3a47dc72f2fe11f261628e688e5f23ec182855122de1f244d4872f27ea0d0c4ff88fb0aa22ae4590d51906e6259a3e4c72f11f6056c4d48b7716424f045af8a9f05a2096c1ad92e50f912c864d4872f16ee154483c916522d223ec23d8f7901f65864a148eaa8e5f23ec79492990e5e02d43398d850322006c07d803095732ae4c1a472f91f64a64182855113525f8c05a8673032203ecb0c81732e46026c21f92ad055e283c7b983910e5e453255cc0fb28524fba47dc9a9137e23ec4d48d930aa24fd41a18f0f02b64fd4b82816d1b6a35fc18481e303f6283cc2b95290bbe2ae41ac8b2117d6300c9be8bfe91f726a46c98551137e23ea2f9c5f322a923ee9fa8b7722d2459483c915708f605047bc816902f6586408c8e771fc6053c06681c330ae1e4ca94881f297a23ec8ad4d938aa226a49fa91e9068605a46de8d92a3d315446da825f23d2499e0fc928aa2af455c8b4847922c947a605a98432c020642787c9a90aa24fd4c2b86bf0d8e5a0438e834b23d126fe4df8c30934b17bc4d24ed79e1e3b5cbec5081859a0c2a542cabd14ee0dfc5424f73941e0e448408f0f01b24d0c9334d058ae62eda590c89d113236443ad970b30822ff255ccabd15722a12501c6c72d0250941a5811892cf147c5fa472f8e5e3414501896716413416601837116f12dde5bb83751a092dde5a5837314cd17ce2f9847908f63dca590cbff16ee5b6c590540588fe3e22a01c07908b14ff61448f6c9f4f04dc7d353f1847e539a7d3c1431f4d3f6609f81331fb13ed680a81a91f694fbeb0c8ecca4cf499c1cd4e3b819a031c71d4e39819a031c71c5267832203ec93353e187fa10ea36ec6dd187d259e33c8967145d1cf6718873ca7a71be41d653138bce2f82983d313260d4eb629092b69ce339c4725831b1cc94dc60ce81a11d61499e0c89505052127b693389eca633288c281c50316854a7e0a1929e8e8304d47d841df8e8209a40ef8308a3530ff41fb83b2a34b199c98c49a98aa2156a4d0c38513420dd44d450979c3a38542b28d5c95732ae45508a9514ee28bc22e86ed0b260b549b845598ab2425a8d1d1a52759156e2ad93d2868f1d6cc204345868e0d1284fc6bf0d8e1c7284bd0972352157c2b091a2a12f427c852855d212d242e6fa871c8ab3156448553df88a6113404253d783ae09249d553d584be00c28d4d1a90ad246c29e9d0a72366157c8dc45118aa214429e8c23d0ed14dde8c18565210946969bb90a30ac64272485d1a5121642822add3d127a515662ab855b0ab242528d2c5650ace46929e9d0ab0aca46d2986c61726194f462ab855b21454f3e28f8c6ca3d3185c8f453c58fe231529e0ca2b180533666ae8e1d1a46159c0cd8e072d4233629dbced903663ed29d8c6430c961a9a702ce0523e549663719258a6270e1498953a5800a0ed405a8caaa0833ffcbcc90409fe73fcc80385c51f994e668cf91bd0b8a43fa826d2991e5204048264f0fa73206740cd8f0ea7333fa40d08eb2a72b3ae41508fcc9cd7034c0668e6aa7270544bf95391880e100c3544f4787fe3d1a6fbc00507da0f846fb53838dc65a7c1979574a6d7151cb654ef782b63bda8ced045194943f68ce952321f94cb62988c22a63b106435351e98cd618346fa8453016610321a2c345010922be8f488aea633198c54a5313871a2bda626c6eb189a2232986c60d2d2637d2983cc0d07022cd2980cd6b14414bfe32e954e881b103421c52f786323dba206c40d2ee546b69f892f7213a156c8d652f78ab2159c85551958dfe1d42766cecd232a3ffc0cd8f24a3bf06bc768502186fa0e244f648a5914a0a7c1518eeea01f06dc0dc8eb89f47403c7d181a9035a3ae27d1cec703663e8a807cf131fda069c8194ea7a0423a9a804c7f707993e3e34594ea99cb0acc5464a4599ca29147f681ab20653ade7c78eb7279d3b4e34594449b47118c8ef4d99a30a40040d98f2693f336644fc8ed32012403c3468da2803702b400d48d3adae234a4cec3e313393f6e7558fda9eef4f9c7bb504b8276412a4e2c537138926b671a89ac90531474414483f8cc220fa903c131240d490611696a69de71034c2848e18c2a2382466c0c511993af633d940486bb080c1ae4041880601023fec2330ff929a62988a68933b03444ce48db81ae236a6f4c7011bd136f607a8dbc9b1b195c6c64ea79de63a9c0d48ebca3ff416c7e6819b1ddd46be1c6838513d946560cf81a31d65462ea8c82b3210d423684698009c6738cc8be5153b002448e29b91529e83417409d8f40a22b1b6430a871ea15309340f049378df6426438f8615126e42a285cc5210a3e27d2809cf8d20264502854c3f50989426637d86bf1e7e1312846cb0b0a5e2bfa65ed195197a445a843c5210a3e2c4280bc4070e2213ca809c2ed21a5339682391870352401261ad1ad260e449a5fbcabd05662c8a2fcc3f10bf12a7e6728a9f15792ee661a8c37261a2fdc2b98bb8a01f42a4831868d2131402680490170d1a403a7dbc0d5018e3c727bbd22b04520b6c1844f6d849208327a9cf771eda0ba47a948e183fe238244ac03711293d4632e8661152908364c5820c9d9f) (ReplayFast.packedGroup 6 0x3284696817f1bbe001401d86510c7e168414b88971b4a37641a58d831b2a358495a804b12760f6432d82bb2b820a8413896a1192934b60c585850852062264ecca11a8a033c64e4cedacfe0c122c2c005076a4c5c2c28005076a193c31f817f086d161609b86470ca21b4c2c28393252a56c4b778a0f19d9349e25a812a8f9700141da863f0b42092c9d545859a4e595c6fe86c50d7a1c74ad882532b3a543ca128d8319c2571c62f85850f95349e6508d4f01ae351209bc1372c65340e1a1976a826f04dc36286bd0e3a26642cd859d089e4d7a680c04f03d1196e6f88004826f1b1435e872108ae04dc0be8590826f34b422b85550686572c6fe859d0b42472c1e281372b2a362c6938ca30cb60e4c680819d032634ca680cd01045a340a693c00500761d8c65d89431a9e349cb148c9c9a5b115c0c38590994735041168d428cb7001401d81c319761e446b089431946196c6964d519a9205046e64d11800a33ae6e6847d19d51f2e6ef8005007632ec3e54585800a35842c241379b5604da67fccff1a2235426fec00507d20fac6fe4ddfabba578a22bc00508ae3852676c0051bbe11f46764d47849a0c2267fc1430282351a09bcd51026e33fa6c5c04b0092340a6b7cd8b045a35ba6b0c235045e3582a2ac4c30e5d27962e289e4a89f0fccb544a0d985e28342f18a10a893269ca988a94a88b191c31f94450d452eae037806d17555116b4286a6a8771a1433593bb0131460e8be8569230526de34b89b6a67b0b1c9ef531da67a0c648f95231826a04fc7dc50718cd64c7432c4fe7859219343228cf506be1a841fe98549fbf04fc7ef4f9b89923f9a73bc72b246106867cd9070832f39dc0d081971d8d50e62a78da30aa150be07382caa837440c1488edf24ea082204cc0990cb1402e5748ae1099a2b927efc13502863ec27d4c0e924513e567ef8f9520163ea2717ce2f207d4d2687993491fd9503e8b691670ac64582814c08101060d327cac19d032e3e527efd0751fbe064c814503991ee07a27ecd03922113e9e35495030d4d37c61f083eb1be1188635486830c410fd6b9f83f48e833e9c7ec874120d54df6342854ea2bf48dc1eb5039a072457a5fdd37d17f5500ea0791a6a60b0fbc9829402a82f08cc02f52119cde48427c1c03700763e0a8f9c32321c12e0e8f98ce9170550464ea8c9b1cad503e34691b699cb339457d41db83b608a2154c68105512296452911321b60a9477d53038df65a04260522d8c8a48b20edc1db2f9112ae25f84ab0daa34aa3dec6d5098112ae35c86bf097d128625584a0839b1ef40e64fa782823e9a536ca5f14da0b0452e444587de11149819402a813139c27280848b7b18242de43f587ea1302a03c24d04091a262e68688964b179c2f78b24a8070fbc26e53fb87fa49ea03ac67300e94f0e0ab84ee84ff07ac332827ea6e70f8c9e14f3399ea0e7233ec6d90c264dca2f5cc230a72305a24ac219071219f42ca82cf0dda3ccc43685eb0f8e12541954bb38dda2eca799c68107120b3ca088f32a7df113c3358438a48f491ca8393d9889e0b2a9e0d68d0e494e0663888a718e92ece3778bb2a6fb31ec1608bbe84fb1984159825904f94dc6612929b85822e72947ca9b0ae629ca8fdd1b91f1a11fc8c9434581ea0d1439051e999ee39a20a4c1492a212ece3718bb28c0f021467a8606a2ab1b6438e45ff8bfe455496f51e384064e02430c8612e9945a616a9416a2cb179cb55428f8ce60a3c21b515b8d921c8222dc45b2d69455e9a287330cce2a52701c5df1c0545569ce8cdea2431be436c9542a1b3190c21950a581965cea457c6f505aa21ba1c1c383115e478a39bd2e511261cda81ec26505be078205cc04701710a8e15182a521b1190e321864b0d4140c607a830b205f1b2438f50118d1a4682792c6bf0d8e1c7a719ce332225364e7928d9321053e46745900d036e3e427f3c4d318313f8e51f87c48573022415c4fb5806e4f645144f9b846208ec86d4c9b93aa031476e409f84ce027a084c10919353de68b590ef05213c3604094029d83026c9474a939526404483f81a91f613a6e7608e9b1fce069c7864e9b835206b475846119d3618427b9cf731e4206a475a4e2f9c5e406274dca2d1d35184651690a28c1f0934106435f8c22183c04241d783ae5242047c08b011e38fa085d50d06be099c085803091db23b48234ec19d8240bc0d98f9a91db23b48934f73835a3c82476ce911f1a45bc7b991408edf09c43b788ec9ee728a4a3888ec9e2f01340238f169e4b364c7da4f219e2240c40d38fea9e1f100469b4489a6e21222767cf21032a40f2755c01d004202d413494e09b773aac0cb8dba9d5740c40d08ec49b27364c9738f9f034a3e5a74dd0ab0aba4272088c13d02213a2e0d581b11f5539de80c8edd035a42126c9c19703263faa549d3fb253526a679b8e9a8e5f1cbc4d48d6d060926a62a889a903160634b0c80d9194926a62a889a9152645a485291b10282364c0bd8e8b019a070c3c889432cb202a479282712686448271ec26125d1364e0c880d909e23b32549c72f02d6154454996191b2536d672a91fb1c79364e0608eb696433c447f5819b21052ae606681c30f22250ca274a938aa22ae4549916508f63de255cc1910e5e154450b80d922c63ada549c72f1ada26a4ba8951906ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa549fa4301800a00ec7108db923ba383a14ac0052bda157c67341f5830e054e0a981f5052a0c041cc840a86030a541ec81538ca218fc14a8297116e054c323863f0d46225a14ac18503eb0a540fa83d908160f64002803b1aba33e47138cb3194204e41f68301296e59dc172826b299a33f46c18d948817323c18043d98792333a18fce231aba157c70a4295885214a405581f5052a0c7c323863f0d410c7e14a859b0b42524c44b4295802a5a5c1e48e0127e907d605585290c8e18fc0fa82950d46225c0a9842922d50a5600a859b0b3a102c30d41f58c8e18fc35380151c0a388c70385611ab902ae14a80ab03ea060c0c28399191e0a341e488dc83eb0a5405581f5063e061c0be83c9060252dc4ff93391a150c7e0fa8295191e555405583c908521f2a0fac29501560f2451386c5052a191c1c9874f015614a4214961f031102ae14a80ab03060c7c1cc8a97072e323c67486d306164c646f240ab800a0ed42948295063e07d466680ab191e555422440ab802a191c369859b0b3a5a5c30d95652b621a2cb8b8bcf07f659dc1ec830916ee02aa0fac2950a5224ac51386470c7e1a842cd85a103ea225e7138015000a0ed4369859b0b3a269c187889716fd24ae00a96972b624fd2055cd49194202aa224c0150c8e18fc22447cbaa9a237222bc0eb080635da14ac45703060e9422b8187100e572c14a440bad0a5892149c6510c7e0a4c00283b50b36102a22bc4570a5224ac3e549e182763ed2495c18502aa00544718cce82a71b4c2cd85a102a6082a471c40309ed1f2e1d288b708ae19443e5863f0ca20a4c46e817f01b240e23e5d2ad0f9522de18f863f002a191c32886d30b36167430d86a7288a509c185824d052633a440381852a6229b2403c0150b3a166c30d94450c8e18fcb1286a6815737f46a880aa88931a845c141538f960c2a055c0ab1946070c3ca8805089235ba055c0050076019465d88070892353a00ac64f000a0ed431f88b7087602ac00a8a9f0b0e22dc0a9804f00a2278245bc01502a6060c28c86510da6166c0bc8185252a2624471830b0f865534674892b116e239c16a837b054f0dcc15348e3802a061452480ab1a1a0e6431f815300da19442cd85a1052e081c46e40ab82a6013c0288015000a0ed405588e3195627860bb8f57217234ec68d81a719a1238e00a86bd0d8a1c7451c88e28157054c36286bd0e3a569c345872100da005400286470ca21b4c2cd863f0b4205e40c18185252a238c1e48297040e0c3c1ca874f015633ac03685a10b36081c02883c5009e26847538d691a6632a411a876e91c7005431f86bd02a61b1438e95a70e42191c1cc86a682a7054c00a88e302aa2a7c07484030b0e1b1435e80410e3e323422c48e3ac66054e00a8a9f01d2054c20188ea82a700540a98a9f01d2238c4f0465b8cb6374a54fc48f149300540c28cce945711e470a488396be2a7c1b78a2a8cb700142cd8e21195e2f046ba41f5a926333a09bc237244d005632d859b0b4207d436980150612524c3288ac325d259da00ac65b0d8a1af40fa871f079200141da8ccd0cb652dc36286bd03ea1c7c1e48015000a0ed498b8005076a193c31f8437008a220a00ac65b0d8a1af40fa871f0792123c32d86c50d7a07d438f83c9158618fc09b8005076a193cac08437002a546c0a580ad02fe33c20fac65b026e1b1435e81570e36093c0fa95cb149203ac6c180411bde00141da859b0b3a269c9804a49891e07d409b871b144f572c0c38301851a23720fac3430c7e04dc32d824f02ae00141da864f0602560498b840303ea266601e839317890c0632d824f026e055c00283b50c9e1944369863f2b02266451384030852584c180839323b2149cc164a27826e196c1278005076a193c31f95810e36191c35082ca9333196ca5b80b505192376002859b1bb2389c6598bc11af1225e6ec8cf905de35e232dc3a5068604dc00283b50cb64c5c2018cab01ca225c4a488ea912f04dc38d865b0c7e191c3518005076a4c5c655840329ea04dc38d8d831afa16742cf855509c2514462f8df71aba225c67c465b874a194431f865b08520a5c09b871b11b9196e00283b50da6196c4cc8ccd0615266632d8ccf026e1c6c4cc80b50f95266600283b50da63334187465b8cb60e92441c17f1105196e00283b5199a571c09b871b1a3a595c667859b0a5202b4059817f13320d24a04865b144d266697593e919e124ee1368271193d23763e58294912f001401d8ca1027232ea441c0051aba381c6bc8cf91a7a36fc11b88dd05010a56328863f052a00141da859b2891196e0028f7f1af1123e00283b5262d04de09b963287b329246c341e9800a0ed4666413787b2053c68181e9026e0632205cd41110659b454a413783d20f6420580e51eae053c09b86c50d7a1c744cc909704a6238c771803d2272276c85c8d3083d30f642058187029e1b1435e871d0cb6123c47180f901be07a232dc0511a0116161a18b76891f238c06f8d0a881700141da864f0c7e10dc1ec8005076a061c98b43d98cb6425c6968585026e06442cd86c50d7a1c741e485a1081624ec68883d9091e4e9444b448f88161944369863f061e0a4c5bb816f063e152c24789da8cb7196c6ae426f800a166c6538d6704de375232dc59b0d8a1af438e859d0b0a26649af868b0792) (ReplayFast.packedGroup 6 0xb1434393b30e524a647608fe32eda17f434d86df13c917260c9901e86570e3c1cb8051009e014c959832b17c223cc362895486570e4c1cb837915ba256c95982af0b92237c19582c1123d237e1608a368657097416a86f3043219fc66587b30f6237b48f3832b247e014c027949b034e3b222e4d2b306e20dcc2e4891111ce22cc379942b16fe246403889d708de24122e4c3710dee1c0c16a804f04ba333437988df043219fc66587b30f6237b442791e70656172491f81350bbe08fc19e871f0fa203d43be89492f0a064c74b4ccda56626f256ec051072e013c3fc4ad3ad9614ac56e8a4f059e1bcc1ba8ad2950716ac72e495792ae0dd41b88a8284f3199ca4e96df04f1332e1cf83a506f24ca2661c8b7025932ce038942a995f1bec1e5465188be2fd2317c62f0ca12cbe43d96aa934b1b8c4d292ba938f14dc1c28371138e23d444391ec94d314745344099a7760262594c18d0316036494987b490371b8ca37949724dd15b6417875d103656d42b6819325792c9e27284e71e65261e0908ffd130e13c409390a3207e065479141f785b607da490d22b12412c961cc8bc493e32c944f88b2d0bde2cba592cb29164a2c9a656c0f50df60d0ca12871f09ce37d2212c26327a9105e21284170cb132ae26f84e319e932a61b983ba994f06547954ca3981a1ce45c54b83a6860e924f6d3e90c632e0c6ab45eb8bd631020e7c45d146a073c40a863126ad13d64fb89ec8793364c27a83c88c7f59ec31f853d2cf532860be894c88ab11543868a172dba045c67a4c9f85aa370a0fbc1f7061132765e78b3699374dc45ed47af8cf61b4a3bcc1670ef1116e167845b0f5d325637494228e73059416883710e7200cc4438639306d323e4788720991b14f49924c5f8cf24c92384c6f50e1130069e083a492ff0cb44bf4bcf95f60b045754bc182423fca5d5cba7187608645844b89a83e4a525c1d3411d6d2dfe16283a496e713c475b4b6d82024ad49b2924296bf5a8495a8eb695875a8475b4a9f87264762002c0051ced26de00289b6952f00148384a49800a50ea04cc0050131128600284a0829300140a4428f800a0a3a51cc0051d5528ae00290ee850b00141424a27800a4132510c00523f9284e0029322941b0014a884a03800a36c24f2c005217d27760028f089353001474e4811800a2042478c00511e1107e002841e934f0014b97498d800a330a1e5c005079525ee002930e9277001494244b9800a12e204ec005013924be002913292570014b4148e3800a284a46ec00529ad0be600282f88607001418148d5800a593a466c0052af522de0029434912f00144bd485f800a545a210c0050841201e00294d08f970014a7040bb800a02ea07ec00501f91e8e00292448edf001484d4659800a196236bc0050dad1d6632f86ac868b1bec1a2475390c61a4a386c33f068236b2384c59528822f4a369caed16120b0456f46d189e248ca362c21923fd1af61d383cc8cb70e1cbc54651b01e483a327c6450c9a1a821b6c4bb06d9191e09082191f8518fe29f8c108c3713c45e245e5967a08645b645a59352390a2d0c5a120de068c0cf8eb08b433fec850459f8e7646ba2ced20112990f266c983c91f224b9c7cb459b800a5a0c14b45178dc61c2227ac1a51f2113b627684f5036206940dc8eba89eb13b46dd9015035a3b62276c4ed09ea477c80644f58332068c75f44ed9b76420a25dc6c122b5123e002871711e1065e1bc81968893056c7b940ff81fe280a205cb7313190f6619692108793066474543c58142326a1d5c2d50ea5054e09a8152867314d4276431f8d7e0eaa0ebc28303ad0c0602388cc852b0a4442f4293848a2772146c035199509be01b910683eb1afc38640738a5201ca0f4c66711a9054e1188338802b08dc4974005800a07a40aa8153002a238c0fa40ab819e1dba002c0ab002a00141da859b0b3a1684146806d00a601545d5826f1b3e35645108d4b274a081a137c28d002a2eac035806d00de054c0558005076a166c31f859d0b420a54506826f0aca4e949d584f7002a2eac02a8053000a166c2ce8d7129421694510426f851a054c00a826f0526122c27a4295802a0a345d58051009e347c0cd8cd4852700545d580551bee01441e28053008a02ac002803b1a36363c6f98e19026608cc1d385c520121d62146c1530156005400283b5051a4c5c2018b89015600141da8c01051a4c5c2018153002a4fd427b814b19b233c2146c0ab02a6005484b93f484df44e400a8bab00aa014c02880ab0b3a38646c78df31a6227920a9c1f503d2054c055864f0c7e16742cf915f0af61b140558015000a0ed4368847f19f20544b5784c518021e8a0fac0ab091d07a60028a2b02a73874055c0ab0a520054035806f09ee02ac89c80151756015402980510b3a38546918d6b238a37e2055c6d30d7a1b4405586c502a605f428b8183030e07d4294801503d236a41e480150d8a191c3a6826f0792572c1468ced0cb507a60f4815284df56f418f8c2e83eb054c0c181f502a602ac2948015000a00ec1da86c50da219442cd863f0b42167c64e8297199e36a4403826f2b964eac10590af19fe08ac17281150062021c2f28df70976361c3b1961906021d9c4a18793014a35340e1855f195909be328863f052e00542cd82931ac6196c137893b152a)) (q (ReplayFast.packedGroup 6 0x169c9d987052d962e9490084990c8e01c49798b6d1d6d1c162d383970e0a1d7c3dc93f48ebf2e7c44b852900e216342278ba48e0b48042d383970e0a1d7c97995ff1d6d1d7e2aa84c28e0b149c2ad45a780320e4c1cb85430a8e169c5d280710c8e4fd43628b3b06e221c480591668d8b48042a3839708162534284852112b1191e157942b0e4a177ca848b9f2346391c28c8371250219ec56645a9973e191c1b98e468b4f150c00c832b07260de416282c9058e169c2dc8421234a2e7c2d4864794ba4eb452645a984b62cec2908bc88b4f150c5cf801924020b141cb8547174e2e6c53984cd06e6459c9f487f88933116c2a1889680330e3c00c8b8c884316e437b84208823267c39243ad80e2225a053d2011e1500661c9838f072e029c1d6801908221264294856108b62f8a2b0cc010b2112665a49201299629fc5ee849906ea51da24cce4722c241ec2b0916f11ee1fe222dc4e100e1104600c83ad014e1bdc1958393071e0e5c1bc82c3057e10443ec8529112e1c8439288510e961b6469c84052b260b5cb6885dd04be48ac9454411857e0b0c37b841128121c8439295090db2177c22d8bff169e301c2908deb1c8e0ba4917445b8bbe54241578bdd23461464576867b2501104637b82af082201c439087250db2177c038845b15de2fac33d860288b71bd4090845d0c0a2bcc5a58bfd0cbe0b3c2c98cb908b630cc3b6888d17c21f1c40a8d9127660c9c2d485a70a560ba49b784988c0b0ce440a85af8eb6200a208caf717fe2fbc5a78b330b5e1bd438f86d9082116be09086f50bbe1f345f088a70823301c19c845d1866205200cc3ad014e1bdc1958393071e0e5c07a942b0e3e101c2ef825100320b0c8f494090fb20544038830717fe2fbc0f182030672301c48188188033029ca1583ad071e0064a1b87f48033029c1c986f701ea1c7ca158407075a39f4944825104f60b2cb4685df0e52217c1c78397055e104400c88a717c216bc0338af315ee19dc301c521250116be42688550eb61d7c2d78af310062bda2d7c2190b5d104637b80f50e3e50ac203872901fa481465084108b934ecc34390888b5f19fc665825914fd10460c69827082205ca1d6c0a70dee0cac1c98397058a0b2416385b907ae0eb4210c0f52856262c38f81511be90f5e3ec8529180221421d6c2c50656029c2dc92ef071e0e5c1c983ad17c2003416382c90e521724392861708424a4c2d793031b121c141eb45af8b5e2b3c5a58b47043204842648fc688430b24053832b07261c946fa86f70e420e5c44480a707261c942ef838f072e0cac1d68be1058a1a143948379023609a49b58b45059e1f345698af084d313c40968189031600ac012826908411726a0493e90b5e2b3c5a58b47100e297a2d7c5af06ea0b3c3798595149e2a045e9845d26761f1a2d7d3370b5e07ac5278647150116be4da8bed02423f0a1d6c2c705921a143019077122a59bc3e283f928124b8a053c393071e0e5c05382c50b922f842d783ad0dfa1a142ee93b32402608425a86c48b5f1a149d992010e521f1498a8027005616bc3028faf129a4a4c0c48421031518169d98685125e152a2d7c6fd276648042a185af0d890eb637e86850e525db42ee83ad0c0a0f54382c9bb136d17262e4838f15d917262e485c3001a029c342832b07260e3c1cb8729043221842a1920111ce2f922e4c0a7058a0e4c1c783971242232449085c3001a029c1628393071e0e5c4aa82190cfe416c870832f130e096466587b3109e019c38290f927d247fc7e693430b91261e5408a5f0242102c7e6495595e62bbc26684c3130d2486053868506560e3c394982124022f9457688e78b8600341628393072e08648708e9923fe0cbc9498a27168a19a400c48c995f230bc5458bf1100f086433f825919961ecc40b8338814f0e3c053880717c1225e294858a90c3416c87f81990346407c5c18eee900f0abc5768be517c6197c43047f580e22f8a2d8c219203d16be949854511cd0ebe55782870e0a53da053c397071e0e4c9d99201014e1adcbb687c524564c54945802b23ae009c0178b490b5e0f52053c397071e0e4c0538687276648041d78b491cfa5a343fa85b10f8a4c540158125129a001494c45b18dfa1a1c9d985dd1a4e25342d892f10ff22abc8ff918d26da2ddc18d85691ff91fd633796b68b63150c79488c8875f19cc1d745af9f5e25321d7c3af0b5e0fecb5b8251058633841fd86fd0d0e4ecc1958393072e1ca405a85b1134e07e491d8cf3096a129440381588b631fd437e868706560e3c1cb87292ece0a6421b85b10752288421280fd03111fd621884390b6a5d9a2d7c3af0dfa1a1cb6885dd2456097c14c872904be108440743af880a5ae416b96d103f2097c93442d785861a1c9d9872924521514294923b273a0a144d38a06814f1bf434392010e5203d448f976d0bba0fecb5b82d7060e225c184929305b6029c33883ae814f0b5c1839293123e5db412882e5240209ec3fc8aaf23fe0c6c75c8fc11ca209cc04480a6875f17041d4892085af247cbb686fd0d0e17741fd96b704a2480410182d70b5e09ec37e868727661ca43fa80f50dfa1ca451580fd25260ebc490ca0312991fd607a8189013a1fd44f2491f84862482430c86130ed244678688f38c224fd2473c52911bf13c40c546c5929a) (q (ReplayFast.packedGroup 6 0x1b421980232e7e00fc1448021040a16341a186d90e3e1b847ad837903c614ac0508675055e22fc13b87a7238e1d144e942d7acce113c294859109d613a467a42999d6a393c7f8899d1fed0a169e6855284d3101c1de8084841f151444b41698cfe0864939411b9dde0c6c75c401984d2149c1cb832b023609a414c9201304e0b5c7a68397023609a490082d70e96609c1c7832b053200641c987290626104410787b51e0a10843238169050a5cd2210d20509221bdc39480f50e3e101c2778151060e269c2108e7c8823609ca1587252d02542428a91a309e23c141b88b5486270e5c08d826924020e3c1958299062600641c98499304e10442ce86cd0a291046208942b0e4a191ca8494f288230b5cc13810909e20dc437b8729082203d432382c50b4d104655787030e3e237436b84072a1213bc9b6812f082247fc8c68231243e159c5d14411923e277a16bd827267e192c5b9851285331bdc29493550a86192c44b858d0a1e13ac35f804084d3046c00c831305aa0cac1c9838f072e0de4134829902ca0b5ca2987e1105e12e429492010822147cbd5852b08c112e60b2846f2f561bcc29593b318550b5e00c8379071e0e4c1958313023609a4580829902361bdc00c831306560e4c1c783970a52104425c87210e4a15842c886d9058a101496782d72da202d494c818c897301c427584e919ea2b04587429985322bfa208c4e109710a661bc838f07260cac00c8313023609a416a82990a3214a41538aab058a0b0c15f8c690cbe4adc5b485a928550a661bc8397071e0e4c19580190626046c1348411053201c42db84eb09d233d461145b78a965b2c634429986f20cac00c831302360e3c1c9826902360e4c39282510dee1c8436c83970e5230742b0858b0b220b143a584050c3e0b5c2ee922b262a0a62208c411183a12e62a2858a8823138460e42698a4209a425c8aff055e16dc2dc867b00e210422dcc2d5189211744f187090b264e022dbc2d5054e308c157867b082213942738cf7152112e62aa83af210e14c40b286f705aa4fac1b8846f2f561bd4379882f15a2224448f942b10062c3c2e48b2c84d3155416282c9058e5b2c210852b04d212e428e93f28973059416a9087110a50f45254269858a155413490872386294a134c2c505920b1c21089572d96155415789450a963084a04966e841f4fa4aff92f282370e5c107811b0972609c03882690a86162a134c20f0972609c134840b072e480475b86c527e912e61cb8393041e09a4900811b0d1612e42058eb70a12167225cc0f508c6151c25c8eb70b6e180a24cd7ff0932151c8b742698236083c00c8393071e0e5c293868b04d21c1490085a70a863ada2d3c64729e6532c271c3fd308509a6c1382690b3a056c5c185a684d3609c096812b004a01e405e84988237083c1cb86d30e0a0e5c1c780190626083c2dc86d30e8e0de428c929302360b5439482a7169a1f1c2718c95187e1a14162982104d11d1e1b8837309c729b416284e28e0b4a4cc1388de8da716e400c838f072e480436987f906e22d62369c2c50ff2191e1b894768b730e5c1c9820f240203d439485b90e961a143a38eb70896180e20589ff024a1ee448845b9872e0e4c1079201123e0c4c00c97e10816138c1628eb70a864fd4261849906e62a9c7fe91ff06362aba107c38f041e326a24cd07b2e1e169a230c89727d23b32107c499041e4fd4162801902ca0c4c16a839706f231fc90085a706e20dcc528923f0fba2984547840b0dea04842308d2110dd169e81684f10ff114061b883731495083e00c8313071e0de40b282d5055e1b4c91f87df24b6216c10784e3858230fa107c65f0cf649c4348820f0432177cbb682c11875126600c8313071e0de41d786d288a3197c39f43af85aa14c428e816508a248fc44387e10e6220bc31592d0862700641958393055e0de424c8313075e138c16285a70a3a14c40b28885149a114444398450e62297431591a50a025df44188cf525ca045c84094528b4f2b8c53a825d06e6199cc17949d04f22cf444381e324060c241668a5689c70abc5d284df15c62ef433d8871167a247c30185df0bce5db45dd44df8cbe0f5e29881650e7d0ebe24c801906f20ebc1628adf173a169c12e91c8875f0c4c9fa8ba50626006419583970e520de490083af00e2138c37f854509be4ecc6b983d701ea3adc225c8b724c50f5e32f8ba71d6e57fc73085e715ce5b6c5a043af872e0c4c24c801907260e3c44b85290e961d242a2859107ae2e9c07592010e52330c2258b491cfa5a347de98252eda0dcc53d96ad075d112e661859d0ce624ea1ebc3970a52164421f8ba50cbe0c4c00c838f055e0de407a87af0d26218c47a8b3a853319cc14c4313893200641958393072e1ca41bc86f706260f5c5d28b9f08b614a444b87210e4a16442b0874b0db2094422586730c3e0b5c21a922b262a0a663e582988b53502403843d7858a0b2416385b908420f5c8d28b3f176e2b9428f92b686271bdc24c801907260e5c2aa85a90c8e0c4c5d246478aaa01c432345a98aaa00641958393072e0de490085a9174a191c38284e709ca33dc2d38f0b20f6065481645a9858a0b2416385b9195a50248d28c010b511c1690083930aaa006419583970c8e139c27295ff19ee1fe42d3c37314e5126600c8393072e) (ReplayFast.packedGroup 6 0x4461158111045e3c0c057840501d62662088c3e51dba04e41e28035062208c43b487630f02250c23e8f1509d63b9c17694bf022113ae12685b5298600bca6c88d0893308c418d878683e711f423f8f231e4e055c38d85812d790416177897481ef09cc17781f2815f02bc83281051faa01241809025258e06a40d59113224e0e54882813501ee060473680352672447477a84eb09321dc43b3906703423da489481d5271913ae1809025015e419407b81811cda022c27540f7815e41940828301258e03dc06c8e6c81ef3d9c0579065020a0c047ea90250352444c1ca910501ee4434175891b0f02155c0e285132a15155e0579065020a0c049638fd5204a06a48898395220a06ac893831b21b64ce4915911d1dea42f424c94de8a273d9c0579065020a0c049638fd5204a06a48898395220a443448d87810ee6036c027822b03423da411f8059010a44a413595f50c02183a180c0af20ca04147ea8301224e06d4abe8efa860302bc83281771cda44340828fd502ea3d9c18096a11df606cc04480c5243a4414359891a860302bc83281c50b3a447c2ab817521ae0ffc0e481771cda04147ea8f670262144c88d911d07c655f477d81b306024874115928303411676057906502ea3d9c2ab86028a27144c2abc0af0e0d144e89280af20ca05d47b3847b223e129405790650a26470486b452385d658fc48d41cd8b9a53c2082c147256a4a4c7b3810502760732082c105039b441481283950b39041694985a9223a041420183fd2615041681285b70ef61fdc2d4911d01d2051c0288513010a041488b81cd0922122c2568223223507360829293261504160a3812b039a409488f814700a216a488e80e9010a08ac2db8781065a4a4c7b380370aae041425a911b009a1da4291860388f64492291d339030a148c77d4557a23e144c89385b927ea155c21191248b731bec3908f3f0f8107360a380510b5244740748085045640942db87830fae4a4c7b3851309ee1c0c0e6833c8b6f4a4c7b38a29221916a62d492931ece06fc4259105221a15848128a29290e16dc254911f0f0a209425a911b07ca122c289813b1aa6158c89287810ee60614b148e6c8b6f051c2b09025024a009489381af2c423bea2d4c561204a16760a38125004a444c0e4859c8b4f03d412595a10db20d322cec1ad017a3bea2b0c1472569148e0628e6c80bf08fc02f4513839602bc83244eb9dea0292057c0af037e485c9a992aa89330fbc1f183e9223e446c88b8479894a4e72057c0af224e068c0cc8efb204a06fc20ec10126ca2e0a057c0af037e4d941d241d989a6489a0e6c2eb221904161f583e5222e446c1d494a4815f040481281951df603e47b381050206009401680af223e369c05e807d00f2037c88e8569025612dc23d9125261614a41e188e927e902be47b814b224e066495a902480e74a84af0928680c7016c03993e31aca0734039802704c254340e38673015e1dbc05a8d6500b6018c9f1927708f20e5c0c8841d0832102494b928b03aa07641c79277072e02d40c8851906f2454c24c84eb183e30c2275cc6d2d7e47bc5db4499abfe28b20ecd277072e02d40e3936504d643947a58e57211e416c84e907307d208c409d81d888f33594039950d00b6018c93b93e3016a3f4c0bc82c3071e153c31843d5837e4db42b497e4839b0e3c2a74063aa1a49dc130928b03f202d40e3817d0232580404084311c7a532a02dc073004e0984a8681c70ce602bc3b79277252e4a2c0ea81f903a200bc12480b504d6155429481cb2ea6472c08c814f2c025ccc040812f0862113c0e697710c3e1c0c9e985c309160f5455c805b20da41a423c906a80b7016c0318ed51f62415cb2c831b04621e843b8406389ba018c02e83eb015241547d6877106361e8202dc823103a1e944a180a92fea016c76492a31d450f56381812f0aaa395c7528e671cea08c41ea819b1c7d0f567258e491c5600ec06397a2839b02040e683d528325b520e6c12f1d4a155413585d9039a118472b849903861e4c27584b91d1a2fa473944eb9ce23a1c74196071cc912e623c8e80893338ec0638e3908f238da230c3c50152250c3c881c320a2408a0ecd2a111a102be130928b00e607e401780b50ce6192c05785292ebd02be32580732a1a009c93b929727c6098494581f903b200bc6b280b5015e4ebc21e817929865cfc1c782610a9e2a7c39288f2815f49dc6b281c70d320e3c1cb854f1e1a049475b4073a4ee02d433981c704c252e46c68073015e5afc161816b00620efc21b84610d7e48a47794461877e19cc41e8436815f49dc0e396bf016a0984a5c807313ba474c1cb818902323c3421e83bf0062480405741c785c2059c9ad40739b1a49d4130928b24ee092405a80730a52071c7d0818d077e1de2210c25905663af216bc69f0b2105a63798168807f483416b803f089e19ac27584210a4602cc986442185ae00fc30c842101661f62210c42109c2131c31f89d312b626c40e789aa88431bdc3428db300321622208c05112990c4e585838717510b5e01f860d0a5218da142c52910a100fe01f9667072e0e64bc0403facce113c321852927de19ac2198c3d0b1a164427082d700da008c010973f007e0a2410283431e4a0a144c4831306e622fa189c44f0a52164416b8c3d0cd61a84b33864327de)))) (q (q (ReplayFast.packedGroup 6 0x8b639481a100d601a4036806f07421d2c1c790451472063208fc1a113a608b428c85270846047c4d8806900de11643658685267e14ac4d9843f009e01cc4dc87050cc620dc997873e823f01a40d0806f08b208b42118527085210fc03593f509ee1264a8480af0b62013c039805500a6014431f8ffd21f246648c78e89054208bc1f089ab023e02e22d8d54b0a5626c438289cb106e4cc224cc06900de116434292b31ab61264265c0192d0d12664de806b00de13dc02a80530c7e53da116c9b3034208b44d5843f00d201bc4eb86ff08b2492c29580510a42400402780730e0a20dc496422d891608b21e8c135093108b6264852125d646ca0d0c22d0342007c00e8021004627020d0c3d1009e0144265890103423adcb0f894c83430f442658901009e014c0288179030606147d1931f072a0e5c0d08f5d015e39bc02780730196014c4d988f908820a8496d8e6689970f444e98051045a013c0e58c6f1d6e14ac517889900a647fc039806900da23e415080af059614aca79870487a3014c02792b307a226f426588f912b601cc10c81b521fd0f461e892b300a6007c00e804f137a01cc26581a712b604844d58faf0b6223e2265c95b256626f402980511f9a086447c43d191f24acc4de838f12b60f440298ee8888f0acc057422d845a0f464ad838711f108b61e8868b00aa013c02880731fda45f48bb83e3045a132c7be422d845a0b941e8917d00aa45dc1f1804f00e6032c0288fed0d1625d43c08805088d08b61e8917d00aa45dc1f1804f00e6032c02990f300a23fb43458045004201b42f18f7d006e04c42239373100208bc1168943015e4334b2c8205051239ea2f1c3d122fa01548bb83e3009e01cc0288fed0d16132e06584471002250c0d39659206605ec73d43d1899614ac1e896cb13a600fc4d9852f0a66191a1e8c52b0bc60f4463f89d30f7228ea2f1c9cb0a5601ac02a805100de13dc23a84bd1ffa4c6c8cc44cb8996274c342832b0cd61a9a265c6b30e760de44e5946f113a226c44c8d9125c2210c3ad85e3137253044de84cb11f2019c4ad44cba98226f444c805500a6177c26590fd0a4e1c12265c8990d86015402985df2732272c035806f0e0a15044d584f3099646fa2f1c6e300aa014c9de87070bbe178cac589bc8e0f198cbe046b380aa245439d803f12c622643598705a3a226c2379c37116b51b4e293854e8d9b153ca9085508d8b015402886c90f791b0e28c89008d7b247427b46b38a4e240232cc66f2f8d191e4d5891d136118fe23a84c913d518de0c69669032118bebff916e83bb1bf40ee461f9126598a30cc0f51afe1b5a301c67304be19621aac25b06e61cdc1aa46018d0a24ba2e6c68118c116de7b1818a8b534a4c0c7459da16e53c438e458186e629722abd4f330860ff405a94eb2996264403a4513827e034c20a44eba0e6409c0cc91408897167c27a42dda30642120f9d085235640ca0e0c45f0dde0b3c3174139889612bc9f4411183821cca082c54700e103de16c933481530b7418540958b2216343d1962c80e73c2c04a8edd00e605dc09c8f0300a2023e1ca8fa280e7025476e807302ea3b1c0478e3f02723c0c0298eef01520b9417f86c31dcd02a64a480739c7e025476e81391e06014c77780511d7200840368e9f026204147738073015208143e1826b022213aa054c0511d72014c7778e9f020a3b9c04a8edd02723c0c010806d05ca25d43c0877301ee081c13580a90223033c08840f79d3e014475c82e512ea1e040298eef020a3b9c09c8f030262025476e80551e320c442da8f2d04660f9c47e811080e738fc04a8edd02723c0c07b82e500e609c4088c399015d03de0288eb900a63bbc0828ee701ee1f0a039cf1500a23ae471f89750ef61e043fb877300e6282c2c380551e320f8409c8f0300a63bbc0f992eb1e5a122c2e286bc820b09cc71440f79e2a014475c80951dba04e4781802100da01bc2d180f71dce081423f847d1e4e3c8cb1e871b19bd025602a8f1900a23ae4010806d0266044404a8ee7040a1f0c13585a3020a38fc4ea84eb1e2a0e9c3bb80551e323c541f0826b00a23ae4099831111a113ae02a8f1900a63bbc18885b51e5a08cc1f388d0878b05f4793410582220254773806d004202d4102409580a23ae409980551e32014c7778039045a0f1478a851309d63a7c0828781084e025478f44eb80a23ae40bd84ea8a27014c777811100a23ae471f82731c52252474f43c580a63bbc11680511d7204cc02a8f1906220f841e28e3f13aa09cc46843c5878a155c74f43c580a63bbc116803900a23ae409980551e3204143c08095078a3c7a088c5131d3e04444ea8581243d0f1621483c48b03109c2148f15078b11fc793411185ca014475c85131d3e25d43c087f30ee61df401b8133037e015478c80531dde008c18894171e5a160477383c50ec6530c78a83a72886014c777822f015e04e478180551e3200840368207292609ac71f807302225ae438d8f22878b015478c802307c20f122c0c2e500a23ae42898e9f12ea1e043cd80370266015478c80531dde0c441168c89012a1da471f8f1f07c2109c78a451385ca04e478180531dde0bfc77385130aae38fc13994c91911155e02881bf18b5144e0df89d502f61042275c1931d8d0f16a618f148273014c028811b12b5) (q (ReplayFast.packedGroup 6 0x148411046258eda1394273871b00d6442c31247cba40213b23e4c25f2ea91f0e94981888f7b5d840c640fd81fa23740c447b38d16155a03bc55500ed1ebe07e81188f5b0e140f447a78a3210aa3d2c37304b609e23d0d6dd00325e02311d22d0a76507a02dc62300b5013e2a286ff009d1e16371886a8ef739ac83180cf1ca91de616486aa8eef130c2ac461981fa5f1200ec01d0c31155e00e855684d30074134405b803a016a142c01d05091dbe00e8a8280c70074031476d803a2c9a3afc01d1959109600e84248e1b00743864751803a32aa22ac01d08a9115e00e8456868b00741a24747803a3f9a3a2c01d267914ee00e853a8e870074a2a45bd803a16f239fc01d281112ae00e84aa8c0f0074303410b803a042a1afc01d06bd1cde00e91f68e5f00744854709803a1cba383c01d27bd1c1600e90b48d9f007445645ab803a16aa365c01d11dd07d600e81f482e300740b846c5803a31ca361c01d12ed010600e80408d7b007467746b3803a37fa355c01d1be9191e00e8de2882700742094315803a0c5231fc01d10ed189600e86aa8c47007441c45e3803a27ca2e0c01d132116c600e8c668aef00746e84571803a373a2b7c01d306115ae00e8dc88abf00746e24539803a3592299c01d1b7910be00e842e8a5f00746db44b9803a576a24cc01d1b5d119600e8dac88c30074b48445b803a361222cc01d1afd10d600e8d768537007414d442b803a35b2210c01d1aa9104600e8d38878f007469a43c3803a4b021b5c01d1a550cae00e8d2886030074232429d803a344a10ac01d19ed068600e87d8823f007449f40b9803a1b3a042c01d19e901ce00e836a80df00746794031803a00c2036c01d010901ae00e88ea80d300745e6405580aa46042b4917a80ab157c14e40539ffa3ee42b48ff880a31984210404f871e1d42010c1b31f3d007e0cf8ed0803b007c0d0844f1386047c01086ed003a068421f86790cbe217444e885b0d26013c47c40459f9a011487a404f809e01cc010801d003e068402a805300a24e5415090ff21ea15ec022c49321f1007600e85e2803f007408f804500d214bc00f806b023e1bb4034804526ea2592035c01d12c1007e00e8045023e01a4377801f26ea276200fc11f07161bbc00e80450e761534034801f0342104421f804f00a2048475a806b13fa2284a05851d0eba4cba035c01d008a047c39d854d00a204840298fcb0432241408f838b1092226c40b8051003a011439d854d00aa04847f883c700a63f2c10c8215009e3ad40348a35098e133c05c8e4f003a011408f873b0a9a01a40d0851d0852116a034c0450342007c208801d023e1cec029805113b628444fa853912d6153409089091f95011608f801d008a276c29f840f00d205bc4c983850e76154497583910b6101a608f801d008a276c29f81a1003e104450892eb08ba01a44b59433059e0b3449c834323f2060cb40851480d30114027805119320de44b581a1003e10440228a11003a276c08f853f1092226cbd782cd1132117497585950dda0b5499d899312724e7c1a18c00808b007408f873b25d6008429985510c45008600e89aa803f007c08f873b003a154200fc01d27ea18fc03581a11b02047c29b91b4803b014400e804f003e072c75b401f80aa014400e84bd00d601bc35e811f0932007c08f802128be25aa010c01f264227d200fc1a100d201bc22c811f0a6e007c41a91c7259626f43418946803f068408f853700aa014400e84bd098e10fc85c856a803b047c39d801d0396153c00f84c7003a072c0df852b023e068421f951f02b605bc4c489b30ae220dc41a91e7238e516200fc11f0e7600740e5805500a224c4362801f037e14ac0d0843f008a24a44b1889f27ea1d740104045823e1cec00e80238396153a010c5210add007e70d854e803b0684034806f003a116400e832b023e1cec2a7816f0a12007c290815b0a56047c4c9838524721f6c1b888cb12721f249fa401f809e01444ac401d865614ac0d0801f003a15ec2bb854102e6015402889310342047c035806900a6007c010806d00de113c01188bd286e177c08c975303220b2c102842708560e842e08379086a19d403680690596014c027805100e647fc3fc83010e860a8444e89191166265c48640238342113c08f8053009e014403991ff18de2f14011839306020a8448c8c5f1209008e027805103422f141b18959089e1554034805500a60114011806d00de0e9455782cb1fbe09ac05a97532b0a252410183c30c4a118425c8e888c47015402891b52572467a2f1cac7023d14be299852f13b11046034805500de10422d8c05500a245d47f584932301126629e853713e9116e02a80510a7e3ffc8cd84932361104648a8458845b0dec1d7411f823e274c0e58499045a11dc3d6806d00d601bc03490450657013c208422d893201b437b81cb0e5201a400f8529045a0cacac1838f0c9a0e841cf91d905961b541819752865701ac034801f003a0084011806d00de41142a1858b08b62702116c52900a2072c0279577194a3264195822c8933068422792b300d201b4037862309320b2c00c8529039601ac011806d00de02d40c8839f069a3eec17f83c3140d12660d08529039601ac24c858b0b62275cb5745b1839601a4036926b00d6013c028806f2339126629481cb0a86) (ReplayFast.packedGroup 6 0x39e431b803501ea1054509831f2219010611193f528d6054407c805f1fca41ec0998ddb080613bc239849f051a44b4120815105ca03d45158041015e3da40698ba28447054407c907b1bb6088c8b6856722c2100c277847309ee127c140828d91aa0c0a140c15120f6088c8b6856722c2100c23984f7050239e40c686372d4203d402084608503017c7f2907b04df05ec0a34241ae6603ec0a34223a0f6017c7f2819982fa051e0c9902c827b2354a8240f980be3f9483d819f22dd022e317907a80cb050406a946b0889017e02f907b011645bcbff8199083a40b202fd2930396017c8b38f7b027a01948b083ef011645bc2ae86210916354c40e894301f240b40bb957d1cf2596478540f9a2ce3dec09e848b22c20fbc8b7855d1aa620744a1879d030a58a473c406580ca017c0c1881880cb017c949879c80bf072c0a38ddb0c4212b425784a322ba01342b0902d00ca100c07488cf04564f6c016802b004a040c07c801d104a3dec8ac8f8307c209bc896813b04460e5c057805f0502432c23f824109ee45b487588e9030a082c73c826b0519017e05783e1009a1e043b4805f01924ffa111d15104460e72137c561205a022c8b783951045088e8ae824f0d8649747de811f2b1e44b48b890eb26660c5c7df406581161884256915d22c20f8c2b0804d094612bc24581471bb6498c949802d02063dec01b8821072e02bc06b882522b2088c3ff8395225a09bc09d8064904b0ffcb9f88e909ed2086410916e904706c48a84821a2a206c48164621828e18840944701849a4cca310d27f205a022c8b780252c4206bc785408b91ee022a137d12d046208ec11b90eb221a188486540a784de47048ac408b8116029c3808e78900f4ce48b040a7814e06140c0879d9ef6459c23d916c8117459c053808b1cf20604053818522da11ec7bd408b8116457425a9619035b4e74bfe408b900e40b40458035035a44b48b3879d17a2591a3cec1ad25261d5cbfe41ad814e0e540d69150848b0914b1b9364835b1e747858807035a40b2403c561014d1e760539621004a4d92053c0a709e2029cb0c907b205a0654c158f0a8eaf44b411b8756814f41ec25484b522ce457402683e525263dec01b879d225a201c73c88210a2611ec88680a722d91d5e3ab90ca814f5ff42119161133a029a410d16720f6391c2b2916d1033108cbfe4807a52612a47bd916708f645b421697fc8f3b1e749b3902c8f3b50549499367031118be06680c70b0f4ffc73c44619e1641ec89681950ff218bc81681012c16459c83d80af006a08ec06991d722ba2f4445c405fa25a1e6c73c803501d2376c05780cf0476017c3b4917107c20f948ac91670b0e05542308f0f049a43ac86588c3248252542d182e5266628149c988d70df620423b6c31b245643aa3abd12d1bb608c411d823f21d644348b8963913511c0606880c522c215f699c8f0a85e304c402481e3017202bc0bb82351cf2230c671413780720ffc2be907b0e02376c02482f102a213cc3818193205a03ec4698119225a0b9409b431fa5121fe2178cf7b07fe15f483d81330092078c3808ddb0e72055cb1684f322e20c7c389871905e25acc36b8781033a064c4ba9151205a0b941b090608e733dec0f1912d2666537c708470181aa03348b084271cf115f62be8e7e8cbb05e48164639aafa3c2a310c2492c6d166606a83e32e75165e19f89e70611004e01b85990b2e004a2fdc14d00d917464a188568b8f01341f28512823f092408f44fd8806161c73f449b8df21c042794473a5f213ba1e1c1d50ba10ee612883c2876f100ca6942f5826200dc02483e510410bb69498181193109fe790827784ee06bc0d58eac84ef3afc0da8f9683cb07941c5838716450796572838d178d058e5be914482bf1bec07a83430eda1c82005c049046e0bb477289750f3a1e0400594a2821f394471f819b1cad0286245812109e23cf479a82e91e6100ce08785290066113c2d184f903961644ba0815f2cce585c050415f8a52113c0e585912b861d442a9410f8a3e117c27c915304ee2d744e889cd02ca058c0af866317ce018c54e8375181607ac6608473111e223444383b9076e1eac3df92a909fa18e413f890712be029411e87710ece1d5c08781e484ef13e48a98827288d0286227803f0c421622019c739153a2d741ba865d00662064050851f1816223c3d58d91111a11cc1dc8cc1047a0bd424d81eb0e06117c40390c704ee05e40c1818520363d3c72d85c7021e022c06780a50ee21fec3b385fb08e22492403c3750b46201a40ccce51819201e27c820b2a1a454c77b427786ea0abc0f585a3074a55b486540a180660abc28f8b5d153a07ac2d1852903960e94ab690c68067147c5ae8a9d03d6199422f84f906ea302c447888d110e1eac3df92a9120e09dc31c8259014200cc27e815b15d60b3c17b810d0312072c84647398cba018c5f3449b96ba1974620873915f6303c28f867b0bde126c940922f151a0abc504473980c61ce45658b370a3e0dd460596df1161171e2e3942d17a91ce622f85930bde331453e851f198119761a7865d0cc6147c651465d8cba147c39c8b5c900b0b441b88da09003147c39c41c18a7a07023fbc53d0a6e31a23fac26702d60da23f9c53117b51ed6bb287b48fb760d446e818a8fb3147c39842219006))) (q (ReplayFast.packedGroup 6 0x493209bc4110d8a1c9208fd31d2691003e1cc8397027a003c9f180f9249a4d2207cc561023d003e09e8399072e44bc020813d026e0e641cb800f04460bac5a2400f826e0bac09d800f027a072c1cb81ad04de03e4915924d219a00ac0e8823727b63fb448d87810f061e6c3eb9513067a09ac2b98cd281f30bac09d90f301f208c42b0903314521e0c3eb8b7b067909be976800d21e603e410c948716ea5fa41d785e4835b04f41cc83970445003e09e813707320e5c0d68041001e088e48f80a901f1003e57681cb072e14040e282c5042a0b04280837305d6088c866823720961f443be8797001e574a111c3df15b2239456b813b24560a248798e7b04620c74772846f08862b54271917c835b04f41cc8397225d04f60738399072e04f40d68041044615849ed8025020602f41b390e1204e3c0c1a882a515d9088e1cb8399027a06b4111424195b60dd452d41998dee06642424223a3e63f720d6d24d001a4f8c976902109e90666361871e828f3f041398e50827b04dc09e82eb008104f618b831907320e5c09e8a1727c6288c926838715b651d42b08fcc827b0df40a34137826e04f41cc83171edd04de7b083971efa017c09b85611e760d441cb931506d2051e1c38aec827b0e5c7be4137872e3df479c839925ed04ae1c6838717ad03e607c8fec823f0d9c17093da81534a4c05493da81f30c6c87940c58c261c9205cc1250256119c081898c811702d4148880f140e0ff410a4065880e34da020c0410116017e020805f1fca019478580c5034e04f473c406581b2010473c80d1100d010605c80650082503c72380f91e16017c7f281a70cb9010605c916700823decbfe847b084645b207cc0650172017c7f2948520f604dc72340658172459c032915d00823dec23d916d00be3f9407c907b032640b43fc9343015e047c17a852908e903e605c916700823dec23d916d0cba01948ae80b922ce01047bd847b22da5ff402f8fe5033215e423a82f503521d5c1ca915080cb02e48b380411ef603e423d916d2ffa017c7f28423085a458473c83ef00ca06b42bc916f035640b40a387712cb218e20a3c0b922ce017c7f280411ef604c401b8789103e5aa4903814709b906b607c805f1fca01047bd80b922ce0194bfe847b22da108c8b083ef085a39e40988d5302f22074b2e902c80cb010405c97fd22ce3dec23d916d0846458483d852900c9051e198912d073202bc117823d046a43ac8b883c3219503e605c916700be3f94249915d091601040d640b9814e02e483d862f0aaa017c7f280411ef604c401b80490ff2064c8169343015e047c65d80b920f6017c7f28193205a03e48b0819f22de0f8c1f4915d08f2456208fc22f046a43ac91590ca8173072c053c0a700be3f9483d8193205a4d4c3fc40a782aa051c8b080411ef6029c8b6847f22b20ffc73f84f7023e02e406880cb0b0d047e1ff815500be5f7c06d806d00d624da05cc0411ef6029c8b6847f22b20ffc73f848b02aa13dc0a3916100be3f940788131006e592c8ae83e3023e481c3c3878b01721d5a08fc14722c2592c8ae83e300823dec053916d08fe45641ff815509ee017c7f28223023e432c1788738823f0ffc02f8fe500823dec09880370092047c057824122a20e1c18c88db225a1c6c8b84241872a017c7f2876d2259088e0a3916122ba0f8c020805f1fca063c070806b225a1ce43b690ca814f051c8b0805f1fca01047bd8131006e01240bc8185205a39e40d581a901a245bc8a8964b072e0e548ae80af225a0f8c11d87390ed2029c865878b09161db490340b980be3f940208f7b026200dc02480b90e3602bc8b880d707e24f420a3c223028e40b2111c0f902ee39e4111840301d20554036822b00be3f940208f7b026200dcabe8f0b2fbe03140d99659094a45443b8915d072a1dfca7389750e0245c2111c4fd01f35a8407c414780be051c7f24199a2de017c0d58fe482a7230ca8c4147834e15f2020c04102ea40b402f8fe5034e5214785413d82ee40b209bd6a1028d03e602f87f88083017c7f2907b028e01048b3805f1fca41ec099804901f605f48b6856502f639e401a80cd0ff25a849a19161015e0fbc289912d2a0a432c4618eae808341ec02f8fe5028e04f48ac83ff01f201042bd916120f618bc2ba815100be3f9409980491bb605ec07d88591cf218dc01a82e50332234c279912d0eae1c0c09b9017093654ec8b8921907e243ac3b287d702a504de1ff815109e603d402f8fe51bb6284c51594bd219645741f18136833303e407d805f094e150447194290ff104f683d805f1fca09bc07c80410af645842ba83e9007641ec317855500be3f9409980491bb639e40c6863701f603d43fc9343015e144c89682fb012a54148b888c3047a2342020c05f1fca41ec0cc822327ea054407c805f1fca41ec09980491bb601048b080d504821afc363849f09de235c1ef83f9080e45648ae91710e3e00ec1d3813d219608e49c391e48483088c9fa8ddb048244b446a87130605090683d804122c2088c9fa815100be3f940998049048211cc38883ff07f20a02120c04122c2088c0a8805f1fca41ec0998049048213bc46b83f9080e0a068ac915d22e200ec11f8598848341ec020916101aa088c9fa815101f2017c7f281330092376c25284e50326457481683e302f6) (q (ReplayFast.packedGroup 6 0xe9e50a85ea873b3e3480291411c1a43fa1cbc561252606421c4ce431e6e3a540cf85a4829f053cbb54381a686256219bc66b07fe101c86c408582a20b1c3628381066e00342618085080e003c32184cb09864fd48d68151094e127c2a788450e5659cc0b6801d2ed50e060a88187010a101c1ff82c70d8a19ac21e86a0866f003c3a89619066e05f42ba8ca4866f0544ba0808486630064927405580aa41fc83e9082863f4fdc1bb4317862e464218cc04925b10c5e23d8cd685f71bbc454920e855b035c0678e848533224429686e7099a15b210cc3730a6205949098a69105e2244523415982ca14c439a9213110e4aa453441378dee4552097c5dd2b36175a08fc53f15f9042e2c982d108ba1dac40240e7a1e244441508f10817700347344017802e16ac342800d1ab5016616a825d0cfe08640338ab50f9a21540d382ac802f0034342866b0d4e114c6ad861700d60e92006c00d00324a9a006c059001a0e4400a400d858e003400b812f01ce003c164805901760b142a880bf021604dc08f89bf05321c943bc815909e20bec83c8f07032a40aa17dc8fb16a90a669f490b71d523f6c65285a502fe0bac7708298823f27b408f42f581e2260a09bc2c9001a003c16380590176154405f80e72c323d92085c649001a0b1c02c801701ce0b14b4687070846106422681371e4a1c9446683db02962024085801485e3013402590f485cf1b0481742a582de0a9216bc379002904deb4689cf026d0a962a88570825f039c1638059025e045c0be8015026e1de41c8864f283904be1638059058a04ba0d6c0b50359077634381dc850b0e4c5924223880253720d0c6ff0b91058e2bf8fa8802b00541ce41418e76220a085c3630215046e08d8f02823f300430840e7801e0b24163805901760034073811f031615442788630827b059c1c8411f82a2047a097c98b0c1a40c208fc66b058e021409b83ff2e865692073c00f00b20b2416380bb001a1c2205dc1a10a520b5c3924059858e0b2400780bb050a0b2403586170176193c321834b072601649f191d906d21b0436486d5020e1cbc42280d582d600c202cc0bb059201ac1a5834307260034162800f00b2039c30b86430c9219ac06c80d50e261c641ff8a0d086605fc64c40d58e1203542168e47141e058c8a4405986960d0c324811911aa009405e805881cf003c0c882c900d6185c05d864306860034162800f0cd610dc1ff804101ab2ddca4f861081770d2c3a240598e1205f47b1400d858e01641a587070df60b24163873f00b20d2c39786c100d659840068617213e0e4c4cd82c50ebe34bc01f848b001e193c8ec81e10176035471782dd1c8e334c140835107122bb206ac703141e16148a3907522924314871914f0282035401c823900965ed205dd367098212fc1e784210a9d0166007839f05920b1c39f87250d5604bcb3786170d361a7c34b875f007e122c324868b0e06003c02c86110e4e1f042dc91cb072202ec07383630c7e454c08f908b214211f47a4411f9f6e3b3c98290031e39039e6c489b680bf05bc2a7405985920b1c39f9681072200fc9e6854e802b0e7c007c399002a03d405489ff038a088c08f805f001e072c0738059027a0b9c28e866d054a05d40b6925d060e0c2c7b6806d05b65df441e8576854b0e5c15242e7827a0e6400a80a9072e48046cc413d87320054054839702f20a9202ccb9306e629da00ac11f002a017c00781cb07320e5c0cc828127c651d440996bb02ea05dc0bc813d0a3a0162140c28106ea0dc4538419994ee0dd459f413d967a0dd453a411f838a005402f800f03960e641cb82c5174a04f40cc81c5042a00540e5839727c651d4409811f02ce05ac9e496c300621b2436a864b108a617c137c3cf09810666976800d03320dc45668381225e0bc48798125252608c4077950b1ef9066697682af17262ce45768be10cf609bc5cb81990db22e542908a8684df4bb45f0865f0dca179cba692812a9e219428e82e7091a2e44bf48b8e827b003c1628ba5072e0054976800d038a017c0e5839905ca03d411180a905e206649fa826f07022f8409e8b9684df2ba4573813d8a422e1202cc13d1d1e43441398a5c802b016418b806300b20c5c1cb93e300be003c1cc96bb05ea09bc52e96cf030205dc00a42f5862e017c00782f505f50c5e1cc8223029a285a17dc00f14462d0a17ac37514fa0e34526426fa25e0ba4866405980b2003c1cc839704de0b9402f891f08960bc6073912f1fda43cc09a8231066a1f443be891b1efa05d405f8fa284df01641cb826f02ea0a969008fa2851b14744ab426f801e017c02c81cb07320e5c157826e8503160459c426f9b36167c8978fed1efa0f6417580f112362cfc59c8acd2a161e0c29b825d04621f5c92c8336844703d41cc839727c64ee485882d90ca60c24a178747292101661cc80a900b2158402f811f001e0e641cb8cd304460e1453883751671088e8e58015a06644bc7be801501e60baca859591046243ca02cc56100be047c0078399072e4a4c05480590a3254f202cc26b00b2088c281837117cd088e2cf8059a25e46148198183030a3df473d8a2905d660e43c0877300b106b6339806f27c24eba09ecf8b05d644fa08fc39701f100567be912f219a0054819400f801e4a4c0ba80e707320e5c08f8fa32be6) (ReplayFast.packedGroup 6 0x25bc5e280f511e10346336805107220104057839304d610ac3458e7d01a22d2402880a506ea2d6c16c891f0612118425e8e13021e2abc8ff8eb7046214ac0958bd718be2ef2095d18d02364d3c66e965881a34a4c95a818a814b48d40958b36811b096433d82b30cc2476cb70888f275209e43d5925b10b61bac0f3827d055220fc34996590ba217e2028c05116122e9c1bd846c80a32c243508be50c4202340348b5b174e476c447925b00a2196c61d408d8d42197404686a316b5023635093e300e2306458482590cf60acc32e8c2f0cc2476c1ba96e1111e09e46eb87ab10b600e40f3863b04fa20fc349808d01a202941f887710ff617e42e1822913922eac3b384cf21cd1a8e31093dd2fda152a350c019071e02bc15980bb15d901463438051070e2e9a34fc62116251a7600c865c8d37468491191b68cbb287c32e812726a6521492b466d801e02ba332c1772205010e35c85a70085197650f81cb0c35194e9b392dd26c910769dc9679083918fe85394612309013e027838f28f2072c368420f8396083a310c38f0c4118be5618d568c37186c0cb46218c7e072c36491d90d9218bc31f86f7002a0e84294824f0ca618847ac92468ca7093c97a978d27b24d32327c197290e3e8a324d12f2aba3fb231fc6ff0d920e3c1b3816f0a9649aa31cc3a12afa2292317c38f279118861c790b102e248b404a8399002916fe36b893d274e16fa30ccfbb1c062bb230bd5510aed099e43e836906ce193413382e11bd117ee2988c868bdf4cb4616414d839605322f2d047200a069c795414d829a06040c18f4709dd177600785ab05ce2e2210cc51d04310396072840300d5007e0da801e8bb7072c0c543cf91ae0f3a2ebc1510d89011e02390a48b93101c0ab806c8b730a8479345b78e2e18622d4c7210a761c722d2c2e10061166611e883289db13b406c87c30791165e06c92012205161e29b8ba88b0305ec652457fa08646e40d78f268afb33243d38b188983132409084c085df2d145ad82c11675075e1778f52821306340c8810903ad128e99c94850b210daeb50957d0b210a760c181750a29078627284e700d601b41b5829d03c234dc79241e1893e1b54792824d002a07841c8864d24910a7636a86bf09ca01ac273806d0df60a74792806521510daea4284a3093e1b5435f84e509ce01ac03686fb0602005449b836b02ee05e40b583911f4249221b5c36b07224924326864b258915ee0248135242915e60198b808adb14d42988c4a8a8327144df452d8296283228dc45d115d144e20380150032124436742f785ee2542281c349069614ba1b7cbc526a6495a17bc1eb0cca096c1b782d10fbe1f746c887ab0f7e4784483895f28960bdc1f6823b112913de23a851b25a513762009694899b1abc60c4317862e4644a02918e898334544f144bf8a4a10ac395840f09723dacb9489a7011512f6144827a895f19cc05a818d031e071400781c901165de476f843b07fa01b40fe81ff2c050e5e1cb85a889372f5c56589fb181d125e20280e900d911262ef85ef1f762e82151d7650b6d09fe33d8ad081cf0a8c0734021889209fc0108ec4891b06ac0d78eb288f327fc217446f82a20852233c7d1067911561448249083609ec466869d084e4f5a211c6f90bb5002600494c4861b05e497d42a5822a0622125c13111b5081e54a80331565075e07d830281770dcc0204095812a02ec0b8934d049605c404a81d7245a0b6494a80bb269a1cb49fa84230c2103b603686bd1a8d02560eb939101760b640b8922d252a1aa407a872d040e0c2c0ab96bd012a0c349a980ed00d9081e0a896bd02a205f427987a30b19075e103811708aa081c16c8309059202ec0b880f503ae4a549a080850549115616480bb040e05c416c8737153e0e4c327940d080e0a960be85910497468c9fa420785b203d4185830f153e0d040ebc74703ad05a612c816882e31154125820702e20a921fbc341067e01b2125c2d904960054329846684974ce410381710aa6102c16c824b252a3294074800f072a507c50b8309080a09342fd424b85b2092c1fb846786821c1a1fbc455040e05c42338a1704cb05d41e74171840e0b641c78b13092e55cca0680150ca6442c363865706821c3403691a902e2152a103c2070dfe2c4a103c45305b2081c94a82650497092c2cb426588de0b641039295256a119c232806d07ee017c25e420788de0b6407a865704ce0984132830108f203ac230874700da081c8d48309061e00c41c980fb281911e616c864d0c8a11bc23c848d093603a41ca806d1a8e507a24dc46f0e0e0b642cb448d880a1a8a23cc46f0e0e503416c94e3049705d4519824b06150a8e1518eed053e3be2237c341022e285a233c2d908ce47e416c84670616055c187824b0d65119e0a884670d660b640a8846f08f2507c23ec2531a8d11e616c929502ea165a237c4610d89119e23c846708de5072233c40306c6113c2334479a81a11be0ba80ba88cf054427b856b09dd118612788aa888b17bc97f41f38d561aa20cbc19703e508be11e822f220109de3458f0c836309dc0db81b903623a82221cec3036a3e72219d6cb276653a2211c50926fa2a5a20ed3e328350bbea2690c105de44aa20ccfff21f60c6c89e441582de15c21fcd3531d990f3e0be870887872dc45df832f18f5))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0a018c249097900b632e92ed254e00c4016804500e22c3c62e8bb1057a3012022c6f725da011465f802d0062414c32e985f084a0dbca4288a50c9e2c3428485211b31011600780312402186a016c045005a09149768cbf180a011437b8031284a2cec020865d06ea0dc45398b8d259a617a022c031008900b6018802d008b029c829865d240a02fc0cb4043899e3b72016c137048a00c437b92ed0e52010c01680af197e2294a4283a30e2e01140a4829f078d011638b8149197e0112016c6f7005a00c432e87292a12003c16e80150e2e05249bc819d00a5010e39286f70e3a4bb4016824500621d3c953834b069232fc02180af114a019c03680db01be0b7414f90f921ee15a482d406780fa02fa021c0f50d821934976865d001e2a7c0208be104de01f45a483210252019c05e802700850c8605a832084df003c10a94cb05020dec16e41298082003c5a48067008600ac094828480cf10a403382dc826f00b412280310dee1d3c32692a725da5ab4afe83dd07b653c42ce802f01021c943609595114a2d240078a9f05ba468c020804317c2019e1a8851a805b19749768c2b00621bdc976872900ce146409b94f1005904de32e92a700ce04dc137836d0a32147c01886f70e9e192c32e8c1d087a427c34d91630a2910f637b874f20a61ca438b848f06de16a415d94ee86db1bc42ca84852d0203d422e851f185a2d5460e865f307e4f345ee426f80624a9c32e8071185904de01892a70cba04da016c3dd216e56647a2802d0e4a0c0c18b406780624a9c32e8067026f177c61680710bc204dc6144067848a4a9c32e8c2d06ca223c9708067173d09161378aed006209149768b0506da32cc56843c7a6a245da1b6c6f10b2a197c22e983e84df00c437b865d30be414c1e393cc848b4a9c583403184de091401897e90cba0dbca428fa302f23664290896684df196c12286f70e9e4bb400a93e706de0104a4282bb001e22948818500848b010439486f720a612a464780f5006209bc94992a725da0054122834b16da049401280c1114a003c88c818884df2bb41b88ad08063414c01884a90dee1d3c32692a725da2db4329836c806300c4919947480631bdc3a7864d0e5251e40e493e527c600548ec88dd02d601ac05c86d504de00c2212d55d1af5108e2129360812f025c05e432387160e1c52d4315a6a613b2156c9e9018202fc012955885374adc5914197978a58340cb4221a0e6428c94f90ac82ab1fdc2fd8c7881572f1c1108bb4814f072c05c82931db6029c05584071e4a4f1c2a5414d95da2c3c5608b168157072c73f40a79db6001c00b86f7039605543a684ef24be0ffc21e4007829a3b6c14981cb0172001c0c284911cfe0a6c1ff8f250a22153418291fa800f072c053800f015e3b6c3818293029a02e427e8e7f07be101c1ff8f83000e44dc8a190271cea08f434680aa800f02bc156823b062a0bac09d833d0fa21f543be8769000e574a18ac0af1e763e1c0558e408627533423342f98a424002178ca8106e2298a149c179039605dc14942bd8922089a149cf471cfd09a605c815504d240c2074d1871e5606cc80240b9839602e206bca43188102e60aa80b9080603a4035923d00d902e605c80d70985092e2a683051869035e05382bd02aa003c05780b9029a1a841ca832d0e061c641a18349039201b46f783df07fe3e0c149842301ae0bc406c8ddd055a112c32491891c663df490d9177026217142cc40d7a90e02bc354832d114a035c125934b1cc60c8c5758ae50f6e2b82149d22b24aa0a4c93693e30aa2334c2cf8b770a6e461a15ec0b900e20e5497686a1001e1aa4a4290b70497521c9f38ba5114a2cb45e08b0e81af19248be91891efa012412540b98d660d0c07a800f0d420e5405380b9057a035c97693e70d55035e4fb80d6857b0c54a0693e70c71035e00780af0d52379c8be91891c6604e406b83f1047a2e947f68049001e02bc08e82bb057a39ea15dc17701b23e8a05cc0af01ea1aa405c82f91bce45f48c48e330272035c1f8823d174a244c48b8fed023a0aea17ccadf07160c4a05cc0f502aa1ca497691950dfe1d3c05c849f290a18f417c85bb0d5d1ace0e486a3069248f2357c9f12312401c0d98f2c8d575214452459f8b3e334a351c73f25e91a8612981c90b9105c60b88095001e48b4a0e90b102ea0e5450b4661aa4e018a21ecb1f0879182e07a800d272239a40aa84730edd182639283a50c1618240e281c900d9196e1a180148c774934a868390884310849e345f98a6a4a922e8c1672df9164e22d8673016a006c3de457d831210a40c544cb8a96132c2a7457b832228840c4451b82fe38ba267cf230ad23c7a246c9231f3111b611886da88c32ddc0204443a082123422143458b26146a194c08100f2139c1a242a989c2083a150c8f511320dc45e592d523d509f622f853110fd09e61579277014908a615083288377048429a81ba814b2a6c028c051014a0acc59b8ae90cf23bac576857d00a202941598b3711162ba2068c393015d029605792010d1609ac02880a5015e08a40208393001e39f4068894d23aa0dd45ad40d18d1609ac02880d1014a02bc1148391001e39f495a8eb704b305bc9484229801e04aa068c051014a09ac068866d015e04ae095801483cf08c42bd412b8d163dd406e978d1bce) (q (ReplayFast.packedGroup 6 0xe4c01880d900a60174915811b00c223fc02b4061818e066c188800f24623f347fc823100c2159c451900080c33fe4a6085a30d16070c46c87931fde1fec2da900707e217dc8768ff280bb0364000803100720114020805300ba05fc0bd80612d1a015c21386bb30a90186007921f298248641c091f526da47fc2b382eb08d90176007894c80af5a3422a4053801a0e4c00792ef1eda02145818187022e4fd43a291a28073003c00083931f72009406c8c5b000200c402280410726003c7a593fd01e2260c11f8231215a416c2fe9218804b43748c64001808a010400c8393001e04dc0128d5f209e0ba411b805300ba01840008e5700723d2c03380571f7203c4a85918d04864c54113826f04f61a0c84e841f07d2423a033c00f004a0e4c00c8045026e014c02e80610002395c85183ef07d64274213908e80af01140078025072600e400c813700a6017403080011cae038c1ef814b2bfe01b40cb8251213a0fc48564039801e00941c98019008a04dc029805d00c2000472b803902f603648e5894c8073003c01283930032011409b805300ba01840008e5701c60f7c18482db0f8a00e48c68067022e09440364039801e00941c98019008a04dc029805d00c2000472b80e300ae0f7c020904f05d200e4b0c814500da0944856822107ce12b48494001a09e08dc02082e904e600043e88335067a1c0c094834f0ae60eea029c00f004a0e4c0298309060e0b6c3e2808725264632043c00f004a0e4c029830905b61f1482d804b0daa0c1cbbd8045209e08dc02082e9007204dc539811704e6395c071806704a2104467083b900da427404884071dba428c065884680cf00940078041072604dc18482d9060e413c53982db0f8a416ca9d8045046e0ba400c8379215a315c0338335252648c2033c1d30f9e1f443cf8797043a086c3fe867f172e07a45eb4053808a003c012839300ce04a41a7805280cf019c020800f004a413c1398e57008a0ba46af813700320e4c06c8edd019642741c881ed04de463405b8acc80cf00641c8800f004a413c02082731cae011411b80d90622019c2158041209e0ba411b82731cae019c853851f16a5019e0bf8187203227847a54025826e0114020801906f204fc012803905d208dc12280db010e056c9a1805302de0d3c077831104ea019c85d92270e0604f455f83c2827b0114020802505d204dc12280db010e014c1a7813f046e4d0c188803906f200640ad816f01de019c91390bb04ea14dc290946481df29bc52e837714ca1bbc3f2940b2c35019e0298025008209d4139808700ce011417480db048a08dc09f813700320de40b7813d0e060a7c0b486e901de49341e181d1057a070c3c88797006607c215ec4db0a3a14c4398956311220fc4984429f96862cf436d86e3302104f600c813d2686011409f8041001e2d6c19e800d0fa21f4c73e877d0f2604940e191f5021e246c0bf82f882d340f40228041004a0ba406d808702de00649a1813706f2003c157870301de09041e18169170e0a7c16e82bd0af10b76020801904820abc5c5867b0a3e4a0215ec4870bfa13c4143429f8bbe17d42f88b8b1702341c35c965a82d317b40b440ef810e05bca0080ee810f006431d808681df0104012804505d2036c5a94067808a010401282e901b604dc1c9800f2526019c043934302f647fc0878273191229743cc88b90235019e949804500820ba400c800f249a18ec1c881d1268605ec1a7810f04e60ddca54806681b70e4c18482d900a5021e00c839307222894043800f01b60624949894c81b70114020802505d2021c00c83910e5a08dc09f8137001e14e406d8ec7129a4a4c0f6818b1e7640ec294842d053e40d407789412b99036e043800f129a00641c880450082009417481370a72021c3968245046e003c94981ed031614a415e80db0db62de45b48e99063a5fda15ec8f722a6329a14fc019001e04949318e7d001a051e2a788f281b70654021408780320e441a78245008a0104012800f01ba036405e808701b609cc729818903264a4c0a34245a4020912137c41b04864c54466827a848b003ca088137243e031c66d8019072207b44a6817f084e0e040bd8f1508fe47d20f6c41b2526065c1b192b5119a39f20cbc00f0af900063cb894305d209cc00080a2804b04dc00c8391004a48047738197001e0254006804500824a4c7aa82eb16b607b4aff90cf160611d20f6c1ed1dcd009673e82451dce03749a180bd203a00940c981251f8109160cd8fc1256a07b60ca901c826f04dc029419783363f0209bc261251504a6020904f05d20ddc3f3879900ce52540e887c520b5036e17483770fce1fa43cc8773292a028c733406785d208dc0f6405380320e42022c39300a639d4007907300ce011406c8f03032a409cb0683932276003c03380531cea05fc89f929308f63dba029c393001e41cc00c80530aaa019c02288f71bd644ec2b2913f26723c0c0ca961f204d0116839914109d6068c02240538726003c02980679fba41cc55781932686409a029c3930082003c83980cd00ce070c3c8894300a609cc861824904d61e5401a8019252608341c88a1724565aec9d390e1004e00ac94b8f0301b6068c8a040db825a37048eb84b1096e44d436b94170b66450a033ccb125264d3a029d5d70146409c0448045a686) (ReplayFast.packedGroup 6 0x261200cc0c112f200a40974011942a17ba006c03d058a00341648001001e010c9fa80150032004401b91a30ab60fdc99c84cb085600c2008c019001e010c006803d0a4e009422684cb002100962938146803300040078043002a00349fa866b0592006401284350c8600dc1ff8527086e132c0bf87ca8087010c007844f0a521d442c840438592000400780150086113c29485912e8210d2021c03d001a003c9fa84c30e86149c2a68611089a004201ec2c5001a000400787290cba36cc198869f2d0e29249fa80150d72130c4788045007a010a022d6870cba152a021c5271dae12249bb403d806a010201cc479131500de2268337234500d69fa8aa706e601da018c04119a626849bb863e804b00040078457073d006616382c90002172400a40118002003c18a82c70592005401e82848013285c1c840059fb63aa41758388800710ac0b7882d0ae100069008001000a4374022804100320e4c0078311002200d40018391006e04e4aff828305a5000e0078005000200641c9800325260e4450b80092a1a41240c440098012003c00c839102de225c8a990aa8007003c0208045000243741888011072604fc06381950346000c018802504623a644308009800a002400040318002001481f91b5001300c40048396806300641c8816f001e00c458184ca8013006412c839080070014004800325263e22004c00f008a001400090dd00220e4c11f82311d323d8443091012c32051425a841102f605f487a90f71cce468c4ce40038022068c0ca80c7008a04fc002801900123cec7c6810109e2475c2458f8507ca00e40e180030f2900e62aa85652c3e3e2a01ac72d0e56357c6cb813f018e06540d182311a7e389408081732c1a024c70b8cb5004a00d467d961902fa12d470f8dfb0aca371a01bc14b24c6475401c402585d6009426b84d11745009601b81d9197500460228001000a003c76e801119b6092402080190726010c9498391041a3a7c50b82eb2d76009401592631e45010ea088057243d00e601596ba804b00dc188929f1e5a16d42e94011808a003c76e813f062200140008249008209ac1618289282238fc9158eef0462004478c90911e464a4c74f82eb1dca533426b846680230114000922b1dde08c41448e3f001e5044162826b1dba04fc02080091d3e0baca6687d106223b9419e83e707c21c0c79694cf1e29002694980058002092402280410726003c01c826b05860a2402180110336002490080052822043c143922b047e00d4024923123fe046c17a91f5004a3c640258f2307e655aa025c1511bdd009601a93f12c0e1dc4648400999b64d0c9884005808600440cd800f00720b0c318800105120b1413580452462010400c8393240250444a6810f245647fc08d823105ea47d402980051e463c64118803500920f9424983d10ece0022008c00f00720b0c318804300020a24162826b008a48c4124804100320e4c6af80251cae480401a9411129a3b7404480a30ee21fbc3bf878912363d2c02590ad00a6428c02e81230022001484983e517a20f3411885c32432416a002c68901f60a0c145809d000a153c02d817280bb357c245937907f6073491d89a680a7101c237404b809208fc833944f213a175c8514043801e3ee40008039051239440668035058a09ac02292310082006490083111d72022405187710eea250c3f587910386155402181d51f9a08c40254043808a003c000803905160b0c3189201129a0a24728826b1f72033475c8089014648c44a18791038615541418019008600142a74043801e01149188fb9000200e41448e51019a09ac9008eb90112028c4a18791038615543ba87eb0ee20c4401a82c500820064021804b8ece0f7c10a8391069e432479c815129960f52021c23f0462401c2e78fcc80734804022804300ba3f34118804b001e3ee401c8e51019a00d49188eb9117600641c8800f129a3adc0218fb900723944066804524620004124839306c6019c4a18791038602149b680530ace11041648060810b349412480eb2d1a0b2c8038699082e0fb47f7406780863ae401c96591ca10186416900080bb48ac0004043800248ac02280430462003c8ff8045008608c411f91011b2e000412480dd05965a8c34b892a8087017400780450002018485780430636064c8ff9343203d010e022800100c24bbc17283931eda0174124819b00ce010c1654067801e030c06e80eb0db62534043936c80c301740248039001e01149188001049201040308e7d16920b2c70980c301d6019c17a819b021e25349b691f5006a02140e180878ace0f12042d2310f261e548339653050e16d478a4067863648ac8ff4061801e011400082c900860c6c91580bf23fd010e02e80490072003c022923100820bd4030941100ce1b6c0cd810f23ea00d404296091e46010c1f9968d050d019e020837514e5018616480be80bb00e40078045246200041c980252402003c000804500ba08c4915905a80bb003c72b80352822017484e8edd011201240008061215a019c1f183e92126423c1d494c280cf00d4b214061801e427472b8edd282200d40229067117101760248001049201140208393001e03acb4682cb215a08fc17a8f4b010a428c3dd83f324a5014e1ef83ef07e20fa40368ffd050e3fbc0a885b50c1d00e601c8001008a))) (q (ReplayFast.packedGroup 6 0x1a2c73e41b78d162d220d0c5ab0005066e23b8002832f5e4c00141938d161d820c3d41f000505a66ad800282cf1a2c1ae41618b12000a0aed38b00050566581800282ab178c001415198fe000a0a6c5b10005052e4978002828f11940014145ad96000a09fcdb3000504f634594ce826f266c001412fa64e000a094c8730005048e345922882431834001411f8d0a000a08dc6830005043e3358002820319a400140f188a6000a077c6a7000503ae354800281c740448cb40db801a5dd2065c69f007901a659580331635014e1918a72809f013c02995790a7a42cc57f4053807a2c2a027c03d023e2c2a01ec38f009e032c310800301b614e42a580690006032c06d80e3007a0e3c027854b1612014c32f8ad1160a2bfc2f3851d0e621d6c5978ade81c700f402793f481b70e3c01e804f0c424fb43aa86cb210e2b7c5848365111a210c06d40dd80a2296206dcad122ca59d206bc5ad09b9035616f85a4819b192c31e923721da3e84a7a974281970e3ca3c801527c64d9c9a98a3f050a2292063c395014e1c82061c175079d027628e8158803f06dc00f409388060cda048c00d2ccd022612985c8810f0ab478b405d8b7e3d0a005c1350015014e9f196d104ce0f4c029405b8cde07ec30b40578396314c9e5806680a7059c06a40138eb64fe443640118cb60004734400380b6015c0088003010e02242058c6302c205741728a41069e014c2908bd50dba278c090805d09820d0c684810d0026029c72c408980ae0044001808702ca45fc63c408780b6015c001801100a614845ea91c31592021c55d845b1915021e00880570006221c90188671669016e02b80111716015c00880530a42000cc228b3480af000c02985210a6e0e144e388290c662e9437782d5291a2104313845d10ea056c02b8b6f2a3e2d9202bc053174a000c29b8521070a18cca46862710ea056c37782d5108211748e1882900ae116c558951f1549015e3318c592a3e31c2001cba500a61554008805b0a42015c61f847500063034983948d2706206c3338663169e177cbc78a8880b728540aa40038022324c043800300b5021e0088c3f0006014c63c8059aace4d640df809280af0044029855500ae01640aa805b0022310201bc6fb0db200543909115000200da02ec339101625c202dc0530a421bbc1c5948d26ea199c3318ab10cc231c202cc00300af004402985210aaa303498385370dde4dd4a1f8bf90cce198c5448c070aae18648f18c388023004461f802d071e2e9402b97eb17c6014c016837900b21bdc2908555161e5b345b2834318ae144ca1540598a420ce44f188150c524efa02bc011187e00b45d2838f06f2014c2908057029a2f8c12e827d2d9a31245b789e30242102c6904057802230fc5d28053265a015c9c7802c80af00b41bc80530a42015c02c8b17308a2dba02cc05300c20ebc56c4057805a00041bc86f700a60d0c62b942b1cd2177c12384c7037e068496b8b1700b231d2008c05700222f8a02bc2c117490046029855508ea1c0c1a78011174a015c261805b105a10ac2a5405b871e46041c38b0680af18841a780530aaa00445d2838f00d2000c61180530e462d62029c053174a022402b809d00b5014e044805700b6017404885eb185a014c28f802516de030c0438bf881871bb41b88383162d014e0298c2d174a022402b805d012217ac02d80c3039e131c0e58553112d030e0128b6e8147072c0334053985a02245d2812100ba014c0e5852900ce55747f0405380ae016c5d281c1012202240298bf90242117402e85eb185a0dd455881c70a5204b458b8d190d020bea048c0030121027641d8c3e8123017402b930701222fbc22e83a7185a016c5d286ef28c6226c40b8dcb187e00945a7942d19722f849d08c06812330b45d281cb00ae016c02e80910f8e305c16a86ef02420c9c049c32d00cd02465d2805700b61bbc048805d1bc22c3c16a845d02423484436409180ae016c02e838d01220d3c049845d0b9a226c1c88ba51bc2048468788ae8127015c02e80d70122017402b805b01260ac455240938122015c02d838d00ba30b415084bf16c902460018be280af30b40278be300ae30b4048815b2aee024c05d8ab0812702440ad92b11859024602b8c23185a14943238b6318ee19741bc809106b22a62048c40f005e149405a92672ebd022602e8c1680af30b402e804f00ae2fbc0308ba516ca0b040128c3e80af027402b405b80b602440448c790a3e01742f58c6308ba30b40e5840b012502765608ba4812728f459a8b29174a0e1c0ad86f5024213fc7f48fb3105620c40008ded102e1e3c7e88a35093a06f42e3822880b7022463c8b8b00c2303428f805d0bd6318c22e8c2d174a1bd41678c831816016c56440918a5230b2044c003185a022401286dc8113303402e8c6308ba2e2c1b882d1260e2cd4a2b92e50112224c904873281131bd45d2406182ca20041b882d10c5a18ac1ad87e32e550176030805d1749021e5b7804106ea018c558408589c2314c2818067874a000400a4061985a1ee4611405d80ba222c620405d985a0aa461f8ba50582015e616804f17c5014e1b88f7080970d0cb40829d2591012620793af30860ff4885806b002901160f5810a808719cc82c93fb087500f61c7802c806f13943674031868a226a012c4d90002) (q (ReplayFast.packedGroup 6 0xb64b38847d01ee15ac07696f5014e0312004c009005e01cc0e481c500420e5411b800124ee15c40e580cb026a4a4c0cd80a701f212ec04b419b8e5a1bec25587150f5d04d60c780af01b2462c2bf40f98a82521c2f24009805e01cc0e481c500420e5411b800124ee15c4a8680530196060c0c28009015e501c28c80f90db21854337856e80e700bc032c0650a4e01ca07cccc714e6287410340658196008a017c1cb0ac200841b083950002032c396802f02de05e40e481c502ea05dc004854f00ca06840f987251e4a065c20195fb052611cc84c86d680cb153c8a9927700be501c9c68cb714e6546420c405f8e4a071c61a402f82ea017c81e8021072a032c00481d1005e55f42b0800102de05e40e481c502ee0a4407c829309ca11cc032873f006e087c09a81e107e904d609a8319052a0bcc0cd819703b1066e0eb8cc721a244fc1ec91bb0bd229aa09ad0872a323e84223816881f3182465f405f80420e540e8802f2afa1584381800103aa05e40bb80f900be05bc0108001210e49dc223951880bf02bc02f81351ce63bf486f82b92255017e726805f1fc104d611d813503363d7c29190e8833716e419d40f982ee07140e4817900420e542b08001034207cc39281971e4a100c14986fb006e0fd4afd405f9d660ae47e440218042017c00a936726860a1202fc00300a6008414e83a102ee39ec057804104e205bc0bc95192309000ebba829d00424d0c00181cb036a2f12010c0210a52008402f8fa303965d9202fc0212526176a010c05f01f21fd4b10802101bf032c366405f86d2195c1b382e10daa1fd406a84ed00be037c0c480d91932475c21683b281bf0da494993bb1931017e0c6818b01b20bb2029c0df06f2014c00683a080a70de406f805f23a650341b382e101960de4029828b06ea3e5409293650345017e9a980df06f2017c95a936707360a740de800c80bf032c1bc80df0336017c00f40df85ae003c1bc80cb01f20aec33680410fea1074b10805304e2037a0dad367256a068e0de839a83370de40018529053a072c1bc977500ce06f412781b70386384c1cb8c6e82c31514038808e825b334c02040bd839602f2074c0e9201e3c4c0da8fec81bf38fc0d98e50817b1ee4292812d0abe009c05e80df0b1904b675b855f005604b20a8d6191f25052e08f929b023e05140b2865f05821f6428f8887255213fc5cd4145807a1ca40a28165029619740e58545112e0de409f82870cbe4e6c177414b828a137c9fa4145a536047a09fceb726a6355a08fc03d023e04fc617897317ca30940288a9b00c212e45ad413f807a2f9432f83d71849047e0a28c2f0ada047c60c803d027e18145cb411f828a30bc08f8c18828b00f45f280a5007a01041b88b5b039614a42c9413f82ca114208fc6051779026e04d976081e30034075408f8d3a047c0b0401b8036072c00d8543001a066c0a88897039a13cc0ab806680fb38b46da819f034638aa00dc041011e0de4065800d028a006c0ad85470452095c3228187043a177c202807d037e05d40bb81c9038a125c1068155049a0ef40dd407d803605149a980170a8e13c406582bd02aa01f2047c00d023e00541d081cf029501f601a97e68037006c09f86c7278d006e0a285470196005c394800d023e043c07781692672023c078822900fa1d2411086df038a055429381d3003609340ef82ef0f5e0ab40eb4221838a07c2047cde1129901f60a285472aba01f4047894c80fb52140a280d9002e4fd400682bd023e1ca405f807d00f65e3406f822123461bf40c482a50a0e0c0a118d8091ffa40fca4281a71e45073e1cc8230828b05140e786c7135d007e00f8288828b0af40a293f5058a0b2416342cb8b4200d47ed42c982f218bc30842c7839e1b1c9a342c589e2047cbf042bd823e5f8400b84c283772ddc14082bd0f1a06ec46182f0857b1f8442983ab239e2bb2158c19101b23f6a156c52127e9069637d81e10989007e0d2801e83631224778401f803e3ab40d18faa804306c401042a1860a1534144c289164107e60fc8576853f30d457a81ab26950a7603182612162000493b40138dd20b3c4b6801310f50a2e5118b43070e2b6a144c90f276d0a1e07a81388507300c5e389fb157909ee1368271196e2a8c0da8e4484eb4a4c2c042739f0e03aa0dcd10305223bfc10441a5803e06940dc8ea284df09349c24211822e14ba023c85b0d260fc492d82ab0f56163c4348a1b00a2084402341e98cf207a4539857301ba2874012852114a9099e374865f0cf6223c446925b10b6210c4348a1b0d221a4c10885f5008f123482e8333008d097664e80a519ca0acc12cc2c114e509460188b568487200c9d1897082bf057c121943084931e8c2a64247816a15ea122c6b5059a1ac424140dbab1212ba001c0db0005013e345804e807b1a2c01e40d78d16035a066c68b0199010e34580428487182c001417182e2000a006c00d000508fe3458f74846f17740014095812a000a118c623000508a630080028127024c00141f383e6000a0afc15f0005005e00b8002844f189400140918122000a01fc03f0005058e345816284433e9c001421da45a000a10dc68b24f50836303800283e30d7c00141eda762000a0ecd5f90005074e3838002839f492c00141cda722000a0e3c68b24bd070e3458f58837b) (ReplayFast.packedGroup 6 0xa4476f86032b1902e603c803d0e060d94448875d028a1fcc463407b8cf609fc1b88aec804f3a1439482911dbe02bc91590f705723c7c06080bf2776009c03d81b880f3029c05c802d0002034c1488edf22061bfc01e872901c601e40e4806701c3180c2d387af01c1038e05380b9005a0004069829122064cfc76f803d05521ea43818729017e4ab430180e301ca019c01b818302f201d41158f8f049a0a3c3928af525fa09ccb9f83a90952345cb138b9926961dc40d381310ece3c7c29183f11e0103961a486a301aa5682071c03d095e010c04d40d3816a029a05cc0a727ea25cc0e5869d041e49b42c18066814f00f4049cfd728ed01f61468b76800b3aa4765823b1fb632940bf817d0ef601f4002838904e20c4a026c04d00d50176053805c80d7029c033405d80ce00fe026815700ba01ac201803f09dd01ae026962d01e1017602681572c5a5abc078404d809a3cbc0ab804d076e01c405c962d0e261c6402e872d0292008400092252696482c0cf836102de30d42ba824880bb0134294834306921c643898157009a0edc05c962d27860ffc0358527016a19cc45a864101fa10dcac283b100b901ae9e183ff02ae0d0c38c8713009a0edc28c8071017258b4293867d1ea201ac32087af0312056c0208cd302824abc4ab406b8a4e01c40bf824b0e321c4c03880b90002152418283c91c4a14b2026c071009a0d0c03580d301264f0c7a380b5025901ae026834300e202e4b1680630a7218dc05980e5038601ac12540938cf201341a48157017258b406992052786024c6f783ff08065d0c8d6979f0a561cf42d7889881a70d0c05c806b016618da026c07102ae58b419684c709865abc27983ff1e8e5d0c05a80d3282601340718679176603b40798573174229cc62195372aae111412d852b11020abc1368c45017a3f6427d8c6a81e719e449a888110f621e43ad91c714f261c429580bd17721a5453f40ed82ae13cc7a396af07fe5d0c069804d01c619e42638c1901da3f145cb40ed9832055c2798f472d5e0ffcba180d3009a038cb169413016a02ec54a825114e500c6018956e81c702d403880e300a22b2a026c0d302ae5abc27983ff182a0b6454f804c81c702d4b16815709e60ffca098f510966130c038832d098e038c9cb85d90d921b1c37096990e160c3c43d817b0eb6556c3ec8bfa81c72ebcb98870b110221ec3ad8a79077632a4a5d8be10cee265a069c157205213ca026d62d221e32f405c9225086201342aa85670986382438987190686204423f8272809b02ccbbc962d007602e49128157012601ac25984f307be02bc07180d3009a55749a58133197608bc11a823d2d324352035c4e900d5024eb1684c3240a4f0c38984031e8e024c05a807118ae08fc0208b770856092a070c673048d035e33d865f05660d1c3a940d58df61b6401b871d0c2601aa064cff509e2521c0939037212a065478d40c7833a06a40d99095206e55f478d40c58a8602f2050c65f157d025e159865f04ce1f62003c00d1cd2057c0d0800726f501ce087843880cb3e3c24b405f9a0a31b2017d7eb00be0194285850700e600bc04b82a2805f10fc02f80650a0e11a435f86c7003601c403993f50e3a00bc207803d0302028450085f328562dda050c43f00be019428384690d7e1b1c00d807100e64fd438e802f01c210040fa4097a7ea141c28586c70d7e006c03880c701fe062a039c01b00ca11ac02f85070a161b1c35f8071087e468c9ed94851f46031c7cd823080cb006c21f840f29e6149c9e3806502ee10e42188659001e01cc0ba8177273a01c401e843f012e035c057910f0ac6500a04bc041259200b4697839528ee0a0455b80a11cbe2a3a039c01b087e53cc03293c702ea01c401e93f525921182032c527087e53cc00d807123464fd401e80670b0a010202fd857087e1b1cb62852700be4fd43bb817729de1d3202fc01b00e2149ca7996c508d21b1c36a86bf007a1c74017817702f6156402f858506162dda02fc4f1056100be2078439044610c2011c0d904e9002e004806700164d9c09f400ba156062482380d9194d00260108001072a008c00480af008200bc2b0957d02ee05d413d805f1e56450474890051f1a434c064800a80bf072c017816f0196454a017c02100820004057800900460a741ca80cb0ae2072c017805f01b2019413690d3203a06bc7734065805e008c010804100120e541a78065208e45047c69013027603cc18f40658046032c2b881cb22a5017e00080af198e23b489197fa805f008c0e481cb0ae2032c94980bf22a61792004c1cb00461054004929300460a740108001039205d40c1802f05b205c404b8443231602ba017c021001205d4a86929300460a740009407040a020c017821b053d00be010800902ea543414e82050106501c10581830392060400080eb032e061c05f95fb252a48841df80d48013008c20a8021072a032c0118001001205e40c2915311d900260108041000202bc1ca80cb2456008c004802f0ac2454c1ce402f831e0364156857e8047032c032816f0045002601083950002032c396802f2a1a002439282e71e4a001c27292950df6522c326826111d2082c02f964b0baa27bc12a86ce80bf0084017839500120b9c94a80cb0002061c0e5857122a6017a004c02f00420e540e481c50012)))) (q (q (ReplayFast.packedGroup 6 0x6c61480290cbe00d401b805900c217fc718806b11321d6c3ec87b3007a2da2035c011141e49e2030c03511c20184161873f01a9018637d8059006a19c4030806b052e195412f826327760c0447482e30206041c7d1406b816a00d2030c011072201660318034807b367432f803d172619445fa8be10fb250b4446403d932a0dc4b318bc3176e375c6264037806a00a43d980350052197c01e801116f2018c60181e5053500d60088029006e00d45bc8abd06ea01640298b230a7200f4605888f0f56496c238978b03c65ce46424059802200d45bc8abd0052300c628953f25ca187a01ec011279d00d60088037005200d45bb8a0f284100d601b802900a655bc44c875b16aa476c01a8364806f00440148703178e29cc0cc8b3f006e014c0468ae4806f00440148bc70cf21eb45c940358a3210aca8c4029802204040148b9f18622d54609800d025e2c04615845d092900be03587248053003409080eb0db21bec09b871f09ce0d240e9401b802203d4003801b19022e8437780290df600bc50e85190a3e31941e5842b1b464cac1668bfd02b614ac95f8b1c805f0044640805306fe2ff2014c01119020d0c0038c4f14621174632802900ba3324bce95290a3247e413285108053313c03381c9002232040df81c523e216f41c580090a7e31f4a108bfd06a650ca00dc0110036001c01a8679005e005c1a18a0f191a5e6c23c81fb005200dc210952908c6017201bcaab176e3bac5fa401b802200d4017834313fe001c07a872d00a60b6407b81fb006e006c28c805b08f2504c0378427267205ac04f4037a5be00dc8904035802e00d201bc4a100b900d60088abd178e00d4000802118060b545079884806b004400380af00222fda017c343005e0714033402f8c2618541a1802d80da0724033401b8cbe332494e8bc2802f0d0c1018fbb11c20c1c309811700da08540584013a4062012008c011011e004c00b93f48027004400b80cb0022006c009802f184a2f9410c802c805f004400d8c9b002600bc10c825900220532017cb8d0022006c5ed86e90022006c3f9805880270044290808f006a0bbc01b802f171a11d422f8012805f00d401782ee806f01845f240358022006c64d402f86e20272016c011029a187413e8a72804f043c077402388ea46d200cc3450fb900460208019002200b40e583ac8033009c008840b196600b401e93f50032003ca42802f0bca4ecc07480af1eee0e54011402f8a6a1332011c30d02ea1c141ce816d00f100660138011081600b400c8eb701b24d4c0c4401980460044013840b196601c4016803d0032329416582852261006600c8027002232cc205802d0069008e0088027081632cc016802f0032008c01ad201017e4d4c99c819313f1008e0a882ad1d9900660138011081632cc038802d007a1a1c37e94ff0002008c00c82cb02ce0a42017c027002232cc2058071005a03d401e872906160c1c36486d5006a00bc343801902ce0b2a01ad3470fb500be0138011005a0c2c36a8cb327ea1464c2b802e80235fac013802d0dfe03d4394803528560aa499f83430652315c008897b276600dc2198269034a060c0664035804e00b407a8729006a4fd40e5820f027204fa01ac03d004e052c08f85210fe62f6c1b2888d108620345c684d3048a117c3748c82805f00f40a58077023e54cc5f0402d805e00d4976865d005a047c23a807a806b00bc01380f5007a1ca43a4874b006a25cc0e587a10a52058420587db0212128c62d4035805e152c3a587490002009c07a8729006a131c25484a5093e077403d8e690686315c27281c9290a09a401b826f030605d40c08f7902a6254a03dc03d023e052c9fa8be10a4254ca01ac03d2856047c0a593f5015e2bb41598521170a2f8453f81670d4900be013803d0e5203140178547020a32cc9fa807b0e9200d47cd91a6806b102c99c8527013600d404c80b50212019a04dc2771f1e08c4bf3816d02ea0e540328099007101ee01385471966102c08280c5005e00f403d809b006a029c7c7821b02c652142028e9b0d6e05dc0ba822521f219b479182b91d11029e8bc80c70191026e06294f30133138c10d407b80ce009c062854719664fd42058105007a01ec01a81b115261424b5091a280f7009c2a3840b0e5202d403d93bb0b2e19cc2cd407b99320a1428491310321009e0538027018a1eca013c027014e00f404c811f005a000405a92ad00f6152c0e5852901364ac204cc099004e029c01e872928d6072c32e83ad0a52019c3a480b5021102662aa8027014e00f42a580b500f614840a58365023e2f6414c8bda80f700b499f8001220501e629a85311821009e05380b5014e19cc01e865f004e10fc03d80b9000246542958079076a10dc21884090a321cc40a2888725862f6a03cc0790cbe148404c93a30e6102e603c802700f610fc32f80a70e52440c1488edf0a420a3c39883b5111a203404cc11f0aaa00f40a284f717b501ee21f80a70ce61ca401680c10002440c1488edf015e076c04c828f0c061a34b1a8f2d22020ae4749402780f2155405386ff007a1ca403d811f005a000488182911dbe009c7c7827700ea19f401b821b01c101ee05c80790cbe00f438185210e62223c42d807b0d1e051498940b9814e01e4060811f0a4202e2060c6870dfe1ca401680010426) (q (ReplayFast.packedGroup 6 0x7401e8499053a014c32f804106ea29cc02586e9059e1f6428f845f111a221ca2e8c831bda4aa431a8c9503565caa01ec0a700770d3c177834f0cbe60bc097403993fe03d40e5866f0046177c356843f00b65544184958708b1008e33780f5085e16ec0569551040208440c8401d8026007413b8023013203e401e81c9001e002410d81c700ca048c05783df236a46f4043823d007201041ca803b1d2203640bb928c8077033c13884d511a100e610d83fd232600ec00780af04ee01948de823d0392048c04381c7236a0f7c8a0814300723a44021904702ea4e2201cc27700ca3e3c0c280b5030202b48dc8041007201f2021c0cf192d00f6033801d1f1e09dc1a6802301f20264855801d04ee004c769855b08522d7c28682a526c9008e00e872b0a72041cb508023007a010c03680f511e20a14080406d808600747c782770699010e0118066807b149c0098ed30ab5008e293801d038e041c0ba821b07fa0c5a00ec01d001200f4293810729e605dc0208659086201b45ef83b5004614ac2e580a706e60132011c5270012004c995811f004500f600e8009013203e4011c00f186a010401180b50ce60a5c148813d1169008e0078c35038a01b4b5e8022803b010c00991ad2346026407f803d0a16129c395853929e6103c0b6804100ce024c00e884526c501b654d837317c9010e0098527013203e409f90ab0086184499c8f2b032a411c9b380668087149c04c80f91c4a04fc7978b15050e48f43518066805700b428c80b500c604d4015808300fe0afc04592ad1dbe07fc131806d023206440c7817300860552036c673016a3b7c705843a805702d428c8081005601d4036819101f60632036c673016a0724007806d1dbe0f0421d4075838a044a015c081005602d4016851900ea0824007808b0227044c0c84081816a146408a800f0322003409a802d0232020413b8673016a045a09ac0b5005a14640e59753031a053c0334117881a203caa881f8822b19cc05a802d0a323b7c211870f00e9007e05a8f29003e0004211402d8a3202d433987c90186045c08a808b035a0bfc0fe802c818719cc05a9261032207140e4800f00da5de476f93e080230d0c0fb89ff035a005c33980b500de10ec49980f5022e022c10a82fd03fa4ab4036865503921b5c0c686fb0185001e2aa800d000e0d2c0f980eb2bca07248d140078022001a099c011054101a600880688263004412e40ab802202aa097c0111939030e00880c2825b00446544129802215e2093c011040d0486008849a823f00444e2410b80220902019c01100650426008844a820f00447c04105802213d2081c011179d0406008972681ff0044a1c40fd8022339207cc01122a503de008858681e700444d640f1802238d2076c01119a503a60088d9a81cf0044b9440e5802259ca071c011129d0386008894a81b7004454640d380222d0a066c01117ad032e0088980819300444be40c780220e42062c01117e503060088c1a817300445b340b180222c2a053c01117cd027e0088c0e813b00442a9409b8022153204cc0110a9d023e0088ada811b00445da407b80222dc203bc011163501c60088c2680d700445ae406180222d4202fc01114dd01660088a5a809b004454e404b80222aca024c011155101160088c08806f004461b403180222caa00dc011170100660088019003600c40318a9c8063004427a801317ce1484b66401b802200640098a5b15d60b3c00d84f515da0e441b88927163645342a8803125ca224cb319345001a17045954031a2fe0d5a00dc01100c6296a00cc013138e006400d8aed00c60114529401b8026271c00c801b28be22643ad8031006e2a44022c01122e500de00989c714fd00c60088063072200c41b28011016a00340ae8129277648ac07386d30a0900c62908012803729cc0318b8c8033004c4e3801900360e343409324803729cc0318aec803314740e04013973e004400c93f50026147c00d8007006607045aa401980322f740088c3100a600d40094029802200a2009c013183900a602e8708803300440098019173e31b40148a19155500a60088013173e0d3c00c8029185e31b41bf8b11132a2da40038a1d0a32036a00cc011173e0064377834f141e327a00cc0111861004e008801b006e012400c803100262f1c5d686ed0089004e008801b003200c40f58049006e012c62a801316d5012e00d8019006207ac01b86f5021500c6008804b006e0d3c00c82e516ee2af43f88a72803300449fa804b009200dc1a7801b0032001c0268abd14e62a140188aa0809b00449fa8019000e006c0258049006e0d3c2d18373009a2f1c5d691570dda221c8e3806a809b004401b8373003601240268345278901364469840803300440258049006e006c59f8b7916c2299c00c8b6a8097149c008804902aa013402c93f5068627fc299804b0e1101663d9815480934fd401b834f00b200442938391009101660088037069e283ca35801b00b2018402f8969167e29cc17b986880bf00dc1a7805916ee017a030c01100362de455e81eb002654fa02fc011069e1fc41414059802200dc1a78a0f27ea1bec23180f5000e104c65782cd0506621453986ef1992146428a850f02b614ac95f81e8807b00442a840378a722f7201ac6791919006e00d93f48053004402f8bf48037) (ReplayFast.packedGroup 6 0x5e40bb804124ca0dcc76f804c800f0004003826b0392071400680af001e01040878169002203bc0f8817702ea14ec3078e5e8023000400680af000e0104136800f038a043c0b4810701de026424b824d21a5003e33a8013000a002400381bf001e1eb49da8be4801f002405d80a6800f00240028007001e01349478a7e801f00040e480bf0c96003401591030cca061407280990afd001e00081c5001a001c0e9816904a600240638014800f000401340058002003c1a4834b001a00140e481d303e500160008013001e0d2c1a4800503a6001a002c001001e0d241a5800d0a4e074c04c80eb0e360012007c001001e0004392802f044e019c00480c6801f0684033400b8012002c949813e800b000400981d30c21000e0b88001800a00b400e851f003e00041a780f1020a0a9a000c00f0026072c033801f001e004c294802d000a0074019851f09f2197c001812900d2005c1ba82b300a64424000914a80070cb40078013039614a4016851f000a004432f801d000603b4079806101fa4d74884810d03860642001c0030db2072c396801b0069007e00780130396000c294802d0a3e001427c80110cbe007402c805f024e29cc36c895d01b61cb401a806700371bec27088bd0b6e4d34b4480d4801f0074058802d000a007427c80230cf6003c016851f08be200c44392a9111a2034447885b000a197c00e80030db2006c349937f076a2ab424084c70aba473431a801f0dc21bec43780b9059e023200fc71d0005006e008801d0061003e2ef8803111e216c00e8011001e20fc026400f803a02c2002c005005a000c0128013001e031c2b5815b0141003e007802d00060094009851d0686004400e8021073604140de81b723aa006c050933502b6494464c400f805a000c01280130a620d0c008801d001e00240548105018e02848e881650f62036c07e8aed1f9e286a002c003004a004c01684f9003a102c04d8037043200140df80090156041406385f9018900160018025002600b427c80790136102c1a189ff000a008400f400580ba000c1a1840b0e82009401487030002031c00282d92e2100de008801d14e61814024403185660132016c011003a01040188021001200b429c804a8063004400e8003018e196c076402d802200740018001015e0acc0208e690215008e0388033006d007e04d8133285213b200dc011003a0b3400d83550099006e00e80a6802f006c5d0804512ba00c2008c02d0046005c00e80c1000600442938099068627fc009801d06560414063801f0152498c092827700a9007e2938a4502f24d4c00f40118022030a016c0230056197c00e8063005a004c135801901ee029c4ae80b0805b007403180230026034c030802d00f608b4047402d8f66008e0158017003a000c0e580250a52019c01680b9006a00fcaae80c50f6a0dc41b58f04802f00ac245805d0cbe000c011802500261cc4447885b111a005c01d843f00720434121403b901a000c0128013068607dc4ff80b50ce601bc21b83b5155900e600183430cbe007418391f903c65e742ef922f0d1e19ec0184023891600740118013039614a401a8067007e4d3408280c72aba4ce4bec40238916197c00e8731111a205c02e8063020a031c264833901d2452200ec65f003a547444391c7131e0e34623401d8006004c0e580230f7201749a685030039008e00981cb000602140118012806b1264011c529004500b60e5806700060d2c0e584e1269a0d2429740238396017404e858a803b028c00940038006008c1c6803b11321d6c1b2802b003a008c01a80010396000c1c6812a8047000c00e8c470076008c44d8899087e210c3ad8a7906ca00b414e80dd0dc6015a016c003188e2bb401581e90a01008e00186790cbe00ec44e889910b61d6c3498a7906ca008c0288a5904f200b43798aec804700ec44c875b06ca1464001889d10b61d642ef8679003a1b8c93e8039053a12640278023007a1e1462f8a52804712640e585d100461fb201ec00318be2b5201cc0030cf22bb43d68573005629ca01ac003071a00ec44c875b06ca00e401580348073000c1c6803b11321d6c1b2803d0dc6226c421889d10b6496c3d586790cbe00740e5855523b6163c1598869143620fc1558693046602dc2fa848d20be212c023905d2c12079c7a092931f4900d600e80e700060e3401d88990eb60d9401e889b108637b43df889d10b6007424c8a73015e00e401a82b5056e0e3446288c114ca5b8c64a896d2dd20cbc16785f5023a0c943b1821708f61e5c0f7403986ca146432f81cb05b217444d28a95004600e42ef897e807b00ac052403b8006007451792bb0a5614f405e8c248007007401e803b0cbe072c00187d9110e4aa428f82d90a52174459489a302b6511c29583f88007007401e80030002126414e8077088e012a01ec0a7007a032c06480cd069e197c00e81cb0aaa040c08480c70cf6010c098812d14e61e940888b3120ea0d1c06b82390d6221ec2464043807a03341a7803b020619ec00e802d08924a0415780e6807b0d3c01d801d06fa0b0409080c7005a14a48c2403b803a072c01d803d013e09e400180d100cd00f6021801d007a126403d829d00be000c04782b301a2034c02980e301c215540e58001012d011e00e82b30dd219ec32f81cb0aaa216c023883e8087))) (q (ReplayFast.packedGroup 3 0x226c44c8843068e29cc000800d00ce0574196800b030d0016000800f000e001400683a100ce01041bc832d06e20dcc5ad8341067e043c0a681d314e603ac07785df14b2046c8b48ac4801f003c0028be50002000c0038005012a01045ad83750031003e0038067065a0004003800300121b8c00683a106f251bc44d884326d1002e2ef85168013000400480050082002c1a7837105dd002e001800f01be002a007c041000603b4030826b00310026003800d012a0402001c041002614dc004804d06e60dd4053800300d500260008007001a0e8414e80c6800f000400680130012001c295811f01f214dc23180a7135e) (q (ReplayFast.packedGroup 1 0x562003c0030a52000c000800d000a094c0a381ed039616440448001016601ca002c0a30007000400680070742001c0018009001e00142b9837928de) (ReplayFast.packedGroup 0 0x2000c04880030002072c002800702ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38723 : (runProg 6 (evenMask 217) (s38723,get4 s38723 0) p38723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h39 h42 h62 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s38723 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R (R Z7289 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z905,Z4636,Z905,Z905⟩,⟨(R u68 Z1860 68),Z5569,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2695,Z6662,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z172 68),Z3862,Z7457,(R u68 Z172 68)⟩,⟨Z1102,Z5106,Z1102,Z1102⟩,⟨(R (R u42 Z2157 42) u58 58),Z5842,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u53 Z2821 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4222 u87 87),(R (R Z7632 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1329,(R (R (R Z5261 u39 39) u87 87) u103 103),Z1329,Z1329⟩,⟨(R Z2319 u61 61),Z6178,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z3039 121),Z6990,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4367 u91 91),Z7788,(R u78 Z689 78)⟩,⟨(R u15 Z1567 15),Z5407,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2491,(R Z6410 u94 94),Z2491,Z2491⟩,⟨Z3417,Z7150,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,Z7334,(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4676,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u102 Z1959 102),(R (R Z5727 u39 39) u103 103),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2716,Z6702,Z2716,Z2716⟩⟩,⟨⟨Z228,(R Z3906 u87 87),Z7480,Z228⟩,⟨Z1135,Z5158,Z1135,Z1135⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨(R Z2906 u128 128),Z6901,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4249 u87 87),Z7682,(R u15 Z512 15)⟩,⟨Z1355,(R Z5294 u87 87),Z1355,Z1355⟩,⟨(R u62 (R u42 Z2360 42) 62),(R (R Z6229 u64 64) u128 128),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨(R Z3101 u128 128),Z7028,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4409,(R (R Z7832 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R Z5458 u39 39) u91 91) u103 103),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6484,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,Z7186,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,Z7392,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4719,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2047,(R (R Z5749 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u117 Z2739 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4157,Z7518,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1221,Z5179,Z1221,Z1221⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u121 Z2934 121),Z6927,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4294,(R (R Z7731 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1432 96),(R Z5322 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2428,Z6294,Z2428,Z2428⟩,⟨(R (R Z3234 u61 61) u64 64),Z7070,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4538 u39 39) u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1750 102),(R Z5488 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2611,(R (R Z6532 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3568,(R (R Z7214 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,Z7428,(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R (R Z5077 u39 39) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2757 53),Z6809,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4189 u87 87),(R (R Z7587 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R (R Z5213 u87 87) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,Z6110,Z2274,Z2274⟩,⟨Z2999,Z6947,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z613 15),(R Z4336 u91 91),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u15 Z613 15)⟩,⟨Z1485,Z5383,Z1485,Z1485⟩,⟨Z2463,Z6350,Z2463,Z2463⟩,⟨Z3341,(R (R Z7106 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z859,Z4602,Z859,Z859⟩,⟨(R u4 Z1822 4),(R (R Z5537 u39 39) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6585,Z2667,Z2667⟩,⟨Z3595,(R Z7253 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,Z7295,(R u1 Z12 1)⟩,⟨Z914,Z4648,Z914,Z914⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨Z2700,(R (R Z6672 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z176 1),Z3874,Z7462,(R u1 Z176 1)⟩,⟨Z1114,Z5111,Z1114,Z1114⟩,⟨(R (R u42 Z2162 42) u58 58),Z5856,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z6877 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4228 u87 87),(R Z7648 u94 94),(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z5265 u39 39) u87 87) u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2325,Z6189,Z2325,Z2325⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z6999 u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4380 u39 39) u103 103),(R (R Z7796 u64 64) u128 128),(R (R u78 Z699 78) u94 94)⟩,⟨Z1571,Z5412,Z1571,Z1571⟩,⟨(R Z2501 u128 128),Z6424,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3425,(R (R Z7166 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7353 u94 94),(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4682,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u102 Z1965 102),(R (R Z5732 u39 39) u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2722 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3942,Z7486,(R (R Z254 u14 14) u38 38)⟩,⟨Z1153,Z5164,Z1153,Z1153⟩,⟨Z2222,Z5994,Z2222,Z2222⟩,⟨(R Z2910 u128 128),Z6906,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4254 u91 91),(R (R Z7687 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1366,(R Z5300 u87 87),Z1366,Z1366⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6238,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7034,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4517 u39 39) u103 103),Z7837,(R u15 Z717 15)⟩,⟨(R u65 Z1689 65),(R (R (R Z5463 u39 39) u91 91) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u58 58),(R Z6494 u94 94),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3528,(R Z7192 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3783,(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4728,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2056 u38 38),Z5792,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2743 117),Z6756,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4162,(R Z7528 u94 94),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),Z5189,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u42 Z2243 42),Z6074,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2938 121),Z6933,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4303,(R Z7736 u94 94),(R u68 Z580 68)⟩,⟨(R u96 Z1438 96),Z5332,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2448 u103 103),(R Z6310 u94 94),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3256,Z7079,Z3256,Z3256⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4543 u39 39) u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1787 u39 39),(R Z5494 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2635,(R Z6546 u94 94),Z2635,Z2635⟩,⟨Z3575,Z7223,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,Z7436,(R u68 Z160 68)⟩,⟨(R Z1070 u87 87),Z5082,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2126 121),Z5819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2780 117),Z6825,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4193 u87 87) u91 91),(R Z7593 u94 94),(R u68 Z378 68)⟩,⟨Z1299,(R (R Z5219 u87 87) u91 91),Z1299,Z1299⟩,⟨Z2285,Z6126,Z2285,Z2285⟩,⟨(R u57 Z3003 57),Z6962,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4343 u91 91),(R Z7763 u94 94),(R u78 Z632 78)⟩,⟨(R Z1497 u94 94),Z5390,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z6366,Z2472,Z2472⟩,⟨Z3355,Z7120,Z3355,Z3355⟩⟩,⟨⟨Z879,Z4608,Z879,Z879⟩,⟨(R u4 Z1831 4),Z5551,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6602,Z2672,Z2672⟩,⟨Z3602,Z7261,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7302,(R u1 Z16 1)⟩,⟨Z922,Z4656,Z922,Z922⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5717 u39 39) u103 103),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2705,Z6682,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z202 65),Z3878,Z7472,(R u65 Z202 65)⟩,⟨(R Z1123 u94 94),(R (R Z5140 u39 39) u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,Z5867,Z2196,Z2196⟩,⟨(R Z2881 u64 64),(R (R Z6882 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4236 u87 87),Z7657,(R Z461 u14 14)⟩,⟨(R Z1340 u94 94),(R Z5285 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2344,Z6206,Z2344,Z2344⟩,⟨Z3086,Z7006,Z3086,Z3086⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4394,(R (R Z7814 u64 64) u128 128),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5423 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R Z2506 u128 128),Z6440,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3470,Z7173,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7367,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4692,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1970 102),(R (R Z5737 u39 39) u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2728 53),Z6718,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4122 u87 87),Z7492,(R u78 Z268 78)⟩,⟨Z1185,Z5168,Z1185,Z1185⟩,⟨Z2228,Z6022,Z2228,Z2228⟩,⟨(R u57 Z2922 57),Z6912,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4270 u39 39) u103 103),Z7707,(R u4 Z548 4)⟩,⟨Z1403,(R Z5306 u87 87),Z1403,Z1403⟩,⟨(R u15 Z2405 15),(R Z6254 u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7039,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4524 u39 39) u103 103),Z7843,(R u15 Z721 15)⟩,⟨(R u65 Z1703 65),(R Z5477 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z6506,Z2600,Z2600⟩,⟨Z3538,Z7197,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,Z7412,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5062 u39 39) u87 87) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z2071 102),Z5797,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2748 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4170,(R (R Z7563 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5197 u39 39) u87 87) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2253 42),Z6086,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2942 121),Z6937,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4312,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 Z587 68)⟩,⟨Z1450,Z5339,Z1450,Z1450⟩,⟨(R (R Z2452 u79 79) u103 103),Z6330,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3260 u128 128),Z7087,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z811,(R (R Z4551 u39 39) u103 103),Z811,Z811⟩,⟨Z1799,(R Z5500 u91 91),Z1799,Z1799⟩,⟨Z2649,(R Z6554 u94 94),Z2649,Z2649⟩,⟨Z3582,Z7234,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,Z7442,(R u68 Z164 68)⟩,⟨Z1090,(R Z5088 u91 91),Z1090,Z1090⟩,⟨(R u42 Z2138 42),Z5824,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u117 Z2786 117),Z6834,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4198 u87 87),Z7602,(R u1 Z389 1)⟩,⟨(R Z1310 u58 58),(R Z5227 u87 87),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2291 u106 106),Z6146,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3013 57),(R Z6972 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z644,(R Z4348 u91 91),(R (R (R Z7768 u64 64) u94 94) u128 128),Z644⟩,⟨(R u62 Z1507 62),Z5396,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2479 u64 64),Z6382,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3375,(R Z7128 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z888,Z4620,Z888,Z888⟩,⟨(R u4 Z1837 4),Z5556,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,Z6634,Z2680,Z2680⟩,⟨Z3635,Z7275,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R (R Z7306 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z935,Z4664,Z935,Z935⟩,⟨(R u102 Z1952 102),(R (R Z5722 u39 39) u103 103),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2710,Z6694,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z214 65),Z3882,Z7476,(R u65 Z214 65)⟩,⟨(R Z1127 u94 94),(R (R Z5144 u39 39) u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2212,Z5962,Z2212,Z2212⟩,⟨Z2895,Z6888,Z2895,Z2895⟩⟩,⟨⟨(R Z490 u106 106),(R Z4240 u87 87),Z7671,(R Z490 u106 106)⟩,⟨Z1347,(R Z5289 u87 87),Z1347,Z1347⟩,⟨Z2348,Z6217,Z2348,Z2348⟩,⟨Z3094,(R (R Z7021 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z709 15),Z4400,(R (R Z7826 u64 64) u128 128),(R u15 Z709 15)⟩,⟨(R u96 Z1649 96),(R Z5430 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6454 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3491,Z7182,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,Z7385,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),Z4706,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1974 102),(R (R Z5743 u39 39) u103 103),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u53 Z2735 53),Z6726,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4130 u91 91),Z7508,(R Z304 u39 39)⟩,⟨(R Z1203 u32 32),Z5174,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨(R u121 Z2930 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4288,Z7723,(R u4 Z557 4)⟩,⟨Z1418,(R Z5313 u91 91),Z1418,Z1418⟩,⟨Z2413,Z6274,Z2413,Z2413⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),(R (R Z7052 u64 64) u128 128),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4532 u39 39) u103 103),(R (R Z7850 u64 64) u128 128),(R u15 Z725 15)⟩,⟨(R u42 Z1726 42),(R Z5482 u91 91),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2607,Z6522,Z2607,Z2607⟩,⟨Z3546,(R (R Z7201 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3795,Z7421,(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),(R Z5070 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2081 u103 103),Z5803,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2752 117),Z6793,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4178,Z7575,(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5204 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2258 42),(R (R Z6098 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2974 121),Z6943,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z595,(R (R (R Z4326 u39 39) u91 91) u103 103),(R (R (R Z7747 u64 64) u94 94) u128 128),Z595⟩,⟨(R Z1471 u61 61),(R (R Z5369 u39 39) u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2456,Z6342,Z2456,Z2456⟩,⟨Z3323,(R Z7097 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z4592,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R (R Z5533 u39 39) u103 103),Z1815,Z1815⟩,⟨Z2662,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2662,Z2662⟩,⟨Z3589,Z7243,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R Z7450 u94 94),(R u68 Z168 68)⟩,⟨Z1098,(R Z5096 u91 91),Z1098,Z1098⟩,⟨(R u42 Z2147 42),Z5834,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u53 Z2808 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4212 u39 39) u87 87) u103 103),(R (R Z7626 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1316,(R Z5232 u87 87),Z1316,Z1316⟩,⟨Z2295,(R (R Z6166 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u121 Z3027 121),Z6979,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4357 u91 91),Z7782,(R u78 Z682 78)⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨Z2484,(R (R Z6398 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3382,(R Z7134 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z897,Z4626,Z897,Z897⟩,⟨(R u68 Z1853 68),Z5562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,(R (R Z6650 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3644,(R (R Z7282 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7290,(R u1 Z7 1)⟩,⟨Z908,Z4637,Z908,Z908⟩,⟨(R u68 Z1862 68),Z5571,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,Z6666,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z173 68),Z3866,Z7458,(R u68 Z173 68)⟩,⟨Z1103,Z5107,Z1103,Z1103⟩,⟨(R (R u42 Z2159 42) u58 58),Z5843,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u117 Z2833 117),Z6864,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4223 u87 87),(R Z7633 u94 94),(R u65 Z427 65)⟩,⟨Z1330,(R (R (R Z5262 u39 39) u87 87) u103 103),Z1330,Z1330⟩,⟨(R Z2320 u61 61),Z6182,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3052,(R (R Z6991 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z691 78),(R Z4368 u91 91),(R (R Z7790 u64 64) u128 128),(R u78 Z691 78)⟩,⟨Z1568,Z5408,Z1568,Z1568⟩,⟨Z2493,Z6414,Z2493,Z2493⟩,⟨Z3418,(R (R Z7151 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3730,Z7340,(R u65 Z27 65)⟩,⟨(R Z966 u87 87),Z4677,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u102 Z1961 102),(R (R Z5728 u39 39) u103 103),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2717,(R (R Z6706 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z249 u14 14),(R Z3914 u91 91),(R (R Z7482 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1137,Z5159,Z1137,Z1137⟩,⟨Z2219,Z5982,Z2219,Z2219⟩,⟨(R Z2907 u128 128),Z6902,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z517,(R Z4250 u87 87),Z7683,Z517⟩,⟨Z1358,(R Z5297 u87 87),Z1358,Z1358⟩,⟨(R u102 Z2376 102),(R (R Z6230 u64 64) u128 128),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3102,(R (R Z7030 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z714 15),Z4410,Z7833,(R u15 Z714 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5459 u39 39) u91 91) u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,⟨Z3503,(R (R Z7187 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R (R Z7394 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4720,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2050,(R (R Z5751 u39 39) u103 103),Z2050,Z2050⟩,⟨(R u117 Z2740 117),Z6749,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z4158,(R (R Z7521 u64 64) u128 128),Z334⟩,⟨(R u96 Z1222 96),Z5182,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨(R u121 Z2935 121),Z6928,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4296,(R (R Z7732 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u96 Z1433 96),(R Z5326 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2430,Z6298,Z2430,Z2430⟩,⟨(R (R Z3235 u61 61) u64 64),Z7071,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4540 u39 39) u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1762 u106 106),(R Z5489 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R Z6533 u94 94),Z2613,Z2613⟩,⟨Z3570,(R Z7217 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,Z7431,(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z5079,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2121 121),Z5813,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6810,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4190 u87 87),(R Z7588 u94 94),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R (R Z5214 u87 87) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2275,Z6114,Z2275,Z2275⟩,⟨(R u57 Z3000 57),(R Z6949 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4338 u91 91),(R Z7759 u94 94),(R u15 Z614 15)⟩,⟨Z1487,Z5385,Z1487,Z1487⟩,⟨Z2465,Z6354,Z2465,Z2465⟩,⟨Z3351,Z7107,Z3351,Z3351⟩⟩,⟨⟨Z864,Z4603,Z864,Z864⟩,⟨(R u4 Z1825 4),(R (R Z5538 u39 39) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R (R Z6597 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3596,(R Z7254 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R Z7297 u94 94),(R u1 Z13 1)⟩,⟨Z915,Z4651,Z915,Z915⟩,⟨(R u53 Z1888 53),Z5577,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2701,Z6673,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z180 1),Z3875,Z7465,(R u1 Z180 1)⟩,⟨Z1115,Z5112,Z1115,Z1115⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨Z2859,Z6878,Z2859,Z2859⟩⟩,⟨⟨Z436,(R Z4230 u87 87),(R Z7649 u94 94),Z436⟩,⟨(R Z1337 u94 94),(R (R (R Z5267 u39 39) u87 87) u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2334,Z6190,Z2334,Z2334⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4385,(R (R Z7802 u64 64) u128 128),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1572 15),Z5414,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2503 u128 128),Z6426,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3427,(R (R Z7169 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7359 u94 94),(R u65 Z31 65)⟩,⟨Z970,Z4683,Z970,Z970⟩,⟨(R u102 Z1966 102),(R (R Z5733 u39 39) u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2724 53),Z6714,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3958,(R (R Z7487 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1154,Z5165,Z1154,Z1154⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨(R Z2911 u128 128),(R Z6907 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4256 u91 91),(R Z7693 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨Z1367,(R Z5302 u87 87),Z1367,Z1367⟩,⟨Z2401,Z6242,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7035 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4520 u39 39) u103 103),(R (R Z7839 u64 64) u128 128),(R u15 Z718 15)⟩,⟨(R u65 Z1694 65),(R Z5473 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u58 58),Z6498,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3531,Z7193,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,Z7400,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5057 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z2067 102),Z5793,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2744 117),Z6759,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4164,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z341 4)⟩,⟨(R Z1231 u87 87),Z5191,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u42 Z2245 42),Z6076,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2939 121),Z6934,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4309,(R Z7737 u94 94),(R u68 Z581 68)⟩,⟨(R u96 Z1439 96),Z5333,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6318,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3257,(R (R Z7081 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4544 u39 39) u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1788 u39 39),(R Z5495 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2639,(R Z6549 u94 94),Z2639,Z2639⟩,⟨Z3577,Z7224,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,Z7439,(R u68 Z161 68)⟩,⟨Z1076,Z5083,Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z5820,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6826,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4194 u87 87) u91 91),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z379 68)⟩,⟨Z1300,(R (R Z5221 u87 87) u91 91),Z1300,Z1300⟩,⟨Z2287,(R Z6130 u94 94),Z2287,Z2287⟩,⟨(R u57 Z3010 57),Z6967,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4344 u91 91),(R Z7764 u94 94),(R u78 Z633 78)⟩,⟨(R Z1498 u94 94),Z5391,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2475 u64 64),Z6370,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩,⟨⟨Z882,Z4612,Z882,Z882⟩,⟨(R u4 Z1833 4),Z5552,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,(R (R Z6626 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3603,Z7262,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7303,(R u1 Z18 1)⟩,⟨Z924,Z4658,Z924,Z924⟩,⟨(R u117 Z1914 117),(R (R Z5718 u39 39) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2706,(R (R Z6685 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z206 65),Z3879,(R (R Z7473 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1124 u94 94),(R (R Z5141 u39 39) u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z5870,Z2198,Z2198⟩,⟨(R Z2883 u64 64),(R (R Z6883 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4237 u87 87),(R (R Z7659 u64 64) u128 128),(R u78 Z467 78)⟩,⟨Z1343,(R Z5286 u87 87),Z1343,Z1343⟩,⟨Z2345,Z6210,Z2345,Z2345⟩,⟨Z3088,(R (R Z7008 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z706 15),Z4396,(R (R Z7816 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u96 Z1637 96),(R Z5424 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6442,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,Z7176,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7369 u64 64) u128 128),Z35⟩,⟨(R u4 Z980 4),Z4694,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1971 102),(R (R Z5739 u39 39) u103 103),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u53 Z2729 53),Z6719,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4124 u87 87),(R (R Z7500 u64 64) u128 128),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1186,Z5171,Z1186,Z1186⟩,⟨Z2230,(R (R Z6026 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2927 57),Z6913,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4277,Z7708,(R u4 Z551 4)⟩,⟨Z1404,(R Z5307 u87 87),Z1404,Z1404⟩,⟨Z2407,Z6258,Z2407,Z2407⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7040,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4528 u39 39) u103 103),(R (R Z7845 u64 64) u128 128),(R u15 Z722 15)⟩,⟨Z1706,(R Z5478 u91 91),Z1706,Z1706⟩,⟨Z2601,Z6508,Z2601,Z2601⟩,⟨Z3539,Z7198,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3791,Z7414,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5065 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z2072 102),Z5798,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2749 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4172,(R (R Z7565 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),(R Z5199 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2254 42),Z6092,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2943 121),Z6940,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4314 u91 91),(R Z7743 u94 94),(R u68 Z589 68)⟩,⟨Z1453,(R (R Z5365 u39 39) u103 103),Z1453,Z1453⟩,⟨(R (R Z2453 u79 79) u103 103),Z6333,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3261 u128 128),Z7091,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4552 u39 39) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5502 u91 91),Z1805,Z1805⟩,⟨Z2659,(R Z6558 u94 94),Z2659,Z2659⟩,⟨Z3583,Z7235,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R (R Z7443 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1093,(R (R (R Z5091 u39 39) u91 91) u103 103),Z1093,Z1093⟩,⟨(R u42 Z2140 42),Z5827,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6835,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4200 u87 87),(R (R Z7604 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1311 u58 58),(R Z5228 u87 87),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z2292 u106 106),Z6150,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3014 57),Z6973,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4350 u91 91),(R (R Z7775 u64 64) u128 128),(R Z651 u79 79)⟩,⟨(R u62 Z1509 62),Z5397,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2480 u64 64),Z6386,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3376,(R Z7129 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z889,Z4622,Z889,Z889⟩,⟨(R u4 Z1838 4),Z5558,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,Z6638,Z2681,Z2681⟩,⟨Z3637,(R (R Z7277 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7310 u94 94),(R u65 Z23 65)⟩,⟨Z938,Z4670,Z938,Z938⟩,⟨(R u102 Z1954 102),(R (R Z5724 u39 39) u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2713,(R (R Z6697 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z218 65),Z3883,Z7477,(R u65 Z218 65)⟩,⟨(R Z1128 u94 94),(R (R Z5145 u39 39) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2213,Z5966,Z2213,Z2213⟩,⟨Z2898,Z6898,Z2898,Z2898⟩⟩,⟨⟨Z493,(R Z4241 u87 87),(R (R Z7672 u64 64) u128 128),Z493⟩,⟨Z1349,(R Z5291 u87 87),Z1349,Z1349⟩,⟨(R u42 Z2349 42),Z6218,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3098,Z7022,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z710 15),Z4402,Z7827,(R u15 Z710 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5455 u39 39) u91 91) u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6462,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,Z7183,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R (R Z7387 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z4708,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1975 102),(R (R Z5744 u39 39) u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6727,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4134,Z7509,(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1207 u32 32),Z5175,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,Z6036,Z2236,Z2236⟩,⟨(R u121 Z2931 121),Z6917,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4290,(R (R Z7726 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z5316 u39 39) u91 91) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2414 15),Z6278,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3211,(R (R Z7067 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4533 u39 39) u103 103),(R (R Z7851 u64 64) u128 128),(R u15 Z728 15)⟩,⟨(R Z1735 u38 38),(R Z5483 u91 91),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2608,Z6524,Z2608,Z2608⟩,⟨Z3550,Z7202,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R (R Z7422 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5072 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,Z5806,Z2083,Z2083⟩,⟨Z2753,(R Z6796 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z4185,(R (R Z7577 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R Z5207 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,(R (R Z6100 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u121 Z2976 121),Z6944,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z599,(R (R (R Z4328 u39 39) u91 91) u103 103),(R Z7751 u94 94),Z599⟩,⟨(R Z1472 u61 61),(R (R Z5370 u39 39) u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2458,(R (R Z6345 u64 64) u128 128),Z2458,Z2458⟩,⟨Z3331,Z7098,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),Z4596,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u103 103),(R (R Z5534 u39 39) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2663,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2663,Z2663⟩,⟨Z3591,Z7245,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u68 Z169 68)⟩,⟨Z1099,(R Z5097 u91 91),Z1099,Z1099⟩,⟨(R u42 Z2149 42),Z5836,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u53 Z2810 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4217 u87 87),Z7627,(R u65 Z418 65)⟩,⟨Z1317,(R Z5234 u87 87),Z1317,Z1317⟩,⟨Z2297,(R (R Z6168 u64 64) u128 128),Z2297,Z2297⟩,⟨(R u121 Z3028 121),(R (R Z6981 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4358 u91 91),Z7784,(R u78 Z683 78)⟩,⟨Z1564,Z5403,Z1564,Z1564⟩,⟨Z2485,(R (R Z6400 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3412,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z899,Z4628,Z899,Z899⟩,⟨(R u68 Z1854 68),Z5565,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2691,(R (R Z6652 u64 64) u128 128),Z2691,Z2691⟩,⟨Z3645,Z7284,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R (R Z7291 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z911,Z4638,Z911,Z911⟩,⟨(R u68 Z1863 68),Z5572,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,(R (R Z6669 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R (R Z7460 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1105,Z5108,Z1105,Z1105⟩,⟨(R (R u42 Z2160 42) u58 58),Z5846,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u117 Z2834 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4224 u87 87),(R (R Z7642 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1334,(R (R (R Z5263 u39 39) u87 87) u103 103),Z1334,Z1334⟩,⟨(R Z2321 u61 61),Z6184,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3072,(R Z6997 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4377 u39 39) u103 103),(R (R Z7793 u64 64) u128 128),(R u78 Z693 78)⟩,⟨(R u15 Z1569 15),Z5409,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2495,Z6418,Z2495,Z2495⟩,⟨Z3420,(R (R Z7157 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,(R (R Z7342 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z4678,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1962 102),(R (R Z5729 u39 39) u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2718,(R (R Z6708 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z3915 u91 91),Z7483,(R (R Z250 u14 14) u38 38)⟩,⟨Z1146,Z5161,Z1146,Z1146⟩,⟨Z2220,Z5986,Z2220,Z2220⟩,⟨Z2908,Z6904,Z2908,Z2908⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4251 u87 87),(R (R Z7684 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1363,(R Z5298 u87 87),Z1363,Z1363⟩,⟨(R u78 Z2378 78),(R (R Z6232 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3103 u128 128),Z7031,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4418,Z7834,(R u15 Z715 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R (R Z5460 u39 39) u91 91) u103 103),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2576,(R (R Z6490 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3505,Z7190,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z7395,Z88⟩,⟨(R u68 Z1004 68),Z4725,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5789,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u117 Z2741 117),Z6750,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4159,(R Z7522 u94 94),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),Z5184,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R u121 Z2936 121),Z6929,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4298,(R Z7733 u94 94),(R u68 Z574 68)⟩,⟨Z1435,(R (R Z5329 u39 39) u103 103),Z1435,Z1435⟩,⟨Z2433,Z6302,Z2433,Z2433⟩,⟨(R Z3237 u61 61),(R Z7072 u94 94),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4541 u39 39) u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1765,(R Z5490 u91 91),Z1765,Z1765⟩,⟨Z2623,(R Z6534 u94 94),Z2623,Z2623⟩,⟨Z3572,Z7218,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R (R Z7433 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5080,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2123 121),Z5817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2760 53),Z6813,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4191 u87 87),(R Z7589 u94 94),(R u68 Z373 68)⟩,⟨Z1288,(R (R Z5215 u87 87) u91 91),Z1288,Z1288⟩,⟨Z2276,Z6118,Z2276,Z2276⟩,⟨(R u57 Z3001 57),Z6957,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4340 u91 91),(R Z7760 u94 94),(R u15 Z615 15)⟩,⟨(R Z1495 u94 94),Z5386,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2467,Z6358,Z2467,Z2467⟩,⟨Z3352,(R Z7108 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z869,Z4604,Z869,Z869⟩,⟨(R u4 Z1827 4),(R (R Z5539 u39 39) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R (R Z6598 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3599,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,Z7298,(R u1 Z14 1)⟩,⟨Z916,Z4652,Z916,Z916⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5583,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2703,Z6674,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z182 1),Z3876,Z7466,(R u1 Z182 1)⟩,⟨Z1118,Z5114,Z1118,Z1118⟩,⟨Z2191,Z5861,Z2191,Z2191⟩,⟨Z2878,Z6879,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4232 u87 87),(R (R (R Z7651 u64 64) u94 94) u128 128),Z440⟩,⟨Z1338,(R Z5278 u87 87),Z1338,Z1338⟩,⟨Z2336,(R Z6194 u94 94),Z2336,Z2336⟩,⟨(R Z3076 u58 58),Z7004,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4390,(R (R Z7807 u64 64) u128 128),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1573 15),(R (R (R Z5420 u39 39) u91 91) u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2504 u128 128),Z6430,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3465,(R (R Z7171 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4689,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1968 102),(R (R Z5734 u39 39) u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2725 53),Z6716,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3962,(R (R Z7488 u64 64) u128 128),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1155,Z5166,Z1155,Z1155⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z6908,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4258,(R (R (R Z7696 u64 64) u94 94) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1394,(R Z5303 u87 87),Z1394,Z1394⟩,⟨Z2402,Z6246,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4521 u39 39) u103 103),(R (R Z7841 u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),(R Z5474 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z6501,Z2598,Z2598⟩,⟨Z3534,Z7194,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R Z7401 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5058 u87 87) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z2068 102),Z5795,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2745 117),Z6760,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4166,(R (R Z7538 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1235,(R (R Z5193 u87 87) u91 91),Z1235,Z1235⟩,⟨Z2248,Z6078,Z2248,Z2248⟩,⟨(R u121 Z2940 121),Z6935,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4310,(R Z7738 u94 94),(R u68 Z583 68)⟩,⟨(R Z1444 u91 91),Z5334,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2450 u79 79),Z6322,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3258 u128 128),Z7083,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4549 u39 39) u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1789,(R Z5496 u91 91),Z1789,Z1789⟩,⟨Z2645,(R Z6550 u94 94),Z2645,Z2645⟩,⟨Z3579,(R (R Z7226 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,Z7440,(R u68 Z162 68)⟩,⟨Z1087,Z5085,Z1087,Z1087⟩,⟨(R Z2131 u106 106),Z5822,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2783 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z384,(R (R Z4196 u87 87) u91 91),Z7597,Z384⟩,⟨Z1302,(R (R (R Z5224 u39 39) u87 87) u103 103),Z1302,Z1302⟩,⟨(R Z2289 u106 106),Z6134,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3011 57),Z6968,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4345 u91 91),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u78 Z634 78)⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨(R Z2477 u64 64),Z6374,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3359,Z7124,Z3359,Z3359⟩⟩,⟨⟨Z885,Z4617,Z885,Z885⟩,⟨(R u4 Z1834 4),Z5553,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,(R (R Z6628 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3613,(R (R Z7264 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z7304,(R u65 Z20 65)⟩,⟨Z926,Z4660,Z926,Z926⟩,⟨(R u117 Z1917 117),(R (R Z5719 u39 39) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2707,(R (R Z6686 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z212 65),Z3880,Z7474,(R u65 Z212 65)⟩,⟨Z1125,(R (R Z5142 u39 39) u103 103),Z1125,Z1125⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨(R Z2885 u64 64),Z6884,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4238 u87 87),Z7663,(R u78 Z472 78)⟩,⟨Z1344,(R Z5287 u87 87),Z1344,Z1344⟩,⟨Z2346,Z6213,Z2346,Z2346⟩,⟨Z3092,(R (R Z7015 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z707 15),Z4397,(R (R Z7817 u64 64) u128 128),(R u15 Z707 15)⟩,⟨(R u96 Z1638 96),(R Z5425 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6446 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,(R Z7178 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R (R Z7376 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z4698,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1972 102),(R (R Z5740 u39 39) u103 103),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u53 Z2731 53),(R Z6721 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4126,Z7501,(R u102 (R u78 Z274 78) 102)⟩,⟨Z1189,Z5172,Z1189,Z1189⟩,⟨Z2233,(R (R Z6028 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 Z2928 57),Z6914,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4282,(R (R Z7717 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),(R Z5309 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2408 15),Z6266,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z7042,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4529 u39 39) u103 103),(R (R Z7847 u64 64) u128 128),(R u15 Z723 15)⟩,⟨Z1712,(R Z5480 u91 91),Z1712,Z1712⟩,⟨Z2602,Z6510,Z2602,Z2602⟩,⟨Z3540,Z7199,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3792,Z7415,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,(R Z5066 u87 87),Z1018,Z1018⟩,⟨Z2073,Z5801,Z2073,Z2073⟩,⟨(R u117 Z2750 117),Z6790,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4174,(R (R Z7566 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R Z5200 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2255 42),Z6094,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2944 121),Z6941,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4316 u91 91),(R Z7744 u94 94),(R u68 Z590 68)⟩,⟨(R Z1469 u61 61),(R (R Z5366 u39 39) u103 103),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2454,Z6334,Z2454,Z2454⟩,⟨Z3263,(R (R Z7094 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z840 65),Z4589,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u103 103),(R Z5505 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2660,(R Z6562 u94 94),Z2660,Z2660⟩,⟨Z3585,(R (R Z7237 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R Z7444 u94 94),(R u68 Z166 68)⟩,⟨Z1094,(R Z5094 u91 91),Z1094,Z1094⟩,⟨(R u42 Z2141 42),Z5828,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2806,(R (R Z6838 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4209 u39 39) u87 87) u103 103),(R (R Z7617 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R Z1312 u58 58),(R Z5229 u87 87),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2293,Z6154,Z2293,Z2293⟩,⟨(R u57 Z3015 57),Z6976,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4352 u91 91),Z7779,(R u78 Z679 78)⟩,⟨(R u62 Z1518 62),Z5398,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2481,Z6390,Z2481,Z2481⟩,⟨Z3378,(R Z7132 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z890,Z4624,Z890,Z890⟩,⟨(R u68 Z1848 68),Z5559,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2683,Z6642,Z2683,Z2683⟩,⟨Z3641,Z7278,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R (R Z7319 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z941,Z4672,Z941,Z941⟩,⟨(R u102 Z1955 102),(R (R Z5725 u39 39) u103 103),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2714,(R (R Z6698 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z219 65),Z3884,(R (R Z7478 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1130,(R (R Z5147 u39 39) u103 103),Z1130,Z1130⟩,⟨Z2215,Z5970,Z2215,Z2215⟩,⟨Z2901,Z6899,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z499 15),(R Z4242 u87 87),(R (R Z7677 u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1350,(R Z5292 u87 87),Z1350,Z1350⟩,⟨(R u62 Z2351 62),Z6222,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3099 u128 128),Z7024,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4404,(R (R Z7829 u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5456 u39 39) u91 91) u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6468,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,Z7184,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,Z7389,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4717,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1976 102),(R (R Z5746 u39 39) u103 103),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 Z2737 117),Z6728,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4146 u39 39) u103 103),(R (R Z7511 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),Z5177,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u121 Z2932 121),Z6920,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4291,Z7727,(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),(R Z5319 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2417 15),(R (R Z6290 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7068,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4536 u39 39) u103 103),(R (R Z7852 u64 64) u128 128),(R u15 Z731 15)⟩,⟨(R u102 Z1739 102),(R Z5485 u91 91),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2609,Z6526,Z2609,Z2609⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,Z7423,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z5073 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5807,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2754 53),Z6803,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4186,(R Z7578 u94 94),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5208 u87 87) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2267,Z6102,Z2267,Z2267⟩,⟨(R u121 Z2981 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4333 u91 91),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u15 Z611 15)⟩,⟨(R Z1473 u61 61),(R (R Z5372 u39 39) u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2459,(R (R Z6346 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3337,Z7099,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),Z4597,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u103 103),(R (R Z5535 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6581,Z2665,Z2665⟩,⟨Z3593,(R (R Z7247 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,Z7455,(R u68 Z170 68)⟩,⟨Z1100,(R Z5101 u91 91),Z1100,Z1100⟩,⟨(R u42 Z2151 42),Z5838,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2817 53),Z6858,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4218 u87 87),(R (R Z7629 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1322,(R (R (R Z5259 u39 39) u87 87) u103 103),Z1322,Z1322⟩,⟨(R Z2316 u61 61),Z6170,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z3036 121),Z6988,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4365 u91 91),(R (R Z7786 u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u15 Z1565 15),Z5404,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2487,Z6402,Z2487,Z2487⟩,⟨Z3413,(R (R Z7144 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z901,Z4632,Z901,Z901⟩,⟨(R u68 Z1857 68),Z5566,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,Z6654,Z2693,Z2693⟩,⟨Z3647,(R (R Z7286 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R (R Z7292 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z913,Z4646,Z913,Z913⟩,⟨(R u68 Z1864 68),Z5573,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,(R (R Z6670 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨Z175,Z3873,Z7461,Z175⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R (R u42 Z2161 42) u58 58),Z5849,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u117 Z2843 117),Z6876,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4226 u87 87),(R Z7644 u94 94),(R u65 Z430 65)⟩,⟨(R Z1335 u94 94),(R (R (R Z5264 u39 39) u87 87) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2322,Z6188,Z2322,Z2322⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z6998 u94 94),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4378 u39 39) u103 103),(R (R Z7795 u64 64) u128 128),(R u78 Z696 78)⟩,⟨(R u15 Z1570 15),Z5411,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2498,Z6422,Z2498,Z2498⟩,⟨Z3422,(R (R Z7162 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7352 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4680,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u102 Z1963 102),(R (R Z5731 u39 39) u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2721 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z3930 u39 39) u103 103),(R (R Z7485 u64 64) u128 128),(R (R Z253 u14 14) u38 38)⟩,⟨Z1151,Z5162,Z1151,Z1151⟩,⟨Z2221,(R Z5990 u94 94),Z2221,Z2221⟩,⟨(R Z2909 u128 128),Z6905,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4252 u87 87),(R (R Z7686 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1364,(R Z5299 u87 87),Z1364,Z1364⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6234,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R Z3104 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4420,(R (R Z7836 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z5461 u39 39) u91 91) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u58 58),(R (R Z6492 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3527,Z7191,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,(R (R Z7396 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4726,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5790,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u117 Z2742 117),Z6751,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4160,(R Z7527 u94 94),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),Z5186,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u121 Z2937 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4302,(R Z7735 u94 94),(R u68 Z577 68)⟩,⟨Z1436,Z5331,Z1436,Z1436⟩,⟨Z2439,Z6306,Z2439,Z2439⟩,⟨Z3255,Z7076,Z3255,Z3255⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4542 u39 39) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1773,(R Z5493 u91 91),Z1773,Z1773⟩,⟨Z2634,(R Z6542 u94 94),Z2634,Z2634⟩,⟨Z3574,Z7222,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3829,(R Z7434 u94 94),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),Z5081,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z6817 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4192 u87 87),(R Z7592 u94 94),(R u68 Z377 68)⟩,⟨Z1289,(R (R Z5217 u87 87) u91 91),Z1289,Z1289⟩,⟨Z2278,Z6122,Z2278,Z2278⟩,⟨(R u57 Z3002 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4342 u91 91),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),Z5389,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2469,(R Z6362 u94 94),Z2469,Z2469⟩,⟨Z3353,(R (R Z7117 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z875,Z4606,Z875,Z875⟩,⟨(R u4 Z1828 4),(R (R Z5541 u39 39) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R (R Z6600 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3601,Z7260,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,Z7301,(R u1 Z15 1)⟩,⟨Z917,Z4654,Z917,Z917⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5585,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2704,Z6678,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R (R Z7467 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1121,(R (R Z5139 u39 39) u103 103),Z1121,Z1121⟩,⟨Z2194,Z5865,Z2194,Z2194⟩,⟨(R Z2880 u64 64),(R (R Z6880 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4234 u87 87),Z7656,(R u42 Z456 42)⟩,⟨(R Z1339 u94 94),(R Z5281 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2342,Z6197,Z2342,Z2342⟩,⟨(R (R Z3078 u58 58) u64 64),Z7005,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4393,(R (R Z7811 u64 64) u128 128),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1583 96),(R Z5422 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2505 u128 128),Z6434,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3467,(R (R Z7172 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,Z7365,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z4690,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1969 102),(R (R Z5735 u39 39) u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2726 53),Z6717,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u102 Z264 102),Z3970,(R Z7491 u94 94),(R u102 Z264 102)⟩,⟨Z1182,Z5167,Z1182,Z1182⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨(R u57 Z2921 57),Z6910,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R (R Z4269 u39 39) u103 103),(R (R Z7704 u64 64) u128 128),Z546⟩,⟨Z1398,(R Z5304 u87 87),Z1398,Z1398⟩,⟨Z2404,Z6250,Z2404,Z2404⟩,⟨(R u62 Z3178 62),Z7038,(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4522 u39 39) u103 103),(R (R Z7842 u64 64) u128 128),(R u15 Z720 15)⟩,⟨(R u65 Z1700 65),(R Z5476 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6502,Z2599,Z2599⟩,⟨Z3536,Z7196,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R (R Z7410 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5059 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z2070 102),Z5796,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2747 117),Z6761,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4168,(R (R Z7560 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z5194 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,Z6082,Z2249,Z2249⟩,⟨(R u121 Z2941 121),(R Z6936 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4311,(R Z7739 u94 94),(R u68 Z586 68)⟩,⟨Z1447,Z5336,Z1447,Z1447⟩,⟨(R (R Z2451 u79 79) u103 103),Z6326,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3259 u128 128),(R Z7085 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4550 u39 39) u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1793,(R Z5498 u91 91),Z1793,Z1793⟩,⟨Z2646,(R Z6553 u94 94),Z2646,Z2646⟩,⟨Z3581,Z7229,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7441,(R u68 Z163 68)⟩,⟨Z1088,Z5087,Z1088,Z1088⟩,⟨(R u42 Z2137 42),Z5823,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6831,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z387,(R Z4197 u87 87),Z7601,Z387⟩,⟨Z1305,(R Z5226 u87 87),Z1305,Z1305⟩,⟨(R Z2290 u106 106),Z6142,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3012 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4346 u91 91),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u78 Z635 78)⟩,⟨Z1505,Z5393,Z1505,Z1505⟩,⟨(R Z2478 u64 64),Z6378,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3373,(R (R Z7127 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z887,Z4618,Z887,Z887⟩,⟨(R u4 Z1836 4),Z5555,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,Z6630,Z2677,Z2677⟩,⟨Z3620,(R (R Z7271 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7305,(R u65 Z21 65)⟩,⟨Z928,Z4662,Z928,Z928⟩,⟨(R u102 Z1951 102),(R (R Z5721 u39 39) u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2709,(R (R Z6688 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z213 65),Z3881,Z7475,(R u65 Z213 65)⟩,⟨(R Z1126 u94 94),(R (R Z5143 u39 39) u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2210,Z5958,Z2210,Z2210⟩,⟨Z2892,Z6886,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z478 78),(R Z4239 u87 87),(R (R Z7666 u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1346,(R Z5288 u87 87),Z1346,Z1346⟩,⟨Z2347,Z6214,Z2347,Z2347⟩,⟨Z3093,Z7019,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z708 15),Z4398,(R (R Z7822 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u96 Z1640 96),(R Z5428 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6448 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,Z7179,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,Z7383,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z4700,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1973 102),(R (R Z5742 u39 39) u103 103),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2732 53),Z6723,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4128,(R Z7502 u94 94),(R u15 Z289 15)⟩,⟨Z1192,Z5173,Z1192,Z1192⟩,⟨Z2234,Z6030,Z2234,Z2234⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6915,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z555 4),Z4285,(R (R Z7722 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1417 u32 32),(R Z5311 u87 87),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u15 Z2411 15),Z6270,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7050,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4530 u39 39) u103 103),(R (R Z7848 u64 64) u128 128),(R u15 Z724 15)⟩,⟨(R u42 Z1720 42),(R Z5481 u91 91),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2606,Z6514,Z2606,Z2606⟩,⟨Z3543,Z7200,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3794,Z7418,(R u4 Z147 4)⟩,⟨Z1023,(R Z5069 u87 87),Z1023,Z1023⟩,⟨Z2076,Z5802,Z2076,Z2076⟩,⟨(R u117 Z2751 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4177,Z7574,(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z5201 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2256 42),(R (R Z6097 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2945 121),Z6942,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4325 u39 39) u91 91) u103 103),(R Z7745 u94 94),(R u68 Z592 68)⟩,⟨(R Z1470 u61 61),(R (R Z5368 u39 39) u103 103),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2455,Z6338,Z2455,Z2455⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),Z4590,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u103 103),(R Z5507 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2661,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2661,Z2661⟩,⟨Z3586,(R Z7238 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R Z7449 u94 94),(R u68 Z167 68)⟩,⟨Z1097,(R Z5095 u91 91),Z1097,Z1097⟩,⟨(R u42 Z2145 42),Z5831,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u53 Z2807 53),(R Z6845 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4210 u39 39) u87 87) u103 103),(R (R Z7622 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1313 u58 58),(R Z5231 u87 87),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2294 u106 106),Z6162,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3026 121),Z6978,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4354 u91 91),(R (R Z7781 u64 64) u128 128),(R u78 Z680 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5399,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2482,Z6394,Z2482,Z2482⟩,⟨Z3380,(R Z7133 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z895,Z4625,Z895,Z895⟩,⟨(R u68 Z1851 68),Z5560,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2689,Z6646,Z2689,Z2689⟩,⟨Z3642,Z7280,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R (R Z7331 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z947,Z4674,Z947,Z947⟩,⟨(R u102 Z1957 102),(R (R Z5726 u39 39) u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2715,(R (R Z6700 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z225,Z3885,Z7479,Z225⟩,⟨Z1134,Z5157,Z1134,Z1134⟩,⟨Z2216,Z5974,Z2216,Z2216⟩,⟨Z2904,(R (R Z6900 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z500 15),(R Z4244 u87 87),(R (R Z7681 u64 64) u128 128),(R u15 Z500 15)⟩,⟨Z1352,(R Z5293 u87 87),Z1352,Z1352⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6226,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨(R Z3100 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4406,(R (R Z7831 u64 64) u128 128),(R u15 Z712 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5457 u39 39) u91 91) u103 103),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6474,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z7185,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R (R Z7391 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4718,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R (R Z5747 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u117 Z2738 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4148 u39 39) u103 103),(R Z7512 u94 94),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1219 96),Z5178,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨(R u121 Z2933 121),Z6923,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4292,(R (R Z7729 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),(R Z5320 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2420 15),(R (R Z6292 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7069,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4537 u39 39) u103 103),Z758,Z758⟩,⟨(R u102 Z1744 102),(R Z5487 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2610,(R (R Z6530 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3566,(R Z7205 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,Z7425,(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z5074,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5808,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6805 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),Z4188,Z7584,(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5211 u39 39) u87 87) u91 91) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2273,Z6106,Z2273,Z2273⟩,⟨(R (R Z2998 u106 106) u126 126),Z6946,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4334 u91 91),(R Z7755 u94 94),(R u15 Z612 15)⟩,⟨Z1484,Z5382,Z1484,Z1484⟩,⟨Z2461,(R (R Z6348 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3339,Z7103,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),Z4599,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5536 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2666,Z6582,Z2666,Z2666⟩,⟨Z3594,(R Z7248 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,Z7456,(R u68 Z171 68)⟩,⟨Z1101,(R (R Z5104 u39 39) u103 103),Z1101,Z1101⟩,⟨(R u42 Z2154 42),Z5839,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u53 Z2819 53),Z6861,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4220 u87 87),(R (R Z7631 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1328,(R (R (R Z5260 u39 39) u87 87) u103 103),Z1328,Z1328⟩,⟨(R Z2318 u61 61),Z6174,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z3037 121),Z6989,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4366 u91 91),Z7787,(R u78 Z687 78)⟩,⟨Z1566,Z5405,Z1566,Z1566⟩,⟨Z2489,Z6406,Z2489,Z2489⟩,⟨Z3415,Z7145,Z3415,Z3415⟩⟩,⟨⟨Z903,Z4634,Z903,Z903⟩,⟨(R u68 Z1859 68),Z5568,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,Z6658,Z2694,Z2694⟩,⟨Z3651,Z7287,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38723 ok38723)
