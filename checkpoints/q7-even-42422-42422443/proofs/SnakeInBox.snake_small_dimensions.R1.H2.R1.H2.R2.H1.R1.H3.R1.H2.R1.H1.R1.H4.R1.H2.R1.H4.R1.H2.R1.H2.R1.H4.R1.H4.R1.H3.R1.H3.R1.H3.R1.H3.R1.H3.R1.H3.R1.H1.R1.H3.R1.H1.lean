import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s38680 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227907) (lf 7674539165976971395084) (lf 155653)) (node (lf 92370051022980) (lf 918836583665713157) (lf 8191201130125690634266) (lf 92370051022980)) (node (lf 6107553867) (lf 9150422825756193669166) (lf 6107553867) (lf 6107553867)) (node (lf 53332690051161) (lf 1035947767908483156) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1646761) (lf 3522871) (lf 7305577264003856629774) (lf 1646761)) (node (lf 34637904994343) (lf 119852807913477) (lf 8560081973902582349860) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 918834385179476022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7047274537) (lf 1135033558256894052) (lf 7047274537) (lf 7047274537))) (node (node (lf 10134659219) (lf 3391845) (lf 7231844334202947633172) (lf 10134659219)) (node (lf 65424633159703) (lf 126452763508836) (lf 846777889176649784) (lf 65424633159703)) (node (lf 119311441748119) (lf 927843784531230778) (lf 119311441748119) (lf 119311441748119)) (node (lf 16040714415) (lf 990874388038123542) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214813709) (lf 117656670355500) (lf 8560289130689348747284) (lf 2214813709)) (node (lf 12617973936) (lf 1008918473160097836) (lf 8560289170271767347292) (lf 12617973936)) (node (lf 68725987057755) (lf 8265123241897275113548) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781943) (lf 124807723647038) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3244301) (lf 6936714439023520940044) (lf 1204363)) (node (lf 127005875364007) (lf 1035930177802911802) (lf 6936768493214165762080) (lf 127005875364007)) (node (lf 59928551661581) (lf 8486430111093989425198) (lf 59928551661581) (lf 59928551661581)) (node (lf 6510288977) (lf 1135043453861691476) (lf 6510288977) (lf 6510288977))) (node (node (lf 3020005387) (lf 3227973) (lf 8560009904213916385294) (lf 3020005387)) (node (lf 792729753094504590) (lf 981902372551442437) (lf 6789194543922755797030) (lf 792729753094504590)) (node (lf 1008921229322191048) (lf 9371873831031705026614) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 909387) (lf 1022424876948422668) (lf 909387) (lf 909387))) (node (node (lf 1237015) (lf 3539307) (lf 6494001592850987663380) (lf 1237015)) (node (lf 12416639145) (lf 1144040758250029158) (lf 999902477678002236) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 8486466146488078221370) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811091) (lf 1022420480244023328) (lf 811091) (lf 811091))) (node (node (lf 6241296397) (lf 136347495268359) (lf 7674638250666331865110) (lf 6241296397)) (node (lf 97926090784102505085681668) (lf 6711574572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369941) (lf 9298194953222417596492) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 1022438075651555408) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 122887) (lf 3490077) (lf 8560081960708442816524) (lf 122887)) (node (lf 7046897705) (lf 1008918473160097797) (lf 7969840204539308245024) (lf 7046897705)) (node (lf 121509793800333) (lf 9371909855430677545006) (lf 121509793800333) (lf 121509793800333)) (node (lf 1013431976714698912) (lf 1144031961552814166) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 113811198713999) (lf 3178833) (lf 8117504219226196017166) (lf 113811198713999)) (node (lf 483379) (lf 1144031962022789206) (lf 8560181054193896308774) (lf 483379)) (node (lf 14698569875) (lf 981884781036519478) (lf 14698569875) (lf 14698569875)) (node (lf 1859755) (lf 747678910258659348) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3187075) (lf 8117396136133673811988) (lf 3825410071)) (node (lf 103916399583387) (lf 1008901980485435436) (lf 999906875724562494) (lf 103916399583387)) (node (lf 136904298930391) (lf 1116994970223149114) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056518695862450) (lf 1022435873675477028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87971266216078) (lf 1008901983103090734) (lf 8191291199919214952470) (lf 87971266216078)) (node (lf 127008023044291) (lf 1135026961187029036) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690001999) (lf 8486466157483194499150) (lf 53332690001999) (lf 53332690001999)) (node (lf 2056411) (lf 6936615359831718608908) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598041) (lf 3506477) (lf 8560172032700990390284) (lf 598041)) (node (lf 3959775243) (lf 981897977390645326) (lf 8117504229121800667168) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 9371981913024715604014) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 57731273252903) (lf 9150621008329054142554) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731956877) (lf 3277145) (lf 6493947549655459119124) (lf 9731956877)) (node (lf 3825508373) (lf 123152013983749) (lf 999895880608235568) (lf 3825508373)) (node (lf 52232775721031) (lf 9372062982216054931510) (lf 52232775721031) (lf 52232775721031)) (node (lf 1957999) (lf 1022435872601735188) (lf 1957999) (lf 1957999))) (node (node (lf 14564139161) (lf 3244417) (lf 7674728321559367811092) (lf 14564139161)) (node (lf 8389107757) (lf 1144014369366392876) (lf 8560226106682844512324) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 9371873843126332932172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 846777891659677752) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813457) (lf 963870381587218437) (lf 6936714446720102334490) (lf 15100813457)) (node (lf 7047094345) (lf 1144052852273938476) (lf 7047094345) (lf 7047094345)) (node (lf 15101321431) (lf 1144027563506303054) (lf 15101321431) (lf 15101321431)) (node (lf 140204511772910) (lf 7969660049559096819724) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 8559982881516640485388) (lf 155659)) (node (lf 30239724216359) (lf 102260219002885) (lf 8191246166121964421146) (lf 30239724216359)) (node (lf 14698520779) (lf 918829987132964910) (lf 14698520779) (lf 14698520779)) (node (lf 53332690018385) (lf 123152013983828) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2885804043) (lf 3359035) (lf 8559955861018387841038) (lf 2885804043)) (node (lf 25841409253391) (lf 123154362794068) (lf 7969840206738331500580) (lf 25841409253391)) (node (lf 5436465225) (lf 918834386253217846) (lf 5436465225) (lf 5436465225)) (node (lf 136904835915977) (lf 1144052852273938532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3539301) (lf 8191075026037589147668) (lf 10403111059)) (node (lf 101717107859607) (lf 138547391594596) (lf 990893079265787960) (lf 101717107859607)) (node (lf 119311441649815) (lf 9371873833230728282170) (lf 119311441649815) (lf 119311441649815)) (node (lf 893033) (lf 1022405086678351898) (lf 893033) (lf 893033))) (node (node (lf 4093861909) (lf 123151745122309) (lf 7969714098252183502870) (lf 4093861909)) (node (lf 103366442483872) (lf 1144026463994478636) (lf 103366442483872) (lf 103366442483872)) (node (lf 6241869909) (lf 9298140910026889052236) (lf 6241869909) (lf 6241869909)) (node (lf 8121147449) (lf 1022425980218163268) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1597587) (lf 3293455) (lf 6494001588452941152268) (lf 1597587)) (node (lf 8486322024707362447494) (lf 1135009369000722437) (lf 7674638256163890004000) (lf 8486322024707362447494)) (node (lf 100344827939107644646129676) (lf 963865983540953134) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 106389051217826615441096736) (lf 981902373222563926) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 6936723447322287325198) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 1008923973201428566) (lf 7969786164642314584102) (lf 1071952929991475342)) (node (lf 1008921229322158224) (lf 100062269702198) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 614443) (lf 1022435872064864268) (lf 614443) (lf 614443))) (node (node (lf 10256777044238889312262) (lf 3457393) (lf 6789194534027151147028) (lf 10256777044238889312262)) (node (lf 136901614297241) (lf 1144050653250650117) (lf 8191246184813662093372) (lf 136901614297241)) (node (lf 48934106603593) (lf 8265123232001670463546) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023669) (lf 1022431475360464928) (lf 2023669) (lf 2023669))) (node (node (lf 10478164998019837231116) (lf 138547525812268) (lf 6936804516513626652694) (lf 10478164998019837231116)) (node (lf 112163408068740) (lf 139646433132588) (lf 112163408068740) (lf 112163408068740)) (node (lf 139103053766861) (lf 9372081008709192351820) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121531563521933528) (lf 1022438076188426328) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1171591) (lf 3244321) (lf 8191183108030599725068) (lf 1171591)) (node (lf 15637749927) (lf 112159112331340) (lf 936836688792502304) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 9298140893534214635566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 843875) (lf 9298276023513268551766) (lf 843875) (lf 843875))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 5903633724897170210836) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 119855693725786) (lf 8117396151526836600880) (lf 12550856883)) (node (lf 64327672078421) (lf 9371927874227233570870) (lf 64327672078421) (lf 64327672078421)) (node (lf 1941613) (lf 1130500273425743892) (lf 1941613) (lf 1941613))) (node (node (lf 5972893717) (lf 3416479) (lf 7231970434992514236436) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1135002771930857516) (lf 999907975236206654) (lf 9224218816401005428890)) (node (lf 136904298930377) (lf 9298194943326812946490) (lf 136904298930377) (lf 136904298930377)) (node (lf 991349) (lf 1022420480646676518) (lf 991349) (lf 991349))) (node (node (lf 122056529330318) (lf 1116988374025961518) (lf 8560280124589605617686) (lf 122056529330318)) (node (lf 8486466154191170060422) (lf 1117015860944044076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69825364451415) (lf 8265123242996786741326) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664395965) (lf 8559928838321111941132) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1253511) (lf 3457327) (lf 8117504218126684389388) (lf 1253511)) (node (lf 12550758563) (lf 113258623959118) (lf 8191327234213792120864) (lf 12550758563)) (node (lf 122609573945543) (lf 7527109351664846848054) (lf 122609573945543) (lf 122609573945543)) (node (lf 128108608413863) (lf 9372063002007264231514) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3391835) (lf 7231817312605183361044) (lf 10805715085)) (node (lf 11363716799950966112276) (lf 1035951068658057312) (lf 8117450194722365145136) (lf 11363716799950966112276)) (node (lf 48934106488855) (lf 7896125300132025040954) (lf 48934106488855) (lf 48934106488855)) (node (lf 909359) (lf 1022439171136667668) (lf 909359) (lf 909359))) (node (node (lf 6107127827) (lf 100064484048940) (lf 8117459186528457113620) (lf 6107127827)) (node (lf 69823216705591) (lf 963872580610506796) (lf 8117540278809540624454) (lf 69823216705591)) (node (lf 122610379350219) (lf 112156897607756) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800631) (lf 1022435875017654328) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013838499) (lf 1008906381149601846) (lf 6936768489915630878746) (lf 12013838499)) (node (lf 14027399367) (lf 7896026214343152943150) (lf 14027399367) (lf 14027399367)) (node (lf 122610245099727) (lf 9298276019115222040654) (lf 122610245099727) (lf 122610245099727)) (node (lf 8523849849) (lf 6493929530858903093260) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 6936696424625011425292) (lf 548883)) (node (lf 100616656707747) (lf 981886979388424197) (lf 6493992592248802672672) (lf 100616656707747)) (node (lf 13893197963) (lf 918829988206706734) (lf 13893197963) (lf 13893197963)) (node (lf 53332689952801) (lf 1144037459110920276) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13624254603) (lf 3506491) (lf 8117261024846317568014) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 126450682986501) (lf 990882084149510180) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 9371864823832450269238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 128108541313192) (lf 9372081032898448162936) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14161240211) (lf 3457383) (lf 6936714443421567451156) (lf 14161240211)) (node (lf 1107986675685277846) (lf 1117019159478976517) (lf 8560226100085774745656) (lf 1107986675685277846)) (node (lf 118211661586583) (lf 102261292957754) (lf 118211661586583) (lf 118211661586583)) (node (lf 7047094321) (lf 1022431474957811738) (lf 7047094321) (lf 7047094321))) (node (node (lf 6241624091) (lf 6711246853) (lf 6936714444521079078934) (lf 6241624091)) (node (lf 14161584323) (lf 1008919572671741996) (lf 14161584323) (lf 14161584323)) (node (lf 53332555767885) (lf 9150593979034708475980) (lf 53332555767885) (lf 53332555767885)) (node (lf 8121032793) (lf 1022439174357893188) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 172037) (lf 3227927) (lf 6936768482219049484300) (lf 172037)) (node (lf 3288670247) (lf 927853682350473292) (lf 8560081971703559094304) (lf 3288670247)) (node (lf 121509793849541) (lf 1116988373153251374) (lf 121509793849541) (lf 121509793849541)) (node (lf 123710025179345) (lf 9371927891819419615318) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112159850864772) (lf 3375437) (lf 7674638246268285353998) (lf 112159850864772)) (node (lf 3288703017) (lf 1035945570965700694) (lf 7674674288259443916838) (lf 3288703017)) (node (lf 6107603027) (lf 1144014369366638646) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 1022424877082640398) (lf 2056429) (lf 2056429))) (node (node (lf 12282159251) (lf 3424627) (lf 7305703368091958116372) (lf 12282159251)) (node (lf 1531963) (lf 1144052852743716988) (lf 8560226102284798001212) (lf 1531963)) (node (lf 53332287332425) (lf 9298140900131284402234) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 1044959918857977888) (lf 2056439) (lf 2056439))) (node (node (lf 14966595739) (lf 918829990421299246) (lf 8117414151631694954518) (lf 14966595739)) (node (lf 56630687948871) (lf 1035945568885194796) (lf 56630687948871) (lf 56630687948871)) (node (lf 138553499295962) (lf 113256409235534) (lf 138553499295962) (lf 138553499295962)) (node (lf 1121531562716496056) (lf 1044959922616074328) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 139271) (lf 3309861) (lf 7969840193544191967244) (lf 139271)) (node (lf 12416589993) (lf 1117004865827602437) (lf 8117450185926272122912) (lf 12416589993)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 1859779) (lf 8486511200076538052698) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3539285) (lf 6936651393026784149524) (lf 3288473615)) (node (lf 12550824083) (lf 1117012562409111557) (lf 7305757426680649449520) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 9298167919530025418806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 892973) (lf 846758102060990484) (lf 892973) (lf 892973))) (node (node (lf 10268893333) (lf 3539325) (lf 8191201126827155750932) (lf 10268893333)) (node (lf 499771) (lf 100061195714604) (lf 999917870841004094) (lf 499771)) (node (lf 1117015867454570648) (lf 9372080998813587701818) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852564565) (lf 1022420481317765168) (lf 7852564565) (lf 7852564565))) (node (node (lf 6509830161) (lf 1144009971790233646) (lf 6789122479731647971354) (lf 6509830161)) (node (lf 4899528773) (lf 136347495727148) (lf 4899528773) (lf 4899528773)) (node (lf 12913288357932669026390) (lf 9298140911126400680014) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1139548161054572732) (lf 6124985642184786214924) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253509) (lf 3309873) (lf 8191327223218675843084) (lf 1253509)) (node (lf 33538393350157) (lf 1135020364117164037) (lf 6936723459416915230756) (lf 33538393350157)) (node (lf 113813078204559) (lf 8043618185729653817398) (lf 113813078204559) (lf 113813078204559)) (node (lf 8781695141208057757862) (lf 1135030259721994336) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 3539291) (lf 8191048004439824875540) (lf 14027071633)) (node (lf 1499191) (lf 1117015861950873696) (lf 8560181059691454447664) (lf 1499191)) (node (lf 65427317907479) (lf 8486421110491804434490) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523735119) (lf 1022408384944848918) (lf 8523735119) (lf 8523735119))) (node (node (lf 10404369013426299748362) (lf 102258474057735) (lf 8117504222524730900500) (lf 10404369013426299748362)) (node (lf 1432213954964701238) (lf 1035930175722176556) (lf 8560280150977884684358) (lf 1432213954964701238)) (node (lf 9224371956933029675210) (lf 1144026463994544204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114800375) (lf 1044959920468590648) (lf 17114800375) (lf 17114800375))) (node (node (lf 8338730055520019054755) (lf 1116992771199516677) (lf 8117360110635189665818) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 9297978763947629002798) (lf 14564270277) (lf 14564270277)) (node (lf 14967070927) (lf 1008923970718318676) (lf 14967070927) (lf 14967070927)) (node (lf 8523817057) (lf 8191029985643268849676) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 8117288045344570212364) (lf 1335429)) (node (lf 127005875314855) (lf 1008908580172857402) (lf 8191093047033168429088) (lf 127005875314855)) (node (lf 51132727140421) (lf 9371864819434403758126) (lf 51132727140421) (lf 51132727140421)) (node (lf 53332555800609) (lf 139646433263700) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476885643) (lf 3309887) (lf 6936696425724523053070) (lf 11476885643)) (node (lf 97318524477583) (lf 138546787287045) (lf 8191291207615796346916) (lf 97318524477583)) (node (lf 123709085573321) (lf 8265069186607118663734) (lf 123709085573321) (lf 123709085573321)) (node (lf 893027) (lf 792710506875322380) (lf 893027) (lf 893027))) (node (node (lf 83572884127876) (lf 3391851) (lf 7969732111551181389844) (lf 83572884127876)) (node (lf 1515577) (lf 1135033558256893959) (lf 8560289150480558047288) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1144016568389894202) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 1044959918455324698) (lf 958547) (lf 958547))) (node (node (lf 4093911053) (lf 126450682658821) (lf 8117315072439892623382) (lf 4093911053)) (node (lf 1613893) (lf 1144027563506122796) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 1117004865827799116) (lf 6510321741) (lf 6510321741)) (node (lf 113643491687329514818043960) (lf 1022438074980466758) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1220741) (lf 3244315) (lf 7674638245168773726220) (lf 1220741)) (node (lf 3825541157) (lf 963882476215304197) (lf 8117396142730743578656) (lf 3825541157)) (node (lf 114912724033677) (lf 8265105211006091182126) (lf 114912724033677) (lf 114912724033677)) (node (lf 123709890896033) (lf 9298167937122211463254) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81605370723237347941498886) (lf 3408207) (lf 8117414147233648443406) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 1135024762163740677) (lf 8191201136722760400934) (lf 11879702673)) (node (lf 14698602707) (lf 9150548930943806783542) (lf 14698602707) (lf 14698602707)) (node (lf 2056431) (lf 1022401787740766228) (lf 2056431) (lf 2056431))) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 8191147083631627206676) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 837765192095219756) (lf 8560280145480326545468) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 9150593969139103825978) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056419) (lf 1022420480512458788) (lf 2056419) (lf 2056419))) (node (node (lf 10403111055) (lf 963865983540641797) (lf 8191237156723686408214) (lf 10403111055)) (node (lf 118211393167559) (lf 1008926169741606956) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826911) (lf 1144027563506171982) (lf 1826911) (lf 1826911)) (node (lf 1007707) (lf 5903597691702104670220) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335877) (lf 3260711) (lf 936825693676224524) (lf 335877)) (node (lf 3154485291) (lf 1144026463994478597) (lf 8117459193125526880288) (lf 3154485291)) (node (lf 44535523106831) (lf 1135002771931299886) (lf 44535523106831) (lf 44535523106831)) (node (lf 107598678076773038304280612) (lf 1035947767908565082) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5435957261) (lf 3473751) (lf 8559964871516177481748) (lf 5435957261)) (node (lf 4094058533) (lf 1135026961925505114) (lf 8191201142220318539824) (lf 4094058533)) (node (lf 102762974726246480931749908) (lf 9150620988537844842550) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389501005) (lf 1022425976996937748) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 3441023) (lf 972858889278570516) (lf 12416393365)) (node (lf 8389107771) (lf 100062269456428) (lf 1044957166320730174) (lf 8389107771)) (node (lf 1794139) (lf 927853680135880780) (lf 1794139) (lf 1794139)) (node (lf 16913465589) (lf 936845486160740400) (lf 16913465589) (lf 16913465589))) (node (node (lf 1319057) (lf 918834388467810358) (lf 7969714100451206758426) (lf 1319057)) (node (lf 5436416069) (lf 1135033558256893996) (lf 5436416069) (lf 5436416069)) (node (lf 140202833862875) (lf 9298167932724164952142) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523735103) (lf 666609714825691148) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1384593) (lf 3506485) (lf 6124985643284297842702) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1144027563506122757) (lf 6936768495413189017636) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 9150422830154240180278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7047274597) (lf 9371981940512506298464) (lf 7047274597) (lf 7047274597))) (node (node (lf 1543675923) (lf 3342687) (lf 6493974571253223391252) (lf 1543675923)) (node (lf 31339772698647) (lf 1135030260460388448) (lf 8117540266714912718896) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 927843783457488954) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16040911055) (lf 1022424877619511318) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111115) (lf 112159246352428) (lf 8191327227616722354196) (lf 14698111115)) (node (lf 12685090977) (lf 927853678659469356) (lf 8560280156475442823248) (lf 12685090977)) (node (lf 9224371956382669815962) (lf 8486466156383682871372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783975) (lf 1022431477239513148) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528357437477) (lf 1135007169977434119) (lf 846761396502233114) (lf 55528357437477)) (node (lf 15638143177) (lf 7896044228741662457902) (lf 15638143177) (lf 15638143177)) (node (lf 17114587351) (lf 1135024762163740756) (lf 17114587351) (lf 17114587351)) (node (lf 1024097) (lf 6493947545257412608012) (lf 1024097) (lf 1024097)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 7969687071156861091852) (lf 286725)) (node (lf 11074289796) (lf 918836587491065914) (lf 972862187813453850) (lf 11074289796)) (node (lf 6107521091) (lf 9297996778346138517550) (lf 6107521091) (lf 6107521091)) (node (lf 53332690051153) (lf 1117012562409111636) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7379454317793767374980) (lf 3178809) (lf 7674512145478718750734) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 119855693643860) (lf 8560118002699601379364) (lf 26941189316623)) (node (lf 1712209) (lf 7896125297933001785398) (lf 1712209) (lf 1712209)) (node (lf 8121032805) (lf 1144040757645852772) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403094675) (lf 3424613) (lf 7674566191972782178324) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 136347495727109) (lf 8117414170323392626744) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 8486430117691059191866) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144045712428351662) (lf 1022439171270885398) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 4093911067) (lf 119852807585797) (lf 8191048005539336503318) (lf 4093911067)) (node (lf 12617973920) (lf 112156897542188) (lf 12617973920) (lf 12617973920)) (node (lf 6510321755) (lf 981896875664425036) (lf 6510321755) (lf 6510321755)) (node (lf 16577650871) (lf 118753900298302) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3162383) (lf 738667308863750156) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1116994970222804997) (lf 792721499508572192) (lf 6715398561535624495238)) (node (lf 100344827939109294114947140) (lf 9150512897748741242926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 53332287299617) (lf 1144050653250650196) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3020038157) (lf 3342661) (lf 6936714440123032567822) (lf 3020038157)) (node (lf 1071953480082866342) (lf 981902375437156438) (lf 6936768496512700645414) (lf 1071953480082866342)) (node (lf 8265082710607389065360) (lf 963870381587464246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 909355) (lf 1022425976460066828) (lf 909355) (lf 909355))) (node (node (lf 10256632912558071889926) (lf 3285391) (lf 747678906165018644) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 1135043453861691397) (lf 1044938474622795836) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 9150548933142830039098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 1130506871300915232) (lf 811059) (lf 811059))) (node (node (lf 6241624085) (lf 138546786959365) (lf 8117360108436166410262) (lf 6241624085)) (node (lf 97926681079912863791333380) (lf 126450682986540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369933) (lf 9371981929517390020684) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 1022439175163199568) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 188423) (lf 3522845) (lf 6936804511016068513804) (lf 188423)) (node (lf 11342766245) (lf 1008918475643289676) (lf 8117414157129253093408) (lf 11342766245)) (node (lf 130306960629901) (lf 8265123225404600696878) (lf 130306960629901) (lf 130306960629901)) (node (lf 1013431976446263456) (lf 9150621006130030886998) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11745222795) (lf 3244369) (lf 8560226076996030562318) (lf 11745222795)) (node (lf 417827) (lf 1008926172224684122) (lf 8117504232420335550502) (lf 417827)) (node (lf 981902380672499858) (lf 8486484158687564480566) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056395) (lf 792714904921833492) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 3219847) (lf 8191183112428646236180) (lf 5972893719)) (node (lf 1126003273486450858) (lf 95664222879788) (lf 1044942872669356094) (lf 1126003273486450858)) (node (lf 123709622509721) (lf 1135009369001066554) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 1044959919126413348) (lf 2007157) (lf 2007157))) (node (node (lf 999887088542466190) (lf 95666437914670) (lf 8560226081394077073430) (lf 999887088542466190)) (node (lf 127008023109831) (lf 1144034160575987756) (lf 127008023109831) (lf 127008023109831)) (node (lf 69825498701911) (lf 9150548944137946316878) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056379) (lf 639588117061419020) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598057) (lf 3522861) (lf 8117459182130410602508) (lf 598057)) (node (lf 11745452195) (lf 1008919575154917454) (lf 8191291205416773091360) (lf 11745452195)) (node (lf 100949364644900102929465358) (lf 9298276001523035996206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108203214782563847118798918) (lf 9298194960918998990938) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715087) (lf 3293529) (lf 6789095454835348815892) (lf 10805715087)) (node (lf 4093943829) (lf 123154228609120) (lf 1044931877553029168) (lf 4093943829)) (node (lf 65427317923927) (lf 9372080996614564446262) (lf 65427317923927) (lf 65427317923927)) (node (lf 909415) (lf 990873288526495764) (lf 909415) (lf 909415))) (node (node (lf 7969822190145161576596) (lf 95666571689989) (lf 8117450179329202356244) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 918836583665713196) (lf 8191345268403510935620) (lf 16980091067)) (node (lf 104576584816600607743361050) (lf 963882476215369804) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147447) (lf 1022420481854636088) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 963870384741597238) (lf 7674584209669826576410) (lf 2617548835)) (node (lf 7047159881) (lf 6863008546213539004462) (lf 7047159881) (lf 7047159881)) (node (lf 140202833862863) (lf 9150621001731984375886) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204511772894) (lf 8117234002149041668108) (lf 140204511772894) (lf 140204511772894))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 6125039685380314759180) (lf 286731)) (node (lf 56628540153895) (lf 102263507550266) (lf 8117504225823265783834) (lf 56628540153895)) (node (lf 13758980235) (lf 7896125293534955274286) (lf 13758980235) (lf 13758980235)) (node (lf 6510338137) (lf 1035951066443415636) (lf 6510338137) (lf 6510338137))) (node (node (lf 9597722763) (lf 3391803) (lf 8191029986742780477454) (lf 9597722763)) (node (lf 34637770711055) (lf 6711574533) (lf 8117414159328276348964) (lf 34637770711055)) (node (lf 6510223439) (lf 8486421108292781178934) (lf 6510223439) (lf 6510223439)) (node (lf 136904835915945) (lf 9298276032309361573990) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013723795) (lf 3359079) (lf 8560009907512451268628) (lf 12013723795)) (node (lf 135802102669463) (lf 139646433263621) (lf 999900278654746680) (lf 135802102669463)) (node (lf 135804250415255) (lf 963872580610719802) (lf 135804250415255) (lf 135804250415255)) (node (lf 7315726417) (lf 846761398985261082) (lf 7315726417) (lf 7315726417))) (node (node (lf 6241345557) (lf 123154228576300) (lf 8117288050842128351254) (lf 6241345557)) (node (lf 1597507) (lf 113255335444524) (lf 1597507) (lf 1597507)) (node (lf 68725718605901) (lf 9371927886321861476428) (lf 68725718605901) (lf 68725718605901)) (node (lf 66528440164409) (lf 1022431477776384068) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597603) (lf 3326223) (lf 6936723446222775697420) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1135009369605242938) (lf 7969786161343779700768) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 981880382318870574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 123710025212121) (lf 8486484176279750525014) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 79174300680324) (lf 3260743) (lf 8117315068041846112270) (lf 79174300680324)) (node (lf 1450033) (lf 1008923973335646294) (lf 8117360117232259432486) (lf 1450033)) (node (lf 1008921229187940496) (lf 1035927976699134006) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 109412288176133264657432618) (lf 999876089734742028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118207768879251) (lf 3482023) (lf 6936768486617095995412) (lf 118207768879251)) (node (lf 16711622825) (lf 1144050653720461432) (lf 7969930291925018607676) (lf 16711622825)) (node (lf 66526426882133) (lf 981886980059775034) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 1022435873407041568) (lf 2007267) (lf 2007267))) (node (node (lf 10478164998020239884300) (lf 139646903238700) (lf 7674674279463350894614) (lf 10478164998020239884300)) (node (lf 112163609419908) (lf 981902372551442476) (lf 112163609419908) (lf 112163609419908)) (node (lf 139103322218701) (lf 963883575726997582) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933496) (lf 999917871176597592) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1237127) (lf 3277089) (lf 8560117989505461846028) (lf 1237127)) (node (lf 11879653541) (lf 112159246549068) (lf 990879885126254624) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 9371927869829187059758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811075) (lf 9372062999808240975958) (lf 811075) (lf 811075))) (node (node (lf 1187857) (lf 3424597) (lf 6051207677487115059220) (lf 1187857)) (node (lf 12282388643) (lf 119855827943514) (lf 8560118009296671146032) (lf 12282388643)) (node (lf 51133264076821) (lf 1008906378800791606) (lf 51133264076821) (lf 51133264076821)) (node (lf 893029) (lf 828743701940862996) (lf 893029) (lf 893029))) (node (node (lf 3825475609) (lf 3441021) (lf 7674692292762348781588) (lf 3825475609)) (node (lf 1126002723126591642) (lf 1144009971319816236) (lf 1044943972181000254) (lf 1126002723126591642)) (node (lf 136904298930329) (lf 9371981919621785370682) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566565) (lf 124805710331942) (lf 8389566565) (lf 8389566565))) (node (node (lf 122056126677134) (lf 1135002771930857477) (lf 8560289131788860375062) (lf 122056126677134)) (node (lf 8486466157489772093574) (lf 1135030259721961516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69825364451407) (lf 981897975176052814) (lf 69825364451407) (lf 69825364451407)) (node (lf 139104127525053) (lf 5682263784414951669772) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1384583) (lf 3522863) (lf 8191291194421656813580) (lf 1384583)) (node (lf 12550758539) (lf 1035941172919189582) (lf 8191345248612301635616) (lf 12550758539)) (node (lf 131405666967751) (lf 7600896327959819272246) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407143297191) (lf 9372081016405773746266) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3440987) (lf 7674539170375017906196) (lf 11879456909)) (node (lf 11363716797751540088852) (lf 1117015860944044037) (lf 8560172052492199690288) (lf 11363716797751540088852)) (node (lf 52232641470535) (lf 8043699252721969889338) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523735143) (lf 1044959918052671508) (lf 8523735143) (lf 8523735143))) (node (node (lf 3959644171) (lf 100059182366727) (lf 8191246162823429537812) (lf 3959644171)) (node (lf 69823216705583) (lf 981886979388424236) (lf 8191327255104513048646) (lf 69823216705583)) (node (lf 122610379350171) (lf 1035940071327039564) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 990893079735795768) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476983971) (lf 100064484425782) (lf 792718200973688858) (lf 11476983971)) (node (lf 14564270279) (lf 8264961095818015064110) (lf 14564270279) (lf 14564270279)) (node (lf 140202699612375) (lf 9372062995410194464846) (lf 140202699612375) (lf 140202699612375)) (node (lf 1040509) (lf 6936651388628737638412) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 720652910354235404) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 981886982274367546) (lf 6936714450018637217824) (lf 127004935774371)) (node (lf 14698504387) (lf 8486421103894734667822) (lf 14698504387) (lf 14698504387)) (node (lf 6510338081) (lf 126450683117652) (lf 6510338081) (lf 6510338081))) (node (node (lf 10403045515) (lf 3522875) (lf 6051252710184853962766) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 126452763508820) (lf 999889283538468900) (lf 91277957943849737030778894)) (node (lf 114912858317001) (lf 927841584434233398) (lf 114912858317001) (lf 114912858317001)) (node (lf 1117020816129196200) (lf 666609717308719116) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7748434236364146507923) (lf 3506535) (lf 738671706910261268) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1117019160351539302) (lf 8191327247407931654200) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1035930175722389562) (lf 135804653068487) (lf 135804653068487)) (node (lf 663601) (lf 1022435873004388378) (lf 663601) (lf 663601))) (node (node (lf 2214764557) (lf 8926298156) (lf 8191093041535610290198) (lf 2214764557)) (node (lf 13624729795) (lf 113256409186348) (lf 13624729795) (lf 13624729795)) (node (lf 68725987057749) (lf 9298167931624653324364) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121032761) (lf 1044959921273897028) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 303109) (lf 3277079) (lf 792710504392294412) (lf 303109)) (node (lf 3825541159) (lf 112155823800325) (lf 6936804522011184791584) (lf 3825541159)) (node (lf 121509793849485) (lf 1135002771931168814) (lf 121509793849485) (lf 121509793849485)) (node (lf 123710025179297) (lf 1008923970986836054) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1171471) (lf 3440973) (lf 7969786151448175050766) (lf 1171471)) (node (lf 3288702993) (lf 1117010363385823237) (lf 8560118003799113007142) (lf 3288702993)) (node (lf 5704933443) (lf 8043744286519220420662) (lf 5704933443) (lf 5704933443)) (node (lf 1941707) (lf 1022431474152505358) (lf 1941707) (lf 1941707))) (node (node (lf 14429642899) (lf 3473779) (lf 7674638249566820237332) (lf 14429642899)) (node (lf 34638710399003) (lf 1144052852273938439) (lf 8117540273311982485564) (lf 34638710399003)) (node (lf 66526963769429) (lf 9371927876426256826426) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 1022408385884373028) (lf 2023651) (lf 2023651))) (node (node (lf 10805764239) (lf 927837185984806917) (lf 8191201127926667378710) (lf 10805764239)) (node (lf 98530627489893313900199942) (lf 1117010363385823276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135030266232520908) (lf 1035941170838667342) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1121530463204868280) (lf 1022439175968505948) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 335879) (lf 3326245) (lf 8117414146134136815628) (lf 335879)) (node (lf 15637815465) (lf 1117004866700378188) (lf 8560172043696106668064) (lf 15637815465)) (node (lf 52232238784587) (lf 9298167915131978907694) (lf 52232238784587) (lf 52232238784587)) (node (lf 1859747) (lf 9150593986731289870426) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3359063) (lf 7969669061156398088212) (lf 5435957263)) (node (lf 837769598262853778) (lf 1117012563281772634) (lf 7674692308155511570480) (lf 837769598262853778)) (node (lf 102762089264516544363790356) (lf 9371954895824997842998) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389501029) (lf 1130506870495608852) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 3359103) (lf 8560136008302017871892) (lf 12416393367)) (node (lf 8389107771) (lf 963870381587218476) (lf 1044953867785797694) (lf 8389107771)) (node (lf 1117012018962432152) (lf 927853679062138956) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 958565) (lf 96763667529776) (lf 958565) (lf 958565))) (node (node (lf 1297089471455625232) (lf 1144009971924451374) (lf 6936696432321592819738) (lf 1297089471455625232)) (node (lf 5436416071) (lf 138546787418156) (lf 5436416071) (lf 5436416071)) (node (lf 12913288357932668993614) (lf 9371927887421373104206) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1139548160517701820) (lf 6493920523659648335884) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384581) (lf 3375413) (lf 8191345237617185357836) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 1135020364721520718) (lf 8191102056431446442020) (lf 90671650296583557193433100)) (node (lf 122609439662223) (lf 8264979114614571089974) (lf 122609439662223) (lf 122609439662223)) (node (lf 9076843046387410583718) (lf 1144037459110953056) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 3244383) (lf 8559982885914686996500) (lf 14027202705)) (node (lf 34638441930791) (lf 1135030259721961477) (lf 8117504237917893689392) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 9150503897146556252218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735087) (lf 1022418280549646358) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627475) (lf 102263641554988) (lf 8191291198819703324692) (lf 12550627475)) (node (lf 1432213954964701230) (lf 1116994970222805036) (lf 8117540284307098763344) (lf 1432213954964701230)) (node (lf 9224371956933029675162) (lf 8043744298613848326220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130791) (lf 124807186726972) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 1116992772072472630) (lf 8191147086930162090010) (lf 1351717)) (node (lf 15638012101) (lf 9371765740242601426990) (lf 15638012101) (lf 15638012101)) (node (lf 17114587355) (lf 117654455763028) (lf 17114587355) (lf 17114587355)) (node (lf 1040481) (lf 8559964867118130970636) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 8191075021639542636556) (lf 1597573)) (node (lf 100617059360931) (lf 102261292744709) (lf 6494001599448057430048) (lf 100617059360931)) (node (lf 44535388872717) (lf 927837186387722286) (lf 44535388872717) (lf 44535388872717)) (node (lf 6510321745) (lf 1117019159478976596) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624369291) (lf 3350935) (lf 7231844330904412749838) (lf 13624369291)) (node (lf 131403519221903) (lf 138547391594580) (lf 8117540260117842952228) (lf 131403519221903)) (node (lf 123709085573265) (lf 927841585507975222) (lf 123709085573265) (lf 123709085573265)) (node (lf 893003) (lf 846753702403866636) (lf 893003) (lf 893003))) (node (node (lf 83572884127876) (lf 3441003) (lf 8117306064141126238228) (lf 83572884127876)) (node (lf 3825655849) (lf 1135033558995271782) (lf 882808885621538876) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 8043744288718243676218) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 1022413883174158368) (lf 974947) (lf 974947))) (node (node (lf 6241394701) (lf 126450682658823) (lf 8191102048734865047574) (lf 6241394701)) (node (lf 46734412161093) (lf 117653516222508) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389402717) (lf 1135019264605716556) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 1022439174492110918) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3277083) (lf 7969786150348663422988) (lf 1351813)) (node (lf 7046766629) (lf 963882479369502796) (lf 8191183119025716002848) (lf 7046766629)) (node (lf 130306960662733) (lf 963865984480493614) (lf 130306960662733) (lf 130306960662733)) (node (lf 123709622460577) (lf 9371954913417183887446) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9961593105863934074886) (lf 3440975) (lf 990869989521604622) (lf 9961593105863934074886)) (node (lf 97318457376912) (lf 1135024762768031830) (lf 936839987327385638) (lf 97318457376912)) (node (lf 14430134467) (lf 9298122883533751631926) (lf 14430134467) (lf 14430134467)) (node (lf 1958091) (lf 720657310883774484) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 3408249) (lf 8560081965106489327636) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 918829986595848236) (lf 8560289152679581302844) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 9298167921729048674362) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 124805576114212) (lf 1859795) (lf 1859795))) (node (node (lf 14966546583) (lf 981880382318559237) (lf 7969885235038023893014) (lf 14966546583)) (node (lf 127007486189767) (lf 119853479051308) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690034775) (lf 8043744299713359953998) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007675) (lf 6051171644292049518604) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598021) (lf 3375405) (lf 990868890009976844) (lf 598021)) (node (lf 3959791659) (lf 1144026464464650316) (lf 8191246169420499304480) (lf 3959791659)) (node (lf 52232238784527) (lf 1144009971320258606) (lf 52232238784527) (lf 52232238784527)) (node (lf 107598382910851810972958756) (lf 1117012562409193562) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3288604689) (lf 3490135) (lf 5903651739295679725588) (lf 3288604689)) (node (lf 4094058517) (lf 1144034160575987717) (lf 8560136023695180660784) (lf 4094058517)) (node (lf 102762974726248130400518164) (lf 9298194941127789690934) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389500973) (lf 936830092997951508) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 3473791) (lf 990873288056487956) (lf 14563877013)) (node (lf 499757) (lf 1035927976698888236) (lf 7674737355146901635140) (lf 499757)) (node (lf 52233044189211) (lf 8486430127586663841868) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023543) (lf 1022431476434206768) (lf 2023543) (lf 2023543))) (node (node (lf 15100813457) (lf 927841584031383557) (lf 8117288053041151606810) (lf 15100813457)) (node (lf 5973286981) (lf 1144040757645852716) (lf 5973286981) (lf 5973286981)) (node (lf 15101321435) (lf 9371954909019137376334) (lf 15101321435) (lf 15101321435)) (node (lf 8523604031) (lf 7231790286609372577804) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1646737) (lf 3522869) (lf 6493920524759159963662) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 1144027563976278094) (lf 7674638258362913259556) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 9297996782744185028662) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66527500755045) (lf 9298276029010826690656) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812127763) (lf 3440993) (lf 6789122476433113088020) (lf 1812127763)) (node (lf 34638307680295) (lf 1144037459580928096) (lf 8191345257408394657840) (lf 34638307680295)) (node (lf 103367511432038389123694614) (lf 7896134307331279798330) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16040911023) (lf 1022425977131155478) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373275) (lf 5637505029) (lf 8560262109091584475156) (lf 14698373275)) (node (lf 12685025441) (lf 112155823800364) (lf 8560289163674697580624) (lf 12685025441)) (node (lf 1810525) (lf 9150548943038434689100) (lf 1810525) (lf 1810525)) (node (lf 17114783959) (lf 972880880249536572) (lf 17114783959) (lf 17114783959))) (node (node (lf 6778331173) (lf 1135007170716205110) (lf 7231970438291049119770) (lf 6778331173)) (node (lf 1663051) (lf 8264979110216524578862) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 1144031961552699476) (lf 17114587343) (lf 17114587343)) (node (lf 991329) (lf 6789095450437302304780) (lf 991329) (lf 991329)))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 8117261023746805940236) (lf 548869)) (node (lf 11275640964) (lf 918836587625283642) (lf 990876586591371290) (lf 11275640964)) (node (lf 13893214411) (lf 9371783754641110941742) (lf 13893214411) (lf 13893214411)) (node (lf 6510338141) (lf 1135026961187029076) (lf 6510338141) (lf 6510338141))) (node (node (lf 1006739467) (lf 3277113) (lf 8117234003248553295886) (lf 1006739467)) (node (lf 34637904994319) (lf 123151745449989) (lf 846766894060372004) (lf 34637904994319)) (node (lf 53331750412365) (lf 8043699250522946633782) (lf 53331750412365) (lf 53331750412365)) (node (lf 7047258185) (lf 1135043453861691492) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013707411) (lf 3457381) (lf 7969714097152671875092) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 136348368306276) (lf 8191201146618365050936) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 9150512904345811009594) (lf 135804653084887) (lf 135804653084887)) (node (lf 909361) (lf 1130525562327777302) (lf 909361) (lf 909361))) (node (node (lf 6241394715) (lf 119855693643820) (lf 6493974572352735019030) (lf 6241394715)) (node (lf 12617908384) (lf 1035940071326973996) (lf 12617908384) (lf 12617908384)) (node (lf 51133398294605) (lf 8486484170782192386124) (lf 51133398294605) (lf 51133398294605)) (node (lf 2039929) (lf 120952923586622) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 3244303) (lf 7674584201973245181964) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1116994971095728186) (lf 7231916398394055458848) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 9298086850338686091310) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6510288929) (lf 1144052852273938516) (lf 6510288929) (lf 6510288929))) (node (node (lf 5167521805) (lf 3162439) (lf 7674584203072756809742) (lf 5167521805)) (node (lf 1071953480082866318) (lf 981902375571374166) (lf 792724798043455526) (lf 1071953480082866318)) (node (lf 941365585509941392) (lf 981884780365381686) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811083) (lf 1022431474018287628) (lf 811083) (lf 811083))) (node (node (lf 10256777027746147745798) (lf 3408241) (lf 7231871355800711905300) (lf 10256777027746147745798)) (node (lf 16711622839) (lf 1135043454465704056) (lf 7674737350748855124028) (lf 16711622839)) (node (lf 1777753) (lf 9298122885732774887482) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 1022424878290599968) (lf 679987) (lf 679987))) (node (node (lf 6241624077) (lf 138547391594540) (lf 8191147084731138834454) (lf 6241624077)) (node (lf 918844288368394372) (lf 136347495596076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890977997) (lf 9298276018015710412876) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641107641) (lf 1044959922079203408) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 319495) (lf 3178785) (lf 7969822179145682452492) (lf 319495)) (node (lf 11879653543) (lf 1008918475777507404) (lf 8191201133424225517600) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 981880382990008366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1013430876934635680) (lf 9298194958719975735382) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13892706443) (lf 3342673) (lf 8191327224318187470862) (lf 13892706443)) (node (lf 417811) (lf 1008926172358901850) (lf 828759092620623920) (lf 417811)) (node (lf 48933972369477) (lf 9150566945342316298294) (lf 48933972369477) (lf 48933972369477)) (node (lf 1663147) (lf 1022413882368851988) (lf 1663147) (lf 1663147))) (node (node (lf 2214797333) (lf 3375485) (lf 8560117993903508357140) (lf 2214797333)) (node (lf 1126003273486450842) (lf 1035923578652311596) (lf 936857579513495614) (lf 1126003273486450842)) (node (lf 136903762043081) (lf 1144016568390025274) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 1022413883576811558) (lf 8121131109) (lf 8121131109))) (node (node (lf 122056529363094) (lf 1035923578652311559) (lf 8560262110191096102934) (lf 122056529363094)) (node (lf 7896134315035445444742) (lf 123152013983788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69825498701903) (lf 9298122896727891165262) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072701) (lf 7674485122781442850828) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760605869320014184452) (lf 3359023) (lf 8191246158425383026700) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1008919575289135182) (lf 8560226086891635212320) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 9372062977818008420398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 108203214782563847118798886) (lf 9371981937213971415130) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456911) (lf 3342681) (lf 6936669407425293664276) (lf 11879456911)) (node (lf 7852040213) (lf 123152013983751) (lf 7305793455477668479024) (lf 7852040213)) (node (lf 52232775720983) (lf 7600977394952135344186) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040495) (lf 1022438071625023508) (lf 1040495) (lf 1040495))) (node (node (lf 1269787) (lf 100064618266629) (lf 8191237155624174780436) (lf 1269787)) (node (lf 16912982202) (lf 927843783054671916) (lf 8117504250012521594950) (lf 16912982202)) (node (lf 104576584825607806998102042) (lf 981896874993287244) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 1022424879901212728) (lf 8523800679) (lf 8523800679))) (node (node (lf 11208532131) (lf 981884780365135877) (lf 747682204699901978) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 7527091332868290822190) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15101321423) (lf 9298194954321929224270) (lf 15101321423) (lf 15101321423)) (node (lf 140204511707358) (lf 8191020978444014092300) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 6493974566855176880140) (lf 548875)) (node (lf 56628540203047) (lf 102263641767994) (lf 8560226083593100328986) (lf 56628540203047)) (node (lf 13893198019) (lf 8043699246124900122670) (lf 13893198019) (lf 13893198019)) (node (lf 53332690018337) (lf 1117015860944044116) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10403029131) (lf 3440955) (lf 6125012664882062114830) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 8926298196) (lf 8191201135623248773156) (lf 91277957943850287122169894)) (node (lf 5436465169) (lf 9150503894947532996662) (lf 5436465169) (lf 5436465169)) (node (lf 136355080093896) (lf 9372063008604333998182) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14161207443) (lf 3408231) (lf 6493992585651732906004) (lf 14161207443)) (node (lf 828762948696850582) (lf 139646903238756) (lf 1044936275599540280) (lf 828762948696850582)) (node (lf 122609976631495) (lf 981886979388637242) (lf 122609976631495) (lf 122609976631495)) (node (lf 860241) (lf 1022424877887946778) (lf 860241) (lf 860241))) (node (node (lf 4093861901) (lf 123151745122311) (lf 8191075027137100775446) (lf 4093861901)) (node (lf 4765294659) (lf 963883575726948396) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 1008918473428697164) (lf 6241869901) (lf 6241869901)) (node (lf 8121131113) (lf 1022435875822960708) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 747674508118507532) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135009369739460666) (lf 8117360113933724549152) (lf 1384489)) (node (lf 121510062301387) (lf 1008901980485746734) (lf 121510062301387) (lf 121510062301387)) (node (lf 123710025212113) (lf 9150566962934502342742) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 918813498284261508) (lf 3342663) (lf 6936768483318561112078) (lf 918813498284261508)) (node (lf 3288719405) (lf 117656670470230) (lf 8560081975002093977638) (lf 3288719405)) (node (lf 1728595) (lf 1116992771199762486) (lf 1728595) (lf 1728595)) (node (lf 1958125) (lf 1022439170599796748) (lf 1958125) (lf 1958125))) (node (node (lf 12282175639) (lf 3359091) (lf 792714902438805524) (lf 12282175639)) (node (lf 16711622809) (lf 1144050653250650119) (lf 8117504244514963456060) (lf 16711622809)) (node (lf 48934106603545) (lf 8486484160886587736122) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007251) (lf 1022438072430329888) (lf 2007251) (lf 2007251))) (node (node (lf 10805797015) (lf 139646432804871) (lf 8191183113528157863958) (lf 10805797015)) (node (lf 1630279) (lf 1008923970718318636) (lf 1630279) (lf 1630279)) (node (lf 1135030266232520908) (lf 981897974504915022) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1121531563521802424) (lf 1022439175700070488) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1368199) (lf 3195173) (lf 846753699920838668) (lf 1368199)) (node (lf 12416524453) (lf 1035940071326973957) (lf 1044923081460006944) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 1008901980754280494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811043) (lf 9372081014206750490710) (lf 811043) (lf 811043))) (node (node (lf 1140973581) (lf 3473749) (lf 6493929535256949604372) (lf 1140973581)) (node (lf 12282388627) (lf 1035947767908483077) (lf 846773491130138672) (lf 12282388627)) (node (lf 48933972254741) (lf 8486511180285328752694) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024109) (lf 846758100450377748) (lf 1024109) (lf 1024109))) (node (node (lf 5972959257) (lf 3473789) (lf 7969840197942238478356) (lf 5972959257)) (node (lf 1548349) (lf 837769590141796396) (lf 1044949469739221054) (lf 1548349)) (node (lf 1117015867454570696) (lf 9298276008120105762874) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389566549) (lf 1022424878693253158) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 1135002772535476270) (lf 6125039693076896153626) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1144037459110920236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69825364418639) (lf 8486484171881704013902) (lf 69825364418639) (lf 69825364418639)) (node (lf 1139548161054703836) (lf 5903624713299868942348) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1646727) (lf 3211569) (lf 8560226075896518934540) (lf 1646727)) (node (lf 33538393350181) (lf 1117005965339246597) (lf 8560280130087163756576) (lf 33538393350181)) (node (lf 114912858267791) (lf 837769591886659638) (lf 114912858267791) (lf 114912858267791)) (node (lf 9076870068535266394310) (lf 1035951066443448416) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 3473755) (lf 7969687075554907602964) (lf 14026940557)) (node (lf 11363716799950563344404) (lf 1117015861816655968) (lf 7674737344151785357360) (lf 11363716799950563344404)) (node (lf 52232641470487) (lf 8265060181606887161914) (lf 52232641470487) (lf 52232641470487)) (node (lf 7449927759) (lf 1130531059751780372) (lf 7449927759) (lf 7449927759))) (node (node (lf 6107127819) (lf 102258474057733) (lf 8560181044298291658772) (lf 6107127819)) (node (lf 69823216672815) (lf 1008908577555300396) (lf 8560262136579375169606) (lf 69823216672815)) (node (lf 121510733439131) (lf 1117004865827668044) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798647) (lf 990893081346408504) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013854883) (lf 100062269456391) (lf 7305703371390492999706) (lf 12013854883)) (node (lf 15638012103) (lf 819750796404375598) (lf 15638012103) (lf 15638012103)) (node (lf 14967070935) (lf 9372081009808703979598) (lf 14967070935) (lf 14967070935)) (node (lf 8523849825) (lf 675616914080448524) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 7674566187574735667212) (lf 1138821)) (node (lf 100617059377319) (lf 1008908577555300357) (lf 738678303980027936) (lf 100617059377319)) (node (lf 14698504331) (lf 9150503890549486485550) (lf 14698504331) (lf 14698504331)) (node (lf 53332555800657) (lf 136347495727188) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476787339) (lf 3162431) (lf 6125039686479826386958) (lf 11476787339)) (node (lf 97318524510375) (lf 136347495596037) (lf 1044925280483262500) (lf 97318524510375)) (node (lf 123709085573325) (lf 7896134305132256542774) (lf 123709085573325) (lf 123709085573325)) (node (lf 1117020816129196200) (lf 1022398488668962828) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5704458261) (lf 3539303) (lf 7231862348601457147924) (lf 5704458261)) (node (lf 1107986675685179542) (lf 1135033558256893957) (lf 8191345261806441168952) (lf 1107986675685179542)) (node (lf 122609976533143) (lf 1116994970223018042) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577299093589848621104) (lf 1022438072027676698) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 4093911061) (lf 6711246855) (lf 6936723451720333836310) (lf 4093911061)) (node (lf 14161600707) (lf 1117005965339246636) (lf 14161600707) (lf 14161600707)) (node (lf 6510321749) (lf 9371954907919625748556) (lf 6510321749) (lf 6510321749)) (node (lf 8120901689) (lf 1022431477910601798) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 565253) (lf 3293463) (lf 7231916387398939181068) (lf 565253)) (node (lf 7046766631) (lf 112159112200268) (lf 828750296527601696) (lf 7046766631)) (node (lf 121510062301381) (lf 1144009971320127534) (lf 121510062301381) (lf 121510062301381)) (node (lf 123709890961617) (lf 8486511197877514797142) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9961448974183116652550) (lf 3457357) (lf 8117360104038119899150) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 1117010364258517078) (lf 846767993571999782) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 8265105215404137693238) (lf 5704933395) (lf 5704933395)) (node (lf 1941675) (lf 1044959917650018318) (lf 1941675) (lf 1941675))) (node (node (lf 118209782145171) (lf 3506547) (lf 7969786154746709934100) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 1144052852877934716) (lf 8191327249606954909756) (lf 94905178124558541550665770)) (node (lf 53332287332377) (lf 1008908577824047162) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023635) (lf 1022413883442593828) (lf 2023635) (lf 2023635))) (node (node (lf 14966595735) (lf 95663149137925) (lf 936831191234363414) (lf 14966595735)) (node (lf 98531217785703672605851654) (lf 1135024762163740716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138553297944780) (lf 1117005965339295822) (lf 138553297944780) (lf 138553297944780)) (node (lf 1024123) (lf 1044959922884509788) (lf 1024123) (lf 1024123)))) (node (node (node (lf 139269) (lf 3162407) (lf 8191201122429109239820) (lf 139269)) (node (lf 15637881001) (lf 1135019264605519877) (lf 7674737335355692335136) (lf 15637881001)) (node (lf 44535523139599) (lf 9371954891426951331886) (lf 44535523139599) (lf 44535523139599)) (node (lf 57731139018789) (lf 9298167939321234718810) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3408215) (lf 8117243013746342936596) (lf 2214731789)) (node (lf 3825623077) (lf 1135026961187028997) (lf 7969840213335401267248) (lf 3825623077)) (node (lf 102762974726248130400632852) (lf 1135007169977810998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7315693645) (lf 81370504740884) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 3383707) (lf 882786895388983316) (lf 14563877015)) (node (lf 4094124077) (lf 981884780365135916) (lf 999920069864292414) (lf 4094124077)) (node (lf 9150593986187843141784) (lf 8043708269816829296716) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 958549) (lf 1022424879364341808) (lf 958549) (lf 958549))) (node (node (lf 1319065) (lf 837769590141796357) (lf 720660606935629850) (lf 1319065)) (node (lf 5973286983) (lf 139646433263660) (lf 5973286983) (lf 5973286983)) (node (lf 123710025195735) (lf 1008919572940324942) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 6789068428839538032652) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646725) (lf 3424565) (lf 8560280119092047478796) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1135020364117164039) (lf 8560036937906308562980) (lf 90673421238059478307651620)) (node (lf 131405532684431) (lf 837769592960401462) (lf 131405532684431) (lf 131405532684431)) (node (lf 9076870067985174806694) (lf 9150621011627589025888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7674638256168252850316) (lf 3277151) (lf 6051252713483388846100) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 1135030260326170720) (lf 8191291214212866113584) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 9298077849736501100602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449731119) (lf 846759199962005526) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111123) (lf 112155286667269) (lf 8560226080294565445652) (lf 14698111123)) (node (lf 1432213954964668462) (lf 1135009369000722476) (lf 8191327260602071187536) (lf 1432213954964668462)) (node (lf 9224371956933029609626) (lf 8265105227498765598796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130775) (lf 1022424880169648188) (lf 16712130775) (lf 16712130775))) (node (node (lf 3020202019) (lf 1135007169977434117) (lf 8560081968405024210970) (lf 3020202019)) (node (lf 14564335817) (lf 7527109347266800336942) (lf 14564335817) (lf 14564335817)) (node (lf 140202699579599) (lf 1035945568885194836) (lf 140202699579599) (lf 140202699579599)) (node (lf 1024121) (lf 5903651734897633214476) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8560009903114404757516) (lf 1138823)) (node (lf 127005338427555) (lf 102263507681338) (lf 6936723457217891975200) (lf 127005338427555)) (node (lf 51132727140365) (lf 8043708253324154880046) (lf 51132727140365) (lf 51132727140365)) (node (lf 53332555735073) (lf 1135033558256894036) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7674566188674247294990) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 138547525812308) (lf 8191345250811324891172) (lf 96218744414351)) (node (lf 123709085556937) (lf 9150512902146787754038) (lf 123709085556937) (lf 123709085556937)) (node (lf 892971) (lf 1022420478901846028) (lf 892971) (lf 892971))) (node (node (lf 10000416900) (lf 3457387) (lf 8191093040436098662420) (lf 10000416900)) (node (lf 8120639543) (lf 1144040757645852677) (lf 936852081955291196) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 8265105217603160948794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 1130500274231050272) (lf 974931) (lf 974931))) (node (node (lf 6241624097) (lf 136347495268357) (lf 6936768487716607623190) (lf 6241624097)) (node (lf 55531042054213) (lf 119852807913516) (lf 55531042054213) (lf 55531042054213)) (node (lf 68725718556749) (lf 1144026463994675276) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905775456441) (lf 1044959921408114758) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1613957) (lf 3375389) (lf 8117360102938608271372) (lf 1613957)) (node (lf 3825606697) (lf 981896874993221637) (lf 846764695037116448) (lf 3825606697)) (node (lf 121510062301325) (lf 9150548926545760272430) (lf 121510062301325) (lf 121510062301325)) (node (lf 1013431976714764496) (lf 1117010363385938006) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745239183) (lf 3457359) (lf 7674728318260832927758) (lf 11745239183)) (node (lf 1466419) (lf 1135024762902249558) (lf 990883183661137958) (lf 1466419)) (node (lf 14430134419) (lf 9371909859828724056118) (lf 14430134419) (lf 14430134419)) (node (lf 1958059) (lf 1022405086275698708) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 3449251) (lf 6936804515414115024916) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 95663149137964) (lf 936856480001851454) (lf 94905178124557991190806554)) (node (lf 103972048137830297449857048) (lf 9371954898024021098554) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859763) (lf 1022424878559035428) (lf 1859763) (lf 1859763))) (node (node (lf 14966546575) (lf 981880385204600878) (lf 8191246163922941165590) (lf 14966546575)) (node (lf 118211393151171) (lf 1035947767908483116) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690034767) (lf 8265105228598277226574) (lf 53332690034767) (lf 53332690034767)) (node (lf 2072827) (lf 6124958620587021942796) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3440941) (lf 1044912086343729164) (lf 204817)) (node (lf 3959808043) (lf 113258623828046) (lf 8560181050895361425440) (lf 3959808043)) (node (lf 43435743043599) (lf 9150620984139798331438) (lf 43435743043599) (lf 43435743043599)) (node (lf 107598678058756990325784612) (lf 1135026961187111002) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5436088337) (lf 3178841) (lf 6051225691885624573972) (lf 5436088337)) (node (lf 3422855189) (lf 1144034161046044762) (lf 936845484885524528) (lf 3422855189)) (node (lf 1761367) (lf 9371981917422762115126) (lf 1761367) (lf 1761367)) (node (lf 7315497005) (lf 1022431474555158548) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458905) (lf 3506559) (lf 999880487445446676) (lf 12416458905)) (node (lf 8389107757) (lf 1116992771199516716) (lf 8560181070686570725444) (lf 8389107757)) (node (lf 104576584825608357357961290) (lf 9150512914241415659596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 1044931877553332272) (lf 8523817079) (lf 8523817079))) (node (node (lf 1843361) (lf 927841587722567734) (lf 8191075029336124031002) (lf 1843361)) (node (lf 7047028805) (lf 1135043453861691436) (lf 7047028805) (lf 7047028805)) (node (lf 123710025162959) (lf 1117005965339426894) (lf 123710025162959) (lf 123710025162959)) (node (lf 115457101795695841518534718) (lf 7305577262904345001996) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384601) (lf 3408183) (lf 6936642382528994508814) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 1144027564110495822) (lf 8117360116132747804708) (lf 90673421238059478307602444)) (node (lf 8781650092566125297806) (lf 9371783759039157452854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121032807) (lf 9372063005305799114848) (lf 8121032807) (lf 8121032807))) (node (node (lf 3422740499) (lf 3514795) (lf 6936696429023057936404) (lf 3422740499)) (node (lf 34638307680279) (lf 1144037459715145824) (lf 8560280138883256778800) (lf 34638307680279)) (node (lf 122610110882003) (lf 8043708259921224646714) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718415) (lf 1022431474689376278) (lf 17114718415) (lf 17114718415))) (node (node (lf 981886983751221386) (lf 8926167084) (lf 8191345242015231868948) (lf 981886983751221386)) (node (lf 12416589985) (lf 963882476215304236) (lf 8191345279398627213400) (lf 12416589985)) (node (lf 53332555817045) (lf 9298122895628379537484) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114783927) (lf 1022435875286089788) (lf 17114783927) (lf 17114783927))) (node (node (lf 6778363941) (lf 1144014369836744758) (lf 7674692296060883664922) (lf 6778363941)) (node (lf 5302231115) (lf 837765194913890350) (lf 5302231115) (lf 5302231115)) (node (lf 9371954918371161194702) (lf 1008926169741606996) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1729451534465302624) (lf 6936669403027247153164) (lf 1729451534465302624) (lf 1729451534465302624)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 8191048000041778364428) (lf 90119)) (node (lf 1368103) (lf 927843786745823290) (lf 8560172040397571784730) (lf 1368103)) (node (lf 13758980291) (lf 7600977388355065577518) (lf 13758980291) (lf 13758980291)) (node (lf 53332690051105) (lf 1144034160575987796) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1812062219) (lf 3309881) (lf 8191020979543525720078) (lf 1812062219)) (node (lf 34637770743847) (lf 123154228576340) (lf 7674692301558441803812) (lf 34637770743847)) (node (lf 5436465229) (lf 8265060179407863906358) (lf 5436465229) (lf 5436465229)) (node (lf 7047258153) (lf 1144050653250650212) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161191059) (lf 3506533) (lf 8117288049742616723476) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 138546787418117) (lf 936849882932035640) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 9298086856935755857978) (lf 122610110881943) (lf 122610110881943)) (node (lf 7449747505) (lf 1044959918186889238) (lf 7449747505) (lf 7449747505))) (node (node (lf 1812111373) (lf 119852807585799) (lf 6789122477532624715798) (lf 1812111373)) (node (lf 12349472928) (lf 1117004865827602476) (lf 12349472928) (lf 12349472928)) (node (lf 68725718605909) (lf 9150566957436944203852) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121147481) (lf 127558583386174) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1335443) (lf 3260687) (lf 8191093036038052151308) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1116994970222804999) (lf 7305703374689027883040) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 9371873826633658515502) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6510223393) (lf 8265123247394833252438) (lf 6510223393) (lf 6510223393))) (node (node (lf 5167751181) (lf 3211591) (lf 8191093037137563779086) (lf 5167751181)) (node (lf 1071953480082833550) (lf 1008923970718318597) (lf 7674638259462424887334) (lf 1071953480082833550)) (node (lf 1008921229322190992) (lf 1008906378532257846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811051) (lf 972854491970469900) (lf 811051) (lf 811051))) (node (node (lf 84023517546404981246148614) (lf 3441009) (lf 8117315071340380995604) (lf 84023517546404981246148614)) (node (lf 136901614297257) (lf 1135043453861691399) (lf 8117459208518689669180) (lf 136901614297257)) (node (lf 53332287348821) (lf 9371909862027747311674) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 1022425977802244128) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020239933460) (lf 138546786959367) (lf 8560081966206000955414) (lf 10478164998020239933460)) (node (lf 109964384813188) (lf 138546787287084) (lf 109964384813188) (lf 109964384813188)) (node (lf 139103322218715) (lf 9372062994310682837068) (lf 139103322218715) (lf 139103322218715)) (node (lf 136904835801273) (lf 1130531063778312272) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 581639) (lf 3211553) (lf 8117396131735627300876) (lf 581639)) (node (lf 12416524455) (lf 112156897542149) (lf 8560136014899087638560) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 9150566940944269787182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 827491) (lf 9371981935014948159574) (lf 827491) (lf 827491))) (node (node (lf 13892968591) (lf 3375445) (lf 8560280120191559106574) (lf 13892968591)) (node (lf 3959873587) (lf 119853479051269) (lf 7674674293757002055728) (lf 3959873587)) (node (lf 51133264076869) (lf 9298140897932261146678) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224444023323630321834) (lf 792714906532446228) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410069) (lf 3391869) (lf 846758097967349780) (lf 3825410069)) (node (lf 1126003273486385306) (lf 1116988373152940076) (lf 972886377069330494) (lf 1126003273486385306)) (node (lf 136903762043033) (lf 9150620990736868098106) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 1022418281623388198) (lf 8121131093) (lf 8121131093))) (node (node (lf 122056529363086) (lf 1116988373152940037) (lf 8191345243114743496726) (lf 122056529363086)) (node (lf 8486430125394151096454) (lf 1035951066443415596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 52232909938767) (lf 9371909873022863589454) (lf 52232909938767) (lf 52232909938767)) (node (lf 114852565098911132447113276) (lf 8117206980551277395980) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1187975) (lf 3408175) (lf 8560181039900245147660) (lf 1187975)) (node (lf 11745452171) (lf 113256409186309) (lf 8117540257918819696672) (lf 11745452171)) (node (lf 114912858300559) (lf 9372080992216517935150) (lf 114912858300559) (lf 114912858300559)) (node (lf 108203214782563297027211302) (lf 9298276025712291807322) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026940559) (lf 3359067) (lf 693635710636474388) (lf 14026940559)) (node (lf 11363716799950966112292) (lf 1035951066443415557) (lf 7674728336952530599984) (lf 11363716799950966112292)) (node (lf 65426915254343) (lf 918836584202731578) (lf 65426915254343) (lf 65426915254343)) (node (lf 909391) (lf 999880487781253140) (lf 909391) (lf 909391))) (node (node (lf 3959644179) (lf 95666437472300) (lf 8560172037099036901396) (lf 3959644179)) (node (lf 34638576148527) (lf 102260219002924) (lf 8560226107782356140102) (lf 34638576148527)) (node (lf 122610379350227) (lf 1008918473160163404) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800663) (lf 936849884207251512) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476967587) (lf 981884783251111990) (lf 8117315074638915878938) (lf 11476967587)) (node (lf 13490512069) (lf 819750795330633774) (lf 13490512069) (lf 13490512069)) (node (lf 17114603743) (lf 9371981930616901648462) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678942) (lf 8559955859918876213260) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 6789122472035066576908) (lf 286739)) (node (lf 88858040197222780681601030) (lf 963872583764852794) (lf 8191345245313766752282) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 8265060175009817395246) (lf 14698537163) (lf 14698537163)) (node (lf 6510338129) (lf 1135030259721961556) (lf 6510338129) (lf 6510338129))) (node (node (lf 11476770955) (lf 3473723) (lf 693632412101591054) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 9060515924) (lf 936838887815757860) (lf 91277957880799342247591950)) (node (lf 6510223437) (lf 9298077847537477845046) (lf 6510223437) (lf 6510223437)) (node (lf 136355080093864) (lf 9372081023002843512934) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 12013756563) (lf 3424615) (lf 6789140490831622602772) (lf 12013756563)) (node (lf 1107986675685277862) (lf 139647037456484) (lf 8117504242315940200504) (lf 1107986675685277862)) (node (lf 122609976631447) (lf 1008908577555513402) (lf 122609976631447) (lf 122609976631447)) (node (lf 860209) (lf 1022425977399590938) (lf 860209) (lf 860209))) (node (node (lf 6241345549) (lf 123154362794028) (lf 8560009908611962896406) (lf 6241345549)) (node (lf 13356277955) (lf 981897974504865836) (lf 13356277955) (lf 13356277955)) (node (lf 8389369947) (lf 8486511192379956658252) (lf 8389369947) (lf 8389369947)) (node (lf 8121131097) (lf 1022438074846249028) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 106501) (lf 3211543) (lf 8117315066942334484492) (lf 106501)) (node (lf 2751782949) (lf 1144016568860000314) (lf 8191147090228696973344) (lf 2751782949)) (node (lf 114912724082829) (lf 95664223191086) (lf 114912724082829) (lf 114912724082829)) (node (lf 123710025212065) (lf 9298140915524447191126) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112159649513604) (lf 3457353) (lf 792711603903922190) (lf 112159649513604)) (node (lf 3288719401) (lf 117656804687958) (lf 6936804525309719674918) (lf 3288719401)) (node (lf 5839167571) (lf 1135007169977679926) (lf 5839167571) (lf 5839167571)) (node (lf 1941731) (lf 1044959917515800588) (lf 1941731) (lf 1941731))) (node (node (lf 14429659287) (lf 3391859) (lf 7231916391796985692180) (lf 14429659287)) (node (lf 1116994424628641944) (lf 1144052852273938437) (lf 8191291220809935880252) (lf 1116994424628641944)) (node (lf 66526963769431) (lf 9150566947541339553850) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 1022439171941974048) (lf 2007219) (lf 2007219))) (node (node (lf 10805797007) (lf 139647037456428) (lf 846759197478977558) (lf 10805797007)) (node (lf 47834058006599) (lf 117654455762988) (lf 47834058006599) (lf 47834058006599)) (node (lf 123160135155916) (lf 1008919572671791182) (lf 123160135155916) (lf 123160135155916)) (node (lf 9187586568371679461560) (lf 999917872787210328) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1630343) (lf 3227941) (lf 7674692288364302270476) (lf 1630343)) (node (lf 15637749925) (lf 1035940073407561804) (lf 7305793446681575456800) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 8486511175887282241582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1892579) (lf 1008926170010091610) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3490133) (lf 6789077440436839301140) (lf 2214731791)) (node (lf 12550824099) (lf 1035947769988956250) (lf 7231970450385677025328) (lf 12550824099)) (node (lf 51132995510293) (lf 9150593966940080570422) (lf 51132995510293) (lf 51132995510293)) (node (lf 893005) (lf 1022420479438716948) (lf 893005) (lf 893005))) (node (node (lf 5973155865) (lf 3506557) (lf 8117414150532183326740) (lf 5973155865)) (node (lf 4094124077) (lf 918834384642424876) (lf 990910671452045374) (lf 4094124077)) (node (lf 1008925627905540248) (lf 9372062984415078187066) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024117) (lf 1044959919260631078) (lf 1024117) (lf 1024117))) (node (node (lf 6509830169) (lf 1135002772669693998) (lf 6493974574551758274586) (lf 6509830169)) (node (lf 1646665) (lf 126450683117612) (lf 1646665) (lf 1646665)) (node (lf 12913153249393756520526) (lf 9150566958536455831630) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1139548161054703804) (lf 6051198665889813790732) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1187973) (lf 3260721) (lf 8117540246923703418892) (lf 1187973)) (node (lf 26941055082509) (lf 1117005966212005966) (lf 8560289137286418513952) (lf 26941055082509)) (node (lf 131405666967695) (lf 7896044233139708969014) (lf 131405666967695) (lf 131405666967695)) (node (lf 9076870068535266394278) (lf 1117015860944076896) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3490139) (lf 8117261028144852451348) (lf 11879587985)) (node (lf 11363716799950965997588) (lf 1117015860944044039) (lf 8117459201921619902512) (lf 11363716799950965997588)) (node (lf 52232641372183) (lf 918836585276473402) (lf 52232641372183) (lf 52232641372183)) (node (lf 7449927727) (lf 1022401787874983958) (lf 7449927727) (lf 7449927727))) (node (node (lf 6107389979) (lf 102263507337260) (lf 7969930269934786052116) (lf 6107389979)) (node (lf 1432179320012849198) (lf 102261292744748) (lf 8191345269503022563398) (lf 1432179320012849198)) (node (lf 122610245066907) (lf 1135019264605585484) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986667575) (lf 1044936275599843384) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013887651) (lf 1035927978779656246) (lf 7674638252865355120666) (lf 12013887651)) (node (lf 14027399365) (lf 9150404811357684154414) (lf 14027399365) (lf 14027399365)) (node (lf 140202699612367) (lf 981902372551442516) (lf 140202699612367) (lf 140202699612367)) (node (lf 1040505) (lf 8117243009348296425484) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 7969714092754625363980) (lf 1204357)) (node (lf 127005338443943) (lf 1008908580038639674) (lf 8117306070738196004896) (lf 127005338443943)) (node (lf 1679437) (lf 9298077843139431333934) (lf 1679437) (lf 1679437)) (node (lf 6510321753) (lf 138546787418196) (lf 6510321753) (lf 6510321753))) (node (node (lf 13624270987) (lf 3244351) (lf 6493974567954688507918) (lf 13624270987)) (node (lf 97318524510351) (lf 136348368306260) (lf 8117450188125295378468) (lf 97318524510351)) (node (lf 114912858316945) (lf 8043708257722201391158) (lf 114912858316945) (lf 114912858316945)) (node (lf 136355079848104) (lf 1022405085738827788) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 696341) (lf 3359083) (lf 7674584206371291693076) (lf 696341)) (node (lf 1107986125593821334) (lf 1135033558861054054) (lf 8560280143281303289912) (lf 1107986125593821334)) (node (lf 135804116066455) (lf 1135009369000935482) (lf 135804116066455) (lf 135804116066455)) (node (lf 958563) (lf 1022439171539320858) (lf 958563) (lf 958563))) (node (node (lf 6241394709) (lf 9060515884) (lf 7674593214670058078230) (lf 6241394709)) (node (lf 8338874188302428700867) (lf 1135020364117164076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 68725987057741) (lf 1035940071327170636) (lf 68725987057741) (lf 68725987057741)) (node (lf 66527500640313) (lf 1022435875957178438) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1155205) (lf 3326231) (lf 7305703363693911605260) (lf 1155205)) (node (lf 3288670245) (lf 112159246417996) (lf 7969822190140798730272) (lf 3288670245)) (node (lf 130306155323589) (lf 8043744282121173909550) (lf 130306155323589) (lf 130306155323589)) (node (lf 123709890961569) (lf 9150593984532266614870) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9961593089371192508422) (lf 3490125) (lf 8560081961807954444302) (lf 9961593089371192508422)) (node (lf 11879702697) (lf 1117010363385823239) (lf 8117414160427787976742) (lf 11879702697)) (node (lf 6107619411) (lf 8486466144289054965814) (lf 6107619411) (lf 6107619411)) (node (lf 1958115) (lf 675621314609987604) (lf 1958115) (lf 1958115))) (node (node (lf 14429905047) (lf 3539315) (lf 8117360107336654782484) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 819750793317302316) (lf 8191345264005464424508) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 8486511182484352008250) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023603) (lf 1022418281489170468) (lf 2023603) (lf 2023603))) (node (node (lf 14966595727) (lf 95666437783598) (lf 999881586957074454) (lf 14966595727)) (node (lf 98531217821732469624815622) (lf 1144031961552699436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138553499295948) (lf 1135020364117213262) (lf 138553499295948) (lf 138553499295948)) (node (lf 1040507) (lf 1044959923018727518) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204805) (lf 3227943) (lf 8560136003903971360780) (lf 204805)) (node (lf 1400875) (lf 1135019265209892940) (lf 7969885240535582031904) (lf 1400875)) (node (lf 52232238784583) (lf 1116988373153382446) (lf 52232238784583) (lf 52232238784583)) (node (lf 107598678076773038304280644) (lf 9371954915616207143002) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473613) (lf 3424599) (lf 8191029990041315360788) (lf 3288473613)) (node (lf 3825623061) (lf 1135026961791287386) (lf 8117414165925346115632) (lf 3825623061)) (node (lf 102762974708232082422267924) (lf 1144014369366769718) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7315693613) (lf 1022424877485293588) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780629) (lf 3408255) (lf 936830091722735636) (lf 10805780629)) (node (lf 68723570860077) (lf 1008906378532012076) (lf 1044956066809086014) (lf 68723570860077)) (node (lf 1117015867454455960) (lf 8265069198701746569292) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980582645) (lf 1022425978875985968) (lf 16980582645) (lf 16980582645))) (node (node (lf 15100813465) (lf 837769595174993974) (lf 7674566195271317061658) (lf 15100813465)) (node (lf 7047028807) (lf 1117019159478976556) (lf 7047028807) (lf 7047028807)) (node (lf 123710025195727) (lf 9150593980134220103758) (lf 123710025195727) (lf 123710025195727)) (node (lf 8523800639) (lf 6936642381429482881036) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1253521) (lf 3473717) (lf 8560289126291302236172) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 1135020364855738446) (lf 6789194542823244169252) (lf 90673421184014633310388236)) (node (lf 8781650092566125297862) (lf 8486340043499488362550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1908841) (lf 9298194964217533874272) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3318163) (lf 6125039689778361270292) (lf 1204243)) (node (lf 65425170178103) (lf 1135030259721961479) (lf 8560226095687728234544) (lf 65425170178103)) (node (lf 103367511405016791359471638) (lf 9371864826031473524794) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114718439) (lf 1022420479572934678) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627467) (lf 112159112134700) (lf 8117540251321749930004) (lf 12550627467)) (node (lf 12685090993) (lf 1144016568389681196) (lf 8191345275000580702288) (lf 12685090993)) (node (lf 9224362949183415074970) (lf 963882477154910284) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130743) (lf 1022425979681292348) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020234789) (lf 1135007170581987382) (lf 8117396139432208695322) (lf 3020234789)) (node (lf 15638077641) (lf 7600896323561772761134) (lf 15638077641) (lf 15638077641)) (node (lf 14967038159) (lf 1117010363385823316) (lf 14967038159) (lf 14967038159)) (node (lf 8389599329) (lf 6125012663782550487052) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 6493992581253686394892) (lf 1204359)) (node (lf 127005875298467) (lf 102263641899066) (lf 8117315077937450762272) (lf 127005875298467)) (node (lf 51132458639373) (lf 8265069182209072152622) (lf 51132458639373) (lf 51132458639373)) (node (lf 6510321697) (lf 1144040757645852756) (lf 6510321697) (lf 6510321697))) (node (node (lf 1155085) (lf 3195205) (lf 8117288046444081840142) (lf 1155085)) (node (lf 131403384938639) (lf 139646903238740) (lf 8560289139485441769508) (lf 131403384938639)) (node (lf 123709085556881) (lf 9298086854736732602422) (lf 123709085556881) (lf 123709085556881)) (node (lf 909411) (lf 1130506869958737932) (lf 909411) (lf 909411))) (node (node (lf 10201768068) (lf 3506539) (lf 8560027921910960783380) (lf 10201768068)) (node (lf 11511308765289750265880) (lf 1144040758115811430) (lf 990895278289043516) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 963872581550260282) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974899) (lf 1022418281220735008) (lf 974899) (lf 974899))) (node (node (lf 4093812749) (lf 136348368306220) (lf 792716001950433302) (lf 4093812749)) (node (lf 55531042086981) (lf 123151745450028) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 9150621000632472748108) (lf 6241820749) (lf 6241820749)) (node (lf 136905775325369) (lf 1022435876628267088) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1105927) (lf 3440925) (lf 8191147079233580695564) (lf 1105927)) (node (lf 7046832169) (lf 981896877879017548) (lf 7674692299359418548256) (lf 7046832169)) (node (lf 130306155323533) (lf 9298122879135705120814) (lf 130306155323533) (lf 130306155323533)) (node (lf 1013431976714764448) (lf 1135024762163855446) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13892722831) (lf 3490127) (lf 8560181040999756775438) (lf 13892722831)) (node (lf 450611) (lf 1144031961552699397) (lf 7969885243834116915238) (lf 450611)) (node (lf 14698569923) (lf 8265123229802647207990) (lf 14698569923) (lf 14698569923)) (node (lf 1859787) (lf 1022408384810631188) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 3473785) (lf 7969822183543728963604) (lf 2214797335)) (node (lf 103916399648923) (lf 963865983540641836) (lf 990899676335603774) (lf 103916399648923)) (node (lf 123709622509769) (lf 1035930175722520634) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 1022431475628900388) (lf 1728691) (lf 1728691))) (node (node (lf 14966513807) (lf 1008901982968873006) (lf 8117504223624242528278) (lf 14966513807)) (node (lf 127007486173379) (lf 1117012562409111596) (lf 127007486173379) (lf 127007486173379)) (node (lf 69825498701915) (lf 963883576666538062) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089211) (lf 6493893502061884063756) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598033) (lf 3457325) (lf 8117450174931155845132) (lf 598033)) (node (lf 3959775267) (lf 963883578881130574) (lf 7969930276531855818784) (lf 3959775267)) (node (lf 52232104501263) (lf 9298194936729743179822) (lf 52232104501263) (lf 52232104501263)) (node (lf 107598678076771388835266596) (lf 1144034160576069722) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3227993) (lf 6125012668180596998164) (lf 5436219409)) (node (lf 4094107669) (lf 1144034161180262490) (lf 990888681219276848) (lf 4094107669)) (node (lf 48934106587207) (lf 9298276005921082507318) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980484301) (lf 972858890016981012) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563942553) (lf 3539327) (lf 1044916484390240276) (lf 14563942553)) (node (lf 1024061) (lf 1135007169977434156) (lf 8117504248913009967172) (lf 1024061)) (node (lf 104576584825608357357961242) (lf 9298086866831360507980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 1044959919931719728) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813465) (lf 100064484294710) (lf 8560009910810986151962) (lf 15100813465)) (node (lf 5973352521) (lf 1144050653250650156) (lf 5973352521) (lf 5973352521)) (node (lf 140202833862871) (lf 1135020364117344334) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 7674512144379207122956) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1646745) (lf 3424567) (lf 666610814337318926) (lf 1646745)) (node (lf 1433647) (lf 117656670355540) (lf 8191147092427720228900) (lf 1433647)) (node (lf 8781650092566125265038) (lf 7600977392753112088630) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7047274569) (lf 9372081019704308629600) (lf 7047274569) (lf 7047274569))) (node (node (lf 5570224147) (lf 3375461) (lf 720657308400746516) (lf 5570224147)) (node (lf 34638307581975) (lf 126450683117573) (lf 8560289146082511536176) (lf 34638307581975)) (node (lf 119311441748167) (lf 8265069188806141919290) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114718383) (lf 1022435872735952918) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214813717) (lf 9060384812) (lf 8560280123490093989908) (lf 2214813717)) (node (lf 103366442483872) (lf 981896874993221676) (lf 8560289168072744091736) (lf 103366442483872)) (node (lf 53332555817037) (lf 9371909871923351961676) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577781975) (lf 1044959920737026108) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 1144014369970962486) (lf 8117414153830718210074) (lf 88255274378863047984037892)) (node (lf 6107537483) (lf 8486340039101441851438) (lf 6107537483) (lf 6107537483)) (node (lf 1843297) (lf 119853479051348) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 693631312589963276) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p38680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198a40bc939102e0192a63c84b03a55316481893d1295530e0a98082a983140c28481c8a97f053431283db292b074ca4a853aa97b2374416c941105952ee2a58082a9732444476548b82ba522a497c949125e1c9aa49d4931061237e46f8939296f21240e954b586a62db22c5c35316ed14f61ed853c8b0316042c554b39bfa16746c0458b8b16161c6b354b193a61fb44e054af81f20492a54c7bf295252b6a5685bb0b7a16fc6e354ada95a376c2e38e3aa95b17242e58dbca9531f043df94a91cae52ae6e485cd1c4d52a63e087bf294a529e71885c11ba552962e185c51b75528ea5194a51b26161470754a58afa15fc6b754a39caa36242c88e04a94339fc72a85c91c71527e1e48480a93b1d943b68ce2a93724f443f54998ea624c649e89310e4d525e49c88de90472504411549591be524e49c8848a8eb524ca3a8e2ea92717242e68dd0a9232444447548f86ce338a46cc76b09e62364331481f9286207aa46c15f291703bc041548986d20dac5f8548787ea1ea2565cacb1592020aa42c8c709a9520e9cc887ca9030da4654547f80920aa2427c939109d2c3e5868b0f010551f60738082a8f705840415479836a0e1aa3bc32508b923be3b385c9096e157c47788fd1122257419c86a30fb951d62e58dc4a8e705040a784f4a8e31f0437e840f0fce1cd42b853d98f7e4f62449c893113a23c2a37c7bf0ef21bdc3f05457a8ae1f8246bc93d11ad22fe47e88bea8db03cc04153d78f7605bc2c693d6a8d72274449491192562442a34c5e70fc9506e355941b111d519e1b28384a82f1eec1b49416a8cb4ef44a25463896e16ec2ae545d8f865172a0fc649283d51861d88662a8bf06f4154545d86861cbc3e753b78b321b7405393b686971f0c164834aa8b71014222545987e6020a40cc81900c94e263e186c504d209ac9c4488791ee221a408c81110b5515e39b8342a8ab0d8ca1c491d923a1aaaa1cc7c30fa61f4435a9438a86f169c3e8872d0ae14d463e1873f059e0b44a1b8578928f132c9a84807900e251aa29c2c908b951463e18265068d513e063847c91cf2554473544d87864e12a25c7c305920d0a2a8c7c305920d122a6c54d00fe1542a24c7c30fcd511e1b185b0a88b1f0c1a554438f8605eca1645218f0604dc18b451b8a421cd428d54418822103401646678c92199aa1fc64f0df20f0c3bf86748fbf1dec3ef543d8c9e194c11241df83be0c8c1c149179022245c355543b8bc2190aa1cc72f0685203640688ee91d325244745437882600b2a1ac40b080e00b2253c4a711d150ce33c8664a863509c4ac542f8ca2194c016542d897217b42bc48b5925622d29d4c5ab275150ae368848707fa029c2135429896216142ae488b83da0b241154867818e202e13282a488bb1e0c09b831085271924445888f100e202c433890d123a0a4c22e866690d71cfc291445d88ba1aaa407c80f10d550861649420a84f24f4487542584ba0a32a11c259055a0a32a10c6bd0d720d8c1a1491992321aaaa0fc3b10ccd2366488892b11b1507635588ed283724ac48e54198d7a1ae41a15417858e0cd2a0ac25d058e0cf2a09c4af09e5504625c87830bda04dc291540f8aba109ca06c8e712aa22c2a05c7130e1a4bfaa04c6370391501e4738955128921a64958868a80b038c0728386a807088c37d8226a803013411186fb27c54ffe3bb83250f5d4ff618f8065110a20664918818a7f70e3c1e353f98076090c0f28200a7ef12e42b94105820e04143a0411f8072047a9c2c78127094fd639b873f0a31495e27e85050e81495692a925707a6497a92ac3d507be49529f9c66907da4faa335c64f0cd61b1a927d24f24ba0f44929524f87ae0f7492753f187ce0fa422253ef8df2101436353eb809a4faa9f6c04d048e020a08cc10302b204629f5c22700560f22289c5130a1a1d029f4c04f07da020a932c70f0e2649929f3c64f0f7e1de43a053e582060462055c037015521364a1884ca7c301349f053e3848601340f28226a7c3089c00c8082914b250445253df8f7e1dc49ec53dd893a020a9edc7b511122244408880d128a23bc2af85610e321a6c3e353d98dfe1f829ebc33b0e4a158a9eac1fd06b620229e9c32b065a020a9e8c32507054f3e1fb80828d331a643e389451022222449683350d4e1c9a34cc6990d3a1c9c19a93cd926224f444653cb820204729cfc7c10bae4e7a404c59f073e1d4405386470cbe240c40493c990ba22cc9cb86a908514f1e03b854ea78b22dc355880d123d4f0e257852709e54f063808480a77f05d40bc802ca77b2554444421185960c84108830ea777075409681c8894f201c4ab44a1894201ec25353b9826e072a9dbc48507fa109a9c3d3870af14ed61de802ca72f1b749cb53938c8e1d4c36b9392a767045c26a53b18f860d8c3e786b506854ebe418893910494eb63c18740a7571f042048576a7531b7c3e953a786b607f49d2c11722214e8e1f887a8a7431f0425c85e9273f103c2b8539d8f8212e42f4840f0af14e6e4ab93999292222a9cbc0a704f54e561608334a72707f432f5391904625044604919929224623f2c7bf0fc94e3e163833aa71b1ee425885870ab94e2e1c783e7074d254e4aa8952a71315dc9c3c4bf098200b29c2c64f0df6088433a538387260f32347c77d0fcd1a3634680810d1d) (ReplayFast.packedGroup 6 0x1b7c3e655558d661f32aa9c495080a11daaa8c7710fcd553e15c82b70105553633b954b8a4a1ec2aa4c57f07fe248aaa3c6ff0fc9551637f87e6aa87195caa0c4d12a7f233c483553d8dbe16a43e6553b8ef64f62a9cc40f0b4e15c2a9bc8bd11d954d636f87ceaa671bf43ef55318f264dfaa97c6df0fa554b6299811703fa4462a95c5a50ae154a637e85e30fcd0b5e16b84d4aa4f092c102551d8eae1eaaa87c4b12a0710042ae54ef89a253ae46588eaa9cb0ffc2b054d58cee195aa64c4b90ae152be1298690a93f0e7c32b548b8da61f1aa31c2530d2951863b894578dfa1f9a45dc8bb11ae13caa1bc259120550a635d8478a8470e3c1e4541582964ff2485c3ff121521fe3a9887e85271bd4149540f8f72503a34cc7b50d314f5e00e949e91b3192446c538f87fe4f5a477c7bb11dd4e1e3e09386a1ef1daca3049558f8250da3dfc7bf28ad202636e880892931924a8e49438f6e543a4a0c73529dd24f60cb950292730654a7249378f7643da49ac043295d24ce32494c8925b0944a45492b85925352494c7b729d5248e3dc946292431ba4a11491d86ce5052485c7b928510ce63dd83388caf191c32b46638c92198a0ffc03303fd0e8e01a83a2874300d41d040a9805e02a2093c043024d049602181248253010c09441238086048a05ac041016902e602080b8816f010405b40bb808202ea107c045041d24063dd938e876b011c1da43b7808e0eda1d9c0470765199632486649193252446448fd92922402457c955115d234e4aa890a9157255446940139246004a42cc92310b121be491886e904f248c41348a9924622aa400c9391001228649c88a090af24e442b4831927220c244ec9391151220644e888090f7227443d4863913a218a421c89d1085236e47e88da919f23f446748b791fa22da420c8fd1081240e495891c87cb24ac1f248f9925624a243ac93d10e9232e49e88ca91ef24f4481489b913623e2451c89b1145239644d88e4918b226c46248ad913622b244cc8f7113121c647b887090a323dc428489f9286227a3ffc9410ffd22564a0889490ab250442a4727926e1c9a48fc9350e4d246e4998726915f24b439346ab92421aaa40ec91f0d55206e48d86aa87cb22bc1f24065903a019240ac81b00c9204e40a80649007204c03240139006004a402c805002520064008012a8671b8c3249432866b1eec19a433d8f760cf219bc7bb066d0cee3dd833a8f8f1ed43e347dd8f6e1f722b0c7b90ac115963dc85648abb1ee42ae455f8f72157a2b1c7b90ac5196632386588cbb191c32e465b8c8e196a32fc6470cbd4f5636e93d4aa37013ca8d55058ca25412a38c5ef28e11f7e3df87de91170134445540184865002a01c04d2805549607580aaa7f7013c9fd48678e02219a9d4c7bd275150b63e0942ca7ef1f049fb4119807204629f9c24927e54f9601c93e4844701341114225809a0892113c04d044d08ae026822a8793013c1e443cd809e0f321e3c04f078d0f1602783c48797013c1e55383809e4e0a3f1c7bf0fc51f863df87e08fcf1efc3f3468f8f7e1a3a114c04d045115d63e085748ae71f042b945798f8215e22b8c7c10ae115de3e085768fa31ef43e840af806e02ba0f8c65303e10e5e3288396823b00e408e40c98092032233ac64f0ce94f2e01c93ca8273012c09c40ad806e02b2058c0370161046e01c811a8ce7193c33946718c9e19c2337c64f0cdd19b6327866c840b00ec102420180760802101c03b04050e9601e83a4875300f41d443a7807a0e9a1d5c03d07550d0e3e18342868b1f0c1a243478f860d1a1a4c7c306911f4e3de87d28f9f1ef43e747cd8f7a1f32a8bc7b52a2d54463da9510a87b0134a1e538b807a4e2aa91c5530c851ffe3ff8012872b0f2432883950e8102763a0811301395486360826b04d21d04a8fc4bb097a00b204ec6c10d7e0274a17551d8dd61992a8dc393078d546639587330f51545e3dc87bb1a61545636b81fd04e9544e1648520aa231ee43db8e6aaa1f1bbc3b287dcaa1b191c3248e80aa171d943b38e44aa1354242e285c31b8954266ec85cd1c71541e3ba851d0e5a1eb2a4fc0250822527a3d9c5c50b7e37423d8c7b10e521eca82dd05b22b6064c925550587d60fc41cb54bb8a9252eaa7ad4f51ade16246c4550382fe064c802550182aa054c3d654ff8a96190a91dd23b032e066c7f2523ba2fa064c8395219a4324424170923aa9fb404c87f81a1249553ee2a486450ad6190aa7cd173210e11648b554f78096013418b54f58b3e163470243298eee0ca4096831091131924377876d111153ce3bb94d4a9e307741c34889841a1992408c811111153be39685010f5921fe32388ff10e61964173867706321eaa182c88d127a21fc18254ed90ee217e495885ea71b10049c65395830e3c228e6d1cf21f2061c80650f784ba4e52805d1cd2016061c87b54eb896e17242af54e9a9d24c8a45ec92b117953a632a931aa49b457c82ed05d03264932a73d4e52022061c8e954e582fe064c7fe54e38f7609741b38334a9c30b9c482c905125621daa6fc27529bb240c49e885ca9b721a444753cda79a1c9a432c95510c953660fe8f38a9af08bc7a754d5864a0c3aa69c325070d53463ba85410f51533e19287770f55243e487893d117553364958904a997179432154c98dd6)) (q (ReplayFast.packedGroup 6 0x3cc25457118dfa17ec347570f8b9216fc68e570d9a36170c69445398d5a1ad415243b787aa0e3426683b70a7222a4470570b82aa142409c570987d6154ab83c40f08f95c1628885170e814ae61238226a15342a4142828b254542a68548281215a06f496c50a9a57206f4854502b848a094c3394feba0560bfc7f5570384024fe4127866eae030b3c1348342ab0319d4ac0866cadff510c09c56fd891e122c6035271a3c240840c39110a3234a1493882ff23215bee0ad93e4ad371d14b4d56f98ee21f82b7bc0f101e60e12b7ad055251a09bc96c55bd81e256f2b79c3212b7209340f856f1809601240e556ef82f65bb69a896e8add710242d28574add305ecb739444a6a31cfc9a856e78d8a09a41359386adcb10242b856e3849a0812b70c777062143de32490f6a7131cfc2b3856f27125112b6fc5e72bb15b763868460adb71bf42fd9448adb31dbc45756d78ef61f8ab6ac7572a795b4e4698944a6a315e420a9350ada312e428c56cf87861dfc28c4313843e0c4ab66d44302f61b14a2256cb811a0d1ab64c17b06895b1e1b1944aa7df193c9f755f78f8657dab62c40928595a66b4c8658ad871754a9556c18bee04dc28d56bf8efe19b2b5ec1fd1236533432c56bb922e216ab5cc9031235178e2f195a0abd71ddcaf5556d83b655b2b5bc1dd0c855ad6a6688ecad67195c21196b1916e241a9d1c3ab07e64e8ab57c5d90fcd5ab61278204ad570afc45756a9aaca1eb2b53c3190a4a1eb2b52c3b111b15a8e12d8334ad431e043a0569f83ca088aa2dc49528b55a7639b8348ad371a0c32b569991fa24eab4bc6790cad55fe345957f0ce95a563d0879b0e8104ae0138021025658aa082c1052d095a4e09c9691821a042c3a0568f8022002422c80b72d1b0ecc456882aad17087437d82a2ad131ab435d8448abaf1a44aeb8696889f113c35984468867110c21986c6ad0f0b3c1348348ad0b055c08d568382a6091c184832ead0300bc06c8802acff1ad4362844aacfb009c011817d0b520d92b2dc3f7095550a61fc965a88ff50a423f51bd808e010c8de567b81e612aab3cc43d095559de07684a8801f048c007820eaceb094c3d856738d5a1aec22556718cf2390ab37c08100f212a2b36c679074559ae3be87e290d71e0c09b886b0a4159a63c086fb044219ba18ac42f087e1b1a186c3150e6e0c32b33c25507f21e9c34b566594ba172c541566388da0322b30c10f011a0cfc0be565f9222246ab2ec10f0e81596e3d38694acb319a4348565789ba153ab2ac82711e9594e04680acaca3041408e564f9bee1fbc6fd564d8fe63822b25c077094959261c783a48173021405c56478f4e0e1ab22c38f074d590e39e87330625590620785f10af14ed6a8f962b0a3204cc9da563f84960802b1ec24d040158ee3bb830ea8b300f4a2c563989721472b1bc4b7095e3812b1ad3cd126d58ce06880cf245158c604380b6ac5f03740699096ac5b12dc2578e06ac57547c28e558f8e9e563ab14c73f0a39508e1f39422ac4f3bac1718f42ac4b0eb427d53ad8f860b249d6562382b6047a161c0a7035507d616181f505d958861688348ac3f09941a5561d8a4e045cb0dc4af09a9586607480b0ac2f1be410f8674ac2b038405856138de61f72b08c87505d1583e08b82e8ac1b08ec40c560b86c61542b04c26527b21cdca22560786c2556e3a6955aac0b0b24afc95faac070d141a387370d7a1f82af1c6d52bc558061ff8428abff045c26c483d91ce20f2afec7570f510c5e1108316abf71df43f055f98d7a5112afbc2c90e81565e2929596abeb1be43bf83c30cd957ce1fc8696abe307f43a98658abdf1aa419e47bf86c656dc3df87ceabdb1df49ec55eb864a1d5c3d655e985960892af3c1fd05cd5796258855eabc70e7c32f55e1900e1f1aaefc33f0e815776a908348a8331f8c3f287372831568e24a84050df2568aaedc6a50ab9572e3a786db2b95232646488d4abb31dc43f155d78ee619d2aeac36906b2574e0b788eeaba3553c15255cf8e9e55f2ae6c52b09e9572e1ae87c6ab9319243b68930a86f1bd4a1b55c784d60d1aae2c6770cdd570e4578944ab83020403e8556aae71a9cab955bf858e0cdaadec0e9089156ee43d8726ab73091c11447bf8d5a1ad43df55b78e521cbca0c87e0ab6b1bfc13287beab6701dc25555b185820ceaad7c7010d8d56b611c93fcab57023c05555a982ba020aa95c4092a55569e24a95a58b4a1902ad1c3c308ed56863bc959f8dee1f9aacec7551261566e44e88c2ab33533432b55978cee1ea2acac02305a5564e2b38740ab231bec336558f822e0d7c26c87c7119e253aac6c38f0789562e36a85270ea212bc2c8839f09a2108c45a88ccab1316acaab55878dee1de41f5958587f219b2ac1c5490d121ea2ac0c249044555fe0f68222aafb0d7c3e3557b8742228c032557987d60fb43d45577925e255aabac265055155ce406891ea9df0e7ca7755718eae5474ab7c3f90f5955b624d8642aad707849e9556984aa1a42ab3c2a5054e098c113487189e6235c475481590e22052ab2c1590235558e1328342aac307f443f55318cf6527e36a949ea6331e543c89318a62754c498954ef8b0a53bc485555f892a16ac320555d92ae23a44855407a80e1f1aaadc6db0f8d049e093882d1005556634887b0aaaf) (q (ReplayFast.packedGroup 6 0x3cc12982baa90703c42554307858e0c1ca418334ac8b1aa435188bd12221184386866288470ff421155098eae5622a5bd5cf057e570a9f8c72d0e6a1eb24a0c51b0eea250428c537f8ca2193c39d87330a324db61f483c6a6d7033ca5b42a7ac6203ecbe442a1854e1af415042918dd20a4299ac5fb19fd111eb22844684270b2410952038592558a8e2c6cb2d2d4316328807f074d041e0ab811b27ca041c2bb50a986a20cda838c0e9153b0234055410583ba04144a3c5832fad04160ee8a9d020a132e6fe84c98b423952082c1dd0af6041410885a108125f7c39a81dd0fd65f6470844798e7e4e24b744213864a0c42108c5a30b42359a082c7c103ba07542bd8af51c1e2be42cf8d9308125324bef8e390e5a12b439f87350e76041410885b9036206d42f985f1271239fc6ec8d3b0de2084c292854f2fb60fac1fc86ad0cda39c4bf08e7684271d9c1098cd106220de41928e7b0a560d4408b914c84271edc16383690fba25641098ed522b2132449842138316132c90142118f8215ec0ee8e0f0b3e364c20497df0e761cd43968105097e130439f94c915f22bd40ea81d90aea5ba40d781ad02f234ec016933508f2020c10990a9042233441b489472a1241c423e4947928e4572109caf90952515c73f907109020e54109965d0d161fbc73d50718d7a1be438096f30fde1eb473d4d6faa1239fa23cc1dd1c7211e41fb83e92fc639ec73886830a5647149bf84ef26d911e6040873503ba38e42cf8d9315f207540ec857b1ade4fc4222847928b23764bf18e7b0a5641c4a8490a98fc639fa838d0c526ea11649b54d6f8b3e364c2bd86ad0fce11f40558e7f1bb2113ca8483e729f206842659070953b07740ea81d90af616642cd85951c0a2a6c54e8d6f0f821024a648df92fbe1cb439f87350e76130425f81052fce15d4b748179005a42a499ac54f07ea0fc48bcc0ab089d42a639a85950b3642a46db94572fc942a62ca85990b3635bc2bd85c121525f8c710852f22f2068c99a8379262542a62e087350e7e2a7454d81d503b242a404194590fe60fdc71284450d5a1f9a854cd1704a6093c12481f104c60d44619836521524c82bf3c5f32fcb1fcc71257e38e6a1cb43d457e1876219e446c57df8aee06c42b857dd876219ec46c57db8a9e0fd41f88444a99317b4a6457d98be61f8abebc58f0b12383abeac81911c214eabe9c08100fa153ab2ec3c52f2e0f22088c1112cb95ece1c697b2afa30fac04157cf810e52cabe6c3e908da0f12bc2c0ed2f095f2e31b815f0aad5f269d78122af8f15ac2d856a1804e088c11282cd2d415f160b087a7065d5f0ea4981d2af830fcc1d357bf87da0f22bdec1610f4e0fe42a957bb81d202b2bdcc0e901555ede1c783e707495ed61f8854eaf670f4c1d957b184aa020abd7c14104825eb6091831f110f221c41a57ab810a5ea606680b6af4f093c9f4455587ea18ec2aa57a5802e007c04157a3802a007404157a187a6115c248579f80ee01ec2ab579d925e2434333579b8eea1dcc1e4469384aa1a4abccc49b29755e5e37c866eaf2b023c04886c6af270fd40aa85070a9d54ce22d80b6a967116405b446f81c202aa233c46708de1b1a1d0c3d1071a0ecc1d0889f114d17d62fa9532a9470e441d445818b02528ca5985930b2e35922c0c581294553d6a7a85a10b1e168c6b257918be215c223ac47108ea1b1a14bc29705361b1a34ec4e9024909f601583bf044909ce139869d04f9546e1f686692a355e3e1e583cd00f60094064578d82b6046a239c47307894f1e03d93c6800b22a440c800507655cc606d9730af17025414b80c8a79f03cc9e7493992723f2c0c18fd6aef7196447ec8fd12195c7ebbd971eac87012c02696429c2719f47095783827a03e40914d9f8cf2367abbfd77f1f260f647d254d7af06535c7a157898ca658fabc3c15b0aad59c632796711c795e1621e80acaf0708ec11a8f32af0300d40198f3caeff0f841ee8f8aaefb11041d4577b803a019c056577981160322b9fc3eb2e7d5ddebbb8f2b1e5e18247945777aeee3e7c3068fa2aeef188c3088facaeeb0584bb9c3eb0aad5dc64198124aedf3bac76e87111d895db6792817f1e195dae481888f06755da609f81451dfe4f2c770576782ae047abb2c3372ec7069c42088909c2b385433c8e1aaec3040c08e575fa7ca01a4b90575d8ca658f2badc67d0d0639b2bacd3bd10e55d5e09f8124aeab189479857538e661cec32786510a3e147423483c69ed35d4c3c887931ed15d4e7b887951f615d0605f847cae7b5cf4ba0575186765d3e3548562ae9b194c1278200ae9753ac26a55438daa0e7caa15749ae8a3c92ba3c5bb096e157aba2c6271f155d0e32883a6ae833ca43108f2aae7f193c328850307915cf631286271f3d5cee21a83ef07495c8601c9720ae733d0c77582e11ee15cde0ac811eae6b0fbc076843909555cce327806d00d61a42b91cfb5030a5c8ab3cc0ed2cf15cc640b94b6902b205415a572f9f4a1c4c7af572d83263baaa43c7330e560fdca4355798e661cacabc572b87d61ea2b94c17902ea50bab93c7530caa0b9aa55c7d5295a52aab92cf9b1f5a13a478157239e323ed40cb819b1dd63abcb90c1032e3f0234a17571d8c9e01fc03e8690ae371cac3e6571991e251ac19b571788021582b8ac3f72e27) (ReplayFast.packedGroup 6 0x19c016588b895e622ac88c6490dda10044814135826a12f4089590f8f020c3a4a8c87b12a1643639982c9069605dca7b8173285d642e35f87408d330b1c3a68698b18705ecc615885b10a0ceac84c76b286561862f29860b20f1be433659058e9a1ed4257988eb2071a9c39183348d3312bc34c56398a821dd4b1c44e389c624c2c80c5c7271963fe32a83a2b093161cc2458fd8e5a15dac7dc187203163e61cf8422b1ef05ec1a35861892a6182c7acbd50cf22f6ac79c7730cd963c629284d4b1df1cbc39b87aeb1db171ca8758eb8dea240a34cc76f0d3163a60b79886b17b4ef447384b102de62f2c73c6772cd16396026804f0ce9638e1078859106563860408224b10f12c4c4358df841a2482c6ec6e30cfa1d7c33258dba99a58cac6cc031006a1362c1cc8730c921dac457481d8ed6192420085c7076260e440e588f8c92623ac15c2cb3055635e20785d70ae963564678878b1a7103ca2758b3881262cac68c91121ed633e05e80f48027004c41958c5ad626312268c4d1319b233c48f58cb82de62d44498338b19312e43a058c78dda245ac62c5852c01630e2ed96eab183178409b81c4859b0b3401658bf82ca0ceac5ec5630d520ce2428c74710a162ee380840f0d8d58ce1cf9632b17302340be58b784420c3ac5ac16f30d95d4647393bd2ea162ce24a85d70e0211dac58c11102f962be03e8696b15b176cc1158aba26e617c7f158a9a256617c7eb58a7b0da20f641e81a8906b226441a58a5a6065cdc8a758a3b00661b2c50c84110c1627e4738562b13b2234c4dc56331331a9449858978b1247dcbb09140b12b3b2c4575893896205bcc44986cb12304e40e2588f8ed624c2428c6490ebe60f2402c8511009623637b87790cdd622e29584d4b1131eec47588f1126251ac353833cb0db1614c3658878802158ac3ac40530e91a3e37f868eab9b1d84ae658858e46240ac41c21b2c55620604581c6b0ff029c36e8278b0fb0ff421451eba25a47ac0c39032b0f7453c8298193248561e60cf81a1248561de2008564b0eb125423e56e7adce4d441a458738d063a2ac38d4450d7a1b143f387350af161be89b91f1a3e2061c81e586d896261a2c35c19503323f9ac34c3ff0ac5619ebca80acb0cb06540cc8fd48caf161432b5863915e23fac30c405289d617e07580b0b0b71ab435d84448caf1d44365868309620e7c1ff985b0cad617666492031895616eb5a8562a39f616cc2e8197239d53f63b9866ea39f61740c591cea0b7416ca7e819703363f62c2ed0e1030a43e2c2dd22d226e05fc8f85859809e0f04016585785921174a898247044956162a997092b09615615f983cb0a71aec2bc5851a83a158ac27c0ed15393db633c8e8e862f1e0418b4f6b9eda3dac457584d8cfa3a0ac25d3d51b4d61262588562b08f012c02481c8b08b39a46f585c71c95610e7328e470b8e379ac20c55302aa0584186583f8da209e2c1ec7b9096224bab76c17b0bb65bb2c1dc76f0c920ec4b87891f05fe60e646d84fab06f1794c1ac0c7038d513e380944eb0670994a224e9b9d3660bc78546ab87fe1aac481946b11da4e3a382c85f12061c1413c5831901a1582c17c08d015d60b605f847eb057098c10d81f0b05335b40538ba4b04f04840e158258ae615d426084150059608e25f84130ae14f7624f93dcaed71eecbb5582184b25452c0fc6d50c8e07f412c835b122e216c9cb581d8cf62222c0dd3852cd20fb41e256c389725b0ac0cc7d30fa21ab439487e092ab1f4c3598954ad770ab412c96bb04f15b2e053835b2041023e057808f2d955dee36586792ef65f9ac0bd515302b218c4a857e78cf22222bf2c1dd07095a8e160834f2d4519663a9888f111a533443a86590f260b9abcec3190701384e3418e12ae1f1924bce53b58bee4ed2aeec7c32bb900160238004aaff1cdcabf55218f8654821cac04f0729503e1ff940eae1b0f7cbf356a187c65f92a1ed43d2d415a3eb87970c876f05241db54ef81a65a3a095c071025550a612a9428a6331d44a775313a6324c4ac07c2c7301d0c2e0a9830aaf9f034cbe754b381a652caa99c0d32a651a760a1869caed30534bb4571f806e5c7aab6c5e52ad9560e3b99582ab4f175cad357f587e2154aacfc7792b3d5fa60aa97f4af8b0fb4bf4579387ee518a2aac15f0aa95e463189792ad3f0954be2569b881e5e42b19c6cb2d3543de37690f6ac2f1e04b0b40b9819a02e2b03c5a12c0d58be0699632aa73037cb1749498bae54e249ac765129124ce09e893492571d94499491d8eee24aa237c7bb1239022e045846e8487090cb4f581382ae4f92bc5c0e52f155de60709778ab1b0fc4ba1540187ce56320f2c1e528014fee1f393fab0231c0406382a8b01f096c1b48334b01b064c89e580b896e37c2c04c16f0ac1601e2e58560b00b1b2c704580391260ceac00c4a70fb95ffe3c08674ab3f17e4acf57fd87f2155abfdc7350aed51ee128947aaff30fdcbfbc2530d2d5fd62858138afe703b405857f187ea154a185c30b065e1dd409c57ef810201fc111802702715fb60218143102d5fae11a865503c607fabf4c669078d5f9e304845b09215f96120814f102d5f6e0758a9cafaf1af43628480af9303b421e965290df21bc42556f38eea148ab74c0e701914f3e12993ce8137026c04c86c6acbb)))) (q (q (ReplayFast.packedGroup 6 0x12bc18e81171cda0ba432495bab38717bca97887d058e1fbc3a386cb0d06670cbec87290f9a606635685f30fc919663c2854d26a614ac32c8bacaa5f671c43e82c70ec61fbc3dd85ef0e8e60647398e3b0c8e12bca9759c78fde671c72b99298ef664a2ce3c87d058e1fbc2f78747325e39cc36586833386671c2bd85a91b2a58cc47f8907277a22dc5e6825b06aa50ac19d994d1bb5670e1a699c31799671e2f7992f0fde1f4c36f9854b38b618cb1959c3822e665ace0c72d0ae166ee1aa980eb36319ec36b9996b3530834446949b060565462c4878ab0ab65445e6583b896212bc71355cd92b21f72a8bc117115e66a299ac07701e20cbc1c3487d8f0e1d1c639876310fa51bc69b867d2a2e347429593352a8e2fec4448911127e0c743cc53358a5612bc371867d0b7223641d89334aa2f51bc69b8649325e1dec69493d917f62224c2a890c90fb1fbc69e45ef8f0e21f42f799b12a2e60ec16387f52b9a3952aedc94b128a24c447395dab0771e1c43e951706ce1fd4cab8c52ae9f1bb4c1d55178f0e5d3c1b487f51cfd4fde25c857933764fda7c1c12f2ff917be3c39517336263ac2f7887d8fea33422f7d92f28de3e0c3dd87470ec60b1c3fa8e391cee12bc497887d121a66fc62995470cfa17bc87b8dd8ae9f5d3c66858eb8fea63aacdfc763041a22243c98302b37b19f42379491111166ee20485b6b37316841ac8698b36f0a841249566b36b054c09c59af895e623c4ac574f8fd2334aa8bd517335e66c426485b11f0a1e1c3a387f519a239543b184b102de24c4c44888d2e9d573625887630e8e51bc73b885111aa243449d867d31ba222462993d92a8e1dec2dc8e390a56573417c8798b36717ec6ec4f838f0a15343248f830a5638d2cd7c787335e0b1ccd8c7f51a7566be1608c72b35b05bcba7d74f067966aebb0811d05a20d12cd4c87305d1668e20485a9299154c63a39530b33b0834c6e535182f617b49a896ccb27f17ccb77592d8dfa17ec3f25887aa3e616428f97fd0cd91e1e3f78786ad4b233c26a47878f0e64b42589887327e668c3df877d1a3a1f8ca3787e10a5616e469b86e10dfa19f4b528cfeb27f621c08b999d0f7e0b241b18bcd327e39caccec7870f0664a469e593f868a5c04bb0998e8f0f64b42c487b906a21e1a04dc09b02f962161aa825b0da26212c96c7ef325a6674c9f98873356668c3df877d1a3a12bc29594570fc651bc3f08cff0b7266a469b59abb33a1a0c36587470582045c1a89997325a6674c9f8bcd175a1df4a2b87e328de12bc29587e1172216e45e399a98dc25f72c96c7ef333a64fcc4399a9325a34f4b63960b06c6045c1349761331e2f32cd4d99d0d061b2cc9f8747325a045c1a882c1332e2f32cd3c6cb055a57c4a6ed4dd2a296676cce993eb25b1e0cc9659078f02641abddc08d2f75669616082ecb3471e142a698871a7a2f3471d811706b6582c1b1852b2ec24532cced92b333966861558319070d667e1f484aab33b1fbc739599b84064e9acccd7372ece0e0accbc1fd2be265d648282ecb27f65d4c9f5995aa3e147acbac77d0fc251bc3f186e10dfa16e4c949974b3272db49ea8cecb32305942bc57598582096c0fe833b2eb20bb2cc7c203331b07f41ad9110b3171d84cc3598987365cc2cc3c747095e14aca42c8af2909661636b8658b3071b443678b80b30323ac2ae597f89aa53ac2ae597d818e1c04cbdd44f0d8a0a9232cc2c1069e5a8c0fe8658ad7b1d743db86470d065af2cbcc7b70c921bacb5c552f915e23fcb19952f1b2965de9de88feb2eb39446e48e27076219f4257852b11b165ce13382a8b2e3036cbe158878fea621cc75c7ef1cfd621e3fa877d0fc21f8ca3786e10dfa16e473b867d1bb2621cc978e39095e14acb5258878fea51bc73b86490efa1f8437e8dd90dc257b46298e550f721004c758d3b2c0a2f2c0b282590da21324a0e9886b1d71fd43be87e10dfa51bc73b867d0fc6395425887b91cee1d7c3248dd90e8e0b042fc892f1c72243487b4789880263aa3c3c4b10e8e0b043c581170f0e1e24c6ac4d531aa0ba23c5c4b1022e1d1c160816f06a21e2c2b186a90d4a4f3419d58358be260d2cb7c0c7039165b633d95f0b2d71bac3335969868a5d848a75967a4065c0411259658a3a5dd4291596384ba0cea3c5c2c10e8e23ac478880d119621d4a3584d505d20cec3c586a7123d65863658902b2bf091415d595db1ba3942cadc783097204dc2f6851c859b0b2c166595982f6654acabc5f32a8d655620785f10ae9654e2f693f68bd712e42f58578b2a33654ca7d3d51ce565360b2939cb2970f0c3bf86f92b0165269ea8e4eb28f05ecc1959458b96543aca1c483289d640e3dd9399320565060b7858911dd129e2539502b27f1fbc72b593d8392071404980c8b2771004a1b5939810a033405444c9928e1322c9bc3ed0a3564d63968522b267147428d84bb078d631e3248401318d64c69cc98beb25f1decc96c5eb0fc5515e2f79456b2571df4bec59298bf21f8ac93c93718a51f7e2f587deb0e317cc0bd9870b24b0d043635903b20624bac91c3ef0755648604d98b0b23f067c7fa591d91d65792c8dd71116c96466bfe83f9315d5aae3b196aab22b15f4c8a53c587e20eaa211d3c50845645e3a3839f2a8258cac8ac5bd2a1d4c662589318b227) (ReplayFast.packedGroup 6 0x1bf4bec838507061cd42bc8175336a58cec9e80e5039156d660693352d5e674299ad33533a14d4635994c8a66b4cd43f7952f1b524d4443b94cd2c663a2291dd23b24d644240d0901aa66b30342d3999d2a5e1fbc3b18785058e1eec2ed857502ca4cd4cc18949095a56d412d833b111a21d49a85335981a176c2d381dd0c7e19041fa952f0f0a0bc49d084a500f203cc99a599d981a0d34ce05491a9c65244cce58db858e66a4a7156af8bb2169cc6d87cd28321ca435d96aeb1b7176435686b32d5e1cd42b84e2b8ef24f62606d9d1181a12bc1a899eb31b64d4443993bd29c664a4a3486ff186d3036ce8835133d6636c3a38763058e1eec606859f022e4d444398879115e233c32484c928de64a47154c0db3d6636ca97935110e64ef4a3494e30dfe3032c6dd52f0fde67ac6c5935110ee636c72f59f38f766542cf8c1390042042406481c6b3df176c2ba55998e8e191c268839f0daa5662cdfc7e30fca1ca435687ceb12b1924b5c552f8fea6744a97989528de64a43a385e72a8e1f8c39487352b1254accdf552fb3a26254a3799290bce51a4aa387e30dfa1ca4ac4952eb12b1fd4c4a591782ca5d62c4ad9d133d60c743a387ef0ec61e1416387bb03ba67bc735811726a21694b6185db10e65fc4c8b8e4d0c7e056c2579894b3df1d1c3f782c7275267b41a68e5f1786045c36b8683332d67b62ed99e8b3d71eec3b19950b3d3102436f85a92831674e47588f1126251ac353833ab3a31fec17e59bfb3a612bc717552f8e8e12c4ce8952f0c921624cdf552f8ec60b1ca978c5e8527083414959bf895e1d1c3b182c70f761c9c498891b110223ac48898ed1bca30941b399beb3cf0d3c5f059d18ec60b1c3dd8e4533a230facf2c5891cd5592e03f964ab3c71bfca3459e1855661facefc5bb02de5792ceec047008613dacedc4b1095e38c2408c811272d1056c1780af082a50b2cecc0c72781108e1fe8422b3af16446d4552f86ce54baceac88d0675674e3b182c70f76398c62499d18cfa622aa71c2c729c556d65ea95b51711673e12e8334b30f1dfccc355efa73223a4af759cd8b6e6552246c48d08c142a60b790a8abdf57bc2b259cb881e175c2bc59c98d761132b67c5f72d9d240e3dd825b0da2240aa97c16f2a5d671e0b29640b38b255c9cc99baaa5f1eec3a384b12a5d201640281feaabb55743ee44a7aaaa172c25359c3814e3a6ace0c5db12ab169c4aa59ad83ba60da4afd46b12be224440684b70b921f743508564b32719f487b599182de61a62c69868af2b5e54055559992361e44acc589b82de626acc3c3c30a4563a62c498e8aaab1bc42e587dc8aeb15cc2ba872d2aa9660e2d385db03ba607631f86412fe20fd403b84a5303a54f2caec6f10b9a1f72cabc33106c94d463a382c726a16276379989cb22f5fc40b0863eb1bb01e403b832eafe318fcbf88640b13b1bc4612588b8c92597c44458898b6a18faad1c5250c851346323839f09a117762ee95a2b0770ac4b98581d8e5a54aa0a8c15102715afe1ad961184b20ab4c3f55b58e8e191cce2553184ba0d5405382ad066a2044c1f552f8b126224c4e99ac9da30974768427784b20ab413b54718df65afaa32d9931a695066ce087cca6a30c748ccc11706a20ba247ed81d11fa54c27b5c12f065d3b4619a94650f8d23563248e788f0f2354323892e8bdf21d417342fd8f0e17bc17e87f519a21efc3f78cd289931d1cc4542fd8bde1d1c3b18ed10f7e0bf41a687f5063a0afc08b82e910e646642d884c91caa1ee42588f6aa33317bc76887bf0fea2bd457c993e85fb17bcb808ed10f7e1d8c3c3874728de5064ada9603045616e40b293510b6213243fa8c531caa39dc3dc84b12bca192410688eb12624af417e81bb23314d462f78ed10be65062768c7ef057e0c7457e8afb0bde63ac1b18747179a66ac08b835b1da20ba476688732d5612c42578e5726a238ea9a9c07705753daeb558f6b2e6e3b8a49dc11722f921f61de83968d270fdc3494851809601240e04659ac22252a2f7c78710fa1eec3f7865919a651bc666875f0bde654465f45ef8cb21e1c2f787ef19a664bc65a84af28de333433e875f0c9221f43dd874719960b04457892f11fe2434b1990f7190e32642d494708f170feccc8465990fa0b1c3b187ef0e8e1e14a9799570a9a19647398e3328de14ac3468e6d0cfa21449a9890d1276645cc6e4659b2ae54bc258887d058e1d8c3f787bb0bde1d1c3c28647307a24c4457890d127623ac47f983b28de1a34cae86df0d961a0c32c836733061ca43e6857b0f761e2acc1d3d90fc21bf461c8c1f0b1263b2caec7850d1a15343b187470d0658cc6ba8d8f0a566374c8b9352b07712c416387470f761d8c323893111d62234c1d59578fde655cc948e72b2af54bc258887d058e1d8c3f787bb0e8e191c498888d11d664a4c1dc4b10b1205bc2b186a912020d545e6552f90fa0b1c3b187ef0f761d1c3c299c70a9a54bc72b8e4f3076389ca3786470d0624bc295868d121a24ec9a9995d322f0bcc3cc552fb38e21f416387630fde1eec2f787852a5e15ec2d4985528de1a34c8b8e331cda045c3249986b22f660c341865906ce670c257852b322e655c60759c3b2ae30e2c0cd7d90e5260643e7552fb38e21f416387630fde1eec3a3952f069a670c7398e3328de)) (q (ReplayFast.packedGroup 6 0x6804cae4aef81426322209c413072d20f62009806871712dc71b87212a7617d4628993b1bad0b160508e7b0e9e2f241ae86db0f6a38342d081172c0e252c43a82c5199e0afcb0782f705ea0e2c72985b1096252dc77193cb1e010e2e5788aed327e651c73e836d18a10b1673d8bc906ba38342d08117058a2bc4576838b327e686a1c5ce7b17923834b03894b1196045c2d0874f0db6394c2d884b12b1e13541c58e3708ba0ddc1bc9737226e441c06d94be8717394c73d8bc91c1a581c4a288e70b4265746eb971134350b16b6485b132d102865e48af115da0d8c3df97011cfa687c628836d199e50842a882c92d9205dc0b281731ca600b41c5835b1c1a66ac08b858915d638dc1628929014220f2575c2c9026e1e0cc2b98bb310d0b167668e531c1a12c43aa81651cfa1edc5778aeb1c6e15343b385c9125245348a888eb0a5a06c40de8875126243f483e81f5058a20049b55a1f86c65c041328bc91c1a5884ccd8e6eb43b1d5408b82ecac430474bb096208db3168c36c95ceb4371fac73e58c98fd639eab1cc17b1ca520763e098c89037223c48896388ccf51bcd0c8e750be664a42fd8e531c6e375cd0e8ccf0dda0ec43b584b7080219243dd8bc904b6686c40d881d284e0bfc3335a1db43217ec6eb85f31ca61004c948e370b7251bc73a87bb2bda314412e891934371b2c73749198dda0ec4324881b1232509c45c96ddadba43dad0cd5472cd631441b38cce9277162449d5a17b41639f42938e4ab42b071404981c8ae83125cba054a7a95a529abeec6ed2fb9614ec2987e6aa8b179caa2435791fa0d5c5b05a098c8e682299acd51266a338acc3c6f90786661c0dc8480a6871f6c9a15a1382f64eaad08c1d1034d683e20493bf285968362bd995cb15f1a341fc86f9315e5612d05c53305f9682636b94369f0717dc7c1561b8a4e586ad03c25b120168165f78369180111c636284710551680e12e8788b403161c706538da71a161ca0359ff89620e7c2c284d8a9d353a494259f78e5a1ca42f08522b3db16dcb4d58c5873e6314af157b38f6e0b1c9e69416ab375eccacd97a0b1db19e487b58b78cf24d82c00c0f309495ec62ce949f298a1f1ab67c2bb070d562e33a866d2b02086434b5559881215e27c1d5f52d9e3e0ccc353638e5e1ca4c5b4e15806200d426d4e13841a335a6a5c3bd0a4535262e498011251351e3948d378bce1f8a696c5e72cd534862eb952a9a27384c70a4d039b6a1a0c6d84cf18cfa19e47424bff80fe01f4aac4485890a0ff4ac54b7187d60f22496c3f72f6122c62c699f68afb103ccec43b9877234dc6a488b11a2624b4690857d1a5a12dc9b18d4b0b921fbc6a387572a121f343e78cf10af60d345b899f7014e242c08b848711da629c681885f02ca5afccd68bfea6c70ee469b8d130afa34b44968d210bce51a437e95d90b12340c6a3811732ba53ac26448b19162344a69fc1dd0c7d22c66a48d3f0dbe33c41cf857d1a5a16145b886c9125a348425b80a72c0265b4458870d0d06239ccfb8d4732ba172468194611a9515f61dc8d371a9267b42ed85a72d5e33c4c118d4b1a7e344c1d4859f073e4d8c3ed933e87730ee4c768cf0877315f46968d4933d254f42f987570772352ac76cd1316e24f5469f457d925a34842be98ed0a4e344acfbc6dd014e503a2bec57d1a2563b6c7687fb1a8d63b64968d21096e67fc6788d130fe6352ccfb94eb31d967fe4968d212a9223b445a87f31a96518468193b716e151862fd9460b1db35244968d212bb25b542fd8d2d31da340acfbc755276535266a499f70ff234dacfec58f32b967de3f58d4b0bce1fd4aec8d46b17704b4191831098ef176ca95492db3ee24b463b8d36925b64a4496574bb22a045c258974aad8310ec13198ba925b1fcc6a5486b857e1d5449743b98fe2351a077c1370f0617dc38080c727720724077886b04360854cfd962b2d82147404c83b90e7e0a944968310b3f7057c04183eb32f70fd423f486b8bee21ac2909811077a099c16640ef818e1c0407880ef32f531de2f099291a961edc3f78d470eea1d5c2a0950933f6077468987ad2bd633c42d3864306325cdc5b897f318ee1d541ad82bf022e34b405387692c1e12c474995bab3f71dd43ab85410c7a1ea43d699f987ee55a2cfbd9291a961fac6a459f5897a05f242bc023004e05f214ac24503d60a54111400f9062215c00759eb810a02d2ce0c741022215b40be59b58eae1f32cd4c7a50a021d02ccec0af016260bcc2f9619004201dc08d91ceb307403c0d090fab2db527c1cf98c4a793029c36e93c8ad4b5a9443c596b86b630322f7d5cb06ba07f42f7894aab5f0994ad7595d896e171ca81571782de160c2de9716ac031634b00590d8dae65b2c63c7b9318d63fe1ee98feb0f3064cc3c58bb8f8262eab86c0d32e1953be1e994ee825701a409558d38ece6572af1c7512bc558e63b2996aabe31754b1c55b58d826432a4fc751293d56662f898d2aa5f1b5caf854b78e9e52daa70c3ff2d65303636b95f103fa538247ec7f511f9108e243842291fb5664ada9335181a54bc17885f32a8e5684bec87e50ff61cd435d82fd0ae2660c2bd834d333a23f462c94911d0166766d09491182d5666c94933491fb56d43b182c70f7656642578e4511fa30facc1c5d92a8e64a4a3481dd0d76) (q (ReplayFast.packedGroup 6 0x4d69d698772b3e1e0c16494f728a65cdc1c5983327ce511409a86bd15d50e2ea299929275a61dca89824702e60564cb3836332d263ac3f9838ab1d71fc4c755969b2d268063fd95b4b2d30e2cc8bc7f91d2156d617e8e10a75b09ac0bb834a82b3567cada9513043e1e0c16494f72a3e4eb409b985933ee00b4cb48159062e61dc57585570d7654120acd59f0f060b24a7b94532a2604dc0b0815902ee05cccb4547d87ea51f20acd45302b20584acf9513048e1e0c16494f7026e5114c8b813504d665a2ccac59b128e16547025987a42e48b413790188ccf0bf433359698f06087cc2c9994b2c3456c9a784cd267d64fe12c8679334d645ec1993e7044961a6015821f078d60b605f982d01e20722acfd453064a645cc34959f026e0b2418b953b00e201bc03a951328a6091c3f58b1f165626ac587858f2b965314c865917ab3e480ca9d987706c62cc4c4cc7ef164961de1929452b0d3567c901953b28a60b24b668add30d20d8c56b58698fd20c94569559f8032544ca298247044a567cc3498770fde1fd45985877b0d2514c19280192a26091c112959f164a1fac5955869b0ee514c19280192a26091c112959f00de00e401d81370f060d8cc38986907866264c6d990b152e4e9c582590b8fe26322c6dc07100de00e401d8075161e4e9c54f58c985fa2a1ac4cc5e103ba64f2c3bd453064a0064a898247044a567c03781370f0626ac4cf87f10fd2262c4d285e103ba61c4c9e83c330d15d2e2ca974ab0e30b249d858698e5a01c403a851f33ee155a32cc6590f8d615e394872d2c71614e3bd8d36adcb12e4b72582580da01a42a755578eae555abe8d44f199e676246cd823277e60923c7c4b7121a244c47488db32ba185c279478d8f1a1e3cba7478d8dda0ec446c878d2e9d5e9e01d97a6abdf045c2cf95eeaf3b0d8c4aa567f822e3f5ab1cc04b009e148aaf7c7db22b556c61cf9162aa6f05ecc3887370e7e614aa8bc5f70389536e02797d0a84b03ac079967ea1531d442c884d09cfb12e420799869cf716ec2af4e75858242a2377c6ef29b539be3dc84b10eaa545a729c2510575383618c8dd786ca0e0a6c8c11722c534e6200995d2a6e11924afc19320990cf62e484b712be57bc19e89570d471a8c3ee4c51928a239cc344bc986ce0b1ca1294e306060aac1a6979c858b12dcc3b40a1814234e41628e531cea199c73e85f33431199e70686671cf60b147298c512a7a199c73d82c51ca631442d481170eaa028469c8bc906aa1cb49d599171cdd31467068bc91b22029c0508d3906aa39d41b58c51058a394cb1c88b71082167c08b81a9035605940e698352856375a73ac6671cf60b147298e752a7a0b147298e750cce39ec2d480a11a721cb43a193ab1cde38340b28351022e5d645e44e759b222f240508d3906aa096cb51888f10be6322667c3e90791199e1628e53014234e41ac9a1b0cce17ccc9595472b42333c6288e7529c60974447886912220a32577c76b15dd56769de94e2a97f1f04c8585789f07087cbff4e378eda636a578d6a32736634a162ce0d014234e4160875530ae2f241a78e0d0962028469c87bb2c7220340b785890676157c2b1888d058a6262576c4b12b390b161628e7d0b96375c2dc94bf1c6e2bc457687650ed239d466783c32c2e1be47c1951f082310440628480a97f0b1473e9639101a028469c816f297e24a2271c16f2b6110ae3239960858b2f24215993f014234e412d834f09c60b14b1c880d014234e425b85c702de1592271c0a11a720b043dd9639119e203435284011bae17d47068e3702de045c2c484b106761354af284e3111964fe3aa8e0cb2771b343e358fd8e421592215d92d1bad1096215869b0849621e3e09794b00f5334a975639814234e4c438e7b06a658e2146c6e911120834387828cac732f24c038891014234e412d833531fa31441b59638b1fb2244c0380a11a72096c19a98fd199e603cb1c58fdb10e39ecaf69a1ab10f601c44880a11a720d44c4380a11a720d44c03889130ae0cec0b2993b2a7a10242d498fcb2772f240508d3906a2615c4308d9131934e5c0fe8e6eb0af0284c2b8d38b10f394c0b7833b30af096c5e4580781420b0469c56398cce39f2a6dc36729c60834a6d828c858b64a471b40a1ac720e2c162945118a215446678e75041a5a1c11580a117920d6c95a570384aa0cbab1cce6f07160b14b4380a117920d141a387370d7a5c0c0fe942186b64a12162c38b06c639ec162960934350b16162894d10d20e2c0508bc918a2508473e960528de333cc6f8e74858b0d8c73d82c5179150861b198c8a7cf0b3c1349444a0fb16dc82d438bac7241f473e855902ca2f243e187bf1cf61b6c2c79807067e5084ae5894d128a239c1c587290e6a4f9a1c5c7bf1cf6163c5e486db0f720e2cb6d85630802375a9f3c58f0f721d049f3875b0ef61df473a8e37199e192425b94b6b00f1efc73d8bc906c202842d8931ea0fb41f4c6454bf8b123832a10c0a11792194c1018e6f283f07f479d507d81422f241b18e0d2ec20d6c780c117228d2bbe376941e858b581c70640a1814239ec3a782c5057a1cdc1648ccf15de39f4b6d8dd71e022bc4576993f1ca61d3c5e4835d0db668043e34f0195e22bb4c9f8e53179239ec36d87b5129a252c4a2838b2b92239c73a959f1c6e) (ReplayFast.packedGroup 6 0x5bdc3868f789c2763d47bb835d1ea117be1ab8b2d1d8a193c32983770bde56347be984d1ee60cac100870f2e463d147098e829efb0d5cac68b2d1d8a17bc1bc837704161cec3958f4f1ebe3cc47c38f9305022fcc62d8c3505fe5cbc1cf8f0718325e447db861318aa18d4ac4952b1f6a319c2c38c4a9eef0ab4c7a4f738c9e318433c8c5a8bdf1adc36085ee9e831adc360873d2ac617be1bb82a286af0d5c105872b0e661ea4c2685ef165a082c360873d06f23cc4a2298dd2e6e2a74b96435784161cac39987a9309a2cb41ab8f932e8601fc040832e86af5d741058b2d1d8a535c1ab820b0e561ccc3d4984d1f620f6c01a8b2d1d8a3d3c022837706f23d7c7988f41029a5cc21abc72b0e66082c3d4984d165a1abc3e78f7f34620d5c5f04f498c4a3e327a0d7551f613cfe328872b2b120ea279ac6791ce53c6e328973a9d8b193c32992b893ff193c32883c90bd20f1a4e9c9d31c22168473f49d38b36165471249618a7a60ca3fec9ff164208344e947c58c9e3db229ec17302ee50ba105da350f4e193cab483f71e823cd41bc86452e66689c12a971d28b21afc360873d0d5e082c1b2944529f62a74d14420b9e6a0de41059a350c9e55a41fb9733344e0954b8e94591e8217fc3d387850e561f14ac4973701621ff44b094971e7e1c4c762853d1e353cfe794853d1db93cd6105974d0c9e55a41fb86af0e561f3c2f78f351ea21c4c7bc4f35b2263cfc3898f348bdf1b0439e834284175cccd1382552e3a5164d1a974d2f02193cab4957907ee0f3c7a087a70f0a2cb432982270cee0c64360873d0d5e1cac1be837706861f3c1058f3332263d2226fcce306a631f2105c72b0d5e1f3c39e86c106862cb432780450416335c66e8ce318fa1b2c3a582c106a63ce47bb822f09bd082e39586af0f9e193c2f78e831d12082c366874f1ee517be3a986cb0c8a15ec39586af0f9e17bc1058f728bdf193c74782bf0bde2f6a7b9c6450af61cac35787cf0e7a1b041a186e30eda3df47b98663100f243440395ce9efb68cc6a84f738e7a1b041a1858b008a3dcc17d84de9e831adc7be86c10c9e2cb43298255044e0a8c7a08cd31ce619dc18c873d0d5e1cac1bb87cf06862f3415f87531cfe162c606573d9f4618847d64f418c9e3d027bec64f165a194c12a82272e9a3df47a0d9f91e813df6596864f1cf239cc62a8cd3041a3ccc0fe8bcc9e8368d4ba687a70d821cf4357872b2e7a0de43e783431efa644c79f86211e813df67be86211ef10d5e5ef8b7706ae2ea2d1ac64f0d1968c61aa83611aa165de431827aaed354bccbb96a28a7b5da4d1881931d52133429e5a3183263a829cad3950326060475c5913b462162e1ae858aada75b4c87b577f8ca619440379912a72b4e5475e57239e6a19547aa459788720e922c9c5930b2e35c2a6cc35d29b12cb63958b2d0cee5dfa7b6cf6d1d112cb659697230e661cf4188830f27f24f2cb9c5a33b4622f841a78f38ae472cb432797230d192cb6192984d0c9e1a345969a3306ee5cbc1bb8f5f06f23cc4bae8f430d5e1cacd1887cd346a3bac0bf81931e325f247575a35aeba3d0c11b80330ca2588c9e5973b1f625da47838f9307b618940219730b467193c192868d309a5d747a18b2d0d5e1cac3e79a319d1268be0fe8be0b45b1fd46a75a2b8ed61992bbfd4cf3099590e1fc95d6965b590c5969a2b2e471cf4cd394f2ac872cb439594cea7ff031423e4b2db456590c9ff87c505e21afc39d864f0d1a6134c758f711f621fd45968f310c6e18cc7da85710b1e39a2596cb2d16522cacc26865302965c8cac686352efe3e94b9780dd27fa58fc11c8f42b457193c192868d309a5cdcd1557d58dc61b9c6f353ff8a4a4ffcbea87330e7a5d749fc830ea7ff1cac33b93ff30995f56292864f2faa0c94b9b868d34573bac3fa9512afab1ccc39e864f0e561eb4346973927960c42790c14d2fa9137e7bc8f7d0f6a17fc3228f210af603740a687c72faa252c26f988eb45311242da5a278c9e689603d80790d21688e2478bccb4431a34399872b34316136327984cb1eb193cc7a584db09a1a0c33c8e8cb09b193cc268e86ae5b5cb475742e785821d4c12d81fd2a2a53b41735a1f8d7e1abc32883ef3437112c1d45a198f5a0fe4a5759a78e66193c395868d049255bacb8c3f90d2155beab78690b2cf1ccc39587aaa5171be41e197fe85bf0b7c170928ab1075e7cc3bc3f5095156d6ada80a0ad9b0964cd355fdb1b626aaa89c1171c45514ea2986270c4a4dcaa29d2670c42498282ec5412bf93fb608b8e2486e3388c3418e1882b31e0c26e82c905e20cc409b951328a65b34a7b82472b3e61dc9d698bb026a17fc2f081dd2e6e63040e4817301160564cb3836306ee6804c419a1920ba3fb41b88897112a20c44229783230a05140c981d301b63fa28c2c70f23093fb62ff905b0b6a4f747f692490e26488a7f6c14503263fb4819997112654176d0d837120b9686e44b88312f063fcc0c9918eb433686c387910b21b268648af5a1ba1f244b48669a1986e204fc41a8128b1075cdc2f0878329ee04dc3f599170fde620ad00c69528520fdc32158838fd61e0c5ee811734021c3c156996918c650a4c415a01a2721f6c8965969a3021f6c8af59178fde3882575caeb31d76804c8b80a095d763ac1c5c7f30141))))) (q (q (q (ReplayFast.packedGroup 6 0x22c5534ccf9c4e166c7174aa79de23b5c9e581cb154b1afc39d81f90ae23e447788ed70e661adc0818f43154e3a84b90808d0096013cb1c817d1df21204a248ebf295a2a92553c1f91f1e3bc476b981303363c920fcc1f91f223bc476b97670c263c920fccf911de63cdc7c68aa71de23b5c399873b0e7a1cac0fc8559297e5f247508f43199e3ac27a1c0491ebd2a9e26e84e1154e3e22667cf910c9e1944667937f1b7a0f3422f8f88999f3e4422880852caa173a553c64f0ca2333a0fccf371f1a3bcc7c88ef11dae1ccc39d865327963d0c77c83950a3a3a840218ebf028614dc5538e33175a23840518819045a07e41008f3c9e6f3bcc7788ed70e661cec39e872b2df652fc79b8f45aece3c9279bcef11dae5bec79b8f0c9e8710f42d74f37830216bc21e8ea09de73bcc7c58f911de23b5c399873b0e7a1cac30886091e4a3e34b7d8f369de73bc476b8ef31e4a3d0cc098f0c9e873bc476b87330e761cf439581651e6f52fc79b4f4181f63afc0924f378d7e1abcb4285af00421124ade80aa9de73bc476b8ef31e6704fc77bd3cb1df13bce7c88f8b01ba3bc476b81d3108a212441694971de63e34bc680f79de23b5c07b81011df23afcbab4ef39f163e447788ed707be14dc75f8ef302023be229bc537341614ea779cf911de23b5c01c86b70d7e193c32884dd1d7e138477c8f8900960f349ff942e9de33bc47b2865305c2080c79e4ef19de23c9477b8ef30326065c75097c91f1d3bdebb68ef19e660b8c7784ef39de63bdc7aa4f3386f23dd226fc62f09bd0e561e787330e7a1ce4327872b1f1a0f54ba983949e0f1ccc35b87e09def1c4c7c54ef386fa0ddc79281951ee9137e7c88f810e661adc26f4ef1aeba3cf275fc4dd0c9e194427284ef1f1a2dc47c44b2d9e1a5bec7a44085810a193c32895332f523e2c228845f26da3e221cac3951f111ff611982f9041d1f161548f51054917be08c8f6489bf1f9c3ed820a86ff1fac3f78e8486af1ccc39599a70f55082e596835704161ff47a08f0684170dfc1ab8f4b0bde082c35b86c10e7a081c17f82f305521f1477981b928890dfe1ab8f4b0bde082c596837f040e3dfc26f8f7686ff3d0c198820b0bde3d2c2c58b2d0ffa3d4435b83570d820a9475f837f1ec606cc17a8ef69d7f3d0ccab47fd86ae082c5968f7f09be3d3a1abcebf0ca6080c7a585ef04160bcc79b8f450c9e2cb43fe8f4b0bde1b0439e8357041a511458f853c9d7f193c3298b2d0456080c7a585ef04163d1c79982f51de24f2c1708ebe9e0f2cb42f78f711e96082c26f8f069efb012402682a89ee31adc360864f27c65e241514f438bde3d2c7be8f4306ce082c596864f0ca6080c7b8822b1e8a3cdc1798f329ee3194c1018f4b0bde082c59684df1efe3c1e7b8973905ea4f2c7834f7f8d6e1b043278f4134420a8a7bec72b0d5e0d8c3e74f439e9617bc1058b2d0ca635145bb820303fa137c7a147c596ee3514105865304061f127bbcf7105e63d3a7a1cf371e860bcc7a08f329e972cb466b8f4b16c21b5c7bf8f7705561abc39587cf069a0d8c7be8c7d2a5e096ca6f4f4b965a338c7bb820b1ee63d2a7bfcb2d0c9e337466b820b0e661cac33b867b0f5633827bbcb2d04161ccc3958381069a3ddc5f98f7f0f5619dc5968cd72d9a2d827bfcb2d0c9e337466b8ce10cf6082c1c3868d0ff65cbc7c38f689eef2cb435b86c10c9e137c15193e31e823df47a14631889216da2f7cb2d0bde335c10587330e563ddc3d586771efe18c41b18b612ed231f2318c5ef165a338c59685ef19ae1d2c3698f771efe0d34399872b04161eac3d686770c9e337435b86bf0d5e194431887f919a6150465897c1197a5efcbd88c91088a168431587c708ee2534c688ca08c632cb43188fb18ff2334a318cb2d19ae1d2c36986770c9e337435f873b0d5e19442a086310c6a32c4be08cbd2f7e15c4bd88cc91922161ca2d8f99076232827c3c63b19a53dfe399872b04161eac3d683f9165a335c357864f0f9e338c7c386909eef2cb42f786af0e563dfc7bb4f87849e53645b04f7f965a17bc6708f4b1efe338a7becb2d1efa335a7bfcb2d0bde335c1b18b61330a31f27bec1fd16c13dde3e78ce31e972cb43fa8ce08bdf193c2f784df1e9517be2f7820b1ee71ccc327872b34321eaa7a8c64f0ca60914113496192c2013435b86c128fe258639e89608bdf17bc59684df1ea13d7e01c86530ca2024c081802c9ea31adc36082a31e823e1a7a5c68d1f0d3cee9de887e8bdf3d2c2f78f451e753d2e32982029e8b316c0fe8b4a9e83193c3298f398492089a2c5c58b33ce35423e2c1fd1e6d17be13f87c5041a17ba3e2c64f0ca62cb41158f4a8bdf193c741865317b6080ca0f44df84161ccc39586770f5661321abc36707720834602420b965a3b1410586c10e7a1abc39585ef0f9e0d5c7a78f7f0f8a0d0c7c3978909be0bfc78393cb2c4d384e99a8e248f8b082c1ab8f5f0bde3dfc5968ec51e9e1cac35787cf0e7a193cbae8f4304da644c5ed8b612ac608345a543578e561abc2f787cf06ae05845968ec5309a1f141958e131ee63d0479c858b0e1e3d4279cc65304021cac35787cf0f8a0ae4c7a858b1e721c340fe8f7907ea2c3a709d84d06561cac35785ef0f9e1f1413f8e130e7a1b041a1872b0d5e1f3c3e282bb0b16) (ReplayFast.packedGroup 6 0x41c07b80010ca25df4ac6873b0d7e15dc26f86b7016611ec0df87330bde105c0ab80d307a606d428f855b0bfe124446188c11062208cbe794b31e263bbc004869c8ab71ccc35b87e10bf903de00084df037e194407b958d2efa237c2ad84170bde00022adc73b0e66146439e872b297e1afc35b80b308f6156c7ca8f9711ba4e44b86455b90563e7c7d084e10ab636ea415c0d32f9e20ac462970d2f42180c7d448df8e761ccc28c86bf0d6e02cc23d8f131e1e3c4478a84e10c0618f46de40f79e2e3e6c26f8fa307a6034c39e872b0e661ceca5f86bf0d6e02cc23d81bf0ca25634bbe8fad1f66185446e882b118a124420b80f691bb034cb1840f79f663e8c7d686150c7a03da0dfc4df0c9e11449fd80850c9e11449fd865111be0ea40abc4df1e2203a4399872b08823e840c8818b1ef23b74ac68157037e3e941f988dd0f5a68d20dfcf9f0f2219dc7ca87330e761cac1bc81b50f5e3bf428f81be91bf193c22893fb08b2221678785ef08823e640c58ed902ae2214ba148dd84aa5e94ab2488587e63e7408d80212a4a1c447ab45ef8ca20ea22cbc2f52f5d137e32883ef0b2d041e26f810720e200042f78859b43e5d0a41dc20b0e661cec32793fb0a4652b441cd4a5295517be05980010d6e1afc3278f1b08fa4fec2f78085810a3e8c22c8f9a8bdf0004ac6864f27f61cec3998519035a10e41d287330d6e1f9c79e43a5800215ec6de8f3f074910e621c9724874b1b0439e8dc5074a0d641a6834319f510e621c84e109ca3bea21ccf9709de3bfa1d2c64f1b7e37046e286d30e961f1c4a694cd2d2d041e26f81070166000439986b70d7e1cec3278f2f1d7a0e9423e8f2927f6116c793958d1e565ddc28c84e10c8636f21d2c65107de3c6c1d28f2d087217ba26fc00109be1a4e1f797428bdf068474b44df8362137a2aac6512f81137e000820984125d0a1cac64f1bc619e46ee420987e63cc43868f28820f0004081c103020d06fe2749670820f5d0c03f811a81ef355c2c68dc8810b116c22f8f94800300047c78ef11dae02140818f0d030a3d12042cef1023a3b5a000c1070002137c79240019de23b5c07b8f0d2df63e3400083df1f164f2c1ca40019de23b5c07b8f0d2df63d0c75881bf039a041c0008f8b0c5a5f247c88ea1010a2094a4b93cb0d2500067788ed701ee3c34b7d81bf09063bc476b8f431d62033c7c688591df215547788ed71e863ac42f788dd041220b400081248bdf3bc476b883b0bdd0826020864f0ca623744708823105a20640948125045a0bc40048227016a08247a640f7837e041c07b862d0c563e2c06e883910763d9477897371dad20ee7c68f8b07be041c2ff8ef11dae1e5429d93cb1df215562aa870d1f2520e608385ff11bd03de7788ed727963e4407b81bf039a3be47a0883711ca1a4e7c88ef91d7e3e3408385ff0c9e190c1ca853b0f0a1e543c88f650d263e4a07bc1bf020e17fc7788ed70c6a5e347c580f701ba5f0a0dfcef11e663b5a0b8c3f50a9d041e0df86bf0e76041c7c7857702e25f7c79241719de23b5c0cd975f1d41041e0b88ef11dae1ccc395810703f35e34b54410783f206fc2b58f0d020e05c4399864f0e560084bc28ea1030206347928f7506f2521c3d585f12cde1a42083c1bf03f23bc476b864f0ca23e2c41c8f25020e15ac78681b50be206dc2f68ef9079a3ac407d8f892f9e2094418869d1075041e7788ed710723c940df86bf020d20e60df8ef11dae1afc39d86af10723e3c2bb84450336040cb8f8ea090733e2c0df81f91de23b5c2b58f0d2e8a20e441dd6231f1920e60b88ef11dae14941ef95191dee053407d85550a6e52f4bab45558c9e194426e84e92f7e3e220b8c1711e4a15540508ef11dae5d143128aa48aab05c479281bf03f215547c485ed0a9a3e34d0588391de23b5c9e58ef909d22cb46f848399f1a3bc476b80390d7e1cec32986511f1e15dc30c8a89277d15560b88f25037e07e44ff973f07da0fa47c68f931f16188c44241719de606fc7a3855903f2193c32885f1036e06c40da85ed079a3ac47868f811df23e2404380fb1e963dd41998171107220ec41888270d3a5f3c7c685551f153d2e0fc8f81036e3ac410586b70d820dec7aa82a50fe20a147a4c2fd18593d1e77980a11e7b1fcc1054ef3837e17cc0fc41bf9e0e06fa552cf8d07ea5e1a442c64f2eb506fe0df820b154a3bc476b88850fe23bcc78696fb1f1a3bc476b87950bdd3bce17e873d0e5605bc9d88d0e910b2214552857b154e251a0dfc20b07163bc476b81bf2e6e659a442c5b11f1d216677893cb1dad06fe55281f91de23b5c32797331de63e341fc94290d2252bc7b28357045a093c7aa8f4d1e7a078c0df8eb105063bdc3fec14105f21ff418f8859110906fe7788ed71ebe3c340b481bf1df2050417c97ac9de75ccc55281f91de23b5c399864f0e5614943d6956907ee0fb47c586211de63ac47af8f0d02de4f2c7c485250e661cec360873d1df2147c27494451a393bce39986b70d7e1cec059847b0bfa4f2c28f4aa5954a3e3c7798b2d1e4a3bc4bb38ed6965b07345968ea12e923cde21e97f2965b3bc476b818116593bce7788ed70e661cac6fe973705fa0284b1187ac954b2a942658aa533292a9e357971a954b1abc2bd971a83f307e47c78aa51e1a2a9c0c78ea0954f)) (q (ReplayFast.packedGroup 6 0xa7400d83c9082e00dc01e85cd095e29ac534839f0ea21294348867926c241849ae841d09c2550a14ec01b079216e45608b1f161a0e7c14e8add0afa29ec1d88a7b082e00f4252848726b50a763a886d5073e16e42c283ff0b8e29ec063847f090617ba0f5c417003616e434787812cd21bec9c28221303611c40639811289e0a8412b86b504ca59ecbfc99ad29e6077419281650e5e0af439f93d10f5a0d3429286350ae266d4a88829d03d62b74c518a2e853b2a8cc518a0e83d717243b384af15922b5c3a8859d09a1025e3f58aba80f31fd459540658a8257aa029c04d0092012c2dc82a1061a0df40e4405181ae09bcbf58853109e228c41098ff001a02a2022c38d00ca22b4b2b83b2800f011402091bd2336422c03c800700a63fc402893f9007e464c8e58097234a09bc4ca882b0caa470421b91b8812f0394caf40518082422c8de80512382039c39c4051a37a0114028919a80a7001c020908b008a466c8de977908da4704028c83b007f09241f69658800f0104845803f000e0104845804523360a648d2826f0539001e020908b000e00fe23a8ff0800f07ac020908b008a466c14c91a504fe001c0288053056a21b440f80a9007e435c0c9918d06f246b4170829c807f46f41f38417008a466c04b82150442086c020908b007e00e420d91c101ce11b404184a3078e0f2c2a180250f0658aa20dc3e7082e106cb2491b887cf0fa41f391c1083646e20f5c041211646cc0f5918d0cd63fc40c681af230519ae020908b08eb5854022919b0082422c14c91a500f21ad43568f051e060c5438991c0853b4fe48c941eb80f201048458199033a3fc48e384432c2906fe0df81d2812f01148cd809727c6464c020908b053246940f5826f01163fc20f5c0970082422c022919b236e0a6403c86ad237a266c4b581eb135a1f9caa8877b13424fcc33e91ca83d71fac1b487f3134e25c44c683632fc9025e8de8045233619a48e5804121160a6438791a480f301048458097017a0104845809701ce470403c8045233646f40f58859045107ae0f580412116025c07391c100f201ec022919b237a3c14781847530d20a720f5c0412116025c07391c100f201148cd91bd03d60a7642c8224812f01048458045233646f4782829d012e11b48e0866b10b319a441dd1cb105720ac38891a48cd746f4022919b053a3c14020908b012e3c0c23a81eb08da470411282450492469438891ca812f03240128023012a025c33598e1078d0a76020908b008a466c8de8f051e060a7414c829f08ea4694363951b0e1e472a418c17305a260ca415c041211601148cd879781ca091414c82ba8e730fa423684a48d3b4e842f4813732b6031ca0446938eda622a2f7c6792d65156e241863c8aab16dcaac85b0899766544a384ca82071ccc39d851f07d25d4a02fc15f02e1017602e805f020510e63b482c706790e96327865126d9040e0818124872b0e341d9438bb1c6048a081c83311520eca042c3d71031000600086512f8200041c58651010a040cbbe8eae820700041c580851e3619441d484410e1a3a92042c395010a00040c981811dd6040c78c439587160e54042800103023c6cba1807f0e1a3b749f28f10872b064c042438b80021a4c00086510d5e0e2c35f9a1a871700041c5974300f6021454e83951e2a05fc7724395830a065c75c438b823e431400042098ea6665a0dfc86f0569041e3fa8e0e810b021400081070d260822083c0010e66193c395958d072a0e2c0df83f3020e68d20dfd58d037e1adca8c87330d7e1cec39e872b271606cc0d781b70fc2148c21c94bf08ee082cb27883b2e7a199a1c5c001072a0e94ac687330d6e1afc39d86511e7e18bc3f3820b0aaa54641d4938b2a5614641c543a5ab1a1cec35f97df0d5e1cac3e685550e661adc35f873b2a3206fc0db81b30fce0e94291820b071711dc1c544df8e1a5cba248c7eb19a10e96399873b0c9e508c0d9851c872b1a4c000438b8c9e0dfc3f594751f5a3edc3c886791d1506fe75a870d1d65041eab487ac81ef0c24762409d895e1362042c001020e021404e84df0411027678480b30e661adc35f86510e563a5c9ca818f2b1a3cb47958f1b27165cdc794847b1e4e5f0478f87af08b23cc43cb8394810b041c05980010d6e1afc32880f710b2563478d938b08f61a7404e97c1279606fc2ff862f087202141d241bf9e0e082c399872b2e6e1eb47b4838a813b00040598859271606fc34e86bf1e361adc23d803d0e661cec39e87390e5612442ad862f0bde027403697428ab7000478d958d1056061c7548ea50ab63ab2415c0011e36563476e8ee91dc2156e22c855a8bdf17bc42c8f1b2b1a0dec0da85ef0e66193c39583790f5a1a34bb78f69030e02847548ea50c123ab234ed38b2b1a1ccc39d8519036a147a2f7c5ef0312061c74e45ef9d2a063476744919d46061c76c41bf8002216478d8f1101661adc35f847b1e1e11640df84912e85156e27086090749124678786bf00023c6c35b847b1e225634789803d0e661cec39e87390e5601b404e8491036a146478b84e10749124630481b51e2d06fe787958d1e261ccc39d864f0ca25f049e58f190a3e3bbc2748dbf0cf237020abc583199d03de05980010d6e1afc32784df01ee4feca1185f708f903de000810709be03dc4428f9481ef) (q (ReplayFast.packedGroup 6 0x2394ca88117143a1324acf8aac91cb01cc038806f00ea014c48588eb11961d1c08b99fe91bf2c145698751073e12c4485858511bb23ac46595fe8ccf199c2cf88c08ccf01e42d387f30ccd2316c858078918300e401e88c111870e7c6c848c1807200dc4c980a7022e3f8a456c39f03fa4a5a451cb25110b1fbc03c486f899a4a6a20dc5db0ae10ad63ea82b5083521b6132822130212166b93939290a719f4580484f8d062b2204bc097089920ee3239498904307f4b654533a20a405c0c391d880f301e49ef853290375c642af47e7a20e63ec8ed478d8b421a62299c0790a661a764d58a9f022e2c343aa8039007601cc0fe98db27aa296ca848afb0b2a446c2d48add0d1e0d8c517468f86b605bcbac466b807200dc01d8fe304de446a299c9ab16622a7c1af81170eaa01c4037807300ea581c4a6894b299a21d458781fd2a5e0bb433b866b057e59a44fe41eb873e029c81a4097880a12a203cc09703d628bc160853300f22cac54f834d0e8e2c3408b89ab0dae66c4ccb98e7163d14ce0f580732bf90a767eb90fd030243920f5c09700e2006c03a95ed03d62a5c50589df0f760b1ccf18557150e54ecaa385f314fe51bc2dc85fb150614bc54983c914ba12dc1d8878d268d07ae0f5829d33c6028214ec1eb33c60bf20f5d5ed00e201d42ff85570d1e1a7414e87e711fa27740f58e2b13dd07ae2e084af0a6607aa3f3c4af0a6657b450385c128de28840f5d7dd03d50a7614e953b141d0a76af688fd05391a762fd95468d1f57b44f9807100de005c00d807300ea551c9ec946f0ef64f8458983c902722ad429385fb14de0ec495f91bb05fe4d1a14ed53b13c507ae4f588fd1439025e04b9609012e57b413286ff00e201bc039807528de1f949f0945e812f2a7c595809724060d3413296c7166226ac08b85a12ab6252c46584c92b3e2b0204bcb2b153e01c401c807300ea27f4197831d012e2b042a9852b022e44fa04bc9fd16562a7c18e82bf00e601c4197874704ca00e404b811722860a742bd81eb007200dc7ea8347227a06c434e429d807200dc08b8fd5053a45040d2913c812f27f45958a9f063a0afc0398071065e1d1c13285b90d1e15ec04b8039006e045c7ea87e703d70d341b181eb16611f9e1a3913d035a1a760cc90fa8d1f2a7c1329959053a2b741a3811702ca625a14ec03906c62cc408b85a12281025e4fe8b2b153e0c7415f807300e20cbc3a380750af6025c1a683631662045c0f5c9ab0db6196204bd5630e6e1cfc28e97cb070501e64fe8a9f165623f451740538b721a3c029808300f22a7c04b807900a6020c0f5829d1506172453f45c3818e1c0415282a10d8a0884be8441d8c8e245c42d9514853b031c00d85b92b3215f424183c92cd2088433b98110542095c13282ab14fe282c4be85c305820d3c37286d1150e1c54cd69931124907ae04b80c700f2014c04185b92f465e9409b959f289a4ee40b2882128221a741d68a0b15260a744be82c1064a0d4412d830d0676081c40d409780f2014c04180972cca16e4029808300361f9c09b81eb28220f1c2f7841c8fcf025c03c8053010629742e68a7e812f01e402980830b721a3c54f407980a6020c00d85b90d1e5e8cbd28097026e01e40f587e70aae17bc1e3941108ea29ec57d85bd15b911d623a8ac30b8a29823f3c5b9026e07acacf81dd038a1f9c0be482b8ea2550a410d59f02f91f9e2a0801b282210741e34739814e0d6c08b98a8883b1a5cb34407980a6020c04b959f0b725e8cbd280c7277201e434e817c80f3025c2dc80c7277201e402980832b3e5e8cbd2841c89471f6c7ec441d818e1c04255970702f901e604b878300a6020cacf81370b725e8cbd28079018e6184a2693b90d220a7419283110e5e1e0c3d5429d8aae656c0be40798b72014c041809703d604dc00d868f09465b0c2a086972cd20f1ccfb9589053a01e42e5841c853b0a7456e44a38b7207ac09b801b0aae17bc1e384a28bdf59a411087a70619128e3c181370b72148c39f947688eb16fc2e58a6283d71e0c09b851d32661cfc18b409780a6020c0f58097003616e4347847514b629242e485cd147e28c42be80c7079259a4110867730220a8412b8265055625dc21b8a0288eb014c04181eb012e006c2dc868f08ea606c1e282b50d22128c2f7866b0b9a19e4535466b8cf22c7a2f7c039007a17bc53d8b1f15ba17041d88afb22da4d742d284cf26e117be01b803d0b8617345308a630812169422686df0839128e58785cd14d111d60298083003616e420298612fa2153c3c0966904421a5ca7983250e5e1eb204bc01b0b721a3c51d8aad012e59a4110981b0cee6044063825704ca0a844c08a0f055610dea97834f29b9025e00d85b9012e1014be84097958200dc01e82b514be2a8c2e284091552169422686df012d01e603c8b30883b1fac539441b9546173453042b5856a17242e38a7a856b1074560429d8fd62b5a0f5c0530106006c01e85b90d1e07ac1e4829d08360ad406399d907f610dc2e48ac9159e0e7c3488679268510de2dc847f09062a8c5568ab10b0a0e7c36a87510bdd0ad620d85b90d1e014c04181eb053a0ad4551841d8b96297a20dc5b900a6020c0f5801b079215f415a8aad073e2ac45568a5f082e00f4252869107cf121cc5b42b58b721a3c029808303d6) (ReplayFast.packedGroup 6 0x5424a9484a50cae00f437a866b147e2b3c1cf83e68cd712c42ef87710cae54243ab807300ea1a443d4905d0a4a57642dc931914765f8452746578bbe13e4038806f00e601d4b6f8b0e8bbf195c27c807300e201bc03a8b0f0cd6292434b8b0500a6270c01b82bb1326177c15680a7160219f4820466b8cae13e4039807100de01d458796af1592014c4e180390b562a3415d89930b12045c15691368caf13e4029806f007201cc03a86ab13a22724b5789bd0d2e195c4d885ab136e0aec4b38589022e19ac89b465780a613e44e896af137a26dc34186cb007200f432b996d073e061c8b346ab8d5613e459596af15a62a5c2c4807300ea1a5c029806f007600f415d899f055a07ac52985ab13024ba432a927c83d700dc01e81ea8d5713e44b4897d0d562a7a4bed3a9069a1a0cb66897c8d5725a451a896912fa1b543df89690c8e09643558a0b0dd20d542f1496992d200e401e807300ea1a5c341899b130a26824cdc4f90072213c2d5811713362b724b4c969073e00e401e807300ea1a5c34189a1822e459a4b4d92900e601d434b96af007225a451d8aa30d06045c2d5899b8b1245fa4b4c07500e2154c03986970a5625a46a3958892d300e44b4868322f51aae27c8a9f2d5e2a0a2f1c7b90d55177e0298019003601d42f186f70ef256842ef83c52b15261627c8a5b073e2a7a4c0c039006e410489d81a125f9107636b841c92ef1624ca2481186aa07f440896a29183045c1ad8fd689f31fac02987ef0fe613e44e689c9137e54244e18967136e4f544d844f980a601bc03988c105761fac4d287eb09f21fbc59282ad0fd600e401b81dd29a627dc1b68971a25a40cc0c9922291832304029806f00e60aea460c7f30fde25c43f987ef007200f44cf899313165424365875312fa25dc08b859f073e230489785a70e1e1c4ca70898492e300e401d82ad12e22b8c0fe910d022e2a1a4b8c039007625c458281fd221a045c54b4971aa1225c40fe8039006e2a345248117014e3f4a4b8c039006e00ec80f910d014e25a608b8a3492ab6054b5f48df822e1322462c2bf107522169b187ac8ccf62fca164053910a014a15ad6ff06c901e63b488de80a70ad403c817b00f2199c58482b5134a014c0fe835b1012295c20480390076045c88980371f9e663403880172c3e43744fb96ff0302432c87a82f506f2443a03cc667134a2c240fe805300f200e401b803b15ae045c2c4911b1f9e444c2d887db223a18b4317911721ea1c340c0952f2d6a5792333c2b504ca01e4038806f00e601d41b196c7287223144f589930cce2b2c2d387f315c5199e029875500f21da4333875706c61f3c36f8a492ac60af4a2881650f6e12c4c3688eb12620d6cce148c5856a199c3ab83630f9e1b7c0298079007200dc01e88c5073e25544cd811722923f6c0cc81dd2201255602983630cce1d5c3e786df118a4f5402948c5807200ec9d38976856b014c03c87b7056a287451586470ea225bc0fe88c513ae1da415f835b022e4f541768a0310e6213c45784b114250ad602982b5022e269401c803b06ca66345844947826e0c3215ac2b5128e23144b44947856a014c46289eb0ea2045c9ea868f13b2213c4f348c58cce1d5c0388017002a006c03980752bd6533c3489385118a17bc39f85093036153ccd6894902f911d625884a6856b251c03c82f100a6199c01c8017002a006416982b5134a1d5c3e8899b0b4e05f44c2811706a205bc87242b5856a0c64163805308ea223443a8755069e583a23ad9bb00f10ad603c86e506d21da44b882b50fba255c9cc96a2856b199c3ab87cf0dbe1acc35786ad0fa21ef403c8071003601cc03a85b908ea2554bcd87730d221ec42a786350b4e11dc15a49558cce1d5c3e786af0f7a01c400b801b00ea1d043d684c312aa153a23ac5b90cce01e403780750eea20743a087ad0a8213fc255847708e925c603c8369069e5a8c447885f131a2c224a3c07906d2251c4c9825b0fe60d941a680530cce01c4037807300ea2b8ca848a493196167c56585a71181251e1a6866700f2251c4c08971134a54244cdc7f3131525c603c836912e1263612d97690e1e54524c0c36912ee25c612d980f2ed21c3c447896b90be54524a3c07906d2014c1cf8039007a045c8aa48e5ab9653149c948df84b65eca27cc7eb0fe62bd2029ca8d00f2014c4ef86670fd61fcc54d8a872a1225f451a80a7006e00ec0fe96cb20460d8c1b48a0a80a7199c03c807100de01cc03a8053151a221454d87570fe62a1caf594cf00ca14944be86770d2229fca9793850bde1d9c47f83ad024222ac27c48c5acd208843d3963a8ccf199c442c7eb00f1199e3338885133d199e03c86673131228e3b497b2909f1b7c01b803d1189199e33380790f6e00dc01e884f151a2c14524875d0dbe228c1b18a1d32a22b24462c4090b521132451c667109e29249d488c51609213e4428039006e00ec54b8a530ea207f4427834d06c6289408b868f2eb23f3c569818f0b52446a427c35b152e00e401d93a48ccf213c333888527aa267a333c8a3109e199c0388073160a27ac1978993063a00e401b80a7022e3f52333c667109f221454b466780e601c4037807500a6199c46f8039007a23945648117073e213c34b916691cb167c03c875d00e601c4037807500a61edc48588eb1196)))) (q (q (ReplayFast.packedGroup 6 0x4f4a05bc0151259014e0298e670b1a3692029c5a300a5003641388a9016e00341d940f7802a0c24123815301ee01340e389a10446089ca0187732d2204e428a850f0e8251c4169868904ca57424d0c0f70612054c123802703da0c2c09c850f0e810c9e193963a906b048c41a836e933f1d8437383b10cfa266e331890f921e11824c9c0150e6a1ea49f882552b51262e18695e90621261606387012ae9260600a87010efe0f0c33a99d908220874a20951f0266148a4b7d6eb2c2925a6018802f1f99255604993d6910f08cc17c831f110e04a2437c28505064af2429d0b521560a0485d42758da2096415682748567028c159827289ff38640fe87530dae0b0412d834f09fe54bcccb884f91fe1c6648493bd10c60cec0c3827a89ff13fc1a7825b058238640fe87530dae389438c95cb10a60bb4427833b111e217c0d0827a90a71b5c1a7825b03fa21dc42f870f04e9213e71287192b960d3c16081fd0ea6062c1764719869e096c16081fd0ea61b5c4a6894b128a217c43a93bd04f60bb40c3833a89ff0dc43de8677069e38640fe86d70eae533c658871909fe1dcc33c8e1e89ff0b043dd87530c8e082c43f87a90e824ef425694e3115e30d43b6876f1c3e37ec37d84ff0cd91c6633b94cf19620d3c1608e1903fa1b5c39b871910fe567461a4719802a19dc1a7825b066238640fe86d70e6e0af439783710cf2387c43f87ab0f52533c37d866f0cda4ef419683eb043a0cec9f682d302ca076405e810b0381195e32b86df0b4a213c7124657859e195c38c484f8ff2384238cc57b1c4a572c4a688b51ae21cfc37a8e11285636e40bd99ca8deb1fe471246579ae2169c3e58e111c32080c1ad80a703fa123c81097f3250d177e15f831d03d513e6012802902f9136e073966289a7034406b8fc6899f005439b873f2c7221f401644c780665832231c14302491136247848719fd10863ab86770cf21ea43b983b885cb136c38c84d280eb0054041947b04a61eaa039c0150096530a038c5092e1600a41e4406f85ea5e0a029c58f1b0d00ee3a68587280e612201cc0392236131c88c4039899e21ba01bd61930be0e1200dcfbf032641ea00cc28b2435005e85b92e305164ab200ac039002e014c00c8015139a26c400d803a802b005403787f5006d01be038946f00e601d43484037802a1fe401b801b133e195c5824037807201c452996df14850066038946f0072177c00c801b162619e4582401b806e01c200cca4f0cf2292200ac95500ea006c038946f078e00640398053044a005403780c9002e29cc58b8b090d2219e4c948abb07624b0485f828b269500f63a782e4806f25540378037007a01d4aec96f90d5a1aecb44844d0c5a12a2172c3531da100e601c8955002e29cc03887f90fea298cb6f8a6e807301c400b8053007227343fc87f5137e5b7c4e4403b8fea272201cc071002e00e44d287f90fea262cb6f899e807300e4037805300e60aec03a8955082e129403880150192006cad083c7090e00ec172846325ea117c976403b806e00ec7e290a504de42c201cc4870b7201bc0298073057601d44aa8417094a00f401c82e50842118c973806f00ea255420b84a500e2005c20f92f30bce17cc2d6446380760a14137928e884301c400b89a50ff2179c4c542e5806e40e41429058807301bc029807305761bd41fe807512aa105c25280150192005c01c8037007600f485e8fc5214a420c27c90b108c6108413782e305ca22e4af089a489f300dc01e90bd083e3f12038c01709f22cc4038896e88931b14224407189f2005c5988a9f109e16740388a5a909f13e44aa8a7b109e253454f88b5002e2cc4366807114b6121cc7c8b0c80e313e400b8b310fea2cac427894d10be255453d805313a201c40378037007a01cc03a8b0f12d22b7420485a5089a1ab442989ab12fb0ab4c10496989f2005c59887b500a627442009a091355213e27c8a9f1356005c27c8b31109e572a4aac4f9325a005c598896912aa25be3fc8afa92d313e402989d1055a26aa4aac01709f264b4598805313a201c40378037007a01cc03a895514b6125422789ab0af60d7412c95cb302e2c3a4aad92d002e13e4598805313a226ac4aa86d88ac712dc2b14967ad4607f479d485389f20d74b7c89aa909f005c27c85a116611a763ab87710d391bbe37786210c4a440a377d16f0c4e4412355c71322951a763e786ad0fc11a5e0c9817f1ff119ae12e86ee8bbf1a0c42941eb8ea6579a00bc66b0bbe1dc43ab87bf03d61ef40388017003201cc03a95d928de1f8434886b7299e1ea416992570a9d19ae0f5807100ea155c2ef87bf007200ec3358a1d142e282c512952d12dd19ae335869d03d61a5a34ecb05152e267c56993d5109e294a335c1eb0cd61a5e3fd98c88cd72c1454b899f0ea6045c347465780a601bc01d8073055a07f415d92808bbf13e42ef8b2b03d61fec57d45df89f21a721f3c20d15dd07ae32b85df2a1213e4037801b00e601d40f58a9f146a1dc4a94946f14ba129454983c70d22121c33c905d26ce0ec453f41eb8cae177ca8484f900a601bc03983e713a2296c4d582bb055a07aa1f3c6570bbe54243ab805300e601d4b5787712a5251bc34887a90a4a57642dc866b07ce26c498c89bc8cd728c498c8a6087cf01cc03a85df2d5e1dc4a37869100de) (q (ReplayFast.packedGroup 6 0x178453898ed1571000e103800300ae0164019803105e20c94107963b10aa0af43a98883063e0baa32ec9cb0cba16e42f38b2f0eca1b2c32d88ff12a6234c4a197e728660dac4fa8207123a28a232ec65d2dbe2cba32ec9cb0066197455c85410ea6258cbbd89f492c70c9409b95068cbb272c32e8ad50b92258c4ad94cd006a4e4c4d14963805e00c44a1836b06da077451489f505920ca4a6993ad023e54947f2465dad862ae42c38b2f318607742ed8a292b4e19741b598d314e119764ac88cb12b653340198035006254ac54c872d095a1cd43a884d72b2e19722c3c5d92bb109de01a80310da61d2c57d8907119e267451c82770b0e258c292854109ae12b42578c771541258e369874b15f6241c46788f7129625942c388ff11a6258c24e81dd0c8925962bd957c92c720244b189b50f624fc4348824912ca26ecb618d21137263b44d949658f6219dc9f8888912ca2794b618d2113c263b44ed49658eee1eb439794f292c7202403589630d225f9c3d8832512c928f615f82ea936b0cb41958a9b1586191213bc6d315f6242443189b504ee25ea51cc6d315f623dc4a58a390af6573a51cc6d315f6241c467874b03ba28cc2c38a391479161e2c38b129473168401a80311c2a02742928a390bab175431f499d933a4f7c3f58a58933b202433c93df0da62bec47f88d30fd61b8c1af899d15b65b0c55f876b31da198c53c83ad316526763698afb11ee252c2c78a68933320242c28b230da62bec484887b10c61d2c4cc899c86a700cc0188353334926662c28b23005e00cc018835d04f60bb412c82bf138e27c4af689178fd62ca22c2c02f006600d42c28b03122e29449d4834d06c626749c98a230dae242412d9976922f1614581899d27aa2a522c2c91713322b1c4cc8a470eae2a2c1ff802f006a16143aa8b13119a231c45a88e708521b2436e87cf06c662d44b64a47aa12291a4ccd50913321b5436b89749333245c0178033133229344c18a0f12f529364cc8917149a4f545404a4d805e00d4b0088b311ee196a4ccc9172a121d5c51e897513321f44519857b0cb61d44a9f8b12933300c41b1868f1401245ea8487570062169cb5799b50fa21b241a683631332245c5008a4d148d26660198031132225b43a982c132ea2c7a48bc031122e26645858a4d8cf20b0410449178dd61edc32480331332096c9cb885d10b623dc9de891707fa196c53382c1317e635a32dc033006a19e432d499994364f54504480980662c1458a8b0f159a2cc457385a7163a2c443ab9509149a1f441a68aff152220244cc4b1d96561fbc58e4b3196561fcc58e4b2b961e2b345958b11165b1dc4bec4b2b961e2b345828b152d5e1fec5734b25891e1092587cb0f0b122a4258fc033006a1d4c32f4b0f961e0d6c4cc4b178e4a0cea587cb0f13321b5c57f4b0f961e1d545484b0f805e00c458781a9107e232c5488b1389626362587c16502de0ee45828b15005e00cc0188363068a0d1c15e899904ae0bb4586d4ed04f52c26465887531b21c941764b05960a1fe45734b058fea1fac58896df16392c06017803530f92bee01980350e96197a13bc02f006609da45dc76b07621bb42e38401096e22ec2304af58286052486a4015802a51f24b0c01512c114f600a853c95db0054a6d48d9802a2362571c015341d03be00a80ee95bb0054cfd4ad7802a5bba569c0152dcd0b3600a82cc959f00549df4acb802a6162564c0152dd92b0e00a93dc95830054bcc4479802a11e255dc015279d2ad600a9728956300549c44aad802a4ed2554c0152bb92a9600a962a95470054a8f4a9f802a553a54dc0152ad52a5e00a952095270054a5d4a8d802a5102544c01528692a1e00a9386950700549f64a7f802a4fa2016c0150059020e00a808294c71bcc51a4271841a298a136c27104da3eea53dc27104da4092539d2d325a211648564a6f87a20112535da0506da0dac63c4a698e96522a531caef2862634a530c6470ea60afc4974a5f83ae53fa52ec4bf09720f3252dc01507ea51b252bc1410245294e3ba99a894071b5c50149fd8dd227f2527c7b915d91a3e3a9868e9023096c408403d858200f2083c2fd020d1ff611987fc94931facc8b4a438b8e34e219ec767067928fe36a98f8947717fca534a358ece3522518c7b9340528be3a9996a94571d349c64a258b426792104c6d7041126b62ca89ac930317dc4c04a218f8656ba21bc25b086d0b9e1a782e689bf120c26f4a1d8bd239f250bc4052e81284e3a899fe88e31c042384a0f8daa6312505c3671c6d277e3aa89de93b30d3c4ec439587a20e52038c3eb00e115f62f8857c90fb12ec43e4a07819a67aa003c043000d085615b821505411c16368870489a31d442684a038e925af24ffc7bb310927f636896ba93ef1ed4a5b49f38f72576a4f7c76532f127ae2c698a6891b1b9c24649e78b12677a4f1c7531819277e160919893bb1d54b0749d98ea65d623c4c7b90f11275e3a496aa93a31624c5e49cd8b42563a4e4c01507f2094ca4649c3847a5cc24dfc13d01f213bc0069770937b092c1c049b7aa262f7ccc68e8693631aa435387b909622bb4cc049ad8eaa58724d5c7eb15f1269e3f780a0934b1fe459a49a18d5a1acc23d492d809e012c25c96f28c2b1854931452192165ad4a4f4515802a0b34290450f802a) (ReplayFast.packedGroup 6 0x4e72377c25b1206223c19c452185921d5c54b96c687171d5c9d842a98a42565c98c400f91da23c4a3589fe801708c40078825016a0024005838a84cf1be4bff83bf018e0aa41338263059a00b409883168dd70dacb0946a387fe16342ae433782de0cda350c2b90a1e198e3ab951d0f5a27241c1433792ba224419b87250cc519a66a0952f16e5198e40d83390e3e1a8a32fc8c710e61d5408b89df2d4e1352208d7b729464f1428c43bd86c64ea2077c5b92cd616f42df85bb0b7203bc2088e471bce0ef419287fb1d190ef60ac83b904ba3a0c16081370f062c8422e873f0a460ef416680c5039605941a8833b111e217c5ed82ad2a29197605f81d90391104607784110b7e16f42dc85ff295a1e040ac8d0902de09742ac83510b06056468482c114fa082c2ff833b112221043fc8ded0cba07340d381171b7119763de813702b268540e284f902fa0b3425e811108ba1d5ccb244718ff637aa208c0ef0b7e16ec2dc8471176e16e43c085bb0b7e11c420882ad0ff21fec7268e4b064a547433b8669123a390421b8d268cb762ec9dd80c50599170ed0a82cc8aff4ebcbd54411b20e1be4bff824908221e04c72857f080a285c23b83f7010604b42ac98bb03aa0b3416484f9038915fe2388dfb0bfe11c46bf857f320e1be4bff82490cee10447c1878131ca12c432d80bf2cb611dc20682cd3176020c34485c28cb7120423f8a8d07ee04c4c1684aa8b87685c4158e4088e31e0437c98e50b8503be2de85bf0b7616e407787810cb61be4c7284711882170e94583c3026e087c2088aa30a4511c63c086f931ca59a49c28221289a0efc2e180c7302211c423e826715760b34c5d465b8b7a16fc2ff94ad14fa309c09b938504421bec18b83c1059a030ccb940ef98c2391c59080ef1bcd17663a296990f311616aa4816f3005135e7f097f30ddd0d4e0ec81d501050bee720980706c653343418e4b0eae1f3c36f8d7f03fa578c6fd427b805e00cc01a803122363f3c220911484ef20240018585069a09dc13d8af313461b441a982fb13e90d4e01a802f006600c41928777059224749fc83112796446c7e79115088216da17dc9a300661fcc59793df2df2272c37e827504b20834538885d10b6631ca138ad515de64bc55c427b8d9a1fe40178033006226243a795cb129a252c4a7885f10ea210413d82ed0352095c15e8165288909de4048585069a0bec13b83530e9e1b34ae7894b09ae28221a9c8090b0a0bec13b834d0e9e0d4c43a894b3275167636695ce84ef0d34017803300622bcc51482c10b3a06a441f887504ee0bb22cec1650b3a05bc55c96c515a9167616087bb0c921dac54c8587935a1d542c342fb8b0a167417d85d886a71d3c1a945d995e6176450a42fb901216142ce82fb14362c1c2ecc74f0db225441a9459d94821fe452a4585869a0d8c2ce85d9069a00cc5428a3312f6282412d939710c222dc2c245d9806600d42ec8a0112da1d5426b93c88bb300cc01a80310eaa0b0426b82ed10f2233c17288b3107e00bc01a80310356196c4c485d912e9196e018802f107e06ac01980352792189452045d98c4610922cec7572a7a00bc01980310b3a17644bd8a090da2096c0b7827b314206a22ecc02f006600d401884b10eaa136426b88d1107e217443d82ed05820afc4b689d5035609cc0e682ab29a5167601780331306284454086d104b61d5413d84d710b9161e25798cc85f70becb588585805e00d459244eb9082241a26bc03300622c22214c94b0f8d0bee365865a83b71d448e2405583ae076c0414003901216140018055160d083e0ee85e52ada083c32142eb855653c213bc7551531015602a80030fd65b7c5854271aa96135a107c4990a1d016e3bb83250f5a1cbc3d881dd29a662ec55d864280b3149418c87b080af0db41384055901216145918055156664a448b4055901201545368a950b0a2c8c02c8b2900ae2334463891111ce2bbcc808ad10bb2551c4e3820d2cd627c202bc74d006a00c402b40598b0a1fac59140578b42027202ac8090b0a2c8c48b80058dfa51a2001c8090b0a000c36a805516461d2c57d8907119e001413b8a94800b1b542c28b2315f6241c46788b711fe234c3a585ff005e00d454a859d08522c04350800480ab000c404820f0daa2bec47b894b0db1001602a805700b6016401a80311c2a136429d871d11c2001433c866284ef00d4018859d0139083e2c2820f0eca1dac59798531571083e2c2827713ea083c3a88a98841f1b5401980350cbe241c46782eb041e2a62175ca990daa00d4019865f005e283c56a82eb165e176c47f88d3121221ec2c387b10cee24ac1d689350dd6241c4678953006a00c417d89410fba2ae427084eb09ad161e0198031063228f2175c03327be5dec4e542778b0a00bc0198a99141e578c3a88ad511fe241c46988cf041e09dc2c38b2e84ef0c943d886770eee1eb439786eb0cca081ca79420f806a00c4292854109ae12bc55c4003901216144cc827714aa197413f93df165e1d94365865b11fe2424469887b2866083c175800313e90bae32e93df165e19e4365865b11fe234c49587652866242443d8953299a1bac3db864905f61f741d6803300621d4c15f891b05d613ac18c8ab90a82250217dc03300620bec179875305d5083e2c2865d0d96196c47f88d330c2))) (q (ReplayFast.packedGroup 6 0xd343f9816f178a0b04a84806517062ebc5d0858d3146257e3b385c913612546350893517a61d5c12f877917aa265ca6796ad0fe62f142d381dd0bb6236432094d3128760acb2e49358ef21fac5ea46a18ef21a845ea490f8ef22f5448787eb17a5243e4878bd104be265c3bb832506c60a1a48bc95f228d243e3bc8bd5121e1fc45e2490f8ef22f5448783630fd22f4a487c25f0592512c1a286b502ca243c5e983bd0fa62e845c1857b0b4e045c5dd986d11d6056446584c9175d243e3bc87e917a92156bbc81c0909f178431f425f8ef22f5412f86a18fde2f4225aca4f11d5097e3bc8bd50fe62f140ee877917aa1fac5e987f3178a54245c187570dca265c25a825f0d42169c5dd85cb0b922e4c5d788058eea150410787ac8d432e842dc877917aa18fcb1195ee84bf54245c1875717421a845b7877917aa2d643b487dd132226542cf955d1776169c3e88f85069a1d5408b825e8d431de45ea8b590ed20d8c5d094392aba169c5dd44b58ef22f543f58bd30fe62f14a848b830d9e1d5c5ac8769132e0da43ed836d16de2d0c1b18ac927622e841c28bbb057a1cdc2cf87550d4212c44d883ff2b0627bc5e744b383de1b1a12fc2bf0ed21edc4ac895710ea24c49cc82e905da12cc25a94170636097c13088048ef321545a1953b175e213c3bc85f317751de642a8b430ef2678c5e24779909e1de42fd8b928ef321545a193df17a214bc9ec8779179e122c45d485590aa2d6442785b90bce17e42f985fb178a2ebc5dd8b930f1e51bc5e7478f8ede08341d8878f15dd21563be87e10dfa2e4ca378bcf109e21545e885e732525f645e28baf1776122c29788ba90ab1df44278325121e081c187830d0e5e533c42a825328f1243e3be87e10dfa2e4c370946f179e213c2dc96df32525f645e28baf1776122c1d88aef0802243a427c84f2cd62d62427c84f2bb22f42427c84f16de23f45d048dd84ba0dac19c484f8faa03bc5e987f9178a179caec87f517a120062f88ad68ebf39cc33b80ef1a7a2f3412d82c1069e1b5c0fe952f109e082233dc1f51001198e33c952e8caf0d6c5bb45df85a205cc1a245d9a65e45cc171929886e3688c5c442fba1fe06647ec4269833e403a077c2fb01de195c3df826917860d8c70387572a6a4f546c542d785ae088a143c663070109a614382fb0f7e03bc5d481fd06c61d5ca9a8d712e02023c134428785f6191c1b180ef0eae1f3c35a96c70d921f442bd95350cae1efc25883710b5e58841c581dd2e020d1c39b8383040605949d1832b12a2088c5c48b4b07fe0e7c08b86e9126a45541439124826b1dcca66952f026a57121b8c0ef06c65c04101945102ca12c417d87530eae1f442bd95350cae1efc2d7895117120e7c46e986c85f70d8c07787570f9e1ad4a9a86570f7e397c5ea8d9d0f720ffc70c962106b6045c0538ecd13d627f40b2945118b504d609a82d7848e09243d54135ae02088a077c6570f7e0d8c4a180ef122e397a077c9430f7e03bc15f81351d0e0c743b187bf06c60d6c70c81171cde3b34b9b8f6084d3080cb65413592861b5c0fe80ef0f7204d4258826905ae682c18e87630d06176216bc943026a1efc3dc80ef096209a4ada84b103fa1d4c32382bf0f721efca89835b05da082443b88730cee239c45799150ede1db46f582fb2bea3a32134c7bf077a612c32389d710e60d6c2ef4135928603bc15f87bf1c460c741b88a2e81df250c3df80ef096e12c470c81fd04d232c409a8dfa81df1efc0778e1901de1efc65889430f7e0d8c9018c3506b60dc4b6642698f7e0d8c1de8d7119625b1c1ad80a704d2023c101902081df250ca2a87bf06c603bc66b82d7077a4f5464842d799ae07f467087550f7215ec10587bd19a6682c16b8cdd0cf6324436f835b2e96328420293ef144209a4ca582030a9a4a2233dc39f2a82578a077c94306c61efca2a960b2d8e09a4101816512a2258cada87b90af666ac4db9a0b05ae03bc2af88ed299a1a0ca9742d78dae07f432387550ebe19ecc8685d911fe241c45788cf05ad258e7439a0b33560d6c08b914d026a15324a8c7bf06c60ef4cd593a71b3a0d6c08b80a713d5250e32b87bf17aa2f7c5e186470f721fec5e683bd17122ea425881171426231c47389d730da2d840b2960a926b1ee4c2849179cd20d6c341952f121221ec2ef96cd30b9195e1b194390f7e16a448b8d711752195c49a8c348caf1efc1b182652ac6195ca2e493586b63864b5f96cd10ba19dc33c837110ea387c3ab8773299e1eac6588319057e07aa48bc5a90f7e245c6ce8117122e16a42d387bf06c624d47398e870eae1f3c5ea86b5091e029c1ad96211fae5fcc8a549358b4e674248bc5a90f7e082c1b187bd022e245c5c496c90e5e1cdc1679651331d245e1cf93d50f7e169c5e681170b52082c1b187bd091e24ac3ab89170e6e4e8cb28914922c25fcc7ed818d02f643a2495c7fb17bd245e1b196c891c350342b048d3814e045c2cf8fe290ab1dc4a37956f0f5501fe03f95b2907f0594d03403d86ce00f210dd7d10d8a2a3410d981085b70b6c16c82dd22a10b6e88e82db2519206e160883a8ddf0da469d42678442099a1f9c16f0ddd0e461f98391074d202601780d7103114de0a183d509d214da3a5c2f503a6524c52b4463828614eca5e84628e8b160cc04471d943a) (q (ReplayFast.packedGroup 6 0x1ab4b7c8381064a276c49a89bd2a6a00dc153826c876f5bdc25542a78eae54d401b89bd0f9e1ab4b7c8381064a183c2f68a28824f276c19889d7126a01ec1fa83eb10fe049c2b38a29045e183c136d28704de413a093c9db0662275c49a83b7024e15e451481af04da08be30792d2824f15ac0db826d20624674951912b215a47a453980cd05fe04f415340738eae1f3c35696f906620e0419289d707160cb41958319070a26f4a9a80370d6601cc03d887f024e0e2c3ab87cf0d5a5be41988381064a275c039807b13b626f4a9a80370fa25f8c2b3965b1452182c307932a824f0f3c4ed9767076e049c0db81af0af1049e19889d7126a09b493c9031233a4a8c96a912b215a282401980cd008603e40a1822f05fe149c09343b7836a06b42bc40738eae1f3c35696f907020c944ed8935070a5d9c196832b137a54d401b878507560764287887f00e6013caeb83b7009209b21dbd2d1233a4a8c96a912b259e4b6c2748661076d29161b48be687171d5ca9a838a948311f424096f7333d09b61368285147a46441378fea947b1fcc5f9426d84da428c1378fc09473031c29c4a338e1e4bd2514c93513b65bd2510c32d0656143c50ed7a52f4605f4b7849bd840a0cac4de45e386aa178a50dca11142a0ec465a83691c75285664c83691bb5284666683691cf128264fa8a09141f2ea427f8d1894130da4500c7f31a1d27d66368ca905ce2d424f8c775326e1ea24f7c6b50d5a3df24f0c7572bd61ddc19294cf2ae20a1c025890e93b70d3c49a495196720db45a64935926a25424ebc9d71a7a334c1b38c5493af275c5fd836d18e5275e1b5836917d52486490932f0c2648fa490c60f0c4e491233ac77331ca19d433783ed0a1d21fe1148a830ee61a24b95866c8e33096c1a781fd10fe54bc38c820891771ddc192828686074fe410282b705450b3e1678b63124203bc1b1943906da2ceca28817b0b5d0b3e5c0828d169e57ac29282cf17121fcc5c042cf851a2d3ca3796f9170a1bf45bc848b325664a45bf88bb16f90a361b4836713b504d61468957273204d4b518b8105820b3c9cc96a31cea2dfcc0c89e0859f0d34ce78b3b27be278209ac28d12b653343ab82cf057a0afc490813518d20c0ca674135a99a1d5c1b1878f2ac61f3c3568c89026a198c645492196c61e3c5a742cf859e27bc5c042cf851a256ca668757059e533c3c783038cee54bc67742cf86060b3c6c789e507710b3e146895b299a198c16780ef0fe63632167c28d12b621a46768c6931be1fcc1674303860636344f28cee86071dcc14689592936256c43494cd12a61d5c36b952f069a19dc3e794cf2a3a1ab418c866f040e248416783030fe6321a181c76906050b3e0778cf727be2fd2146c9d7051a0b3c07789f113ea1dcc3ab82c1069e5a8c9de86d728c236724f8c2cf051a280416089f0940303bc4fad46119ed27c616789d70eae0d3cb5193bd13e2368c3b886d12ac2365a4f8c9d7059e0a34a308d9d131b19e4bb442cf93ae0b3c1a796a3111e217c3f9898d1b191b5e36b95608f1f1d5cc3842cf8fe60b3a1c5c5af0fa10b3e4eb8ced06c636340fe838b059e080ca10452182f62b4a146c9d70eae0a346ab8a4513e2634c6ba87750f1e33b41b185210f9e321c35987692aaa510c6c0478f851a355c4eb89f131a635d43ba86d10eae1e3a41ec16f107927c6368875701de365467687710f1f0b041a796a3277a55846c6428d8942275c3ab878f05820d3cb5193bd051a1b443f98d610ee255846ac428d93ae12843c787f32d464ef41a782c10eae1b4414687752ac264a46ce428d89161b9c36896a3111e23e448893bd069e0b043ab828d0eee533cab086770e2a0ab46ce93df181651bc87b8c12851b1b44b51888d11ae4ef41a782c10eae0a346488d7f0ede27d44f88da293eb17041d893c31ae127c63b995611b390a3624586e72d46223446b93df051a302c5f2876f13e251bc60949f18b820ec49e18c08851b1b44b51888f11f22444434885f04b60d3c156892112fa1c541038677311a365c1468c888f1f27c43f980ef19ee122c9ef877117ea64a467489f50b821e3a4fac771064a55c4a3783cb07720ec49a2478f98d25f64a378ceb0f1e0ee24f8c9e519c9275e5c089d713df2d8c4f2c7f301dd275e160835113ad276e5c493df1675275e4eb8b7913b627863f98b8893b74f7c3b88b3b339e224440697172fb22dfa4ebc7f328c22e2242cc2c12ed25a8c33b888f111a1ec4a668875063221624eac6470f762d3c5c28b7b16fe0b043a9876d09624f3473a49c796f22e1487b8b7c937718ac2f685ae907352b441c49b9a46a485417090fe936b22bc32f4029805200ac16949b3af465e940be49a3a6824d6432a9292907320e451d8e56933b26b40d48de1329a39022f1c25b0dba178a4ccce6f16d5265e8af82e1261926561b18d1893230afc6344989857e31c24c1cb630d462daa4bdc2bf18d91ff615f8c7c83c7078c3fe4975857e2d324b6c6770411259608b8755057e19242588e6f307a22bc18c82f3121a231c332954d09a9258e0b78a4f33a925465b08367169524d61b58369166d1d169cc88e902de1d142af86a9162d243e18685ef04921a423bcd411026e00fc18646a18eaa5d2a12fc93517a6097c3508777121e2dbc3bc8bd5132e0c944a882871776) (ReplayFast.packedGroup 6 0x259e0fd80370eae54d43e889671b062dfc09a86351aca588c08b8987331a452cb56870d22a5259e3ab95350fa2259c4de88590a8218acb1189db02de2d8c6738ce906b6045c2e4915093b71d5c3e786b5068d26f601b87572a6a04d407787570f9e1ab4a9a87d10c5655440b78cf692cf1d5c3e786ad2a6a1f444b380ef10b218acaa88d9d171233dc507899b822e27624b3c0370eae54d409a87570fa254d431b85410c56152c08f89670b924774900819521e1259e5be8d6306b6045c87241fb8eae1f44a9a85af0eae1f440fd96fb2a6a60bc01b8966931303bc507463986b6029cb3f863892cf18dc17d41e983d2080a48bc2c11311242e160834f12cd2306aca817c90b300dc3ab87d9aa6a04d2374c6e90dce1b8c61046399bfe20846b2438b896e12c45cd4371833e06648844333835e0e12185c49b0932020a0fdc7572a6a60bc0fd8119006e0c2c17dc2fb202648f40cf90fe85f7245c0ca82fa861707741c542db869e216215cc6270c4a4dd2143c487183d07ee3ab95350fa216bc0fd862f070507ee3ab87d10f6207ec1fb95352d6e16ba0fdc7b10eae1eb43b994af070101ce6a284a71a0100de3ab87cf0d5a5be435a87d12a6a07ec2d798f700e6283cccc8037050e097c6ce80a711810a1e3ab87cf0d5a5be435a87d12a6a07ec2d798f700e6283cccc89bd050e4e9c1674287941e0e7c1438b7706e20d4408b91493246452a143d3d5141d01ce3ed87d90fae1d5c3e786b50fa254d40fd85af31ee6664039890b055626f435696f90d661abc3de82b9285a0c2c2f8833306321fcc3ab87cf0d5a5be4a9a89d713de0a1c3b982db0bb3519468742db86d2284450a8a1b05b6332c643867907fa266a199ca090fe651941b48ccb274e2d5a185c7570f9e1acca16890b0af25bc439a84c1050e0cb41be989085731f6c2d798f733325be42b6856b02ea0ae41c181af148212842ec82a706d21fcc16dca15090e321a15cc7db05b60c64195832d06fa611c19982b90c720c2c0e480c70942276a31cc7db05b61d0416981ed302218e44edc5d9054e0da43f9870d199628bc5ab49bba0aa45440c9924492171d5c3bb8325299e2784143825300ce0aea0fdc1dd03f515865a8836916cd07ee41a807305561d5c3e786ad2df21ad4359953507060c64195832d03f61584330835b16a22d9c5d4897f06da5c041a189db068d15860fd88350eae1f442d387cf0d5a5be435a857b2a6a242c2b08647130e0d441ad8b63169e2e241a382bf0fae1f6c0b28a4f3239261e1ad8b7e9217242c0fd88350eae1f442d387cf0d5a5be4364857b130e0d441ad8b6b169a2ddc1ff82bf09621ee43a886470fae1f643ed8a28930f242c1cf81fb0eae6664a9a80370f9e1ad41a187372746045c7ed81992201242e0fd856186b6097a0fdc383063220d43ab87d10b4e17fcccc8073055626f4a9a80370f9e1ab4b7c86b50d6615ec3c285610ea6242c15f89f521fa4444c5482e901aa00cc0fd81fd10e6239c4c38ba9173a2dec0c087db29c9261e3a982e910f2233c43b94cd0c8e261c5c489bb16fd261e509839f293e261c172809d0d0a3c824fac0373332242c08b89f4945326c4b5c41eb83d624149c949f587060c6415580370cc227d40fe9213032640824fac383065a0cac01b8ba912fe2d9ca73836d2e020d0c4edcb3d0e6e1cfc168817705724e8c0168a93072e29fc3d4490b9216045c640882116a1242e88881fd16c22d445aa8b4f0fb6284ca75890a8ac320d4ccc87572a6a00dc12f856119523224053967e8ac3097c1c183190eae1f442d3999900e60aaca9a80370f9e1ab4b7c857b057e158476698a9014e36746b48d8313771f5c7374561a9ce045c0b28dff1ad238641ff80a70fb6158482a88ed0bca22d4a158db090ff1cdc1a148358eae1f44af5863727a10a361468b4e8ceb36741b48c888cc30cc4507836913e918e6b2d8a5b0f5113a607c8596889b2ff41b68c7484db01ec04082ba80e71d5c3e786ad2df21ad4a9a87d107020e1418c832500e609b4b7b86392cb60edc25083f514721ea439b834305c70ccc6a28b770ffa1084517426d8eae1f3c3568381070a0764195832d064a09b40d7853910fe19d40d881ad27ca01cc18c89bd2df20b8c0778d4516ee1ff41dc8679145d0b8e3ed844d0fb6176438992d905c644e2226d0a724fe44749399193050a0bfc07c813d106909b603989bd0eae54d43e786b5068e0e1401b86ad2df20774136844d19ee20846a2444d870a077435a834707020c9435696f90fb60ccc29c8a39036e0a9cb7a8a7b25e90cce3f989d6854f1134676848b19c909b65bb81278fe62db2039c38503ba01ca061c0c30e261c3c90640c3a3de1c348fa407387020c941c289bd0eae54d43e786ad2df21ad4359838b2ece01cc4f782a30a72031c06181af036e1284a168579150e12fc10e83cd024e0ccc13691ef23e647b43078a1a84db0ccc250871321d60b8c8f141278eae1f3c039853907020e1406386ad0d6a0a8c4f7838b01861acc0d781b7150e0874a168579097e0f34a9a84a12ece0c9401b96f9024e1c4c827914b030e47f2117c7132649049e96c92d1045e286a039c3850eae1f441c5976706620e04192832d065626f4a9a80370f9e1ab4b7c86b313ae276c03981270a9e0edc136822f137628a2136c7570f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e216dd5bb34390b6615f869283f31fcc5bb41ab858212c40b797510cbd01ce1678134806f07e401b807303561fccc0c8ba883f300dc0d5825f0ea61d5c3e880730b4e21643e786af0af654d43de839f022e07e419b83490e4a0afc26c88cd299a578ca4f82d90cee0b6ca6787710fe62d8219bc7570fa201cc2d381ab10b2097c3db87bb01de0cda1a4c0370fe607e408b87570fa201cc2d381ab10b2097c1cf80370ea6191c3e786af0af654d43de80ef066e0d4416d875b0ee20fcc5db433796d22ddc242877128ae2d920fcc1170eae1f4403985a70356216412f839f006e1f3c35786ad2a6a1ef43ba87df274659448a483510fe603bc5bb40378356097c3a986470eae1f4403985a710b200dc3e786b50d5e15eca9a87bd173e0e7c08b83370bb203bc3c796210f6e2d5c15f81f92746455219bcb9f022e097c3a986470f760b041a881f905b74e8cb28914883f31d6c3ba83f3175906ae3ab87d100e6169c01b9535035607e409a82db1022176216dc1ab03fa00dc3ab87d100e6169ca9a81350f9e1b243f982db2d46242c4478771299a578c27f42db806e01cc0d587570fa2169ca9a813527aa01cc0fc87f3303234620fcc7570f9e1f4403985a703f20aac16d833703560ab44f293d518590cde3ab87d100e6169c01b87d883f301cc3ab87d10b4e00dca9a81f9026907ee3b9951c83f306ac3ab87cf0d6a54d40fe835b014e07e4c1790312a4e5b2a0d5c7570fa201cc2d380370f9e1ad4a9a81ab2c4207ec09a83370e72382219bc9e5035507ee3ab87cf0fa201cc2d381ab05560b6c0fd80ee85b751441c281af0a7107ee15687f3189906ae3ab87d100e6169c01b857b2a6a07ec16d81350fe634d45708e0915ca0d3c12d96a3022e029c447888d112222d442f887510821094c3f89df03560e6c0a589c285b7120c3ab87d100e6169c01b9535026a123c2438d351baa0b04a989599189907ee03987570fa2169c01b9535026a0b6c0fd848f1ce64f7c62641fb8eae1f4403985a7006e1f3c357857b2a6a1ef409a82db03f64f7c6a284ff1ce60d3cb5180a7022e223c4468891116a232c420942b13390b6e01b87570fa201cc2d39535026a1f3c35787bd055a0b6c1ad8d111a8a029c08b87712ca262a216dc0370eae1f4403985a72a6a04d4168c2c12a6107ee5fe8c2f18b60d3c08b877128ae5944250914a80e701cc31787570f9e1ab40fd96f91cbd07ee039862f03f61fcc72741f9ad0e0d24101873705a207e44de41fb866e01cc16d81fb006e1d5c3e786b50d5e54d43de869d0eea5344b2896ad082237fc1ad80a70c72045cc5497f30d551a763ab833700e60b6c0fd80370f9e1ad43e8857b2a6a18bc7148dff06b6029c2578755022e1a7469587bb05825a8c44693bd311e197c3b98e588d3b5144b108c45055a62a2317c757066e01cc16d81fb006e1f3c35a9535082320449ea8d0d2d0e588410189bc866f01cc16d81fb006e1d5c3e786b50d5e54d43e887bd04be1d4c208869d17722e741cf8117066e1cdc3ad87710eea1ddc3b9834917862eac5de86e5122e1edccd787dc866f4e8cb2883370c5e459234ec0730eae1f3c35687f32df22f0a208c0730eae1f3c35685b92aa22f0c20887f31771104603987570f9e1ab42dc955117861edc12f87530c8e0b6c0fd86af0fa215eca9a87bd173a0e7c08b81dd106a2d5415f8769066e1dd45d583f3895e633404e4337a74659448a490e903064402039c1fb0eae1f3c35a834700e50aa63f98b5680e71d5c3e786ad00e60cdc15496f91a890aa615482db07fe07ec01b87570f9e1b243e8857b05820d3c12d96a3111e22d442f80a702de61fc2138f0b0e0e5daa19bc2a905b600dc40882db07fe0aa416d81fb07e501ce15482db07fe07ec19b83f305520cdc3ea82db006e1d5c3e8857b143e344437284b10fe634d441a8c750ed2557403985c9100a347a1f9c0a706b607f43ab87cf0d921f442bd83f32a5e241c48488b710c6109c389827287e71d5c3e786ad2a6a19dc21086792c460ee44de877327f219ba19bc037069e0b6c3ab953507fe029c0b786e51d360fca154c2db07fe00dc3ab87d10af60aa434e8411066d22ee3f98b9e866f05bc1a89831066d104616d81fb0eae54d42dc85bf0b92259c45d883504be2d445a9839f0eea10440b7835123f522ee4c788bb16ad259e2e485cb0b721d5ca9a87d10ed216bc160825f0ea60b6c01b87570f9e1b2435687d10af625cc3ba896692e7624c5cd49678582097c3a9864707fe1ee44b38541071626d45cd496783ba097c3d687a90c860cac33b83f709061a44b5998e5073e083c5c5469d85520b6c3ab897311762d343b4869d0b7e172c2e48b6d16ca20145b4469d8dca00dcaae8b668553097c16d87570f9e1ab434e8b770ee255442dc82a916cd1a7634e8ba9135e0b0412f875305b600dc45d8b6112ce2edc3b7989292cf0b6c12f8ba9073e00dc3ab95350eea4e8c1a8931a85b71ef43ab87cf0d5e259c4f0898705b657ac0fd80370d6a1f442bd953513b6097c5bd84b113de0d1c5b1835113a2197a4f7c7370ee60d244ea8b6293c35944b9b811f0ee62ffa4edc35b137a3c046b449bd86b607f4cc691e124e205fcb0c9212930f0814b56832b0f610b6e4b381fb006e1d5c3e786b52a6a360c5bf82db19d63594b4396213335) (ReplayFast.packedGroup 6 0x2244406883c8947012c026830c87f70dac52240e3ade2072c0e280e301050b0e01082d281ef0b0c00080f70eae54f4a848775006e0d341fd816f11760b0412d833b277a1b5cb2643fb8fe637f2161c001006e0d8c16185f5141d0b0ea848001058664a470842c381ee0b043ab953d000200dc1a699291752381c6dc825b02de600cb8b41db82de1b9cb8b840111da23c4a3589ff0676097459e40f7800200dc1b180f73252346207bc001006e0d8ca848a0080031dd400086d109460b0412d875503b617fc07b8037069a1d5c08b8595098a13ac9ea80a7091e175416187ad2c461fcc1fd889110c20cecc3f816505564e741c384a12c323f7a1fdc0a7108222dc0d493b7084e05941fd939d0bd63782161c0a7069a0c641bc97370f4e0ba426b88790c4a210416145d583b61dd42758001014e131401b834d0b2a128c160825b022e1eec3aa951d024e0c6439082e910ee21cc38293bd07f6199a27fc2052d5a0caca8e44eb806e03dc08b834d09460b04000825b098a64bc2758d9d03fa0824d0e870f12d621da275c7f303b513163ab8037069a1dd425181db0b2a06ac00085ff01ee1ef42d787cd0d5e59443f984c53252362a262c595022e123c46997f322e1128e0ed80f7000200dc1b187f3325207e66a293d519ed076e07b803706c607e4a328541006e1dd43ab87ad06f2076c3e5884e83b7000407b8065006e0d8ccda857b03b60afc4c893d518e9076e3ba80010eae534433b85410f5a0c6401b837908220d8c1a689e31a561dd43ab85410f5a0c6401b834d29a219dc00089e330a60d8c6a28037069a1dd43ab85410f5a0c6400080f700ca534433b837913c6045cb9b836303b616e432197f30946029c67741f980021dd401b8363069a1d5c0fc94d10a821eb41bc84110bc2190c1fb82c10632096c4ef8873277a0cec0b28485838e039c51044118b4e17521a4c0a70da2096c1ff98b502de23b447888b510be51ac213987f0e0e27fa0fcc0f700021dd401b834d0eae07e41a4858903550d26ca48d8083f31d5c0fc857b26a21f320fcc0f700021dd40fc871d0692045c16080f700021dd401b834d0eae5f64c2a841106d24f541048c870cee533a1a4c6d10eae5a8c4858135111e375445a942a83f312e408b82c1000203dc3ba8037069a1d5cbec85ed03f20d2405384112d46223c44893bd329e210432f86e503521c843c5890288231dd4bec87571ce60da466583250ef2533a1a4c0f71b1907e608b93d5041219e46c740f78eea542436f99b50af603dc0fc803706c61d5ca9e8d2909621214000834d08220d245fd4485806e0d8c1a68757299e049c211c2bf18e5104633b96cd1a690d26a84803706c607e407b99291a7a0d243ab953d1a5212c408b8a190eea1b7ccda857b000212141dc8765094e33fc20285f708221c04063944f142e124c287951d295e66da1a4c03706c61d5ca9e950901ee07e469487b9022e286436f99b50af600041a699291a7a1b94211848507721d944b28c732bd60c94a6781370a8a151c1a4448589621d5450c898119fe34d42e5950311da23aca6688cb2a5e13542928420884764a44eb8325299e117433b82bd041234d20fcc0010da203dc3ab953d2a121dd421181f91216393a0fcd9291cae2b143ab836906d632fc0fc8c4288471b7ccda857b0eea00dc1a68757035507e6af58325299e04dc2a28547061a17bc0fc44118bee1d5caf58325299e04dc2a28547061a19741cdc04d0492020a1a4c30d03f309240fc4337818e559a07bc7f301ed07e604181d90eea04dca698a9f1315076e3ab81ab0962045c3aa812705d219dc43989e311ce15743528e6f0ed231d207bc03706c603dc0ed82bd325251dc3fe41db81ee045c36f99b50af61d5ca9e80010eea00dc1b1834d325234cc25881270cee08246a24127822e1d543ab951d0f520c6429298d481ef045c36f99b50af61d5ca9e80010eea00dc1a682c1035603dcc948cc9064a07e207bc757006e0d343ba86df336a15ec0d5800104b60b0408b953d0f7a049cc948adf1896076c19d816503f20ddc1bc80f7017a143c2a28e5f12da1ea207bc2a101ee07020fcd9290eea00dc1a6951d0cee082472f41db83560b049de86d71cbd049e3ba81ab0582538c9de86d73252397a000c775006e0d343ab8349024e0cdc0938349022e07e412f86470eea1d5c3de93a300e6167c36a839f000259448b185af03b62d5c1cd8bcd06d245521cdc7bb27be17d43ef8b4117221b8412e842283b700dc1a487750eae4e8c039859f022e097c1cf87bd000259448b185af069a0e7c2cf848f0fe64584250871d0bea17a49ce8bdb22ca05940ed861309d6069a093c349006e0d8c093992916ed049e01b8363024d0d260fc825f0eea00dc1b1834d0eae5624a688541274619dc3d683192e6e614c1a48b4d16c60afca4f890513b90d2608b86470eaa1eec16089df10ee21cca66949f17122d3c146876922b24554172c4c5115d07e63ab803706c6097c03295eb0a4a533c33b81f90eea0d3417288cd299a527c1a442e5822e1d5c01b836304be0194af58525299e19dc0fc8775069a0b941a4c073066f54f436f99b50af606ac5dc87f332522f0a172c59f073e0b920fcc75516da045c2ca81f909aa0b94258839f16d654f45b141f98eaa2334a66949f16c654f45b5974b3236)) (q (ReplayFast.packedGroup 6 0x30601b97370eae1f3436f80c102ca00e401486ad2df20cac102832506c61a4c2c481eb19ee33bc5b18ceb022e07f43ed856f223907ae146899b0ce9030601c80370eae1f3435696f90dbe0c941b181eb0546167c2c485951b3a030467742a3806e0d8c4c494811a2107ae01c80290e6a12b401b87570f9a1ab4b7c86c90d6a0ddc192832d00020d8c1a682c30b3e26242b081eb05a20fec2f585390546560c05e8a8285a31edc323897b1a1655843a98767115d0b0e01b837706f25cdc8e783250eae1f3436f831906c60b444c882c316c50b4619287570f9a1b7c01b803906ee0de4b9b91cf06320a3416082c38e1e28ba060c369190e67bc6424039865600dc10297370eae1f3436f802929460de41bb836320b65854c1797f3333a14e401c80c105a2167c2cc82c305c50b4601b83630eae1f3436f837706f25cdc19582050052528c82d999d2c2a14e4c17803901825fcc09a864505871e9c38986dc8183097c06082ad182103062cf8d1105a230ba01cd24b22b605fc9024029806e1d5c3e686ad0dbe1abcb9b8379064a0cb400083630f7a00e43cf87a70e8207b405780290a9e0fac33682c2805300dc3ab87cd0dbe0d8c19287bd0d5e00e43cf874103da02bc01497370f4e0de41bb832d0002152406082c3a0b600dc3ab87cd0dbe0d8c19287bd0d5e00e43cf874103da02bc17241ed80460b0a060c6ad0cde19b40f68a83078a0b5c060853885cb1ef43ab87cd0d5e00e43cf8741006e1ab4b7c86df0d6a0ddc192832b06320d8c1a6806505460b9439c86670e423062172c03706c60c943ab87cd0d5a5be407a973711a607ae01b87570f9a1ab4b7c832506320d8c1a6866081eb24d431c406583da089a01cc0370eae1f3436f86af2e6e0de419280010f7a00e403280f520b65854c1781c081eb0004195832d064a00dc1bb83790eae1f3401c87bd0d5e1e743a08363005207ac03286ad2df21ad417280f50d220fdc39282a303da3ce207ac03706c60004195832d064a0ddc1bc87570f9a1ab4b7c80390f3a1ef435780650e8200a40f586df0d661a24c72850f075655fc1e284850ae215dc2398469305e03d2242c48509d50eae05e853885cb1ef43ab87cd0d5e1d0435a86b30d5a275c15181ed044e0b4c34481112f4a15dc27541eb8f3a1ab432283f72ad2639405b830b01ce0f1429c957e807300dc3ab87cd0d5a5be436f832506320d8c1a687a90ee60eac01c81eb05ca1ce414687210582368c2c88d9c8e730ee44c88cef0b222d8a390c32506320da41468c8b191219e41608a2e8d2700dc1b1898919ce0da464042e583d61d5c3d48773006e1f3435696f92e6e0de4192831906c60d341728661931215842c285d5877225ec68885918cf2278a2c2c66106d20b04654870f13c50b963ab87a90eb6167c2c287bb0eaa045c16089df22c645dc77182e510e516163ab87cd0dbe0b3e2cf85d9022e19148b197f3073e234c12f41eb8eae00dc3e686df2e6e0de41bb836303d60b3c82d82e3ac2a5fcc29c86450baa343a167c59f32c107ae3ab87cd0dbe00dcb9b8379026a1914bf9905a80731d5c3e686df006e0de42ff8039059e07ac2c8813483d7492c312934e80731d5c3e686ad2df207ac2ca87570f521f3401b8377007217fc36f837928a628e425042cf8eae1f3435696f903d71fcc4c440398bfe1dcc17180370eae1f3435696f90656081436f9737064a0d8c167869303d607f401c872085c71d5c3e686df0bfe1c9425080370d5a5be4192831900020d8c1a682e3126a5a6c2c24725806e1d5c3e686ad2df21b7c1bc832506c6514c2ca85990e4326241fd8ce6875700dc3ab87cd0d5a5be436f86b52e6e0de41bb832506560d8c1cc83ab075201ec1f7802b0162191411382a30e421c940f5859928a507ae01b87570f9a1ab4b7c86df064a0c641b1834d059e1a4c0f582c113211c9601b83792e6e416a390c9d720b51c7607d97ae8e33189c8b94707830a05fc8be46dda69a4a3c32a933c8daf020425545858b0a0dac1b38cdd327e335a36ac16f30066642355cbb114162cfa34ec2c112e9108e16084228d2733bc6ce836b1821199e1b3836b1921161649a825b147a0da41638c410b0a312a31cc95116ed18be156866a8bdf061c0c090fe89d7038c0e080bf0bf9058e0ea8162898b0394041448582222302182cfe520920b8481340f781ee41cc7f2818b200d03de07b920f034243c207bc187031e45f2032c32d0f3a5a4a000c4c5325200043ba803706c60d343ab87bd01ee0194a68854103ba178420886770f5a18fc321831906560ddc3e583f7090a28840b29a2701ce04440e4809b02fa0484011940313120a841fd830516a22f9cb668ca8860b0b1c3b483052b7d03de262992901ee00042758325131217ae3f98b9f194e38242f4c369102113aec948001006e0d8c2758a0e8bab2e7c1688c2c89d71dd4a8e8677098a00043ab87f3300a2e7c70484d785821c62262c001006e0d8c2628a01006e0d8c00080f716ce029c36e8a0d098a1dd43ab94d10a8207742f084110f5a190c31f8d0d041e120c1fb84850af60ffc67c842702ca172c47044c5b25200044ca803681ef000407b9929098a359c3f98d70898b64a407b80010eea00dc1b1875700ca15040ee85e10f5a104431f8d6519ce2dec51b8c811ae215ec10799bb1aa6) (q (ReplayFast.packedGroup 6 0xdaca9841278b4e5932091c1dd0bb623641c389430c8103062cf882a8073108448f401384b6045c3aa82c10f7612bc3b3865f09aa4ef445588af11a25a8c19d99dd0c961934765887b02d6059c3ed9a1d09ea51cc0198013024500a601c87bb006e00a42bd9737064a0c64000834d0eae03040938755058209dc9ef877128de0aa45a98b5b13be12bcc1c42a98d5612bc3b782a9168a567432f42a985821d543dd8649136909de160857b05520cd413b8bb706d21da408b8ed51cdd09de25882c10eaa09da19ac2c116c22d4c4af82d085530cd45b08b550b4e0aa219ac335176e2eac2d384698fe62eb219ac2c10eaa12bc13bc76f04ee21cc4ef42778f7622bc0f5c64704bd049e0608039005215ec01b973706f20ddc192831900020d343c281eb27be5be4a3786fd04ee51bc3b887e30f7615ec3ab875513be0b0408b81ab10ee21cc43c8911277a233c09394e3066a12bc3b789ad013a135445783db0a5a19247618ebb138a60ea19ad7d9186d049e09385f31965049e3b8857b095e049c33b85f3198643dc64b41eb8072096c0608037005215ecb9b837906ee0c9418c8001069a07ac4ef82c110ee21cc43c887b116a4ef44678335067605940b78469197a33244d685a719a511a616087bb0eae0dac2348be9196660d4a9e8c952856320a234c1170eaa12bc4d6809d0ece636439384d50c8e3b0c75d83db0a5a0ac44f6973083d700e4060803700520c64000834d03d611a43b98755058e1eec2bd875713be06ac4398879119e1214257876f135a049c457875f0c8e169c72f44859c8238c49ea953d1afd11a60f58039058e096c06087bb005200dc18c8001069a1d544ef887710e621e443d94cd277a233c19d816f08d2169c2428e470cc63902242c755095e1dbc4d688d50e4d11a673299db1c6219243b58726866f1c0419b41eb8072030418c99bb111a21d44ef41db8c8e07aa060c039006e0c9418c834d0182076c5a88ba927be51bc59e8a0b1745076e0608039005215ec0008037069a096c23481db1bf60b04703962d02de1b5419d8d71112254244068e7b1c21076e2348039005200dc1bb832506320d349ef87712df251bc37e84852a1213446538ca519260b040ed44d1858e13446158c1b03b630b2268c25b0da20ab41b38a0b29c63d4c7008db30f12223a242cd370b5d11ce1b3953088d300dc0608363165a283a060c039006e00a42bd832500020d8c1a680c106d21584651825b05820b4465285a70fe6329a168c16f0676224c49440c185a21b9401c802900021d5c23480c11bea5a8c3f98649111e37c448195890b4e358c1ff8dee818300e423482d1006e00a42bd834d2ba60304700898d1bfd11a60008039005215ec01b834d1736574c5ce85a711750b4601c80290af60c94000803706c60d341688b9b0ac20304172d5d317390b4601b83250faa00e418c834d0da2161401b800100521dcc01c857b069a1d5c06082d1121637fa168c16f11de242c6f94135a1ce47540c98ffe81830c9401480390eae169ca9e85eb026900e601b8029064a00041b1834d00722d9c0608d1908d21dcc68886d11a161d5c16884b705c911a618c85d485cb0b9468643abac8a2462172c5a714010306192831928de175201cc0290af600dcb9b8377064a0c640008363069a00e49ef87712df251bcadc86e10dfa045c1dc80c118de2da45fc820d055a4482060c1170eaa0ee4257876b01820b941568b4d0d3a2d9410683b11d825c3a172c3b9225a4484145820d20f631acbc783b1226103062578be317ee0afc4ee812710ee19dcc684039818200e401b83631a89030601c8001006e0d8c68f83ab007200a401b973706ee0c9418c8363069a030434e82e5089b029c15f8723095e1edc36781170af60d8c1a685a7122e0ffc2e489eb281e27f40b2848717c666b463543ab806e0d8c000832500720c641a683ab1a4e1ff467b89dd2a1221e469e8421919e26b21d5c001006e0d8c1d58ce907f754243f98d1c875700a401b973706ee0c9418c8363069a03044c8950905cb1fcc21140c18ece12bc3db81170eaa277443988af0fe63b5476187db0e263b9c76d862d1a6900e601b834d06c6000418c8325005200e419582052e6e0ddc3ab87510c8e045c06081fd221a0bbc387980710ed03065b18b7716d21a74a9e8767133100e62bd93d516ee2da45a687b7095e1d9c15f87510c8e1344457852511fe1084a4f4029807200dc3ab87cd0d5a5be419582050dbe5cdc1928363018200a434982e3051a0b0c33a42e399de2d8c161c11703fa446a014c0c100721d5c3e686df0052528c39a84ad006e1ab4b7c832b040a1b24b9b8377064a00041b1834d05860b9417182a305a21582171c8c304be0b8c22642e5941e2ddc4568d44858703043ab87cd0dbe00a4a518735095a00dc35696f92e6e0de41bb832500020d8c1618a0f05ca0e7c974925122c61c4c0c9935f2fe6417a172c75505821eec7208cd7022e197c3b78ee3115d0b0e06080390eae1f3436f802929461cd425680370d5a5be4364973706ee0c941b4836b0586230c12f8bed05c7234cb0a853885870da43dd8001006e0d8c1a687570546158465186470ece1d4c16081eb915e5582060c03900521cd425680370eae1f3435696f90d920c9418c800106c60d34060859f13120a8c2b0858505a1) (ReplayFast.packedGroup 6 0x4c2cf80c11aee07f44ec9a1d031e2c32060c013024e167c3ab8037069a00040399589018204ec0d586d10eaa12bc3b381e1024632146c1877703b50786060813b024e12bc3de8757006e004c2bd87cd0d5e0bac12d81170eaa0d3420c4123818204ec3b38127095e1d5c009857b0f9a1acc2cf86d100e656243aa8029006e0d342ed85710e6a54740ed84ff1496048c64440138eae00dc1a68001024e01ccac480c1027606ac12d87550052078425780130e6a1ddc3b981fb03d632141048d8483f71d5c01b834d0052049c060813b03c2004c3b987770e6a12bc00080732b1206ac12d82c10eaa07ac0fd83348413192445141fb8f76217442d988f277a66ec6614013895e1eb432f85252c464ef4cdd801283c31d5c01b834d0002049c0399589018204ec0d582c1005207849ea827703f61eb4ab88aaf055230ea0fdc0010e6a38a40f5c7570b4e1f34359841a83c31d5c01b834d0002049c0399589018204ec0d581170f7a35cc2d387cd0d5e1acc1758d7713b20b0c0b297fb09fd06ae12d82c10b1206ac1a482d10eb61dcc6bc864912c504ee3ab80732b120b043dd8127022e1d540008037069a04ec5be859f02d62eac25881ab316a1b543ad957282d71d5cac487bd0b4e62b43e683a90d5e097c17595b0827704ec12f416793620b4209dc0c10ece049c257875700e6562416087bb022e1d540148037069a191c41d88af125e256443988c7121a68740f9813b02ce15ec2c48b7f02d619dc32a827082d762b43ab87cd0d6a1ab4ac489790ece00a4000816b0f5a5474ab8854b03d61a2c54981e103f62de41e285cd31a6575c375828d04422cea0fdc5d703eb0c2c32041eb92f2271c34889490bae635c124873f098225540f8802c82d71cd43b98949138d059e0938755022e1eec16080c10ece04ec01b834d095e191c4578873343a24bc486875700e6562400083f30cbe195439a87770ee6271c146894913a904ee323859f073e0fca060c75700e6562416087bb024e045c3aa8029000203045db8b89095e1b3c2cf825f0c8e0e7c1f984d90eb62334a8e94cd29a903063ab80732b12049c0148037069a030409d820b0eae562408b87bd05d636742cf8349014e397c2d388d331565fcc3899170827712bc16081170eaa4f5410482a30cee07ec6d140c18eae01ccac48127000239049ea8d7e80e7049c08b80010eae07ac0398bb71c821a3c242407383d6049c01480730182059c09d8e7882cf1dcc3af951c827712bc3aa82a31ce50306039825b024e12bc0f5820b05821eec08b87550052000401b834d0eae1654293961b119a231c46888b511ce4ef4455887b13ce5a8c19d89df343a07d40b2816b02ce00cc0fb80c1115e6774324864b0ffe220c09d87350ee63994b20953d1bce4edc6d1413b8eae1e143de87ad2ae259442a7813b02aa0c7c17a8eb6818300a400087570f0a1d6c3b787ad2ae24f1c2a7807d0276057c18f838711060aec44a827f06e901ce09384af03d60b043dd81170eaa00a43ab8bcd0b2a149cb0d88c711ce279c5e1953d00e60b943ad951d0cee030412f42e5a152097a0f5c2c10f76049c3aa8037069a1d5c17284af0ece1fcc1c581eb115e24c44ac841f0cbe15ec2cf87cd0dbe01ca20fc4af0f761cd43bb877316ae2f1c1b4988f3282634c4468bb91722671cadf438b84e6096c17286d10ece049c25781170eaa00dc1a687570f7a0e2c327877305d6076c665841986d23b54451438b806e0d3409382e50716096c2578755199a228c3238e6c8717096c25787550c920a8c4518cca85cb000423482c1024e045c0148001006e0d343ab82e503fa0824d0e86770cf221cca67951d277a1dcccdd8cb685cb00043f98e328547191c16087bb0ed6618c33141db85821eec0ed4273abd600a43bb95710002153c0aa815f0eae533c03e93c729a6243c15d41278052000401b8363069a1d5c3de81270c8e1d4c4c4827316ce2e6c1518b510ac21fcc5cf958905ca1f3435686af0d661ad4175838b1146097420c8b3c871712b41c5841b173910665bd8303094616345ce98ad075213448aa8419083e455cbf98fd889a3065c0ee89b889474a4498482e122b50baeb1189e085cb15ec2d382e4854722ec3bb84ff0eae533c000897f00520bac1c582a285d71d5cac48b7b0eee13fca67800117361d9c01b836316ce0b044bf87b7005220ec475999105472e742d3812284e7049c4c482a3006e0d8c01484211212218c0fe834d0eae1fcc687958919ce029c1758272884354bc331867703f60ee2151c037024e26243a98647005200041a6875704b60a8c3bb84212a1254f43f98ca71bfa602c45144218052049c01b898905461dcc3bb825b03fa0d342108663131a24243498863272d108665585e91ad50a8e36587572a3a19dc26b4127806e0d8c688803706c6283c093825f0582108400082a31be637fc19ec16f0679108612d8029006e0d343ab953d0fe638246548d69301e223c42f8335b3c253c2093c25f006e0d8c50780011be6096c3ab82c1006e0d34093953d0dbe66d42bd82d11bfd049e3ab94cf2bd60fe43bb82c10052049c2bd84ff151e35a413b85990b1a0cd40918e08824f35a401b834d0582096c1688757299e57ac1fc877700521fcc2518277066a593409384ff02450cd66fe8c2b0553152c54f94f084ef)))) (q (q (ReplayFast.packedGroup 6 0x8f493b823b259518e631c9260866b24f487781811fc50b960b0832e853b0cd414e82e5323e436a438c69721c121be7fd819321c5218ec3590570326454a42cc35106be31ea427c17f03023f9a41ec19b030a3ff241ac253098920ae0cc9004831b40640c691da900b3fbc0c990d48fff21bc42947df9fbe066c8b847d98326065c8314725a45a1c9487c4779a39e1c443bc41dba5ea44cc858903925da076c8d047d5a41a4cc40c89378834b1f7c3ea87d91f9a069488347df8fbe06640ca819d1fc51f7ec3d819703363f5a3ecc1a330f240623ead01130f243f23c7d2472216067c80e46458d0619f46cb4485890a19123bcc7790f17442c80e818723bd1e261f583ca8efb061c80a4779927a45fc3afc19703363f9a39cc193032e3f1a392c1a120191c860d0901c8e33096cbb546fd8c8e192474141e783ce080a36ec6e52fa91b569a6931105ea470a364c9972529175e2eb91a08d6346a498082ff255d07b60f68740863f0c7c05046aba2664b1c170927a8d2733c4c398e80806b0ee469299091a8500be0188035005e3f6a028c0511f71191632290c9028243ea120c23d048100ce0188033005e3f3a04bc3f5012d1a3e3479307236a0be495d468f8d1e46ac17991968d1f0bd417f92b08ceb17ecbbc466d8efa262a31cd22d0e2249b206ec0db01ba4bda2b8c0db0ae11646336910281bf037c2b84485828a164206fc0df090908f611f8237047a08cc94143d987b218e21f0c3e125d60f4497843e187ba0f5c9724241848208ce9fc823287b30f641f092ea848308e412092808cdb43e4388910a8cc31b8cbf0465f809a091404142b98c260ae21d4c3a90a3d19563f989aa8c97134454f4645828e051409e9186898b012426240d98196036402480828c734bdc1ee92e68c5f3f7c3868fe68c5b4054386901c8c571c348d345eba1621c3485b45e9a0821c3481c45d9951a4f02275c4eb212e033480640d98bb217a406c80d31f7117a680a80cd2139176606a80dd019e3f122ebd2c705ea4b722ead1df0e1a475a042d2f7010a4bb22ccd1030e1a442a2c8c14b027e433a2c2c04901c2020a2b8d62f2a7242c22b7d2290e1a48c22b0d13b0e1a44ca27fd13920f6117c89844eb81aa033c7df44d98fea1fe40504097812e12aa26bc6b10d86112a268c6fb31c910860a28420850f5bf41438c0e890b034484e4469912a0dca184c153061204e2226c6830cf22f5a21bc26f04bd108e06880d71f7110860a4813d2311107e09f814d21a5021602380848837042409c441985020a1483c441381da12aa1fdc71320d90fde389917487e7057cbda423384660fcc11f823125650fce11992a1046a4b2a119c233048208f495643c58bfe1fccc7543b595da0fe4ac843a9837614621c5c299048a088a02ec38d00b90dd6ae3802c869f1c0c3634335853a066449c431f891e122c6ae42eb85820d3c21b99a113c50b960c4818d1f990a76a73829c80170a0c00542e38c261c62168c141110d014684b909321424254028909a859f04fc09e90f885470a1417f800a851b0f4c22b89be83b7117c0ed427783e22a8a139c8252f5509c61298a7e82c704bc0b1422182fa104c016420995120e5c01641fb896e21c4cae41f98a8250ea0f5d6170776087c041866f04aa0c3a0f0c7552bfd0056024801483b703344df41ab871a2274450966d076905ae073804902c202da09dc0f307ee1292093c15f0a9d048e462825e818301f49a940378582045cb529a1c80531d5416c40139736328c614862f1be9000601480130ee255c43ab87ad27be0004b7c87e30d5a66d431593c70a9e01f40af96ce802700dc1b181270026048c09d81ab0246049c06084af00261d54014803706c60d343db876703b607ac42e816b0b3e2d8c5028cef03c2191c4be88ff17ea22bc4c895eb03e71524154416b806e0d8c01481270026030425781230356076c0f588b30f7a1d5c2d387cd0d5e0bac3b387b7022e1d54771816b05c60784b5688ff299e2644457416b822e169cc5683a90f7a1d5c3e686af05d6458c0b5942b073e234c680982f31ad07ae3de87570b4e1f3435782eb022e1d5447b88cb03c2167c0b584d511a61494b0c97f30c8907865b1842119dd076e3f98123002600dc1b185d88357048c009803706c606ac3f985d90246004c093803706c6076c5b58ceb27aa34aa0edc1270b121d5408b80c103561fcc09184af002600a401b8363069a1d5c3de81dd03c2232c0ed809d09aa1f341cc85250d5e0bac4c382cf05c507860ee85c910ba23ac4c1995d12521a8c2ae816519ca1aa4c1b85e5070e2fd40e282ab04ea4f2cc1f81f3030248620edc7b70246049c06084af0026045c3aa8029006e0d8c3ab88cb09aa1494af587ad0ee60ee4c47869d089a26420d5c123024e004c01b8363027707e45bb4123824e03042578013022e1d5401b83630eae5424a9e86df336a15ec0918d3d1a66586c3dc88c711ce09cc4918c7d0ffa1a94b6c41238dbe66d42bd87572a7a54240608013024e00a4000803706c60d3437287f32d1e2db46948273022e31cc211812307721dcca8e896d1a69048e3b387b7095e1d54c4789652b9903060098001006e0d8c69383fb006e0d8c009800116d2049c67493d51a3d01ce24388b08027049c08b8001006e0d343ab82c100e6562409d86d104b6) (q (ReplayFast.packedGroup 6 0xd0419f853d04ee5a52037d0752392431c8bf931726ae20bc037495f8ff2319a2bfd03d234644dc2bf90b487871dd4a8e99b52aae1ab4359847d0902596c1e19a248aff15fc49949559b261fac6ca49518eea1cb44a4d38b0a45034e06981ad070d034e00089490a8e15143c296fb070e06c40ec810501a61f9a4a4d87701e20e1a4a1c9170fd6314a357c0e730ed08f68ab930705c24a3a119c23304790096357893d3172009426b98b0927b1f0caef49398f860cfc29e87408b8b404c13792148b7f24e42e285bf183924e662585bd184d24d6499882f905e20cc40f882732720ab4503438face60e3a44ac283205915c6202985b08ed0a1e2b888950e2647c20f1c8bb0736093c0f1828692330c341cd94ce922f2f341568c548cab19544d28afc920f502c519937a81a70e6c06982872f4e078e38981e28343068445d440787e2101c9e240d39176241c2b8839b01a60a1a460c8c10b42163c6d641a187ee06841fd40d38e2642d48d180d325dd241e97d871326ed220e22b845b21011f6653587d91a9e0d9c67047d994d631922d6c7d90b5919163228906834761140d185cb0b92370a0d1cdcf0b9a38b20c8c2cd321d054648b81510322441c0c190ee8323220c0c890da82a3245c0d1819502a1245e48b90fd1106453a48bc1a3248605fc8ff4711a5b24cec388932e8e0f245c38391dd03164422383c707032e43c248bd20f22fa05fc935490fab565112222c40513421112461d7db034916b67ee819b22d10cd619a85ad0fbe3fd40d090da8fbf063c0c58fcc8c7318e446a45918e4a1c8438885910c731f7c0c9819720d1164639287210e2218e446185908d971b2c368825e9217177c08d482ba10a3f1c0c390908cf320ac1568678921356ac1a349079b3e3662482c8bb07f6063c061487790ee49aa481d5d90a9923fe1a88d3a918336dc2c48dd08bd70fd431d9676851b1c4ca0585eb25e2469c069c0d30519218e392875f8e1e1c863af926d0e42442a226d26f2142117c92e43d7889a097a0edd2f703b60f5c97644eb89d61f8a0c6c863031a551cb35854d00f600140ee993d02aa67c2443d2eb0e264d82275c7e50e6e57e2211c42309d521de92c845f213d21be437818102fe3f523bec77d21d6221c8eb477d8efa221c0c08fde8efb1df48814863831a576233cc25f0cf22f1a0c6c5e70319214e429856e8c5b18b48d0485387f6064c1fb418d8a9a179c0c693c728c261da415cc4f0cf2313234bc7130e49063634b87a707f206340d8946f295e0e1a38ed7db070d1a5e0c687710fc21a5c38e80010be65f6c3f3471d80025f1cb3946978ee21f8435693d90be65f4c9e382bb0b5e66d43f3444b90ee49220d1c1a31106062c8e9418d8bce0632203c44f0dbe112c20383a6831b06349e3987728c2153233ad2810e1a49ea319c697239906362a68771278e60940c685f327b218cc33a80010fc21c7428783f10cd91c762a680010a9a1dc43f085b10e3a0fccc2d47e78b6217523eac56f0186214c0bf87e68e3b15343b887e1038205542a783f12ae219b62d8985a8c6715343b885f3031a00043f085b12ce5175626588ba8b5b24f419a818503363f2a211c0db084515c68b88713226d0a9e35699c881bf15c406f4287a5e619b406890c083c7468c96487ff2556078c93e418d8bce153414385f30b5e06343ab87d0831b17cc2d793c70a9a0a9c14394f5031a58540568021070607040b0832502710a9e143815f0c661534be993c70a9e1e143b8800111de06d4ac383f928c217cc9ec85ad29ea22ecb01837d0baa08a415391bf24164c3c3ea868f0e390a9e153870d06a24ce20c6c82b031a490a336c86325e518ae07580748bd31c4c31543fb8bd21c3c1fd462d8e1e470a2ead5ed0cd9158631685d5030e1662143c2870bce15321fbc5610e1e0fda143d623050d22ee45d8713118123be1fa84aa91c3193ccb884de91b300042db48d5a4c2440c461c1a1202922b6858870f21851de638990ae850f1dc49ec85e72fa64f1c15d88ad0bce51842f9877127b20a1c33a87e10d5a16bccda85812c8e12843bc88ba850f22b42f385f328c21dc49ec87e103821ab40aa854f07f216bc0e084a1336a160445d82870ffe534cbf748c18e1a4bf245dd2f30e1e4de2456c5e70002049c1fc87710fc21af41bc87ab0e5e2286a22836490f3039403a47e78ac21c441fb4335866a1f9a429c0c30ade22840bf870f22e91ffe3ff885310f24b7a26fd72f09be1c3c7ad48a1a3de44cc0bf9228912b45c48348187241515be932856e9107065c0ce818521c921de82c819322ad20f643b883d1fa606648954877a44240340cf90f8871f113c20283f1074e0e3c23b4863a37e4c3c96190c1028221da41ec193032a40c2224c6b508911abeac686ae804b113c01283a6905720ac41e9053030247fa415c183033a20aa3afc75f22fe064c83a47258e4a220c0cd81971fa51e3e431878e91235a44afb813890e3213c44890f28d2f21c434b81811fa522460c99008910f05fc0c990008e731ce48424883a07a064c89b46af8d5e1afc2224375ae02177c1ba426b84d600b23e2c6c10f8921e614592aa82a306248ed41018202054243bc2f90015154e040887680f701ec03b85528d2b0fe434a887780fa154a2b6c56d0b6109060aa841a812f025c227423d8482) (ReplayFast.packedGroup 6 0x116022819309fd011602281930475018628483e1005e141c2a387750a8a1374357801508a208b40308045028a052c76480952251018681a903f0356184c47985d30fb640ca022c04701aa01140c9912e806340dc0c99130801b10d42a296790a12141c2a384dd01b61c3c01880dd001a01840a28fe722ce42248c0838d08be5a34bd5400d8e1e036c017812520ee41847e4861307a2117c00694c6824b1c3c09281932112117c8c041258e1e036c092839501fa22741578825140e064c84441258326459a06ec435085a10ec2a296790a0e151c3ba86af002a114411680dd028a052c7769145012b119c3d28a53012a5a440f784ce81bb00bc07e80dd20c103f60238a6e81bb06040dc9206806345b40c99066802301b4b1180090a0e241c28485470a8a137442980fd11b2241c3098417088200c497b80dd25e200444434031882e241c309870d25da4b9c023838d0062037c0dc87d480630fdc0a2803101ff0ac40e940fd8c26588c1fb81450062036c387871303a64d9c4228849114a03f44438441278903f6023839507a2117c40b90c3045a1612042c0ad00bb0244a16401188ae566a004c06d2c46151426e80090ade1f14b3c88d9082e10d44b480430ade004491890f9059e489449983dd106622a402e80cb084661dc228846d0ff9017691884c71032484411a93f9243500463ef870f2216494c4998833105e22a485086af08a211b41ca925c8013021403686d511b210d420b85452cf2588c2bd852509ba0f6400480110196035421198771fa640d4228846d01f2017481b4011802202a682081932275004609f8043005e02a489783dd047620644198129024a004407f80fd060108ee11a823b22424fe4886430187ba3b0c76380432af6204c44f98ff074644343a893f909aa44844638301115d0ac61ee88471092227c40b8687074502a609f80431266064c419903507ba131c40c901f046a4fe48144009827e10d42a296792c4600bc20b84dd01b61c3c3618fe722ce00240e986130cea4602004c043108a211c4258823105a207c092800901520ac41568819140e0f44844862d22d91b0e09f84dd1266064c416884503a6184c83b867580025f1a1ecd6230d860f640c990cc87b3588c387819321b10216036962307ee17a409f80430daa13744998833105a1d5c415808501962a72042d62307ee00c4422808525ee189c0e940858e1a19d403183d90f9a021233ac70d1006131c11a867527f24a9a415d62310a51d5e2f484dd00da588c1fb8933105a211409f86d501b6214c389870f03a63e9c30989070ad65f1cb30875724ad1f3622097b68dab01b4b1185450daa15bcb3c87cd23991ff61ca92268f9b1f3438791de8fbf1c3c80e47cd8e1e40740c3910a8f8b46148c746d580da588c2a287d52cf218cc3e286d50e1e213a3e2c19303021c3c87946d58e1e4022361cfe90e1e3fca316c46d0d5d17a62f4862c889f530423f4407880e113a35cd5f30d1a0924a1f46b592aa1fcc3fc8da88baf1b5438785d68d2f06143ef46598f7264422f5c2c10ff9164635b87c4883f051420f44d38be654da255c40d10f9128e12a9a0089231d3c32c443f9bb6121c6ca442f9cae1fac72a426fa53e09bc83b44138fe61fac707440b8ff23542070c0e10fe61242070cfb119c5025e3668a2a80db01b4b9b809706f201b204bc06d02c264a404b97fd0aae0fd42b780d30c3e22ea04bc06d012e01242a287a70a1e038407388528343637454e409780da0de40d080972f3e2a7413b4097812e01b43d388bb07ee065c2b741a1812e01b40b081a12ffa16420d0c09700da1e9c0d04097812e613c13b40f183e202ee0e49847021200b204bc06d02c20fd42ab87a710c501b6b11806d01e201ba036c09701160e1c04b992901e201b4ca984cb01d2151c2a280bb0fce0e6c1c8c2a1050f1ffc127c57f18a61fac62a40bb870e025cc9480f100da654c26580e90a8a1374b9a84130bd610bc20b843f08a217dc0e581370a126764beb80bb27de093c89b92ef25d2045c1d0424f8156008c11587ff0afe250a0f4c7f301ef1fe47f640f1954e1ef404b80012f3e0e1c0af855707ea0fc4ad580ab2c32616c20586df0d8d02ee35c86c30901025eb1180bb00da0cd4082809700da0a1a05dc09700da0004c8c8904812f01b41fa84ab0bee5bc419a815f01e2155c04188ef0eea02ec0d980c508da0e4429180970e5a1cfc55186b50f560e6c12781f0817701b4255833501e223bc20283f50bee057c2ab955708a2072c28497d709024f0437c810501ee20acc3784d306ca0cc4a22888b03d21ffc05d88291132128c3ed83728aff1fcc4af43918eea25443d58391129112ae19a83c387ea03c425442778382141c0e3406d80da06bc1c341e38e5264d2037d92915d501b6c94806d0bda5b9403797bb070d01be03693a10bda532435984b900de2bac3e681e30e5206b40af97730a4501bea6486b332b266d41b2406d80de5e7c54e806f2f3e09dc2fb83c302be155c036808115b90f0e0378277078617dc0e443c38bee04bc284997b0aad09de03799192df6620c0d041e3b106646445d98832df61a5c46a861f01a702843f795b480df0e1c83884dd2df6034c2288387035a17dc1e184cb0afe1c3c32a85470a8a1e140ec8add03c612ac20b806f0736093c1b287c302ee))) (q (ReplayFast.packedGroup 6 0x401a089c11327ce09aca2241aba53a4c54170917c82975a8c5e5413f9cce04f63f78e6a824b35446338ce329223a3a08ac6bf156a50b2088c049009e11fa087c21f005903fe258997e81fb170c18840dd8b8a488a06bc2bf149d01d62d0802fac0e29a412f4025a7361baa008c2bf13b9002600480110e661adc1bb8f730fc2082c3f980d2802300442fa8011004a00bc004837b0002588c35c85f701ad004601280fd0a0a0044004800127b201d2008c02501fa588c06e8507005e00241bd80010222101c31c831f0fde004206ec0fd0bda0024012800100ea0d8c3de80fd0a0a1f24b1187cb06f6141c01785af01ba043c07f8111afb6022c0e0410f87e210c41d3829709f209da07fd6893242034c3be86270ac103f6012962300120004b6b837b005e03f406bc0d701a503f60048025000203761fc97f681af011c1718598810b012443c4011802210fc2458d60804b0024012837b005e0214c2f85b700da01bc2a28547106a047c390870d0c710216012840500120dec01785f700da0314a92838f0b62510c1b2407584da03042ab406d8bee113a012c00906f600bc012985f325216dc037806d0a8e047a036c6b50152121c31c402580120ddc017802532525e2ca02804915d615143ba854700ea2a7c39780c900da024ca22406da80a012457587750a8e01d454f8835098a1cbc064824b08ba0084036978d047a1c343644025805e00941f880850ef61f84c97866c810b00942a28aea804b64a404285050a0e13f4004837b038217b400497db005e2bac2d896fb09ae18e438687212d2a1e840878024810b00241bd81c9010a4fdc0bd8364815302a43fc87f31bd902a66ed87eb1bb102563079260810b0024b6b837b005e04cc0e380092fb6142c2808aeb279616c431c80250e1a1e84390402f80120fd4b89837b005e0214000855700fa17dc054408580120fd4b8985f5012a0212054c0f30137072406382ba810b00bc00483f52e2617dc004837b07ea5c4c2fa8aeb0eea03cc1fa81c9308e11b40f18074805f0fd40aa802f0002155a017c009005e5f6c1bd808527960fd4b3d85072dca1424b8985f5080a416c91d84cb0d961f6c0dc8481054e0e6404d861303d2441a04dc42f1c2239fc25889cc810b00241fa802f02125c4c2fa967b080a03cc57581550cbe012c285837700ea16c4397830f056900be017800906f6021204ac54715d502161fa95172e2500be017800907ea59ec0aa80852aae155a042c00902aa012c28583f5005e5c4c2fa837b27960d9407983f515d601d419a872f121d01b607080dd049d00be00483f52e260decb3d8405087600bc3de80010aae030414b8276805f00241fa9713273a16c2004c00900da021426f83f5005e000404d80950aad026e1fa97ca805f01b4004808509be02a404d806f07ea1ccc39d872b0a8e1eac2db97c70656148c01783a48137194c328804b0135021603680090c9e1a34b9986530ca20004042809b959e16c2042c06d0012193c05c868c80c31f2c04d40438b7e307a008c48f087d002603680610012057cbfe804303621e843d383f9000216dc0088775000216c425c893d0f820444496881d0b6e10243f1878509ba06b40ec81791232148c1cd808327160a8404280e1049e1a3c38980d701bb275c1b3836d0815035e8cf92c505a24a92042c43b010a59ba05cc0010019010e004806102be010cbfe40a980da003600685b680c3002403097fd012b05841c3408588d612cc2674061ac8e0022021c06d11b201b4b628031800216c2017c5f5092e19540414009801200bc03683f50aae0584be58386805f00bc004806d2f3e010c1fd803127960fdc42981ad030e030a021d653010a16ba018c06d0bd2010c26e83fb10565f2c1bc8081079e08cc102962307ee04f44998833105a2024b4086aa805f00bc09b806d0062141c285850100125e7c03081ad0aaa0d8c3de87c903da02aa030c009005e5e7c01893cb153a1f52018c02f07f64f2c42981ad006100be004802f0bf2588c1fb80d3008f1fec3f99512805f00bc004979f008b022c54e81ca805f002403683fb082e137441597cb07d600c4b7d81af005d00c60619623030e0fda004c06d0a8a1dd400480310786520c1bc85f7086a00043d584ab0b62615c571939d100259f2018c06d11b201b400480310a02141c00081ad0aa900c603680090eea00c41bc80010f5616c439685ed0a4500be1fd85e907ee00bc0ed870d051900c62f4806d001200443ba962307ee1374281890706f264a400087ab0b6224cc3978559106e0c440f4889b01c2173c2e885d70fb6116c3bc402f8e2624d44564011800206bc006d6c50b6100262a3854500da137400485070a12003446c96230ade59e44b48417087610d49278011084600bc91890f9245e489c9129097071a117c1d983a1114e227c1d181150d0e03f2017c7df0e1e497492990a1089a0e54453889d103e2094c9c82ad017100462b786af002a11440088f1d2462489c9128467071a0e54453889f31fe079c9084011845a25a43ef80d70e1e442c92e92530742045407e400d80da23642a2806d002259e40049623001a02a403696230012141c2848545002259e420b800d006210d41f0843b085a151c0308423005e05147e9912f09fe41ec0d58272805f011c0178045206a40fc1c6861301fd) (q (ReplayFast.packedGroup 6 0x886b0a907c834f071c1d381c8821707bc19287a50f3e058402b81a7038a04e4086810b297e123a0d3c05703de0e9cd0a811906560c943cf8161000208849e3854f15da64f41f8959122f215ec48383f70bd203846b784b309da13c40d34221800216dc10888ba83df015c1c3415f82aa65bc0af40fdb08e03f20f4c1e9032607ba0afc1550cb6262c1df990680bf1924498988f0eca38ea02bc54d031a057c0ec805706562bb4192837d00020de43d287a70f3e049cc1281052e6e0fd402f81b7036208841a3834506ea1b14263422187ea0d7422789d711c222ec1da82a10b6201943e0959280bf609402f8ad70b6222ea02fc35d089e1c444eb88e107ee65f4a5484b32d2617a4277822f25a1015e02f805681870864bcb405780ae08a406141a78d9a1fac37e89f680af015c481411386c62baa061c54d034e015c0af80c306f6044c0d7847f07d6153a089c4570002041423d40c38186015c0d3811103b2177cb808a8d0596115c2ef815f0aa20d1448581390e6e044a061c54d00ae08841bd890700ae069c110837b08ae000408881d90596590415380c302de10ba110c057034e04440ec8221059706bcbe98adc8443069c22b80010f0a015c08881d92fa604142aa8add036611aa0d3c54d0902069c0bd8839035a015c0af80010f0a4f9408285b126aa4e0498a91c709d245f20d3c54d00021e1424081ad08a2015c0af93e5034e0d74990933b260a46cc2749150834f049c1f58001020a0fcc2409825035a059422881cd107235bc0ba817906ba115c11082cb089e0fbc18a955b129e210408b81a6898f1cfca8244b3822e37c224bc5cd19fd124eb4981390ca61afc0108a868903153402b800108ae04142aa857310724e04386937688a31144240837b00ae0d940bd848e89031144240448f9072241a240c05706f61534082845708f7155445d44578e5a1cd43d5405780be015a21bc437259911168fc9147030e4132138cf351cf1015e2a684570bf617c402b838103b206c40db81b502be11141a3834512161af436287370e7e044c138847a888b00041c0815f088a1e841fc89c912322b1457c8aab13d22bf450c858f2ba911162408001024e0fcc2d883eb0889120600087850b661604235c35d01f74ce498f91ff260603ec8d844578a9a015c0ec81b1036a16e40af8525000206342fe812707f2115c23587ab0e5e5b24b70835d13ae113a235c5fd0e6e5b2400085b906ba11aa22bc3f92fa60004292945106ba11ac3d583b50e5e5b8422b446b8eee1dcc22bc44f06ae1202227d3230e1a4c7202bc05f031a114402b8aea86af1fac37780e080af06dc1bd81d900ae115c227818d0bfa14e41508357310e1bec22885b90a4a049c1fc962308d6120671d8ddb1c2239e473984af0cc111ae22183f688af015c22b854d06f606dc29c80010b6e16c420483f30c61015e02b8457006215320f6ce5702de34f202bc18d08a22bac0d8845103b217c422b85670ad21f04b11857b031a06dc0da805703da08a41bd834d0f56044c39796e113ae119e1fb80e10886119c71d4443822e104a0f6c7330ee61c0c05884432f29015e02b81ed022608a61fc812682271eac09398250e5e541408941ed88a20d9202bc4510e6e1ddc3b9805706f6049cbe995050452044c4eb91eb03da093a233ce111cfe116e34c8d3c88af0dec2288127020a0fe445d405795d22aac4f48afd14ca015c4e0445180021532227c7012b560a92226c7c10d661aec20498668883107c210910488332ac42bb42b988820ae420c4441857249a4307925e887310e45f087f717bd10e63f887ed17b910dea749285086e4132165c2cb2dc110c63d1879d0e811066310860b24c5102e9e581c4880f255cc69440589c20f5429d430d85320c321fdc00101a50f461af83d087df2f345ab836916d90f8662a87e918a50f763448773077656421ecce551c7234ec668816f08710abe1578e7e87a30d6c5e542138eee084a108c2111b26167c70743cf843a60421aec8ff06ba52d218ac4131c2103b607683152fe50f0e70383b38fde380a18ad5ab062903ee07d8596874f054c192841a874b03540678fc68747125c249850e864f03ccb2e82bb31de091419343a195761ec2189c0ed2ca50b361668312872b38942938e4c871f164cceb8e2480ff01fcc6e86d7065d0e361f783e9072d0c8e7098e90863f0c8c190808285c71fbc6d242cf859e0b8a188c7bb10350c3e29785271c450c06180945285630ac415a42e385c60c3c306861126e50b8e933926b0c124982167c2e3059d0ad615a860b0c26499a187d3770c464df2180c61b0c3e185c92f42b18c0a0ac2167c2cf0c2a49a2171c6010c0e180c92f42cf8c3218749ba42b5a6fa189493542b18c2e187c93442af8b1e395a153d68f1a790a368ae930b05c24a4a141cc6306d63532139c6c10e7a14f4a22426b98ce523c6a84091811602bcbf9809108f908fe91d8a9d0e0d08f6402918a84771ce484f41258fe20492119d02f224e064c90f42319a7a334c73c949118a904963fb812483b7076c884901b030e477204ac613012907b60f681ee840b08fc11b823124e907be0f78281050a3ef20f7c8951f8507b60f4818703da0a04142908c83db423c14191e483d31064891828320fd079e60c866719ed076e0ed90f103023f920edc19302fe) (ReplayFast.packedGroup 6 0xd6cb6640cf845e0f4402f805708261fac22184af15e62bdc5e58171099616c421794a1049e20c408e914f22ee24ec294852d0bfa219c063898506ee0dec84293f92282441c9b5911b0472033c40b424f8fd62f2c575829b0596093a0b8c7eb15d60a9c2dc8171328e1cbc15e87370f5a1ea418c8677145e39c20b8c7eb15d61d9c3db824f059603840b882bf04e10b2e19287b11ce219dcb66429b885e172414d42a782f65bc456b405f87f6017a0c2c55d030a15920a5c001134d04e6160874902171eecce940f982de0b12054c4b73321026e32386d313ed01de65a8c39111238d202fcaeb00be38ec69e80771cf2042c0a58cd280ef017c69e8e7f06b2015c03b8cd3027239fa03bc325013639cc3d88c550cee5b345e6405f80be03e408580770b721b943f580e106ae1f7471c8d3b1cee0f644ad89570be24e6405483b12c8a0d74a0b40f980be015c1ae85b90dca1fac71c8d3b0ece0094629809b01f22f2a04dc773064a221202fc09b0216017c71d8d3d19a639e40a5c2c71cfe38444e99905129600ba02fc09b02161edc3f58e391a7639dc16083571c1e1d54257805f111a052a085c0570eee0c943d887ad0cee1cbc3a194f3040e0a9c71d8d3d1cf2384437e84af0f761dac371810b0cc90a9e3db80770dca104c3f58e391a7639dca869a2b095e042e160965e81371dcc02b82a70136134437d810b0596143c34483dd2b2219bca0093f901c204e473f8e711ade0d5c4d142cb83b202f40d3410b86ba4fc407081391cfe0d5c1ec810b02ca0b2a09cc7eb0d9a38ec7398e1113a61dbc323813881370a9c1ae89d701350b2e2aa8572854f015c15383250ee61eb43d8872f0d1253cc194839b03b250140e342a7864a1dcc02b87ad0e5e0d94b7081ad0705015e02b854c844321bc110420184023952139c5ad24b108062e38dd8835734a42e38cfe80af063400080571c76149473f8e1113a61d342578bcd06c2556c4a588cb276503361558867122d02ae406894f14d101de3b387651c69015e066805700ee02ac00087c3278e60942d882732c460cd4045890f03821cbc39b873f02aa224203bc2a72daa02ac153840900ee609406685250be216e420c83d10af61fac20980a9088638e4257875509aa1d9c46388d112a622ac43d98d309ea048410981ab01c102ae0668057000202aa07cc7eb1a760d5c07099c501f102aebe993c72c460d9414e80ab004608043f5844317966634738402586d6009449b42a7a78e033402b80010b6e02c4b118334853708bc37287b70ece1fac72a8cd118a612dc1b682bf01f209c64ac883b1ce105c637281710fb903e63ee876901c1033614d807702ca16e40668e111cae1624af2880d129e16740008e7e805f0d6401740cd84e20cc41538077053617f4b7d93c7037606f402b80010426132c54e81a520b608ec11e817104fe219c1bb848501f2281c066882910462264422836f03a60bd491c40f99fc6406482380f9074a1d2a138c2a72df64f1c02b800104e10a9e33a8076853701dc02b856b02f60004b7d93c704e32a7411fc365034908be3f58e3880ef576403b4135826a17bc809817f1fb108a6120993c844343ec807818723a106ae15f82f513b9056e83591730326498a086c10d137504e625789f6821b0dc480d81951fc9026e070810d1c7239fc70784af013504363f589d30451042e71c8e7f1a76383c738876f0f6e56fc16384af0c8e1d449e6409b81c21fac3b48d3b324e22341888e7080f3285c0414077821a015c3d3810b04a60fe43cd87a100023dcc09c807702aa01e404d971280f3015c0aa815b00ee094c04d8057038a1c740e49a1507060d3412998472c6607bc14d829900f22b5c0b98939107216c426584c3035600acb1f4079844201e441c827080f305941fc85250f821024b2183ad088e15ecce082bd00f208bc1ab80e11c7639fc7088e73095e1dbc3da94130e9a1e1a117c3ef1ade1ed41178a1504b60d5c07086e7120239cc347888f08a610aa117cd1d092e34f203cc0e1045238e473f8e711a76383c5e584af0c8e1d4403c42298fd638ec22d8e10844316dc110863906ae10fa09cc10d07f2153a086c10d0216015c09c81610f3e1e940d38085018e09b20b8c24f06da03820afd96f018104e608681390216015c0af81c5038e0404062822882bf04e4086810b00ae0904cb7865d2fa60aea09cc057021a0c943bb815f02e2043402b8139038e031408581c502620c943bb815f023608a6000952508ae08fa09cc10d00ae0c943bb815f027208a4109415fb08e01f40af4229a78e5f4c0dc8aed08fd04e619280570595043602b810b045e0584b9b8377064a000411481c5027204342aa81508453015c085822f02c2069c3cf87a5010a5cdc0728377065600041d39633076a01141e8805713760bec114878e845f015c00082a7045e07140e3815502720404086808b047f155419a422f854e042c02b800104820724072822f10725bec2d8823e854f0a9c0858057038e5e2c1a582cb8002375a153c10b03de4eec0008057045e20e438e811f04e316c491d41ef812607ba117c057308e000456b8dd684531f6c13841ef81ca06e418680c88217015cb238057308e07bc0b083250656069c00a810b017e143c57683f12e6e0e1400087e7018e0d34c238ad713ae08842b8857b08cd))))) (q (q (q (ReplayFast.packedGroup 6 0x12bcc69895706a20b1c3aa9902862b379402f8c9f06a236dc25786490eaa228c12d8b9681571e241e69383079629741c6864280ef015c03b80ab062a349c718816f1b8e100472683590d9a0d1e01d8dfa862b1fac7179475058a37143788d2500be32ec1b487690fba08064ab88e931d237e2055c0ab1c9a0804178c7f51c95080602f820081571fac69282f119761fbc724836901550bc602f82c58fde392203bc07700ad03e62e380f8845f176cad241df928a239c4a587b5096e163cc4d407783be0bc403b822f058a0c8a165c4b702de171c09c80f8858b08d43f783691bd22bc45ee42af8ede12dc2c7816f0535077e117807703ba0abc6718ded1aa23fb47128e910f021eec2c582c10ec267cc73585db03be319c162888d1166658c0b296eb038a36a49e5859f07fa1b3c24384273316060475d42c58bb6232c43a84c913be15ec18c98232fe218fc0aa80fc855f08bc03b82350ece08bc03b81dd0512173401281df0fde337a012c7ef18c60d4401241df8f0259a49c283ed06ca0e140ef864a85131fbc6f442358fde3532117c0770fd668b403b87eb06b2077436687f50582388ca8985a11c1a124209dc5a111bd041e08b998a819f4f2c42a40978fea37aa044c7f51cd101de04b80890ede0bc406785eb1aa23a2471287bb0c8e1d4c2c584af0e4e21ec03b40cf8ede1edc0678d431a2e191c3a982bf095e1c9c43d810706b62dd2083da1d03fa2dd2067c7b70ede0b1c1b4833d015658dc72e80cf1ba102ae05581dd0bb6611c3b9872d18ee08bc321813b2e6e1e8c0d380e72c2a143c09a83e902f25644b7440ab8bb61f043b981dd0c9e560cb2880ab0c7e169411a40ab85e202aa04dce07055e312a04bc08905e21fac04b82012c59025e04487eb0ede025c6a2809b1a31025e04482f10fd617ac3a7876f06b2080404b858f02de041a04bce07012e397a100c77303ba193c2ed98470402190c31f85a5046a04ec0d387a301ce143c1f495910ce65fbcc9e413b870e04ec3d8423583ba190c3b995830f5a129407381a684030774100822f8f4a375a100d6230a9202ae2a581dd015602141c3832b2f7a161400a88528137168404d41078536042c34d8562819f298420340898112017c6578c7b19c6335425787510f760b043b383510c8e1c9c43d9a1d03fa2d7a044c089095e017c3f58cb081571f042ed96930391022602f885901121fac63e40898e9e02ac38f87671962335c04486cd0b42045c01789cd0922252c1cf83191196324426a8c770a4a4fc2055c7eb1962335c04bc5a1005e0c444a540899992328466b858f015667f203bda2f3439017e0ee836527a1015e02f80570f7e017cc968057019e015c03b800101420bf4687407780be015c0838089040201dc00080a105fa08bc70582fd02de12dcaa385b9012e36ba117c2fd02de12dc705822f0b8e025e2008096845f3264cde8c1e84030224083805700be080405082fd1a1e17ccaa382fd30320d346168ca72922382a100c00100ad022602b8089019f000405082fd1be1022602f8057020e57b404440978aca52e4cc94089b2560004afd80a10dc20bf403b8d0f011200047a480a0811312dc00080a10ec209743dc82fd300a36bc705874905821004c4a407780020d1c050405780ae025c08380771cee028433e864900be134c72a87b91c7212dc3b087490112334415f82d9125e314c4869547332666ca044c05f09a638e4b888dd933262434474822f02ca581203bc4d900af017c04b84d309961dc4b6d810700ae38e45798e551c1e58dc0678dd91cee1b9ca8784010ed60ec447688eb03f6290c45e891111ae14a4230848d15de43dc27d870b046a5fb432c882501120a2405a4057812e0804083805f09a616c426586cd00be1dc4b6d84d300ae4f7caec96f90b721af403b86770f521ec439795b72e6e0ddc1bc9445117619e4c2787248403017c0d5d5d9042606ecb024107a8de017a03bc1070356201c03b41ab835620344a795ce835712dc2ae995d0d4a0c3464c41079c4e372472896d32b9d025e02f835d058a132c04b8e391a76395470784b7058205bc17e87550142041c668876f0216518411741078eaa045c17e8e5502de0b0471c84b715ee2bcc1789711019e3764117840111da23ac08580ff117a21d427385290a5a12344ef95ad3439025e02f835d058a132c08380a128c2080468e8d291a1e06ac04b8cfe8403041c050877127b2518416295d90b720b04100802f128a0b2c4738314840337f41008c2c85970b044a293bd0596658c050816f068f0bf46fe43159872310c6169901183d0b2e1608945277a252ccb1816f1c4e37f4b7c99050dee3942162c5f3020e576405042af86ce1e32117c0cf045d08060b793db32c5033e1008e38819b1be4a7e405f819e017c07780cf1cfe2f3436d8e3b00be0b1472b82af096e573c4a288e732ba376c16580cd04ae1a9c1a58cd3061b1dbc4fb42cb855e395c73f8bcd0db6573c4a288e732ba376c0b285630d52033673f8bcd0db60abcae7894d10be0d8406695151ce50b1673f83611c22581c4a6894b10be0b2c0bd82c48597384425787b519a61dbc15f883b1ce50b16b0f8c5512fa39ca14dc74f06be1f1c4fb89450d4a627a138c401283a6572127c64913ed08be71c8e55058a37620a5c1212c49033e0a580ce82e3) (ReplayFast.packedGroup 6 0x26c36682ae807b077401e95a700b100f63b782c7007a30d425783610c8e316a01ec5a30d9a00f202cc059183107be1ac8bf3196209742d0802f128a4ef40f78cc902de17ac19d41ef83ba07bcad38c9083df32c436684af139a0e7c66b41df8c861ec4b2e8386835313dc0d484cd0849069e3ae8cb8810b1be43b998e503ba17941c18385041e0cb43d281a70a92021209dc0570276017c3f59a2c83331d743b38d22830b1e040c2413b833204ec3fa87eb1c96388c74684af0c921dac0ef41eb8bca0774c2380c70e0207ac10a93bb06165c1a09dc19900ae00a42f287eb03ba1e040c287f51c96388c2d0802f03de252c465813a83df0d643fa859d18ca0b044a293bd32c507ae2f281dd308e66b4cb784f90212086a09dc16502de07ac734813b1c0d07ae0e2812d2c8212fc37c8781308e59040e3873f0982031405f81eb0059064605f80c50f020efc1dd865b03220864041419980be015a0c7c4af02f10616268826682974e140a58316819f100425b876731a6129c4ab88e90aca06140b2818b031e43fc067901282f31eec16087552c69041e3f78c62816b56fc5f840ab8fde36d203bc2c1020d01666b8866733723242014c0570052179c03b8059015634946838d310dce063425b85c7080202d460195452b421d6c3b883b91a9a0ec4cc9890d122623a445f88db0aca119427d8165016604840e540b58802171c37385e72b4234b41dc8c7b07620834577890d122623a445f995d08c215ec2ad40ab80b2678c2f396df2b4234b40558e491c5e30fc7228179197502ae37480ab033202d40f787613326243448a88e92732203c44080f9198e08345e441ef9cc6336c0b780f9112611ba05acb231cce02d474541999bd237446f28c9f02f305bccde40ab989230944e580b518bd01de02b802900ee02acb6f87f51a4502aeb6f8d2d0bce5684cf1835903ba1fd461e8e4302ea32e203bc057005201dc02c96df33c6179cad086e903ba56841dc876b0c921ed40c686cd0c7e15ec05583b10fea34bc2e3835732b902ae3fa8d0480ef015c01496df0156179c0ee94691a6e1b8437b86ff2cd61d6c03b41758cd666845054077831a18fc3fa857b0d9a0d643da800302ea251401787c70e2e05e46da8199016a01dc62341999cc2317412e827082f3331464e80b519b105d61ac88e7277a05d4a718c4733fa308a0baccc533fa3272055c05700520166b6f85e703ba51a469b80590d761bfcb35873500f608a42bc407784ba0d9c14994e280b3179c0ee94691a6e18fc32186bb0dfe59ac39a85a50af205e4b7481c92c96106a014c05700ee01640148e4d1a4e371c36683590fea392c0558e3102de10041a340ab9c8e19247268d2706b21b346e38dfb00be1d342d08cbd0f8e1db4163894d06c222d42568c771afe121c51f8e408053016403b80570fd63714a858029058a38bc69280ab2aaa0da402f8cba815708047174029858a176c7228d25157a37143db8df903ba017c65d80ab18ee169411784ad0c7e127c1fa850f08ae0aa433b8029187d02ae6be86cf0c921bc43db8d7d07fa2ed412d941b3375016603b8057015605d47478ded165e35443b583b1016a39ac2ed80591d2219f4cc989131222236c49f8e25064612bc3a3852b09ee1e640ee8121063207140e481ef070d02d61d886ed0ed6192425b85c7080203e447688eb117a244446b846508c2123487b84f309f61c2c24486812fda28c432c882504c202d202cc0ab02ea01dc02b8e25095e176c6a887bb166a3a3c0ee805f19c60d4402c857b0b3e18fc3208da90a92127c63b850f08ae0aa433b802918cd01666a882c71c4a12bc3dd876b0c9237b402c8755123501661638e25095e1eec3b58649122243dc33b8755115e21cc4638e251fda004402c84d482eb015c03b80ab02ea68b40ba83b90ed619243668d1900be168425789f718f905d60ba81990c921dac3fa8e23095e077e160836083331fd4746417582ea06640ef876b0c921b3402f831486c31ed43a685a12b8600ba18ac5eb062a58b415789f70b42381a1abc2712c8a23b218accc9096e163c2e3874f13e6573a0efc3590d9a610c7328a2b1c3d06666f38dd30ed6163c6dc874d005e0b040ef417582ea066402f8a0f0b4200bc4a585eb320906662ed83590d9a1ed40ee805f19ba387c3b782c70e9a168425787c7129a252c4a288b512624ef435386a506760594b7581c51b4604042438427030706040c38eba82eb0d643668de700be32846dc82c70e9a1684c82842881571fac03b8057030608d402b80770fd6060c36e80ab28ea0a240cc83b10fde0c5473340ab80ae01dc3f58183051206641d885cd0bb60774055817506e106663f78e8a8307060c68383b9033234c402f8c7b0c921d9c15f8d17096a25da0ccc5db1a0e0ee41d885cd0f6e077402f80ab18f6345c9a484af057e1d54ba741838dba060c1a88198833b07749e84199a8ea06640ce83b106c2017c6638315880203e447688bd12225b720cece6301f220344ae805f31a60da466d41999ba2017c64f82c7032b0da419e4183862a17341ab83b106ea07740bac5db0156496c0ce8183033206549b7920920ca45ac0ba97c92f1a190a1bac357076217342ed81dd01560dc61b2932886c30ec42e6876706d2634c4ad89572c8a4e64a0b43578ece017c66d8e1d06d2)) (q (ReplayFast.packedGroup 6 0x154c74409b813623f462381751cc1026e3dd8cc51986026c6594013802602740b7840101f2003c59e8b5102ea2e8a04ecc2b194a05d4700407dadbe34b42f395a133c65abc0ee8d370c7e66fc3ad857b0b560d3403e809d02de12c40838349172a04e4c5a4107980e31fc0ba8d5a813b30746e68175192d01f660d8c9302ea36ca014c0030052015a038c4b700e501561a882c10eaa042a014c055006a00040148dc71bf638c4373816f31d210040078bb6805300bc0ee802880b31004007402980b201c43b08351059600a2017ce231c0e36e41a8802e80ab00d400080550dca01f404e810102de63a4200800f0fde2eca080c7ef1c5902763728def173605bc2e5840106a20b043688719001e63f203ec6e50ece01f4257809d02de63a420088eb001e0c4412f409d813a4ea4ac4834d0e8612bc3b387bb05821fbc056cbbf1cb6029632381fd05b502763f78d87177e4f5472d407d8dca0ecc0b7840101f2003c3f78ba480ab00d4000805503ba01f202acdab1b8601546dd407d813a12bc160807d0b12373c5c78a031b9502765c58db11a060baa042c355069101f63b38351058202ac3f781a302ce373a038c6e71cd2392c5ef816f0802003c07c40299cd2397c0148bc280bf1c6c3ae8e2d1af6178c5d940599b8e374c0c78dea80ab1d74cf9403d97be3a1ca8989d8806b176c2d381dd00026072017c761059500a634182ea8007015c0148005005e000c01480571aa200d4c308cf5018e34943b385e503ba66b45ba996f02ca029c0908109007a15f4acc80551a2e0eb4241849903d612bc2cf820100fa054c19b93eb07060aacc08834d04ae61fc42e886111ae210445b81a8807b28b46988857096e17245469943116100d6017800300ae00a46a882351aa2300c6928d1700be31ec01e83b9041a12bc3b387b7006a1924435890c807b021411a400380ae000c0028028800700a402b8003007a077406385e532de016410040558afa0efc02799ad159e098c1e740538e021dccc72870107ba075c02a403d8052000c02b8025830a07aa010cfed229d000e02b8029005e000c0108495007a014c24a832305c61b3cc8b81070506120c2f281dd004a655418987ef0c7e39245938b2319be588c16381a508e601c2012c323020e125417186cf322e0a0c24186350fde39245938b2319be1dbc163847300e212bc083802506a2045c0bc8f7b1d9a13940808ef480e30b1c257876f0b3e0d34a71888f111a045c188875502f222d44658875013a0ba426a82ed0d4a19341ed831b029e07fc213884d014a204a01ec05703ba015c01480210932126c2f29847063e375a010c003005e008401e813f05060c8c0b78107322e1bcc2c48a35058900f602b81dd00ae00a401780030bca190c2a980210c8216d4038813b2aa602b4b4483f1007a5fd2056c057004200a42f2808b0159063e3b099f28277154c1f58b7104fa6102088c1c5279604d2056c1c9038e04c4c5c403db08200f442b822480e3179408886f90bca014cc3a9553142e0642010c00300ae00a4017802103ba02b414185e52b4e190c03d86952c4601c4096c44b0e1a4932038d6152ca601c2056c5e50df25c1c2078477017e190c2a9970902c25b3a010c05703ba015c014802f00060084a6540279d2219f474740218bca00840d7822f0bca19042f280210af6009c13381c72c465854056811b8fb6076a013c69500f6594cb7d8026815b1eec7268e911d1e389404dc64900ed009e429855300f60aea010c40f02221be43c095852e0e11dc0968161018a0efc16681ee8007015c014802f0bca0214130849b092a000ca7a85b500be0a0c04d82c70276070c12e949d041a34fc31d854b031e08fc08d8027004208ac8f3921f030202b4817423f82a20cd41a69615304e0c1a0c7c85706264f9411582328007015c0ee8002816b18d4b7d905a800700bc02b802904c2017c141849509061e1404280030bca08fc31f857b05261ec49f8867733960e0c0b287bb069a063c6338c3f18662fc462f80b5095e0b1c44687552b91063e1a6816504ba0ce444688751196223c47c891105825d840c788891c8a3a3c58c8da11c3a1dbc25786e5022e05e4d0e89df03c209c4bb28edf0472053ccc4418f99b632bc65d8649293a063a149c319041e273c4fd8b1b06a2282a141d48904d509c66d086cf0e2908fe31a99550a964f9424a8313047d070e7228e8f067a398a038c47f00e2070a130c05703ba09820d7c5e50c6e6554c1181af16e211fa133c1c7038a4f2c4b78134816b237405a426184c20cac6eb426180ae00a42f2864314be017c0888a93017e0802114c6f907761a24c7942178df21dccc7280c300aa0eec34499068403072420d81c683df2b3c54340c38ee61a2c061408586ca02120ebc2170d1653f20cac7ef1ccd06461dd831f032104f60838c6680a7014c09e87ef02de39346d48761096e02a42c5813882770b1c6338c3f032a312204dccbb19c62fc4663836b0135014e7248e9118c6014c7338283013705bc531402f80ae00a4002802e807b04b40eb81c4805f1fac09d8057005200bc693835f1a321d3436685a10f8e252c2578c7d0ede1ed42f5883b1a8900be1ac803d197a37ec2d0802f128a4ef4a718c41335a20fc5db403d83ba179401e99ad32de106c02cc1531bad00f61ac81ef007a) (q (ReplayFast.packedGroup 6 0xab4d04943700aa09d4083809f19aa077442882c9065253cc192821329a6047c1038245044204841478ac305c213ec22c8eda813b22d4a3a891101b250ac3b3989d021202746198bf10eaa316415f8647123d02764e78213186606ec08b875501390426434885f0ece51d412c836d055a682402a809f020e33540ee82c90eee0ca4a79821329a653dc08f8207048a04840dd828f158613ec22c815a820f02bc64740d98ece2d244d4836d16be0b249d694f3064a084c0578207174e04840988aef022e1d540f084d509f62f641cc8525075a087c9f8820880e3025c056800300ae0a245cb8c2504b201c45388a7514ee1d9c25b989d0ab251d4084816d02d2041c42e885b10ea239c4a988650aba1a8c3ee84031abe0db464f82c9275a03646db8825022e1d5433d4107820e3092084cc25125223b442f810792fa377a04bc003020e02b402b87eb0b1e025c0848bb706be572c4a582f110ea2edc0268cbd057e37ecd0e81fd1c8104262c7813a812f163c3dc8dc7173212dcae5894b012e0424026c2c901520134a794107815a1fac2c7810706be1d3c36687c7129a217c6208bb7027f25f472041078b1e041c09dd9fd101a042e4a7859c820f1b34ae7894d10be041c613410999421dbc15f883b1bc1041e1af8b9912fa3782080d525089103660ee832929e6534c1038245055609b4a928ac3051e0364b1840af83ba0b249d68329042602bc08f85b5247606ec19a40ad8006015c056809b1cd638bc3b395111782040466382bf1c0a58dc72e80a58eaa0d6c05241018202026c56c80a9027d040604d8e6b1c5e1d9c6e8951118920404663836d057e634c4ac963710763972080c09b1c5e39aca3a9637020239ac3b38dd10de254440ca8bc10da238143aa8117189209641ad93ad0592077456c832929e60c9410994d3023e4fe43cb9525048a2b0c08381bb0efa1c34b668e5c820f450c773911d210e45cc16a84552d71040662481dd1cd61d9c6e895111c0a58dca7a85b50eaa0404663836d057e634c7c29576820316d47028d8905924eb40578bc111a64f2cbb0973703825114bc5838681f3509415d40ad8006015c3f5809b1c6202b4703962d144a03e47188cc90ede58b408086cd13ed04063238e5e81f3045c0ee874f15be0b249d68bc30db6581c4e6894b0732232c26a84c90a4a39a402d83250152084ca6981bb064e54942249444815b026c7188d8b0b461b644a588cb1c0e58b40f0839f1cbd02a6b0f821303760c940f9805a813b1354292805a8137176c15340858ed2069a03ec35b17c101c61ad8b9680c31d247f68e25144a14ac07f402586b62ed2007c6fb0549000e009992d001e004c001805700e201840128d2680e317940ee955e804b33dc0388d331a3216245bb8025180a00046a796bf022e217446584c880c3015c001801300fa009638080c70bca1ef40ee99ad004a65bc1008591048204240a9863f0706169c030407d80ae000c009800f0bca0774aaf807100021fbc02fc7b719e62dcc6978d4118020ffc372981e801f004cc9680130006003c02b402984b661fc42d88e7277a4e3a007c00f0bca0774aaf80010052017c03e809b010a063c5db40858b12021204dc18f1afd01f62c48bdf010a369a02fc0010b1217940ee955f02de1b9402f8929146a1fbc47688f106d20daca35807d07fe27fc5a3802516b901f660a80251919017e37280010ab2017ccf98589176602146bd400f805217940ee955f000205bc3dd807d1ae2593c5d480a907fe0d5412d80a711da003c34f870480fb000437287ef00fa17246fb407d8bca0774aaf800100f660a46b68ba501623aac2f14035a7aa397a014c029000201c401a40779cd223f466440298052000403d85e503ba557c03880770c7e02c42a996232be601f43908e690d06397a03bc02900e2000403d85e503ba557c3dd857b016201f47348d8b178614ac03b8117014e3a9cb118e9280fb12bc00087bb0ece1fbc1a882c10eaa02b203dc07b2ad901c62f281dd2abe00042d3939f32aa18fcbf887352ec260bcc5781550e421c3c0af8724806b0404718402980020f0c2f285a7081e6554cf494190d5a024450781dd006a18fc32087db0169004e0018057002600a42f395a1077234b4cf196af031a5b7c03887b900fa12c42c4809d01f2348c5fc809b18dd03e63b583b10b8e65740fd88ed0a56244460083e718f102762f395a1077234b4cf18d0517ee31ac04dc67d0e8e0b6203ecd0b19f234542e399930802267c486848311d2683431e40718bce56841dc99e319fa346c69783b133261dac33e89131222236c49f8d0d095e1d1c29584f70f32048418c81dd2c660e1a01ac5a70bb615d4bb081dd305e48ea014c0130006015c00080291a12353c6938d190e8e14ac01a8d330802171c2c4811701fd00a602b800300260004038807d005206643db85c9096e1fbcac493a91a0a34545138a230e860d346a084010b1225dc08b864711da23ac5b980ff1262533442f887503fa14b429482bf0cd20bbc159868727f900a6014807d8fde348a014c5c90fde00a468240718026015c00180010fde00d469740558da20ab412c82788053348c679807116e5004e00180570052179cad099e3031a1ba4b6f807d031a34b42f395a133c65abc0ee8d370c7e66fc3ad857b069a004c04d816f0962) (ReplayFast.packedGroup 6 0x611c3c280550a92152c08f8201017e022c2878a93070e08b4122824b04a60334a858525000e30fc5f88c4918be30cc25b82bf0c92162408b805a800f001c3ed905b0c6a04b2003c03303b60c1490c828d0482064c06a836d000e65a48a194150cfe336a013c061004e014e436809c804f018403e805318ce01e4633807d17c2009c038407997c20b242f281dd308e1e04c5d80250cee01c6b668e8880c3014c74881dd0bca338c18e80711062219c4c298610e02018404f996f1b5202445f080270c860c240539793209501c667180531d221d24726809b1cd612dca888c6700e2009c16c8e8e80e3014c7488ce3063a39343b0809b1cd607742f286f900fa01c403c8387018209b410088350f2e3dbc338870d077e5f347b3407998ce2f8415698dd1ca62f8403c84952fe636a40538e9880f3190c7ac969f0e1a3d72038c31d057e39bc7124053813600ac7268be11cd612dca88805280b71d54a4240558bca0774c23807880a7338c15f8e4d0ede01c2026c0110006015c026809b00561fac044858f0b3a1fd44a6835f17be533442f80531d1a198c743405397be0614632897d1d0d00ae04d85e503ba611c054805b29a6014c48e8549048a1e5c1128ac108fe00ac1e4404d80ae000c02687eb05e2026c3f58089096e163c3da859d0fea252c670876f057e20ec743404d8fd6015c0018011013601547188cbd06be2edc2c782bf2b9625344a5885f009a391c324876d149e37ea026cbb7009a04fc620405580aa028a03cc20f03bd015625b858f0d9a042c46788db014a02b402a9861335a059414d8079192102b63b5876f19b9015625b858f0d9a01545f9824f18c101562c786cd2b9e253442f894b0e9e0d7c25b81dd0f6a179402a8b6119ba09d4b08988f05ba324424a864331e232c202ac58f0d9a573c4a6885f12961d3c1af84b70f6a0afc14d89f7311e05945ed81c500aa4f2c0c140a5896e163c3668773009a02b45f9876f0536059405240ad809a1dcc2c786cd2b9e253442f835f015e1dbc05640af8b1e1b34ae7894d10be0d7c25b80a502ca0a6c056cb6112fa335a052c6f903ba17940e293e7038e0484ac080c5075a136cad184f68147026c664876f057e026c3da8e072c5a2f0c0528e5e813b17940ee98470139027e0ee85e5335a0904cb7409d9062031c433870104360adc9dd840d061611f204bc89906e502163b38084809b1be43b998e50bca013203ccc510db1014e37c877331ca08a42f282c90652030c03c86f90ee663942f282c9042e0ca406185b503e9013641880c7130a014c10e804d038d01862f281dd308e20c40638985306e0874026c17701760efc2ec40258f024eb4c839797004a0eec10c81730262038a012c781320e5e5c1df810e8023004402b99e300ae000c00885e709a65b7c275804d0bce13ac0bb8d2d2dbe077403080250c8501860ee85e71a5a127cb74993d040203040a98386809b179c69681dd311200961209633327a63741c340118006015c0568097004a00447268ded0b8e10042ac806117c212dc3dc804d19c61dbc15f80719c4a02947444011812e02b401280110006015c1628bb50f72013465d8df90ed20afc25880a51c7d004604b80ad0006009402b80110b1229242ac9475118210042c484b70f72013404e856500e223aa04ec04d03ba20c44b087c302ca60cc3978737023a1a5c04581c12a025a4a038c767195e231470b4011815a025c2ac94750006009402b807132ba23ac4768401096e1d9c25387b9013e004446b87670fde2f74368809d1d1602bc66f88c506fd0046026995d11d623b420084b70f72004405187b9057e2314a868a4f1c2d028e5af8cdb0da20272008c04d32ba23ac43a88ed10be533420084b71062099413f87b906621bec3b98303023a09ec0518123019e385c15f835b022e1d540088a4f01fe0c6417a8ee70a4a1eb475b872f037660ca067d95d11d612dc3dc88c481472d7c4fc8caf06de33541ad81170eaa225c0fe952f01fe0bbc15996a0813f657447688b50ece027c05182e2815f0b240a540a38fde50ac5ee409fb2ba23ac47688b5096e1ee42ac80af013e50ac0918b5e813f041c15f883b1b3502761d883aa80e301c43238dde80e31d9c25b87b900e20594494828911d6013464f80d71b6d01c63b39833057a36dc5cb80a51bbd009604b80ad004a15640388a251c4901c66f68c671c9a10043dc995d11da2f84d048e8880c301847484025812e02b40388dc5080230fcc4e87b9004a2ed412c82ad083a38fa038c0ad012e000c02b8071013a1624524855928ea0774067858918660db404f834d06b606745af409f8ab251d40ee80cf080216342c4857b096e62743dc836d020e03642b288ed11d6235c0518b5f0212027a051d47506da041cc4e80a302122e9a06cc57b02ca32bc051c1dd059253cca69834b048a03e204ec559118101c63b380ad096e025c2ac87b90006015c038840132ba129c47688eb101a232c43a809d027a0db442f87ef17ba2c8c593835b0da2015413a9437014607dc38b87231492045c26a89dd0a5a14a49fe409d91ae232c488947501b20d6c45a94751222232c46b80d928561d9cc4e809d013e305c61981170eaa078426a83990a4a04045f882bf10763162080c1dd275a0c94a69834b064e040204fc6d110d2217c3b3825906da)))) (q (q (ReplayFast.packedGroup 6 0xc00387fb1b6a34146f187bb058202a201bd17724ce064c8374027aec2047426093aa800b001c008800300021fcc2384003800a000c3df8010800b000c02b8011000a4ea401b8027000203bcb8094553356080c2bd995d11da22d42e384b70fde014c6b68b87274e3662029c073090e097c51f8ba4804f004400280572752000c026802703ba0004b808383011e58f43f780a2806f004400280572752000c026800700aa0004a2a857b006e01e402940719bba01c46da40798fde02ac6ee8071a7aa357201bcb8f1b5a35549ea8dca802300dc003801100e201e404e80a50ff63922052d5d927be17cc61f8e2f014a3494160835102de5c5c4499962814b51bc72286492bb217cc71780a50b7206ac65d82bf0eda37e403dc4b52a1d01e600887f91b8901c601b8007002201ec04e946f00e2100404d88ed117a01e42e087fb0dce122c0564079adf21b840088071013623ac46589ad11da22f4200946f0b82122c23083b11c3901c6a37801100f200442e087fb1d1601c47104079a8de17043b897d91cc61dac1d880791c0902b623083b11d1501ee01b800700220274a378de50c921dac0568d070f760b0403d40ad89a637443dc801128de37943b586490ff637a40d58c9f057e01ea01bc037000e0f1400840898b061d1201bc037000e022203dc5871b6d00de0038011006e01ea030cd191a6600e629386a0806f001c04e8ded00c2004424585c11aa2162c3c285ff13a638941ca84af0eaa26b401b88cd11a2232c43d88fb13be18a411c81d1039e3a2471284af09162ccc597864700721dbc9fe83af073a1a141f240a98c921dac2c3409d800e1fe40084061800e0224030409b8b066572048c3e9095102263f9801080c3001c008807b00c2001c0088089013a3a3c6f6876b076201e471240718ed60ec403c4061800e004403d8007015237b4008809100c239accae88eb119601c2048cded00222cd4044847900fa2f840bd848b04161f0c2ff89d31c4a0e544d688cd119622d442f88fb276e18a46d481cd34261024048857f04ca20c437d86c70866047404d40a9800e0276008859b0dea26b4467810a813710ec3be40898b720a9c51d4079935a23249e14007b25a001a010c0a91765001e010800700f21fcc3fd8e4a80f3001c3f9802100f20d6c04d80ad000e03bc3fd8e690b06022203cc09b015a001c3f980ef013a2f0c5ef8b770b0601e204dc0ad000e1fcc2f899e90ff6026a056c3c5000d02a671e93a71bed02962ff815681472efc72d88211b0d02267348d4f01122f7a04fce232a2616548bb409d86a2195a04dcda71c462f7c04ad3d51d0d02167348e2313ce53ac4d64079896e16ec0b787610272157a03ac35b06a20d7c5ba402180421fcc00340218002001c03a808500f60084000807900fa01843fc8d5117c20226160825b02de0cec44997468043000403c807d00c217fc04485b133560082044c0890da212dc085880d119e248cba389ad0d4a0594186855119610216000800700f6001c042800106ca01f403080890da202544188867130a0aac9fc80610bfe026c74485b1023a0b0c712409b896e572c085894d101a217c49197470d521a940b29515061a587c66b4095800e0004030808900fa1fe46338e25135a233442f809192fa3a22044c00117c2042c46789ad175102160008079000d01f61af807c80eb001c000807500f71fe47264075800217c41538365000e17fc04480c70e0215f4acc804f07d20edc50b8075277608540414075811215f42f880070bfe000415383652b320fa41db820b0e021f04076858b01225d8404a8a0f0dfa12bc042807b129601d204ad5990afa013c1d183bf012a5b0456740918afa013c06385f1081e1f042bc983503961cb439a81d50925022600085f1054e162c1b28007012202242ff86f904521dccc728a170a1e026c09383532cea0e0204dc5ff07122484060854f074102563b986f931ca08a4b4d81a50e6a1cb409383530d161eba048c5f1054e000404a80070bfe0004ce686f904521dccc728090812b022400340918be2001c2ff838f0b6e5d84cf68091056a4f1c4779653012a48ea048c72d03b2049c4c940898dfa1fe4042ce251d1e12bc3b580399aa238943dd82c1007101ee46589ad1a32386470f876b062100e63aa803880f31fe47354071935a3892030c59b0b0639aa02dce5b27aa361a02acde11ac22e649ea8db880a72de45ca8b8b171a0ffc3a4852b022e172407f4005800a0d8c001404d8bb65e7201ac035228248e40c99046806b660c0cb819b1fa9001e02b8005000e000a015c11b0269009e5e18d8b006a381a012d043301a48ca003c5e503ba03bc1b183bd3356023c02d4005800e015c0028010800f00440018057009a001c0298057002217940ee8003009a001c04d80270056009403093ad032a04f43f78e4917ba12dc2e482ad00aa1c3445882e3092a190c483807b0aa60aea02ac7ef00aa2f72030c4a3070e09b4a314055a5fe5494060826d20ee548c053849505c5009601585e503ba611c16487813176009433b87ef18c62f740b88e84800f026c0ee85e5000e618404f9888800f009c04d95110bca0774003805480b704343ed82fa80ab04f40ca87ef0de602147248cdf17ba17241b68259055a1f74970895b018221a410080b30521001e04d85e503ba) (q (ReplayFast.packedGroup 6 0x3c60009929038e022c069812703b500fe001803f01d700241c1403f800664a457587750042054403b89410f621eb40b1825307da1cbc53f88350d22549c01f80eb0782059c1c18dd7068205dc0784167801a0cd20a8c003325217b42f085f702a25d841c1871d02d200040b34169837617842f684dd2f8e2bac26580350f0a1dd4004823d0f624fc41d482d1007e08ca0a8c00302a200042fb85e10bda64a41c1816786c601620a8c0030bc217b42d881672c4600240a8416780061784c948aeb0eea17b42d885f700421eb4397838302ce0cd4075890f06c9059e9e581c12f1622820afce8711ca2f7a084c7ef0fea2f847448c671eda5b3204dc4f9308e68540e4851b013611b41f4810882ab0774c2397613252190c0b180f306ca1f0c564833f068214f40b981770b6a125424e842d08762b0c32f8a9f0d8e092c0f887030efe2b2c81540b9835a0d12009c0e30026078a04ac17b288d024604882b880ef4f2cbb081c48043000cc948387039a07740ea81d9017200041c0834d06c6055401080d30fe61fec023892b1a9e388c12d859500ee67a404a8da680ef39a403b976309c505561c380030bee17b405c838106c600040ee992900b3034c3f987fb1256353c7348deb02de1b9c02c9716828b1fec0aa4125aa6a1f3c3e885af0d6650b205cc38703b207540ee8003325205141c0815f001204944a087b1020a06b40d98a7f017209241c8415b8b161fcc1ae4145870e0e040da81b703ba000c0ad82a102be00240a2803f0f61057e1c381dd0295056e1c38381036a06dc0d8800303ba64a4006810515d600240a287b1007e0a1a01ec03d1a9d02ae055853280ef05bc03b415785723cdc15841558fde08c20a9c7f50fde0c8a02ec43d2f0a01742da414f90e21e2a0a5c06f0005047e00185e100dd03e65ae8b73168e19ac5eb40df81f2037c08f41478f261c820a2c77527e2147a0a1c92d011d05062a09506824b0024a83401183ba000cc948075088a275c09287d901720414008413f801a054209dcd871cb634bc4088bbe8273097c5d28b95177e191c34e807a826b0a2c954412b826a04ac63141358fe21fdc6334131979a1fa45e5412b8fda3192093c6130c1614ca091c56d0a3901aeb4e806a82431ac417a82f32329047e8be819f20e5010e02185bf1886172c62a411d985a0db4653406b8a3a038c39f8aa8804f1dd40134025804a6194035923282371f0c398808c822b04542264101828e0402087c1370381042eb62841482131dfc1e341078f866492059c41f0165037e1e8807d06be1eca03cc7750f0a532435d86c532b217b4b72995309721374cad851d0a320b3c0dc80df054a0844bdb89d7267e4d3c92583db00f104060a090d081ff5704bba941105c902a689a819320750196054900a801f60cc13282a1001e019207ed7010bbe00b45518d4a81f3453c16f9302804304dc01040ed835a00e428e40e38e521cb428e4011a0a600448ff40d9a60645040c491f681af146c027877f2d162a9206ac14d028a45da005c03715ea08f411d800b0465024607381b9012100e639f84bd0071033e9338463231503361ef83d326d1031e50b847f2716616a062c1332fd2140449c98b88123024428d40c3826e0722060d5c105c902ee09b878301f90296c2381370f060292059c4210882050c86440af81160722056c1c70266611c0f880bb15460e5c28b9847054207c405d8aad15960e4c1a740ab81563f840c090ec8157064c0bf9002815302a47e8818121bd02a60c9817f1fed0296d0a809a81473a7c79181931da502163c18084812311b404840218f061174042873f0041027e5768522811b023404d409d84860794405401f811a05f400f809a80a7014c920409b90ae2a94099817c811f151c2a28082811332a464d8cd712ee3302042c1372c521172035c26921f501a60358069065d01e60a6949480c329fc28f4057854203a4bdc95ab0046003c1134055a87a1452029d14d03264142026d099247a0a2c90e4039811a0d0c0be402fa46e44fc0c99044804f047c08e9623025500862918013ab822bb2008c187229d001e2d898a520a6061c8ff4005904e5eaa001c0030022001c000800500260d8cb8099ab040600840028011000e004c3f780ee800b004400080050006001c01787fb1c5a370c55b8ab31bee1ee42de86a10eaa045c25885312a1e14d447588f110ea210c01387bf28de348c7218351058205bc4ef9a1d34225724ad6402f8b0616546f74005800a1fec0018011000200bc3df85f33256551c69199e9197230f41608bb308e635ea017c0050ff6009e001801100021fcc72540058022001c02b804d0025000e0088003000a001c013807928de1efc00085c10dce122c0c6802f00721eec1a882c100a6100404d808911d622e44658461135a0ec470d40539cc21dac029402f800217fc2f997d90fca67a439a86bb094215e49ba982f0a4e60a48354027802200040028003000e009c01787f301de0214030402f8bfe17f4000854d0b8214bc3b08faf0fe203bc03082c100aa00ba013c0110002000c2ff854d000a01e43f9830f1c4616544d688cd116a023c2d48027013d023e0008da728562f7a03cc7fb000501ce9b9916f032e497a02ac5271f56161a01ccd15007234ba029ce031cc219242c3400580220014a3787bf0002) (ReplayFast.packedGroup 6 0x10c2028c0510c4a5252028d987242e08dc40a404d8046000c0108159001e06f40d88005023217dc2f085ed0bf216e457580ef06c650e41c282fb0af616bca9a86df0e5e5174ab18295009a028417e811c809b1f5c3f8805106da013464e8cc5195a1894350405197de315c6238c2318620afc323807a809b01341b6835b16b900c621c812b003207a43128971026a42ca00cc05101ba0a1400c4023801e00840bb8173000605643e181bd037606c400281190bc217b426e8a9d2fb6613c06598dd2efe0e143c280010012598404a84cb01660c0401187a30a2600bc01881d31092525c01f80cd26e646fc29b9364807f5254389807280634954930909f24b253bc067402fa5f248b497783d52929008e00185e10bda1752010c003007e003c0d88005023217842f6800106ca0e1401888c28017108c82d800b0e49003e00185e10bda17e4002800f00421dd401181592e6e00bc00487a50a8a5a1ca28829d024a0b5c0db837d03b216c4265850f0ffe00b2017c003000a0084b9b800f0bc200bc000837902cd00be00180050042008cb9b8775001e0a740ae81b5068a0cac0ec872f0e7e01843d440238042003c00185e10bda001418c800106ca008a010c0290042000c2f0800506f217e4b718024804701d426580068043003c00185e10bf200a414e8113007d00763c887d8801f000c002800f01d25ee400e802100b215142874021801e03a400280030bc20de4484837d2f72008c0da8029011617b418c8059064a0004195807500ae088c2d884cb314a4adc0109333217246c496b8149005d00d601a89d6801f0164000800300b6056402c8029011617842f6800500ba0ddc195800f27ce088c2d884cb011600141bb80030bc217e4143405d8bc204fa02dc059000200a400185e106ca04fa02cc003000a047c01f815931ba0d8c4844047811609da01fc0030bee17842f685f900b100ee312949500c606fa005c23d00160bfc11940358fb21fc43fb826a805f0344151402da962273a015c04707ed00a6b9b80048043451c8fc818b263d004628d804f0a4256ac008887f01d9004628d804f00d500160019929004200140ee837b00220004bb39527004b034c3fd87f3136d0046010800506f607640ea81dd000664a457587752ece0414012802b0caa00a4122824b128e00440d6802d054e05dc07e85b101bd00b60ad80e102421ac48d782f925690046001800503ba64a45758775004207540ec80250caa00a412987ab0e5e09144a387b1056e00ac08297670f0a0dec006834502b6004407d902b02665c2a014c08f005100ae012800500060774c9481052ece00841bd81d92fb6042c006890902b64cdc8a7931f23fe1f6c07b81ec8053250453f87b0804b001400181dd32522bac08297670f0a00841bd81d903aa13742f685f7036206dc0da85b101b200941e887f300f9009607d91b121724c7c8ff810104a65c5417a8129010e29fc9968833264e209ca5940058042000cc948151007e01dc01d802d000a14fc2a1802507060d8cc238029153e00ac01a97f7005d00d62a1853f01e602d432f89470fb100be320812d0b4e1f6427c80ba80570444c6087d8804b00fc00180050a8600840a88077308e00a401286351576051c01a402580420544001803f00ee001429f8543007600b401280290056611c54f8363325219042d385ab09f202ecbfb812d0fde03d40f38a0f014e045c317402b8442071c3c98835029d00a638e9880804b4ea4bfb985f0f1e1e4c0124005800600840a8803f00ee00ec01682ab3252058c20886430c7e120c2bd85ab1e6e0e0c1a68363308e021455d802902ca215cb1f86cb000a00f4372802b093209b41f49471005e1c549268927124a1f6c3eb88f711d24e6409c952f0cd266ec044402f8c8a0f5c68980a700e2016c2e5830480572aec1558a9f30021f6402f95f5249a04ec07c8d1306921912002c00332520544010803f00ee00ec01681630c8618fc2d58f3707060d8c042984715761044155834d0052215c04d813305a606e43e487bd0bfe13743f793131ed2283cb82811700563f9c844916d08be174c00288f480571e4c3c8802e8053053c110802b0f26353c5ef8e690052369a01dc54103f205043d8816300962aea016c05d02ca000c0108151007e01dcc9483832fb6611c03285431bae0564564802d0c8248ec01a905b15761f6c39087931d2233847118e690e120bdc51284b1053500b602e815100420e0cc23803f000601942a1853f1bae05dc0b98341067e2b2454f834d325215ec2da803b01ca13143cb80c9049617740f8802d09560e64084806d02be3a42036c1090fd60dfc09e8bdd0d265b3201dc0030042054401f805d0706019431a857b308e150c29f8dd71592056454f834d02ca01dcc9494c100da03ac0788e911c462f7c6f5803b1cd103c652487eb0512337c09e8e6706da1da423a40eb8fde1fd47f68ce31c4a37b473582bf29f20c743b188831ece39ba01dc6db080200ea032c1550c7d0176001802102a200fc03b992900ba150429f85433182071c41a87970116053c0328221022200ac179879319c10176c9481630c8618fc02e80ab04421e54c2398c1038e04440158abb0f623384179806507160a649f387d8807f000c075803f0002000c0a88077325203c40b2838306c6034c3f987fb0079))) (q (ReplayFast.packedGroup 6 0x1b7c0584019801203a40058003003204dc02240198012586400199290012077400280d302ba0cbc12a973706fa10f40154015b2b616c2008c00300120774037400f81d200440d689088013001400781610016000c01180190c8200241908015018500260048023003a009c001800f00160014000801b0e4a5a7c3af4027801601da00ec009001e002c002801d0005008e00180050016003c004800100361ef40b080190a7e18d42d385ab0046009c09b815906426304d0a89b3308e0e1427c885702fa2a8cc6787c900a9009e00180050016003c00480010036006431a85ab005e008e0009615018663740584019801e588c001800500160024000801906c6008c09b8783038a685407f99f532c9008e004800f000a0004060401980060014005800f00120074000801b107a599c00c401d8002022c02380c303410026001800f003a151400287a50a82002400580270eea058401481a50046611c3154029803a0014192832b000664a40058027001e150400485450f4a1dd40b085b1054e24b4011862b153e296c17d80751242275a011c003001e00742a0800907090076002800f0016000c00d814b2e6e0074011864102d600a443140238006003c002800b0036008c0ac9466804700a40078003000a002c011402fae6e5a7c429402981160076002800f0006002c00d973701865a7c00e8863003a001400780030016030c011c01b02965a7cb9b863510a50076002800f0006002c061801b029601a400e8641038e008c189401d801e000c002800b0036052c31a801d00d26374b298023ad861d641c280c503910076002800f0006002c00d9737021e5a7c3ea401b82c2094417281370f0605640e281c9342a0394576941133ea148a00bc0ff0b61003e00580050006005c321863f001e1dd419680010656006c025820f15860074c0083e92da216d200ec0030016005c321863f001e001419680010656006c1c2804b158616d415383648037146caf8804f158616d2007c00b002e18fc32180050046046400199290052003c0dc809301c6146c08184db07d211b400d837705f60434c0087db2a6a10ec216807d01460a5a00dc023001e06e400580170c86000c199801b08220d8c04d401b801e008c1998017001606e400186430a3611b41f4809309b6039c25296c301360d0406b868d001e002c00180230372146c00b86430126136c31f80e708da0fa400281190666129421d842d02065b0c04d8107053e0d0406b833104fe02cc2ff992900521374b71801b040a1c3c926801d005e036c0df81d304de21143ed8468805f49bc88587db2a2500763fa87ef1fda2f8474481fd223d006e4b8803100661a4c3c883e30a761fac04b88e2801f002c0028003001e006c1288f6b0391006e00b800b0036000c002800f31ba01a43218023023264a4014831903920e14097968306c602dc150801d0e1e49343ec80f50fde0ab42f58a2f18b500764b88031003a00ca00dc0050006002c0078069002e18fc3218023325200bc0979683065e0944126838500361f0c15381770a7a0d0419f85b5086a10ec21680ac806702a49154031a08244ec0c992308037001401796830046000c005800f025e0cbc12882a131ba01a400b8643016e0464c94802902a61f6400d40198e1e1e3a00bc0050046046400199290052002c00b80490372038c28d80190eea0cb4000832b13e214743d480210106131425c84bb2476416c05f80bd0e4a132cbe28043050208ca00cc0030016008c00b99290122034a00bc0050046046400199290052002c18c84dd001e005c3c2800100320d341bb842300620ac491d905b0e4a1f6c4e98e1119a639fc11d8037022e0afc14291070922053436d803a8063006401180950032005c00083648037493438789708033008c0018005001600a408c8017000264a418c82fb034a0e140868019054e16c200cc2ab0fb600042c580530c1634f45e682e71ce5005e001800b000a008c08c99290052005c158923b20b61f6cada4017800a000c005800f00460464014802f025e0cbc12a825110a601fc002800b0052000cc94802302ca0464007802f025e0cbc12a82512d060a844298385069a020409998dd0876005c3de83633346034c0be809909524fbc0a287f30079005e00280030016003c017812f065e095412680293252008c08c82512d060a844298435082e00c405083e1026200640f48971002e006c3c88134805f002c0e44023800600a4005800500460124017864301ce102c14e83770c66071409780b70e1e053a017c0290006002c01780270002059a017c02900160014001802f03b602ac09380a1038a1e4409b812f2e06053a017c00b081500a600580290c8618fcbe4843d2c2a071a014c08b000664a4014800b000a003c0ab8023153a5f6cc17984f00ce032cc6e87850eea0004019807902360234265853d015e0e140639661005e144421888ba805f000cc94800b09ba010406a802f03a600fc42480cd292e01cc9bb840526c90106935924b10ee1f6c6ed4033800216c415394668047002c0e340218eea048a007c159021e656c052400b800600840ac87c3001e06f40dd81b1000a04642f085ed09ba008c0268785000216c426581a520b608ec004833f06ee010405980370846002c3928ec5013a0a14019805107c60f5439082730a1a) (q (ReplayFast.packedGroup 4 0x64a400081dd03b20df41958105001a004c00780070972654c0d6851c801f0cac0ec83790eea057400787a314fe146c9fa804b035a2a5ca2240138a8a023c54180490ffe0a84016400f8eea5f8c3d4851d0e5e02e2003c00500120de4001800b002200040ee81d90656003c082992902ba0c6400a801314fe001c28d40158a8a28740474013800a00241bc80030016004400081dd001e0414c94877506325f8c28e8007835a056c003400f8006002c0048011000207740ec8005065600341bc877502ba005400995ab1212003c0d68039013d0056a64892d0229004e001800b0012004400081dd03b20014195800d020a0c941be837932521dd40ae80132d3e007cb7880b702b64cb438992d68027000c0058009002200040ee81d9000a0cac006810506fa0de4c94815b25ae1c3c99c400d801a16c40d6814300410046002800902ba002c001837903ba076400a80110fa2005c09b8012802b00240ec81dd000a0de40ae800b0006005400b81370f06004ccb29535097216ba00bc003325200240ee800502ba0cbcb9b824d06f2009200ac00903ba00140018019002e005200cc009000a0df40ee8379000664a400c815d00160cbc12a8247049a570400685b1035a0ccc153851b054201d49c58035086d006600480e9000a0de400c80110fa6) (ReplayFast.packedGroup 0 0x1800b00221dd4002800902ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38680 : (runProg 6 (evenMask 217) (s38680,get4 s38680 0) p38680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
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
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h26 h56 h64 h78 h79 h86 h90 h95 h96 h106 h114 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38680 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,Z6773,(R u1 Z5 1)⟩,⟨(R (R Z914 u90 90) u114 114),Z4373,Z7359,(R (R Z914 u90 90) u114 114)⟩,⟨(R u53 Z1885 53),Z5232,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2455,(R Z5763 u106 106),Z2455,Z2455⟩⟩,⟨⟨(R u68 Z173 68),Z3579,Z6894,(R u68 Z173 68)⟩,⟨Z1134,(R Z4557 u106 106),Z7510,Z1134⟩,⟨Z2029,(R Z5444 u106 106),Z2029,Z2029⟩,⟨(R u56 Z2673 56),(R Z5855 u114 114),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,Z7074,(R u65 Z415 65)⟩,⟨Z1361,(R Z4674 u114 114),(R Z7688 u95 95),Z1361⟩,⟨Z2219,(R Z5536 u114 114),Z2219,Z2219⟩,⟨(R u117 Z2848 117),Z6217,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4154 u86 86),Z7170,(R u14 Z654 14)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5131 u86 86),Z7849,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2351,Z5680,Z2351,Z2351⟩,⟨(R u121 Z3040 121),(R Z6570 u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z6796,(R u65 Z28 65)⟩,⟨Z961,Z4402,Z7424,Z961⟩,⟨Z1943,Z5263,Z1943,Z1943⟩,⟨(R u64 Z2471 64),(R Z5786 u106 106),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u14 Z236 14),Z3635,Z6944,(R u14 Z236 14)⟩,⟨(R Z1176 u95 95),Z4589,Z7567,(R Z1176 u95 95)⟩,⟨(R Z2077 u120 120),Z5463,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2728 53),Z5998,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z493,Z3809,Z7095,Z493⟩,⟨(R u96 Z1425 96),Z4708,(R Z7738 u95 95),(R u96 Z1425 96)⟩,⟨Z2240,Z5554,Z2240,Z2240⟩,⟨(R u57 Z2926 57),Z6310,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4179 u86 86),Z7232,(R u14 Z670 14)⟩,⟨Z1734,(R (R (R Z5151 u86 86) u106 106) u114 114),Z1734,Z1734⟩,⟨(R u14 Z2367 14),Z5700,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3092,Z6658,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3456,Z6827,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z4485,Z7448,(R u4 Z990 4)⟩,⟨Z1968,Z5284,Z1968,Z1968⟩,⟨(R Z2504 u128 128),(R Z5806 u114 114),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z317,Z3689,Z7023,Z317⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4618,Z7616,(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2128 121),(R Z5482 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2748 117),Z6119,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3866,Z7124,(R u4 Z554 4)⟩,⟨Z1481,(R Z5066 u86 86),(R Z7773 u95 95),Z1481⟩,⟨Z2274,(R Z5574 u114 114),Z2274,Z2274⟩,⟨(R u121 Z2945 121),Z6382,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4228,Z7280,(R (R u79 Z752 79) u95 95)⟩,⟨Z1805,(R Z5170 u86 86),Z1805,Z1805⟩,⟨Z2406,Z5720,Z2406,Z2406⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6721,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3533,Z6861,(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),Z4522,Z7475,(R u53 Z1043 53)⟩,⟨Z1998,Z5306,Z1998,Z1998⟩,⟨Z2623,Z5829,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z361 68),Z3729,Z7056,(R u68 Z361 68)⟩,⟨(R u26 Z1302 26),(R Z4649 u114 114),(R Z7657 u95 95),(R u26 Z1302 26)⟩,⟨Z2194,Z5507,Z2194,Z2194⟩,⟨Z2806,Z6150,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z592 68),Z3889,Z7146,(R u68 Z592 68)⟩,⟨(R u14 Z1520 14),(R Z5101 u86 86),Z7806,(R u14 Z1520 14)⟩,⟨Z2319,Z5662,Z2319,Z2319⟩,⟨(R u57 Z3002 57),Z6493,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4333,Z7310,(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),(R Z5192 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u79 Z2434 79),(R Z5742 u114 114),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6743,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3333,Z6777,(R u1 Z12 1)⟩,⟨Z922,(R Z4381 u106 106),Z7380,Z922⟩,⟨(R u117 Z1905 117),(R Z5248 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2459,(R (R Z5768 u106 106) u114 114),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z187 1),Z3589,Z6899,(R u1 Z187 1)⟩,⟨Z1141,(R Z4564 u106 106),Z7526,Z1141⟩,⟨(R u56 Z2036 56),(R Z5448 u114 114),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2700,(R Z5862 u114 114),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z424 65),Z3783,Z7079,(R u65 Z424 65)⟩,⟨Z1375,(R Z4686 u114 114),(R Z7701 u95 95),Z1375⟩,⟨Z2224,Z5541,Z2224,Z2224⟩,⟨(R u64 (R u56 Z2870 56) 64),Z6234,(R u64 (R u56 Z2870 56) 64),(R u64 (R u56 Z2870 56) 64)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4161 u86 86),Z7197,(R u14 Z658 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5137 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u14 Z2355 14),Z5685,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3059 64),Z6602,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z6806,(R u65 Z32 65)⟩,⟨Z968,Z4413,Z7428,Z968⟩,⟨Z1949,(R Z5268 u106 106),Z1949,Z1949⟩,⟨Z2476,(R Z5790 u114 114),Z2476,Z2476⟩⟩,⟨⟨Z251,Z3645,Z6961,Z251⟩,⟨(R Z1181 u95 95),Z4594,Z7573,(R Z1181 u95 95)⟩,⟨(R Z2081 u120 120),(R (R Z5467 u106 106) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2735 53),Z6010,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3829,Z7107,(R Z518 u15 15)⟩,⟨Z1430,Z4725,Z7751,Z1430⟩,⟨Z2244,Z5559,Z2244,Z2244⟩,⟨(R u121 Z2930 121),Z6326,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4184 u86 86),Z7238,(R u14 Z677 14)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5156 u86 86) u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2382,Z5707,Z2382,Z2382⟩,⟨(R Z3099 u128 128),Z6674,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3471,Z6836,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4490 u114 114),(R Z7455 u95 95),(R u68 Z1006 68)⟩,⟨Z1973,Z5290,Z1973,Z1973⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5814,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z330,Z3708,Z7038,Z330⟩,⟨(R u121 Z1274 121),(R Z4626 u114 114),Z7639,(R u121 Z1274 121)⟩,⟨Z2148,Z5487,Z2148,Z2148⟩,⟨Z2753,Z6124,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z561 4),Z3875,Z7129,(R u4 Z561 4)⟩,⟨Z1498,(R Z5071 u86 86),(R Z7779 u95 95),Z1498⟩,⟨Z2285,Z5579,Z2285,Z2285⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6410,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4242,Z7288,(R (R u79 Z756 79) u95 95)⟩,⟨Z1815,(R Z5175 u86 86),Z1815,Z1815⟩,⟨Z2413,Z5725,Z2413,Z2413⟩,⟨Z3203,Z6729,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,Z6870,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z4530 u114 114),Z7480,(R u117 Z1067 117)⟩,⟨Z2008,Z5419,Z2008,Z2008⟩,⟨Z2649,Z5836,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),Z3735,Z7060,(R u68 Z371 68)⟩,⟨(R u26 Z1311 26),Z4656,Z7663,(R u26 Z1311 26)⟩,⟨Z2198,Z5523,Z2198,Z2198⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6158,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4130 u86 86),Z7154,(R u14 Z606 14)⟩,⟨Z1566,(R Z5106 u86 86),Z7823,Z1566⟩,⟨Z2323,(R (R Z5666 u106 106) u114 114),Z2323,Z2323⟩,⟨(R u57 Z3012 57),Z6514,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4344,Z7333,(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z5213,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2438,Z5750,Z2438,Z2438⟩,⟨(R u64 Z3265 64),Z6752,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3341,Z6783,(R u1 Z16 1)⟩,⟨Z945,Z4389,Z7399,Z945⟩,⟨(R u117 Z1913 117),(R Z5252 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2463,(R Z5773 u106 106),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z208 65),Z3595,Z6928,(R u65 Z208 65)⟩,⟨Z1153,(R Z4569 u106 106),(R Z7535 u95 95),Z1153⟩,⟨Z2052,Z5453,Z2052,Z2052⟩,⟨(R (R Z2715 u114 114) u120 120),Z5872,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3789,Z7085,(R u65 Z431 65)⟩,⟨(R Z1390 u95 95),Z4697,Z7721,(R Z1390 u95 95)⟩,⟨Z2230,(R (R Z5545 u106 106) u114 114),Z2230,Z2230⟩,⟨(R u56 Z2878 56),Z6270,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z4165 u86 86) u114 114),Z7205,(R u14 Z662 14)⟩,⟨(R u65 Z1694 65),(R Z5141 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2359,Z5690,Z2359,Z2359⟩,⟨(R u64 Z3069 64),Z6618,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3425,Z6819,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4470,Z7432,(R u4 Z976 4)⟩,⟨Z1955,(R Z5274 u106 106),Z1955,Z1955⟩,⟨Z2485,Z5795,Z2485,Z2485⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3671,Z6976,(R (R Z280 u78 78) u86 86)⟩,⟨(R u56 Z1195 56),Z4602,Z7582,(R u56 Z1195 56)⟩,⟨(R u57 Z2089 57),(R Z5472 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2739 117),Z6070,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3837,Z7111,(R u79 Z531 79)⟩,⟨Z1447,Z4730,Z7757,Z1447⟩,⟨Z2253,Z5564,Z2253,Z2253⟩,⟨(R u121 Z2935 121),Z6342,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4206,Z7253,(R u79 Z735 79)⟩,⟨Z1782,(R Z5160 u86 86),Z1782,Z1782⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z5711 u106 106) u114 114),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3103 u128 128),Z6682,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3495,Z6843,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),Z4501,Z7464,(R u68 Z1013 68)⟩,⟨Z1977,Z5295,Z1977,Z1977⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5818,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3715,Z7043,(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z4637,Z7645,(R u121 Z1280 121)⟩,⟨Z2157,Z5492,Z2157,Z2157⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6131,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z574 68),Z3879,Z7134,(R u68 Z574 68)⟩,⟨(R u26 (R u14 Z1506 14) 26),(R (R Z5092 u86 86) u106 106),(R Z7788 u95 95),(R u26 (R u14 Z1506 14) 26)⟩,⟨(R Z2291 u106 106),Z5586,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2954 57),Z6454,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z773 14),Z4250,Z7296,(R u14 Z773 14)⟩,⟨(R u4 Z1822 4),(R (R Z5180 u86 86) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2424 u15 15),Z5730,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R Z3207 u128 128),Z6735,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,Z6875,(R u68 Z165 68)⟩,⟨Z1090,Z4545,Z7491,Z1090⟩,⟨Z2016,Z5423,Z2016,Z2016⟩,⟨Z2662,(R Z5841 u114 114),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z378 68),Z3741,Z7065,(R u68 Z378 68)⟩,⟨Z1341,Z4664,Z7671,Z1341⟩,⟨Z2208,Z5527,Z2208,Z2208⟩,⟨(R u53 Z2820 53),Z6182,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4135 u86 86),Z7159,(R Z625 u15 15)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5110 u86 86),Z7828,(R (R Z1576 u15 15) u32 32)⟩,⟨Z2342,(R Z5671 u106 106),Z2342,Z2342⟩,⟨(R u121 Z3026 121),Z6526,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z859,Z4357,Z7339,Z859⟩,⟨(R u68 Z1859 68),Z5220,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u79 Z2442 79),(R Z5754 u106 106),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u64 Z3270 64),Z6761,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z6789,(R u65 Z22 65)⟩,⟨Z952,Z4396,Z7408,Z952⟩,⟨Z1935,Z5257,Z1935,Z1935⟩,⟨Z2467,(R (R Z5778 u106 106) u114 114),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z218 65),Z3611,Z6936,(R u65 Z218 65)⟩,⟨Z1161,(R Z4581 u106 106),Z7554,Z1161⟩,⟨Z2061,Z5457,Z2061,Z2061⟩,⟨(R u53 Z2722 53),Z5981,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3803,Z7090,(R (R Z487 u78 78) u90 90)⟩,⟨Z1394,Z4703,Z7730,Z1394⟩,⟨Z2236,(R Z5550 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2917 57),Z6286,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4169 u86 86),Z7223,(R u14 Z666 14)⟩,⟨Z1712,(R Z5147 u86 86),Z1712,Z1712⟩,⟨(R u14 Z2363 14),(R Z5695 u114 114),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3076,Z6638,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3445,Z6823,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4477,Z7440,(R u4 Z984 4)⟩,⟨Z1963,Z5278,Z1963,Z1963⟩,⟨Z2495,Z5800,Z2495,Z2495⟩⟩,⟨⟨Z304,Z3682,Z6997,Z304⟩,⟨(R u96 Z1216 96),Z4613,Z7594,(R u96 Z1216 96)⟩,⟨(R u121 Z2121 121),Z5478,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2743 117),Z6106,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z543,Z3854,Z7115,Z543⟩,⟨Z1471,(R Z5059 u86 86),Z7764,Z1471⟩,⟨Z2266,Z5569,Z2266,Z2266⟩,⟨(R u121 Z2939 121),Z6362,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4217,Z7269,(R u79 Z742 79)⟩,⟨Z1796,(R Z5165 u86 86),Z1796,Z1796⟩,⟨Z2401,(R Z5716 u106 106),Z2401,Z2401⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6716,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3503,(R Z6850 u95 95),(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),Z4509,Z7470,(R u53 Z1027 53)⟩,⟨Z1984,(R Z5301 u114 114),Z1984,Z1984⟩,⟨Z2582,(R Z5823 u114 114),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z347 4),Z3721,Z7051,(R u4 Z347 4)⟩,⟨(R u26 Z1293 26),Z4644,Z7649,(R u26 Z1293 26)⟩,⟨Z2161,Z5500,Z2161,Z2161⟩,⟨(R u53 Z2761 53),Z6142,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3883,(R Z7140 u95 95),(R u68 Z586 68)⟩,⟨(R u14 Z1510 14),(R (R Z5096 u86 86) u114 114),(R Z7794 u95 95),(R u14 Z1510 14)⟩,⟨Z2295,(R Z5657 u114 114),Z2295,Z2295⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6469,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4322,Z7302,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1831 4),(R Z5185 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2430,Z5736,Z2430,Z2430⟩,⟨(R u64 Z3220 64),(R Z6739 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3569,Z6888,(R u68 Z169 68)⟩,⟨Z1100,Z4549,Z7502,Z1100⟩,⟨Z2025,Z5428,Z2025,Z2025⟩,⟨(R u56 Z2667 56),Z5846,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3757,Z7070,(R u1 Z389 1)⟩,⟨Z1349,Z4668,Z7678,Z1349⟩,⟨Z2214,(R Z5532 u106 106),Z2214,Z2214⟩,⟨(R u117 Z2844 117),Z6202,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4144 u86 86),Z7164,(R u79 Z640 79)⟩,⟨(R u96 Z1644 96),(R Z5127 u86 86),Z7838,(R u96 Z1644 96)⟩,⟨Z2347,Z5675,Z2347,Z2347⟩,⟨(R u121 Z3036 121),Z6546,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z877,Z4363,(R Z7353 u95 95),Z877⟩,⟨(R u68 Z1864 68),Z5226,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u79 Z2446 79),(R Z5759 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6767,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,Z6774,(R u1 Z6 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z4374,(R Z7365 u95 95),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u53 Z1888 53),Z5233,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2456,(R Z5765 u106 106),Z2456,Z2456⟩⟩,⟨⟨(R u68 Z174 68),Z3581,Z6895,(R u68 Z174 68)⟩,⟨Z1135,(R Z4558 u106 106),Z7520,Z1135⟩,⟨Z2030,Z5445,Z2030,Z2030⟩,⟨(R u56 Z2677 56),(R Z5856 u114 114),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3778,Z7076,(R u65 Z418 65)⟩,⟨Z1363,(R Z4681 u114 114),Z7693,Z1363⟩,⟨Z2220,Z5537,Z2220,Z2220⟩,⟨(R Z2857 u120 120),Z6222,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4157 u86 86),Z7185,(R u14 Z655 14)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5132 u86 86) u114 114),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u14 Z2352 14),(R Z5681 u114 114),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 Z3041 121),(R Z6581 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R Z6797 u95 95),(R u65 Z29 65)⟩,⟨Z964,Z4409,(R Z7425 u95 95),Z964⟩,⟨Z1945,Z5265,Z1945,Z1945⟩,⟨Z2472,(R Z5787 u106 106),Z2472,Z2472⟩⟩,⟨⟨(R u14 Z242 14),Z3641,Z6949,(R u14 Z242 14)⟩,⟨(R Z1177 u95 95),Z4590,Z7568,(R Z1177 u95 95)⟩,⟨Z2078,(R Z5464 u106 106),Z2078,Z2078⟩,⟨(R u53 Z2729 53),Z6002,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3823,(R Z7098 u95 95),(R Z514 u15 15)⟩,⟨(R u96 Z1426 96),Z4721,(R Z7739 u95 95),(R u96 Z1426 96)⟩,⟨Z2241,Z5556,Z2241,Z2241⟩,⟨(R u57 Z2927 57),Z6312,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4181 u86 86),Z7234,(R u14 Z671 14)⟩,⟨Z1735,(R (R Z5152 u86 86) u106 106),Z1735,Z1735⟩,⟨(R u14 Z2368 14),Z5701,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3093,Z6662,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3458,Z6829,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4486,Z7449,(R u68 Z999 68)⟩,⟨Z1970,Z5285,Z1970,Z1970⟩,⟨(R Z2505 u128 128),Z5808,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u79 Z321 79),Z3691,Z7025,(R u79 Z321 79)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4622,Z7619,(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2131 u106 106),Z5483,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2749 117),Z6121,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3868,Z7125,(R u4 Z555 4)⟩,⟨(R Z1495 u95 95),(R (R Z5067 u86 86) u114 114),(R Z7774 u95 95),(R Z1495 u95 95)⟩,⟨Z2275,(R Z5575 u114 114),Z2275,Z2275⟩,⟨Z2946,Z6394,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z753 79),(R Z4230 u114 114),Z7281,(R u79 Z753 79)⟩,⟨Z1808,(R Z5171 u86 86),Z1808,Z1808⟩,⟨Z2407,Z5722,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6722 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3534,Z6865,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),Z4526,Z7476,(R u117 Z1062 117)⟩,⟨Z2001,Z5310,Z2001,Z2001⟩,⟨Z2634,Z5830,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z365 68),Z3730,Z7057,(R u68 Z365 68)⟩,⟨(R u26 Z1305 26),(R Z4650 u114 114),(R Z7658 u95 95),(R u26 Z1305 26)⟩,⟨Z2195,Z5508,Z2195,Z2195⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6153,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z595,Z3906,Z7148,Z595⟩,⟨(R u96 Z1530 96),(R Z5103 u86 86),Z7812,(R u96 Z1530 96)⟩,⟨Z2320,(R Z5663 u106 106),Z2320,Z2320⟩,⟨(R u57 Z3003 57),Z6494,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4334,Z7314,(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z5208,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2435,Z5744,Z2435,Z2435⟩,⟨(R (R Z3260 u95 95) u128 128),Z6744,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3335,Z6780,(R u1 Z13 1)⟩,⟨Z926,(R Z4382 u106 106),Z7384,Z926⟩,⟨(R u117 Z1907 117),Z5249,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u64 Z2460 64),(R Z5769 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3591,Z6914,(R u65 Z202 65)⟩,⟨Z1146,(R (R Z4565 u106 106) u114 114),Z7527,Z1146⟩,⟨(R u56 Z2038 56),Z5449,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2701,Z5866,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z427 65),Z3784,Z7080,(R u65 Z427 65)⟩,⟨Z1377,(R Z4689 u114 114),(R Z7702 u95 95),Z1377⟩,⟨Z2225,(R Z5542 u106 106),Z2225,Z2225⟩,⟨(R u56 Z2871 56),Z6253,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4162 u86 86),Z7198,(R u14 Z659 14)⟩,⟨Z1659,(R (R Z5138 u86 86) u106 106),Z1659,Z1659⟩,⟨Z2356,Z5686,Z2356,Z2356⟩,⟨Z3062,Z6606,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,Z6808,(R u65 Z33 65)⟩,⟨Z969,Z4414,Z7429,Z969⟩,⟨Z1950,(R Z5269 u106 106),Z1950,Z1950⟩,⟨Z2481,Z5791,Z2481,Z2481⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3647,Z6967,(R (R Z275 u78 78) u86 86)⟩,⟨Z1182,Z4596,Z7574,Z1182⟩,⟨(R Z2082 u120 120),(R Z5468 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2736 53),Z6017,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z523,Z3830,Z7108,Z523⟩,⟨(R u96 Z1438 96),Z4726,Z7754,(R u96 Z1438 96)⟩,⟨Z2245,(R Z5560 u114 114),Z2245,Z2245⟩,⟨(R u121 Z2932 121),Z6330,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4186 u86 86),Z7242,(R u14 Z678 14)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5157 u86 86),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2388,(R Z5708 u106 106),Z2388,Z2388⟩,⟨(R Z3100 u128 128),Z6677,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3472,Z6837,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4492 u114 114),(R Z7457 u95 95),(R u68 Z1008 68)⟩,⟨Z1974,Z5291,Z1974,Z1974⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5815,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z334,Z3710,Z7039,Z334⟩,⟨(R u121 Z1276 121),(R Z4628 u114 114),Z7641,(R u121 Z1276 121)⟩,⟨Z2149,(R Z5488 u114 114),Z2149,Z2149⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6125,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u4 Z563 4),Z3876,Z7131,(R u4 Z563 4)⟩,⟨(R Z1499 u95 95),(R Z5072 u86 86),(R Z7780 u95 95),(R Z1499 u95 95)⟩,⟨Z2287,Z5580,Z2287,Z2287⟩,⟨(R u57 Z2951 57),(R Z6414 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4245,Z7290,(R (R u79 Z757 79) u95 95)⟩,⟨Z1816,(R Z5176 u86 86),Z1816,Z1816⟩,⟨Z2415,(R Z5726 u114 114),Z2415,Z2415⟩,⟨Z3204,Z6732,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3543,Z6871,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4534,Z7483,(R u117 Z1069 117)⟩,⟨Z2009,Z5420,Z2009,Z2009⟩,⟨Z2658,Z5837,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z372 68),Z3737,Z7062,(R u68 Z372 68)⟩,⟨(R u26 Z1312 26),Z4661,Z7665,(R u26 Z1312 26)⟩,⟨Z2200,Z5524,Z2200,Z2200⟩,⟨(R u53 Z2817 53),Z6162,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4131 u86 86),Z7155,(R u14 Z607 14)⟩,⟨Z1568,(R Z5107 u86 86),Z7824,Z1568⟩,⟨Z2325,(R Z5667 u106 106),Z2325,Z2325⟩,⟨(R u57 Z3013 57),Z6517,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4346 u114 114),(R Z7334 u95 95),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z5215,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2439,Z5751,Z2439,Z2439⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6754,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z6784 u95 95),(R u1 Z18 1)⟩,⟨Z947,Z4390,Z7401,Z947⟩,⟨(R u117 Z1914 117),Z5253,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u64 Z2464 64),(R (R Z5774 u106 106) u114 114),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3596,Z6932,(R u65 Z212 65)⟩,⟨Z1155,(R Z4570 u106 106),(R Z7536 u95 95),Z1155⟩,⟨Z2057,(R Z5454 u106 106),Z2057,Z2057⟩,⟨(R Z2716 u114 114),Z5957,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z436,Z3791,(R Z7086 u95 95),Z436⟩,⟨Z1391,Z4698,Z7724,Z1391⟩,⟨Z2232,(R Z5546 u106 106),Z2232,Z2232⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6274,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4166 u86 86) u114 114),Z7212,(R u14 Z663 14)⟩,⟨(R u65 Z1698 65),(R (R Z5142 u86 86) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2360,Z5691,Z2360,Z2360⟩,⟨(R u64 Z3070 64),Z6622,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3427,(R Z6820 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4473 u106 106),Z7434,(R u4 Z978 4)⟩,⟨Z1959,(R Z5275 u106 106),Z1959,Z1959⟩,⟨Z2487,(R Z5796 u114 114),Z2487,Z2487⟩⟩,⟨⟨Z281,Z3674,Z6977,Z281⟩,⟨(R u56 Z1198 56),Z4609,Z7586,(R u56 Z1198 56)⟩,⟨(R u57 Z2091 57),Z5473,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2740 117),Z6078,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3839,Z7112,(R u79 Z532 79)⟩,⟨Z1450,Z4731,Z7759,Z1450⟩,⟨Z2254,Z5565,Z2254,Z2254⟩,⟨(R u121 Z2936 121),Z6350,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4209,Z7254,(R u79 Z736 79)⟩,⟨Z1787,(R Z5162 u86 86),Z1787,Z1787⟩,⟨(R Z2398 u78 78),(R Z5712 u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3104 u128 128),Z6690,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3496,Z6844,(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),Z4502,Z7466,(R u68 Z1015 68)⟩,⟨Z1979,Z5296,Z1979,Z1979⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5820,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3716,Z7048,(R u4 Z341 4)⟩,⟨(R Z1282 u90 90),Z4638,Z7646,(R Z1282 u90 90)⟩,⟨Z2158,Z5493,Z2158,Z2158⟩,⟨(R u53 Z2758 53),Z6132,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3880,Z7135,(R u68 Z580 68)⟩,⟨(R u26 Z1507 26),(R Z5093 u86 86),(R Z7789 u95 95),(R u26 Z1507 26)⟩,⟨(R Z2292 u106 106),(R Z5653 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z6457 u95 95),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4252,Z7297,(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1825 4),(R (R Z5181 u86 86) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2426 u15 15),Z5731,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3208 u128 128),Z6736,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3563,Z6878,(R u68 Z166 68)⟩,⟨Z1097,Z4546,Z7498,Z1097⟩,⟨Z2021,Z5424,Z2021,Z2021⟩,⟨Z2663,(R Z5842 u114 114),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z379 68),Z3753,Z7066,(R u68 Z379 68)⟩,⟨Z1346,Z4665,Z7674,Z1346⟩,⟨Z2210,Z5529,Z2210,Z2210⟩,⟨(R u53 Z2821 53),Z6190,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4136 u86 86),Z7160,(R u79 Z637 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5112 u86 86),Z7833,(R (R Z1577 u15 15) u32 32)⟩,⟨Z2344,Z5672,Z2344,Z2344⟩,⟨(R u121 Z3027 121),(R Z6534 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z864,Z4358,Z7340,Z864⟩,⟨(R u68 Z1860 68),Z5221,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u79 Z2443 79),(R (R Z5755 u106 106) u114 114),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6762,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z6790,(R u65 Z23 65)⟩,⟨Z954,(R Z4397 u114 114),Z7411,Z954⟩,⟨Z1937,(R Z5258 u106 106),Z1937,Z1937⟩,⟨(R u64 Z2468 64),(R Z5780 u106 106),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3613,Z6938,(R u65 Z219 65)⟩,⟨Z1165,(R Z4582 u106 106),Z7557,Z1165⟩,⟨Z2065,(R Z5458 u114 114),Z2065,Z2065⟩,⟨(R u53 Z2724 53),Z5989,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3805,Z7091,(R (R Z490 u90 90) u106 106)⟩,⟨(R u26 Z1396 26),Z4704,(R Z7733 u95 95),(R u26 Z1396 26)⟩,⟨Z2237,Z5551,Z2237,Z2237⟩,⟨(R u57 Z2920 57),Z6302,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4171 u86 86),Z7224,(R u14 Z667 14)⟩,⟨Z1723,(R (R Z5148 u86 86) u106 106),Z1723,Z1723⟩,⟨(R u14 Z2364 14),(R Z5696 u114 114),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3086,Z6642,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3446,Z6824,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4478,Z7441,(R u4 Z986 4)⟩,⟨Z1964,(R Z5279 u114 114),Z1964,Z1964⟩,⟨Z2498,Z5801,Z2498,Z2498⟩⟩,⟨⟨(R Z306 u15 15),Z3683,(R Z7005 u95 95),(R Z306 u15 15)⟩,⟨(R (R Z1231 u86 86) u120 120),Z4614,(R Z7599 u95 95),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2123 121),Z5479,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2744 117),Z6109,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,Z3859,Z7116,Z546⟩,⟨Z1472,(R Z5061 u86 86),Z7766,Z1472⟩,⟨Z2267,Z5570,Z2267,Z2267⟩,⟨(R u121 Z2942 121),(R Z6366 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4221,Z7273,(R u79 Z744 79)⟩,⟨Z1797,(R (R Z5166 u86 86) u114 114),Z1797,Z1797⟩,⟨Z2402,Z5717,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6717,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3527,(R Z6852 u95 95),(R u4 Z151 4)⟩,⟨(R u53 Z1032 53),Z4510,Z7471,(R u53 Z1032 53)⟩,⟨Z1986,(R Z5302 u114 114),Z1986,Z1986⟩,⟨Z2583,(R Z5825 u114 114),Z2583,Z2583⟩⟩,⟨⟨(R u4 Z351 4),Z3722,Z7053,(R u4 Z351 4)⟩,⟨(R u26 Z1294 26),Z4645,Z7650,(R u26 Z1294 26)⟩,⟨Z2162,Z5501,Z2162,Z2162⟩,⟨(R u53 Z2762 53),Z6145,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3884,(R Z7141 u95 95),(R u68 Z587 68)⟩,⟨(R u26 (R u14 Z1517 14) 26),(R Z5097 u86 86),Z7797,(R u26 (R u14 Z1517 14) 26)⟩,⟨Z2299,Z5658,Z2299,Z2299⟩,⟨Z2999,Z6470,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z793 79),Z4325,Z7303,(R u79 Z793 79)⟩,⟨(R u4 Z1833 4),(R Z5186 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u79 Z2431 79),Z5737,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 Z3221 64),Z6740,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3570,Z6889,(R u68 Z170 68)⟩,⟨Z1101,Z4550,Z7506,Z1101⟩,⟨Z2026,Z5429,Z2026,Z2026⟩,⟨Z2668,Z5850,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z398 1),Z3760,Z7071,(R u1 Z398 1)⟩,⟨Z1352,Z4670,Z7682,Z1352⟩,⟨Z2215,Z5533,Z2215,Z2215⟩,⟨(R u117 Z2845 117),Z6206,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4149 u86 86) u106 106),Z7165,(R u79 Z641 79)⟩,⟨(R u96 Z1646 96),(R (R Z5128 u86 86) u106 106),Z7840,(R u96 Z1646 96)⟩,⟨Z2348,Z5677,Z2348,Z2348⟩,⟨(R u121 Z3037 121),Z6549,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u26 Z879 26),Z4364,Z7354,(R u26 Z879 26)⟩,⟨Z1871,Z5228,Z1871,Z1871⟩,⟨(R u79 Z2447 79),(R Z5760 u106 106),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6768,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,Z6775,(R u1 Z7 1)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z4376,(R Z7366 u95 95),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u117 Z1900 117),Z5234,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u64 Z2457 64),(R Z5766 u106 106),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3585,Z6897,(R u1 Z176 1)⟩,⟨Z1137,(R Z4561 u106 106),(R Z7522 u95 95),Z1137⟩,⟨Z2032,Z5446,Z2032,Z2032⟩,⟨(R u56 Z2678 56),(R Z5860 u114 114),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z421 65),Z3780,Z7077,(R u65 Z421 65)⟩,⟨Z1364,(R Z4682 u114 114),Z7694,Z1364⟩,⟨Z2221,Z5539,Z2221,Z2221⟩,⟨(R u64 (R u56 Z2868 56) 64),Z6224,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4158 u86 86),Z7190,(R u14 Z656 14)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5133 u86 86),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2353,Z5682,Z2353,Z2353⟩,⟨Z3052,(R Z6585 u95 95),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z6800,(R u65 Z30 65)⟩,⟨Z966,Z4410,Z7426,Z966⟩,⟨Z1946,Z5266,Z1946,Z1946⟩,⟨(R u64 Z2473 64),(R Z5788 u106 106),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u14 Z243 14),Z3642,Z6953,(R u14 Z243 14)⟩,⟨(R Z1179 u95 95),Z4592,(R Z7569 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2079 u120 120),(R Z5465 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2731 53),Z6006,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3827,Z7099,(R Z515 u15 15)⟩,⟨(R u96 Z1427 96),Z4722,Z7748,(R u96 Z1427 96)⟩,⟨Z2242,Z5557,Z2242,Z2242⟩,⟨(R u57 Z2928 57),Z6318,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4182 u86 86),Z7235,(R u14 Z672 14)⟩,⟨(R Z1760 u106 106),(R (R Z5154 u86 86) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2376,Z5705,Z2376,Z2376⟩,⟨Z3094,Z6666,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3469,Z6834,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4488,Z7450,(R u68 Z1002 68)⟩,⟨Z1971,(R Z5286 u114 114),Z1971,Z1971⟩,⟨(R Z2506 u128 128),Z5809,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u79 Z322 79),Z3696,Z7028,(R u79 Z322 79)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4624,(R Z7634 u95 95),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2138,Z5485,Z2138,Z2138⟩,⟨(R u117 Z2751 117),Z6122,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3873,Z7126,(R u4 Z557 4)⟩,⟨(R Z1496 u95 95),(R Z5068 u86 86),(R Z7776 u95 95),(R Z1496 u95 95)⟩,⟨Z2276,(R Z5576 u114 114),Z2276,Z2276⟩,⟨(R u57 Z2948 57),Z6402,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4235,Z7285,(R (R u79 Z754 79) u95 95)⟩,⟨Z1813,(R (R Z5172 u86 86) u114 114),Z1813,Z1813⟩,⟨Z2409,Z5723,Z2409,Z2409⟩,⟨Z3158,Z6725,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3536,Z6866,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),Z4528,Z7477,(R u117 Z1064 117)⟩,⟨Z2003,Z5311,Z2003,Z2003⟩,⟨Z2635,Z5831,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z366 68),Z3732,Z7058,(R u68 Z366 68)⟩,⟨(R u26 Z1308 26),(R Z4651 u114 114),Z7660,(R u26 Z1308 26)⟩,⟨Z2196,Z5521,Z2196,Z2196⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6154,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z599,Z3914,Z7149,Z599⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5104 u86 86),Z7819,(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2321,(R Z5664 u106 106),Z2321,Z2321⟩,⟨(R u57 Z3010 57),Z6502,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4337,(R Z7323 u95 95),(R u65 Z840 65)⟩,⟨Z1839,Z5210,Z1839,Z1839⟩,⟨(R u79 Z2436 79),Z5745,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6745,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3337,Z6781,(R u1 Z14 1)⟩,⟨Z935,(R Z4384 u106 106),Z7386,Z935⟩,⟨(R u117 Z1909 117),Z5250,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2461,(R Z5771 u106 106),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z206 65),Z3593,Z6919,(R u65 Z206 65)⟩,⟨Z1151,(R (R Z4566 u106 106) u114 114),Z7528,Z1151⟩,⟨(R u56 Z2040 56),Z5451,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R Z2713 u114 114) u120 120),Z5867,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3786,Z7083,(R u65 Z428 65)⟩,⟨(R Z1388 u95 95),(R Z4690 u114 114),(R Z7703 u95 95),(R Z1388 u95 95)⟩,⟨Z2226,(R Z5543 u106 106),Z2226,Z2226⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6262,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4163 u86 86),Z7199,(R u14 Z660 14)⟩,⟨(R u1 Z1663 1),(R Z5139 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u14 Z2357 14),(R Z5687 u114 114),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 Z3063 64),Z6610,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R Z6809 u95 95),(R u65 Z34 65)⟩,⟨Z970,Z4416,Z7430,Z970⟩,⟨Z1952,(R Z5270 u106 106),Z1952,Z1952⟩,⟨Z2482,Z5793,Z2482,Z2482⟩⟩,⟨⟨(R Z277 u86 86),Z3651,Z6972,(R Z277 u86 86)⟩,⟨(R u56 Z1186 56),(R Z4598 u114 114),Z7576,(R u56 Z1186 56)⟩,⟨Z2083,(R Z5470 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2737 117),Z6018,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3833,(R Z7109 u95 95),(R u79 Z525 79)⟩,⟨(R u96 Z1439 96),Z4727,Z7755,(R u96 Z1439 96)⟩,⟨Z2246,Z5561,Z2246,Z2246⟩,⟨(R u121 Z2933 121),Z6334,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4187 u86 86),Z7245,(R u79 Z732 79)⟩,⟨Z1765,(R Z5158 u86 86),Z1765,Z1765⟩,⟨(R Z2395 u106 106),(R Z5709 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3101 u128 128),Z6678,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,(R Z6839 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4493,(R Z7459 u95 95),(R u68 Z1010 68)⟩,⟨Z1975,(R Z5292 u114 114),Z1975,Z1975⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5816,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3712,Z7041,(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),Z4629,(R Z7643 u95 95),(R u121 Z1277 121)⟩,⟨Z2151,Z5489,Z2151,Z2151⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6129,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u4 Z564 4),Z3877,Z7132,(R u4 Z564 4)⟩,⟨Z1500,(R Z5088 u86 86),(R Z7785 u95 95),Z1500⟩,⟨(R Z2289 u106 106),Z5584,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2952 57),Z6418,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z758,Z4246,Z7294,Z758⟩,⟨Z1817,(R Z5177 u86 86),Z1817,Z1817⟩,⟨Z2418,Z5727,Z2418,Z2418⟩,⟨(R Z3205 u128 128),Z6733,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3546,Z6872,(R u68 Z163 68)⟩,⟨Z1087,Z4541,Z7484,Z1087⟩,⟨Z2010,(R Z5421 u106 106),Z2010,Z2010⟩,⟨Z2660,(R Z5838 u114 114),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z373 68),Z3738,Z7063,(R u68 Z373 68)⟩,⟨(R u26 Z1313 26),Z4662,Z7667,(R u26 Z1313 26)⟩,⟨Z2202,Z5525,Z2202,Z2202⟩,⟨(R u53 Z2818 53),Z6164,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z608 14),(R Z4133 u86 86),Z7156,(R u14 Z608 14)⟩,⟨Z1571,(R Z5108 u86 86),Z7825,Z1571⟩,⟨Z2328,(R Z5669 u106 106),Z2328,Z2328⟩,⟨(R u57 Z3014 57),Z6519,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4347 u114 114),Z7336,(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z5216 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u79 Z2440 79),Z5752,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 Z3267 64),(R Z6755 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z6787,(R u65 Z20 65)⟩,⟨Z948,Z4393,(R Z7402 u95 95),Z948⟩,⟨(R u117 Z1917 117),Z5255,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2465,(R (R Z5776 u106 106) u114 114),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z213 65),Z3606,Z6933,(R u65 Z213 65)⟩,⟨Z1156,(R Z4577 u106 106),(R Z7537 u95 95),Z1156⟩,⟨Z2058,Z5455,Z2058,Z2058⟩,⟨(R Z2717 u120 120),Z5958,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u14 Z453 14),Z3792,Z7087,(R u14 Z453 14)⟩,⟨(R Z1392 u95 95),Z4701,Z7727,(R Z1392 u95 95)⟩,⟨Z2233,(R Z5548 u106 106),Z2233,Z2233⟩,⟨(R u56 Z2882 56),Z6278,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4167 u86 86) u114 114),Z7217,(R u14 Z664 14)⟩,⟨(R u65 Z1700 65),(R Z5145 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u14 Z2361 14),Z5692,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3071 64),Z6630,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3428,Z6821,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4474 u106 106),(R Z7435 u95 95),(R u4 Z980 4)⟩,⟨Z1961,(R Z5276 u106 106),Z1961,Z1961⟩,⟨Z2491,Z5797,Z2491,Z2491⟩⟩,⟨⟨(R Z302 u15 15),Z3675,Z6978,(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),Z4610,(R Z7588 u95 95),(R Z1203 u32 32)⟩,⟨(R u57 Z2093 57),Z5474,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2741 117),Z6094,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z535,Z3840,Z7113,Z535⟩,⟨Z1469,Z4732,Z7760,Z1469⟩,⟨Z2255,(R Z5566 u114 114),Z2255,Z2255⟩,⟨(R u121 Z2937 121),Z6354,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4213 u106 106),(R Z7259 u95 95),(R u79 Z738 79)⟩,⟨Z1788,(R Z5163 u86 86),Z1788,Z1788⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5714 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6694,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3498,Z6845,(R u4 Z148 4)⟩,⟨(R u68 Z1016 68),Z4505,Z7468,(R u68 Z1016 68)⟩,⟨Z1981,Z5297,Z1981,Z1981⟩,⟨Z2576,Z5821,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z345 4),Z3718,Z7049,(R u4 Z345 4)⟩,⟨(R u26 Z1290 26),Z4641,Z7647,(R u26 Z1290 26)⟩,⟨Z2159,(R Z5497 u114 114),Z2159,Z2159⟩,⟨(R u53 Z2759 53),(R Z6133 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3881,(R Z7137 u95 95),(R u68 Z581 68)⟩,⟨(R u14 Z1508 14),(R Z5094 u86 86),(R Z7791 u95 95),(R u14 Z1508 14)⟩,⟨Z2293,Z5655,Z2293,Z2293⟩,⟨(R u57 (R u26 Z2956 26) 57),Z6462,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4313,(R Z7298 u95 95),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1827 4),(R (R Z5182 u86 86) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2428,(R Z5732 u114 114),Z2428,Z2428⟩,⟨Z3211,Z6737,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3566,Z6879,(R u68 Z167 68)⟩,⟨Z1098,Z4547,Z7499,Z1098⟩,⟨Z2022,(R Z5425 u114 114),Z2022,Z2022⟩,⟨Z2665,Z5844,Z2665,Z2665⟩⟩,⟨⟨Z384,Z3754,Z7068,Z384⟩,⟨Z1347,Z4666,Z7675,Z1347⟩,⟨Z2212,Z5530,Z2212,Z2212⟩,⟨(R u53 Z2822 53),Z6193,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4141 u86 86),Z7161,(R u79 Z638 79)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5113 u86 86),Z7834,(R (R Z1578 u15 15) u32 32)⟩,⟨Z2345,Z5673,Z2345,Z2345⟩,⟨(R u121 Z3028 121),Z6538,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u26 Z869 26),Z4361,Z7341,(R u26 Z869 26)⟩,⟨(R u68 Z1862 68),Z5223,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2444,(R Z5756 u106 106),Z2444,Z2444⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6764,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6791,(R u65 Z24 65)⟩,⟨Z956,(R Z4398 u114 114),Z7413,Z956⟩,⟨Z1939,Z5260,Z1939,Z1939⟩,⟨Z2469,(R Z5781 u106 106),Z2469,Z2469⟩⟩,⟨⟨Z225,Z3620,Z6940,Z225⟩,⟨Z1167,(R Z4584 u106 106),Z7561,Z1167⟩,⟨Z2067,Z5461,Z2067,Z2067⟩,⟨(R u53 Z2725 53),Z5990,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3806,Z7092,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1398 26),Z4705,(R Z7735 u95 95),(R u26 Z1398 26)⟩,⟨Z2238,Z5552,Z2238,Z2238⟩,⟨(R u57 Z2921 57),Z6304,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4177 u86 86),Z7228,(R u14 Z668 14)⟩,⟨Z1726,(R (R Z5149 u86 86) u106 106),Z1726,Z1726⟩,⟨Z2365,(R Z5697 u114 114),Z2365,Z2365⟩,⟨Z3087,Z6646,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3451,Z6825,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4481,(R Z7444 u95 95),(R u4 Z987 4)⟩,⟨Z1965,Z5282,Z1965,Z1965⟩,⟨(R Z2501 u128 128),(R Z5804 u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u79 Z315 79),Z3684,Z7010,(R u79 Z315 79)⟩,⟨Z1235,Z4616,(R Z7601 u95 95),Z1235⟩,⟨(R u121 Z2125 121),Z5480,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2745 117),Z6110,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3861,Z7118,(R u4 Z548 4)⟩,⟨Z1473,(R (R Z5063 u86 86) u106 106),(R Z7770 u95 95),Z1473⟩,⟨Z2268,Z5571,Z2268,Z2268⟩,⟨(R u121 Z2943 121),Z6370,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4222,Z7275,(R u79 Z746 79)⟩,⟨Z1802,(R Z5167 u86 86),Z1802,Z1802⟩,⟨Z2403,Z5718,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6718,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3530,(R Z6854 u95 95),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z4514 u106 106),Z7472,(R u53 Z1038 53)⟩,⟨Z1990,Z5304,Z1990,Z1990⟩,⟨Z2584,(R Z5826 u114 114),Z2584,Z2584⟩⟩,⟨⟨(R u4 Z352 4),Z3725,Z7054,(R u4 Z352 4)⟩,⟨(R u26 Z1296 26),Z4646,(R Z7654 u95 95),(R u26 Z1296 26)⟩,⟨Z2189,Z5502,Z2189,Z2189⟩,⟨(R u53 Z2763 53),Z6146,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3885,(R Z7142 u95 95),(R u68 Z589 68)⟩,⟨(R u26 Z1518 26),(R Z5099 u86 86),Z7801,(R u26 Z1518 26)⟩,⟨Z2316,Z5660,Z2316,Z2316⟩,⟨(R u57 Z3000 57),Z6485,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4326,Z7304,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1834 4),(R Z5190 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2432,(R Z5740 u114 114),Z2432,Z2432⟩,⟨Z3237,Z6741,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3574,Z6891,(R u68 Z171 68)⟩,⟨Z1102,Z4552,Z7508,Z1102⟩,⟨Z2027,Z5430,Z2027,Z2027⟩,⟨(R u56 Z2671 56),Z5851,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u1 Z401 1),Z3763,Z7072,(R u1 Z401 1)⟩,⟨Z1353,Z4672,Z7683,Z1353⟩,⟨Z2216,Z5534,Z2216,Z2216⟩,⟨(R u117 Z2846 117),Z6210,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4150 u86 86) u106 106),Z7167,(R Z650 u78 78)⟩,⟨(R u96 Z1649 96),(R Z5129 u86 86),Z7843,(R u96 Z1649 96)⟩,⟨Z2349,Z5678,Z2349,Z2349⟩,⟨(R u121 Z3038 121),Z6550,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u26 Z882 26),Z4366,Z7356,(R u26 Z882 26)⟩,⟨(R u53 Z1874 53),(R Z5229 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2448,(R Z5761 u106 106),Z2448,Z2448⟩,⟨(R u64 (R Z3287 u32 32) 64),Z6769,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,Z6776,(R u1 Z8 1)⟩,⟨Z917,Z4378,Z7375,Z917⟩,⟨(R u117 Z1903 117),Z5247,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2458,(R Z5767 u106 106),Z2458,Z2458⟩⟩,⟨⟨(R u1 Z186 1),Z3586,Z6898,(R u1 Z186 1)⟩,⟨Z1140,(R Z4562 u106 106),Z7525,Z1140⟩,⟨(R u56 Z2033 56),Z5447,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2679 56),(R Z5861 u114 114),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3782,Z7078,(R u65 Z422 65)⟩,⟨Z1367,(R Z4685 u114 114),(R Z7699 u95 95),Z1367⟩,⟨Z2222,Z5540,Z2222,Z2222⟩,⟨(R u56 Z2869 56),Z6226,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4159 u86 86),Z7191,(R u14 Z657 14)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5135 u86 86),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2354,Z5684,Z2354,Z2354⟩,⟨(R u64 Z3058 64),(R Z6594 u95 95),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,Z6803,(R u65 Z31 65)⟩,⟨Z967,Z4411,Z7427,Z967⟩,⟨Z1948,Z5267,Z1948,Z1948⟩,⟨(R u64 Z2474 64),Z5789,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u14 Z248 14),Z3644,Z6956,(R u14 Z248 14)⟩,⟨(R Z1180 u95 95),Z4593,Z7572,(R Z1180 u95 95)⟩,⟨(R Z2080 u120 120),(R Z5466 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2732 53),Z6009,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z517,Z3828,Z7103,Z517⟩,⟨Z1429,Z4723,Z7750,Z1429⟩,⟨Z2243,Z5558,Z2243,Z2243⟩,⟨(R u57 Z2929 57),Z6322,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4183 u86 86),Z7236,(R u14 Z675 14)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5155 u86 86) u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2377,Z5706,Z2377,Z2377⟩,⟨Z3098,Z6668,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3470,Z6835,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4489 u114 114),Z7451,(R u68 Z1004 68)⟩,⟨Z1972,Z5289,Z1972,Z1972⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5810,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u79 Z327 79),Z3707,Z7032,(R u79 Z327 79)⟩,⟨(R u57 Z1248 57),(R Z4625 u114 114),Z7637,(R u57 Z1248 57)⟩,⟨Z2147,Z5486,Z2147,Z2147⟩,⟨(R u117 Z2752 117),Z6123,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3874,(R Z7128 u95 95),(R u4 Z560 4)⟩,⟨(R Z1497 u95 95),(R Z5070 u86 86),(R Z7777 u95 95),(R Z1497 u95 95)⟩,⟨Z2278,Z5578,Z2278,Z2278⟩,⟨(R u57 Z2949 57),Z6406,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4241,Z7287,(R (R u79 Z755 79) u95 95)⟩,⟨Z1814,(R Z5173 u86 86),Z1814,Z1814⟩,⟨Z2412,Z5724,Z2412,Z2412⟩,⟨Z3183,Z6727,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,Z6867,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z4529 u114 114),Z7479,(R u117 Z1065 117)⟩,⟨Z2007,Z5312,Z2007,Z2007⟩,⟨Z2639,Z5835,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z367 68),Z3733,(R Z7059 u95 95),(R u68 Z367 68)⟩,⟨(R u26 Z1310 26),Z4653,Z7661,(R u26 Z1310 26)⟩,⟨Z2197,(R Z5522 u106 106),Z2197,Z2197⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6157,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4122 u86 86),Z7150,(R u14 Z605 14)⟩,⟨Z1564,(R (R Z5105 u86 86) u106 106),Z7821,Z1564⟩,⟨Z2322,(R Z5665 u106 106),Z2322,Z2322⟩,⟨(R u57 Z3011 57),Z6509,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4338,Z7328,(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5212 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u79 Z2437 79),Z5746,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3263 u95 95),Z6746,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,Z6782,(R u1 Z15 1)⟩,⟨Z938,Z4386,Z7392,Z938⟩,⟨(R u117 Z1911 117),Z5251,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u64 Z2462 64),(R Z5772 u106 106),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3594,(R Z6923 u95 95),(R u65 Z207 65)⟩,⟨Z1152,(R (R Z4568 u106 106) u114 114),(R Z7533 u95 95),Z1152⟩,⟨(R u56 Z2044 56),Z5452,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2714 u114 114) u120 120),Z5868,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3787,Z7084,(R u65 Z430 65)⟩,⟨(R Z1389 u95 95),(R Z4692 u114 114),Z7719,(R Z1389 u95 95)⟩,⟨Z2228,(R Z5544 u106 106),Z2228,Z2228⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6266,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4164 u86 86),Z7200,(R u14 Z661 14)⟩,⟨(R u65 Z1689 65),(R Z5140 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u14 Z2358 14),Z5688,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u64 Z3064 64),Z6614,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,Z6814,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4418,Z7431,(R u4 Z973 4)⟩,⟨Z1954,(R (R Z5271 u106 106) u114 114),Z1954,Z1954⟩,⟨Z2484,Z5794,Z2484,Z2484⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3656,(R Z6973 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨(R u56 Z1189 56),(R Z4600 u114 114),Z7578,(R u56 Z1189 56)⟩,⟨(R u57 Z2086 57),(R Z5471 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2738 117),Z6022,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3835,Z7110,(R u79 Z526 79)⟩,⟨(R Z1444 u90 90),Z4729,Z7756,(R Z1444 u90 90)⟩,⟨Z2248,Z5563,Z2248,Z2248⟩,⟨(R u121 Z2934 121),Z6338,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4188 u86 86),(R Z7248 u95 95),(R u79 Z733 79)⟩,⟨Z1770,(R (R Z5159 u86 86) u114 114),Z1770,Z1770⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5710 u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3102,Z6679,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3491,Z6842,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4494,Z7461,(R u68 Z1012 68)⟩,⟨Z1976,Z5293,Z1976,Z1976⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5817 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3713,Z7042,(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z4630,Z7644,(R u121 Z1279 121)⟩,⟨Z2154,Z5491,Z2154,Z2154⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6130,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u4 Z566 4),Z3878,Z7133,(R u4 Z566 4)⟩,⟨(R u26 Z1505 26),(R Z5090 u86 86),(R Z7787 u95 95),(R u26 Z1505 26)⟩,⟨(R Z2290 u106 106),Z5585,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6442,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u14 Z771 14),Z4248,Z7295,(R u14 Z771 14)⟩,⟨Z1818,(R (R Z5178 u86 86) u114 114),Z1818,Z1818⟩,⟨(R Z2423 u15 15),Z5729,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3206 u128 128),Z6734,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3548,Z6874,(R u68 Z164 68)⟩,⟨Z1088,Z4542,Z7486,Z1088⟩,⟨Z2013,Z5422,Z2013,Z2013⟩,⟨Z2661,(R Z5840 u114 114),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z377 68),Z3739,Z7064,(R u68 Z377 68)⟩,⟨(R u26 Z1314 26),Z4663,Z7669,(R u26 Z1314 26)⟩,⟨Z2207,(R Z5526 u114 114),Z2207,Z2207⟩,⟨(R u53 Z2819 53),Z6170,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4134 u86 86),Z7158,(R u14 Z609 14)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5109 u86 86) u114 114),Z7827,(R (R Z1574 u15 15) u32 32)⟩,⟨Z2334,(R Z5670 u106 106),Z2334,Z2334⟩,⟨(R u57 Z3015 57),Z6525,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4350,Z7337,(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),Z5219,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2441,(R Z5753 u106 106),Z2441,Z2441⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6760,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z6788,(R u65 Z21 65)⟩,⟨Z950,Z4394,Z7407,Z950⟩,⟨Z1924,Z5256,Z1924,Z1924⟩,⟨(R u64 Z2466 64),(R (R Z5777 u106 106) u114 114),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3609,Z6934,(R u65 Z214 65)⟩,⟨Z1158,(R Z4578 u106 106),Z7542,Z1158⟩,⟨Z2060,Z5456,Z2060,Z2060⟩,⟨(R (R Z2718 u114 114) u120 120),Z5970,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z3801,Z7089,(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1393 u95 95),Z4702,Z7728,(R Z1393 u95 95)⟩,⟨Z2235,(R Z5549 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2916 57),Z6282,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4168 u86 86) u114 114),Z7221,(R u14 Z665 14)⟩,⟨Z1706,(R Z5146 u86 86),Z1706,Z1706⟩,⟨Z2362,(R Z5693 u114 114),Z2362,Z2362⟩,⟨Z3072,Z6634,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3430,Z6822,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4476 u106 106),Z7439,(R u4 Z982 4)⟩,⟨Z1962,Z5277,Z1962,Z1962⟩,⟨Z2493,Z5799,Z2493,Z2493⟩⟩,⟨⟨(R Z303 u15 15),Z3677,Z6980,(R Z303 u15 15)⟩,⟨(R u96 Z1213 96),Z4611,Z7593,(R u96 Z1213 96)⟩,⟨(R u57 Z2095 57),Z5476,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2742 117),Z6101,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3841,Z7114,(R u79 Z538 79)⟩,⟨Z1470,(R Z5058 u86 86),Z7763,Z1470⟩,⟨Z2264,Z5567,Z2264,Z2264⟩,⟨(R u121 Z2938 121),Z6358,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4214 u106 106),(R Z7262 u95 95),(R u79 Z740 79)⟩,⟨Z1789,(R Z5164 u86 86),Z1789,Z1789⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5715 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6702,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3501,Z6846,(R u4 Z149 4)⟩,⟨Z1023,Z4506,Z7469,Z1023⟩,⟨Z1982,(R Z5300 u114 114),Z1982,Z1982⟩,⟨Z2581,Z5822,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z346 4),Z3719,Z7050,(R u4 Z346 4)⟩,⟨(R u26 Z1291 26),Z4642,Z7648,(R u26 Z1291 26)⟩,⟨Z2160,(R Z5498 u114 114),Z2160,Z2160⟩,⟨(R u53 Z2760 53),Z6138,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3882,(R Z7139 u95 95),(R u68 Z583 68)⟩,⟨Z1509,(R Z5095 u86 86),(R Z7792 u95 95),Z1509⟩,⟨(R Z2294 u106 106),Z5656,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2973 121),Z6466,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4314,Z7301,(R u79 Z791 79)⟩,⟨(R u4 Z1828 4),(R Z5184 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2429,Z5735,Z2429,Z2429⟩,⟨(R u64 Z3218 64),Z6738,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3568,Z6881,(R u68 Z168 68)⟩,⟨Z1099,Z4548,Z7501,Z1099⟩,⟨Z2024,Z5426,Z2024,Z2024⟩,⟨Z2666,Z5845,Z2666,Z2666⟩⟩,⟨⟨Z387,Z3756,Z7069,Z387⟩,⟨Z1348,Z4667,Z7676,Z1348⟩,⟨Z2213,Z5531,Z2213,Z2213⟩,⟨(R u117 Z2843 117),Z6194,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4142 u86 86),Z7163,(R u79 Z639 79)⟩,⟨(R u96 Z1643 96),(R Z5114 u86 86),Z7837,(R u96 Z1643 96)⟩,⟨Z2346,(R Z5674 u114 114),Z2346,Z2346⟩,⟨(R u121 Z3029 121),Z6542,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u26 Z875 26),Z4362,Z7349,(R u26 Z875 26)⟩,⟨(R u68 Z1863 68),Z5224,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u79 Z2445 79),(R Z5758 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u64 Z3276 64),Z6766,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z6794,(R u65 Z25 65)⟩,⟨Z958,(R Z4400 u114 114),Z7419,Z958⟩,⟨Z1942,Z5261,Z1942,Z1942⟩,⟨(R u64 Z2470 64),(R Z5782 u106 106),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z228,Z3633,Z6942,Z228⟩,⟨Z1174,(R Z4586 u106 106),Z7564,Z1174⟩,⟨Z2071,Z5462,Z2071,Z2071⟩,⟨(R u53 Z2726 53),Z5992,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3808,Z7093,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1419 u32 32),Z4706,(R Z7737 u95 95),(R Z1419 u32 32)⟩,⟨Z2239,(R Z5553 u114 114),Z2239,Z2239⟩,⟨(R u57 Z2922 57),Z6306,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4178 u86 86),(R Z7229 u95 95),(R u14 Z669 14)⟩,⟨Z1729,(R (R Z5150 u86 86) u106 106),Z1729,Z1729⟩,⟨(R u14 Z2366 14),Z5699,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3088,Z6654,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z6826,Z88⟩,⟨(R u4 Z989 4),Z4482,Z7447,(R u4 Z989 4)⟩,⟨Z1966,Z5283,Z1966,Z1966⟩,⟨(R Z2503 u128 128),(R Z5805 u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u79 Z316 79),Z3686,Z7020,(R u79 Z316 79)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4617,Z7613,(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2126 121),Z5481,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2747 117),Z6118,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3862,Z7123,(R u4 Z551 4)⟩,⟨Z1479,(R Z5064 u86 86),(R Z7772 u95 95),Z1479⟩,⟨Z2273,(R Z5572 u114 114),Z2273,Z2273⟩,⟨(R u121 Z2944 121),Z6378,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4226,Z7279,(R u79 Z749 79)⟩,⟨Z1803,(R Z5169 u86 86),Z1803,Z1803⟩,⟨Z2404,(R Z5719 u114 114),Z2404,Z2404⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6719,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,Z6859,(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z4518,Z7474,(R u53 Z1041 53)⟩,⟨Z1995,Z5305,Z1995,Z1995⟩,⟨Z2585,(R Z5827 u114 114),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z353 4),Z3727,Z7055,(R u4 Z353 4)⟩,⟨(R u26 Z1300 26),Z4648,(R Z7656 u95 95),(R u26 Z1300 26)⟩,⟨Z2191,Z5506,Z2191,Z2191⟩,⟨(R u117 Z2787 117),Z6149,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3886,(R Z7143 u95 95),(R u68 Z590 68)⟩,⟨(R u26 (R u14 Z1519 14) 26),(R Z5100 u86 86),Z7804,(R u26 (R u14 Z1519 14) 26)⟩,⟨Z2318,Z5661,Z2318,Z2318⟩,⟨(R u57 Z3001 57),Z6486,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4330 u106 106),Z7305,(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),(R Z5191 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2433,(R Z5741 u114 114),Z2433,Z2433⟩,⟨(R Z3258 u128 128),Z6742,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3575,(R Z6892 u95 95),(R u68 Z172 68)⟩,⟨Z1129,(R Z4554 u106 106),Z7509,Z1129⟩,⟨Z2028,Z5443,Z2028,Z2028⟩,⟨(R u56 Z2672 56),Z5852,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u1 Z402 1),Z3775,(R Z7073 u95 95),(R u1 Z402 1)⟩,⟨Z1358,(R Z4673 u114 114),Z7685,Z1358⟩,⟨Z2217,Z5535,Z2217,Z2217⟩,⟨(R u117 Z2847 117),Z6214,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4152 u86 86) u106 106),Z7168,(R u14 Z653 14)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5130 u86 86),Z7846,(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2350,Z5679,Z2350,Z2350⟩,⟨(R u121 Z3039 121),Z6562,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z887,Z4368,Z7358,Z887⟩,⟨(R u53 Z1879 53),Z5230,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2454,(R (R Z5762 u106 106) u114 114),Z2454,Z2454⟩,⟨Z3317,(R Z6770 u95 95),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38680 ok38680)
