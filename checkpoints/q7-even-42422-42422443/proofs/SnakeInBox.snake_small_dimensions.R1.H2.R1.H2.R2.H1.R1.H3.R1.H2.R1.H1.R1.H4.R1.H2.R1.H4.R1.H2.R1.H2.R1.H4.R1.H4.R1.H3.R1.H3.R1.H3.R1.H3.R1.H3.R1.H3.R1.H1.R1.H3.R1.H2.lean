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
private def s27683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424565) (lf 936849882932035640) (lf 155653)) (node (lf 127005875364007) (lf 1135043453861691397) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 1117012562409193562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 107598382910851810972958756) (lf 8117288046444081840142) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 837769591886659638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672078421) (lf 1022401787874983958) (lf 64327672078421) (lf 64327672078421)) (node (lf 1941709) (lf 792714902438805524) (lf 1941709) (lf 1941709))) (node (node (lf 14161240211) (lf 1144009971790233646) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 8486466146488078221370) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1022438074309378108) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 6125039693076896153626) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214764557) (lf 119855693643860) (lf 2214764557) (lf 2214764557)) (node (lf 127008023060679) (lf 9298140911126400680014) (lf 127008023060679) (lf 127008023060679)) (node (lf 12913288357932668993614) (lf 693631312589963276) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 140204511772894) (lf 8560181050895361425440) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1204363) (lf 3350935) (lf 8117450201319434911804) (lf 1204363)) (node (lf 11342766245) (lf 7896044228741662457902) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945543) (lf 9298276029010826690656) (lf 122609573945543) (lf 122609573945543)) (node (lf 7047274597) (lf 990869989521604622) (lf 7047274597) (lf 7047274597))) (node (node (lf 5167521805) (lf 3457387) (lf 5167521805) (lf 5167521805)) (node (lf 11879702673) (lf 1144014369366638646) (lf 11879702673) (lf 11879702673)) (node (lf 52232641470487) (lf 1022435873004388378) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114718383) (lf 7969840197942238478356) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282175639) (lf 1135007170581987382) (lf 12282175639) (lf 12282175639)) (node (lf 8389107771) (lf 1135009369001066554) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 1022435875957178438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 8117414153830718210074) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764239) (lf 1008923973335646294) (lf 10805764239) (lf 10805764239)) (node (lf 5973286981) (lf 1008923970718318676) (lf 5973286981) (lf 5973286981)) (node (lf 14967038159) (lf 6494001588452941152268) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 8117396144929766834212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122887) (lf 3440975) (lf 990900775847247934) (lf 122887)) (node (lf 1400971) (lf 9150512897748741242926) (lf 1400971) (lf 1400971)) (node (lf 53331750412365) (lf 1022425976460066828) (lf 53331750412365) (lf 53331750412365)) (node (lf 893027) (lf 8559964871516177481748) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3473785) (lf 1140973581) (lf 1140973581)) (node (lf 7852040213) (lf 9150620988537844842550) (lf 7852040213) (lf 7852040213)) (node (lf 122609976533143) (lf 1044959918857977888) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 8560226080294565445652) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 1135009369605242938) (lf 5972959257) (lf 5972959257)) (node (lf 12617973920) (lf 8265105227498765598796) (lf 12617973920) (lf 12617973920)) (node (lf 6510321749) (lf 1044959922884509788) (lf 6510321749) (lf 6510321749)) (node (lf 136905775325369) (lf 6494001599448057430048) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1297089471455625232) (lf 1144034160575987717) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663051) (lf 136347495727188) (lf 1663051) (lf 1663051)) (node (lf 6510321753) (lf 882782497342472204) (lf 6510321753) (lf 6510321753)) (node (lf 3326223) (lf 7674728331454972461094) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598057) (lf 3178841) (lf 8191345269503022563398) (lf 598057)) (node (lf 15906349221) (lf 9371927869829187059758) (lf 15906349221) (lf 15906349221)) (node (lf 941365585509941392) (lf 1130500273425743892) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1958091) (lf 720657308400746516) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675685277862) (lf 8043708259921224646714) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287332377) (lf 1022431476434206768) (lf 53332287332377) (lf 53332287332377)) (node (lf 1728691) (lf 7674638250666331865110) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 1135019265344110668) (lf 12550627475) (lf 12550627475)) (node (lf 97926090784102505085681668) (lf 9372062994310682837068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138553297944780) (lf 6936642381429482881036) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089211) (lf 846764695037116448) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 136347495727109) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 9298167937122211463254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 123709890961569) (lf 5903624714399380570126) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326241) (lf 7305793455477668479024) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 8560226100085774745656) (lf 286731)) (node (lf 8486322024707362447494) (lf 1144050653720461432) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1695823) (lf 9298194960918998990938) (lf 1695823) (lf 1695823)) (node (lf 108203214782563847118798918) (lf 8117315068041846112270) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885804043) (lf 3457381) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221927) (lf 9150422830154240180278) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400632900) (lf 1022424877619511318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 909391) (lf 7969786154746709934100) (lf 909391) (lf 909391))) (node (node (lf 204821) (lf 100061195714565) (lf 204821) (lf 204821)) (node (lf 94905178115550791936065562) (lf 8265123232001670463546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357895706) (lf 124809065988158) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800631) (lf 720660606935629850) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241394701) (lf 126452763508820) (lf 6241394701) (lf 6241394701)) (node (lf 127008023109831) (lf 9298167932724164952142) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101321435) (lf 8559982881516640485388) (lf 15101321435) (lf 15101321435)) (node (lf 1040509) (lf 8560226086891635212320) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1597587) (lf 3342661) (lf 8117504244514963456060) (lf 1597587)) (node (lf 11879653541) (lf 9297996778346138517550) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 1144040757645852772) (lf 122609573945487) (lf 122609573945487)) (node (lf 7047274537) (lf 8117459183229922230286) (lf 7047274537) (lf 7047274537))) (node (node (lf 918813498284261508) (lf 3408241) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 450611) (lf 9371909859828724056118) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 1044959918455324698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 860241) (lf 882786895388983316) (lf 860241) (lf 860241))) (node (node (lf 118209782145171) (lf 927843786745823290) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091067) (lf 9371981919621785370682) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817045) (lf 1022435876628267088) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147481) (lf 8560172040397571784730) (lf 8121147481) (lf 8121147481))) (node (node (lf 14966546583) (lf 1135024762163740677) (lf 14966546583) (lf 14966546583)) (node (lf 7047159881) (lf 1135024762163740756) (lf 7047159881) (lf 7047159881)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8117504231320823922724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3244369) (lf 990910671452045374) (lf 1171591)) (node (lf 12550758563) (lf 1008901980485746734) (lf 12550758563) (lf 12550758563)) (node (lf 5436465169) (lf 1044959917515800588) (lf 5436465169) (lf 5436465169)) (node (lf 909355) (lf 6789095454835348815892) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 9372062982216054931510) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1022424878559035428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007267) (lf 8191345242015231868948) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 112159112200268) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 8265123241897275113548) (lf 13356277955) (lf 13356277955)) (node (lf 68725718556749) (lf 6493893502061884063756) (lf 68725718556749) (lf 68725718556749)) (node (lf 136904835801273) (lf 8117315077937450762272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813457) (lf 1035951066443415557) (lf 15100813457) (lf 15100813457)) (node (lf 13893214411) (lf 1144040757645852756) (lf 13893214411) (lf 13893214411)) (node (lf 6510321697) (lf 999876089398935564) (lf 6510321697) (lf 6510321697)) (node (lf 3277079) (lf 8117504232420335550502) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3359067) (lf 8560280156475442823248) (lf 1384583)) (node (lf 1062946280492531852) (lf 9298167915131978907694) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1728595) (lf 81370504740884) (lf 1728595) (lf 1728595)) (node (lf 2056395) (lf 8191075026037589147668) (lf 2056395) (lf 2056395))) (node (node (lf 7674638256168252850316) (lf 918829990421299246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986125593821334) (lf 9298086856935755857978) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930391) (lf 1022424879901212728) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131093) (lf 846759197478977558) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698373275) (lf 963883579015348302) (lf 14698373275) (lf 14698373275)) (node (lf 109964384813188) (lf 1117005965339295822) (lf 109964384813188) (lf 109964384813188)) (node (lf 53332690034767) (lf 7969660049559096819724) (lf 53332690034767) (lf 53332690034767)) (node (lf 114852565098911132447113276) (lf 8191201133424225517600) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11342749859) (lf 139646433263621) (lf 11342749859) (lf 11342749859)) (node (lf 100344827939109294114897932) (lf 1144031961552814166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1013431976714698912) (lf 7674512145478718750734) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309861) (lf 7674737344151785357360) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 8560280143281303289912) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1144052852743716988) (lf 3288670247) (lf 3288670247)) (node (lf 43435743043599) (lf 9372081016405773746266) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407277777063) (lf 8117360104038119899150) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624254603) (lf 3408231) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082833550) (lf 9371864823832450269238) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400518164) (lf 1022438071759241238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449927727) (lf 6936804515414115024916) (lf 7449927727) (lf 7449927727))) (node (node (lf 83572884127876) (lf 981884780365135877) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126003273486450858) (lf 9298140900131284402234) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610379350219) (lf 127558583386174) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114800375) (lf 8191075029336124031002) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241624085) (lf 138547391594580) (lf 6241624085) (lf 6241624085)) (node (lf 8486466157489772093574) (lf 1144027563506303054) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114603743) (lf 6936696424625011425292) (lf 17114603743) (lf 17114603743)) (node (lf 1040481) (lf 8191345248612301635616) (lf 1040481) (lf 1040481)))) (node (node (node (lf 106501) (lf 3260743) (lf 8191327249606954909756) (lf 106501)) (node (lf 15637815465) (lf 8043699246124900122670) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 9298276032309361573990) (lf 122609439662223) (lf 122609439662223)) (node (lf 136904835915977) (lf 8191327224318187470862) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282388643) (lf 9371927874227233570870) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 1022420480244023328) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577299093589848621104) (lf 990873288056487956) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1677910037) (lf 1008908577555300357) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 8265069198701746569292) (lf 69823216705583) (lf 69823216705583)) (node (lf 51133398294605) (lf 1130531063778312272) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121131097) (lf 8560262112390119358490) (lf 8121131097) (lf 8121131097))) (node (node (lf 999887088542466190) (lf 1144031962022789206) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564270279) (lf 1135026961187029076) (lf 14564270279) (lf 14564270279)) (node (lf 53332690051105) (lf 8117360102938608271372) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326217) (lf 8117360117232259432486) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598023) (lf 3424597) (lf 1044956066809086014) (lf 598023)) (node (lf 12684976293) (lf 8043744282121173909550) (lf 12684976293) (lf 12684976293)) (node (lf 123709085573325) (lf 1022431474152505358) (lf 123709085573325) (lf 123709085573325)) (node (lf 109412288176133264657432618) (lf 7969687075554907602964) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680295) (lf 8043699252721969889338) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1022418281623388198) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 6493974572352735019030) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 1008918473160097797) (lf 12416458905) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 1008918473428697164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890977997) (lf 8117206980551277395980) (lf 123709890977997) (lf 123709890977997)) (node (lf 9187586568371679461560) (lf 7305703374689027883040) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1335331) (lf 1135030259721961477) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 8265123247394833252438) (lf 13893198019) (lf 13893198019)) (node (lf 6510223393) (lf 8560181039900245147660) (lf 6510223393) (lf 6510223393)) (node (lf 3277083) (lf 7674674293757002055728) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384581) (lf 3490139) (lf 8560289170271767347292) (lf 1384581)) (node (lf 1433647) (lf 1144009971320258606) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 972858890016981012) (lf 5704933395) (lf 5704933395)) (node (lf 893029) (lf 7674584206371291693076) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 981880382318559237) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 1008908577555513402) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930377) (lf 1044959920468590648) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024117) (lf 990874387568115734) (lf 1024117) (lf 1024117))) (node (node (lf 4093911067) (lf 1117005965339246597) (lf 4093911067) (lf 4093911067)) (node (lf 47834058006599) (lf 8265105228598277226574) (lf 47834058006599) (lf 47834058006599)) (node (lf 69825498701903) (lf 6493929530858903093260) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139548160517701820) (lf 972865486348337184) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 56628540153895) (lf 1117019160351539302) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301381) (lf 9298276023513268551766) (lf 121510062301381) (lf 121510062301381)) (node (lf 843875) (lf 7305586271203111387150) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 8191291214212866113584) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 990895278289043516) (lf 1597573)) (node (lf 3825541157) (lf 9150404811357684154414) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644899552838074382) (lf 1144037459110953056) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9076870068535266394278) (lf 8560117990604973473806) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624369291) (lf 3539303) (lf 13624369291) (lf 13624369291)) (node (lf 3288719377) (lf 9371873831031705026614) (lf 3288719377) (lf 3288719377)) (node (lf 52232775720983) (lf 1022413882771505178) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718439) (lf 8560117993903508357140) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632912558071889926) (lf 1035927978779656246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126002723126591642) (lf 9298167921729048674362) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 1022438074846249028) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783975) (lf 8117360110635189665818) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998019837231116) (lf 981902372551442437) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 5436416071) (lf 9298276019115222040654) (lf 5436416071) (lf 5436416071)) (node (lf 140202699612367) (lf 8117288045344570212364) (lf 140202699612367) (lf 140202699612367)) (node (lf 991329) (lf 8560036937906308562980) (lf 991329) (lf 991329)))) (node (node (node (lf 1155205) (lf 3440973) (lf 8560289152679581302844) (lf 1155205)) (node (lf 3959775243) (lf 9371864819434403758126) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092566125297806) (lf 1022398488668962828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 128108541313192) (lf 6789077440436839301140) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 13892706443) (lf 3539315) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 9298167919530025418806) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610110881943) (lf 1022435873407041568) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 8560172037099036901396) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 1035930177802911802) (lf 2214797333) (lf 2214797333)) (node (lf 12685025441) (lf 1008918473160163404) (lf 12685025441) (lf 12685025441)) (node (lf 6241869901) (lf 1022439175700070488) (lf 6241869901) (lf 6241869901)) (node (lf 66527500640313) (lf 6493992592248802672672) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122056126677134) (lf 1117012562409111557) (lf 122056126677134) (lf 122056126677134)) (node (lf 15638012101) (lf 1117015860944044116) (lf 15638012101) (lf 15638012101)) (node (lf 6510338129) (lf 846753699920838668) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 8117414160427787976742) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598021) (lf 3408215) (lf 8191345268403510935620) (lf 598021)) (node (lf 12685025421) (lf 9371909855430677545006) (lf 12685025421) (lf 12685025421)) (node (lf 123709085556937) (lf 1022401787740766228) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941707) (lf 6125039689778361270292) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3408255) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 9298077849736501100602) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 1022431475763118118) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056403) (lf 8560009908611962896406) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1117004865827602437) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232520908) (lf 6051198665889813790732) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1040507) (lf 8191147090228696973344) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1144037459580928096) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 9371927891819419615318) (lf 14698504331) (lf 14698504331)) (node (lf 123710025212065) (lf 8560262104693537964044) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178785) (lf 8191201142220318539824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3277151) (lf 1646737) (lf 1646737)) (node (lf 25841409253391) (lf 9298276001523035996206) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 1130524462681915412) (lf 14430134419) (lf 14430134419)) (node (lf 7315693645) (lf 7969741118750436147220) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 1116988374025961518) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297241) (lf 1144016568389894202) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570648) (lf 1022425979681292348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980582645) (lf 8560226081394077073430) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241345557) (lf 1135020364855738446) (lf 6241345557) (lf 6241345557)) (node (lf 118210990497987) (lf 9298122896727891165262) (lf 118210990497987) (lf 118210990497987)) (node (lf 69825364418639) (lf 6125012663782550487052) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523604031) (lf 7305793446681575456800) (lf 8523604031) (lf 8523604031))) (node (node (lf 100616656707747) (lf 1135033558995271782) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306155323533) (lf 8486511200076538052698) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859747) (lf 720654009865863182) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 8560280138883256778800) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 990893079265787960) (lf 286725)) (node (lf 6715398561535624495238) (lf 1135043453861691399) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898132620) (lf 1135026961187111002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 107598678058756990325784612) (lf 8560009904213916385294) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1138699) (lf 3375461) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 7896044233139708969014) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133264076821) (lf 1022408384944848918) (lf 51133264076821) (lf 51133264076821)) (node (lf 1957999) (lf 7231916391796985692180) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 1144009971924451374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 9150548933142830039098) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189211) (lf 1044959920737026108) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147447) (lf 6493974574551758274586) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093911061) (lf 123154228576340) (lf 4093911061) (lf 4093911061)) (node (lf 118211393151171) (lf 9371927887421373104206) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025195735) (lf 7969687071156861091852) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204511707358) (lf 7969930276531855818784) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1335435) (lf 3547567) (lf 7674737350748855124028) (lf 1335435)) (node (lf 11879653543) (lf 8264979110216524578862) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967751) (lf 9372063005305799114848) (lf 131405666967751) (lf 131405666967751)) (node (lf 66527500755045) (lf 1044913185855356942) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797105876965343236) (lf 3506539) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450153) (lf 8265105215404137693238) (lf 1450153) (lf 1450153)) (node (lf 52232641372183) (lf 1022438072027676698) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040714415) (lf 8117414150532183326740) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429659287) (lf 1135007170716205110) (lf 14429659287) (lf 14429659287)) (node (lf 1024061) (lf 1144016568390025274) (lf 1024061) (lf 1024061)) (node (lf 9224362949183415074970) (lf 1022438074980466758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577650871) (lf 8191201130125690634266) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966595735) (lf 1117010363385823237) (lf 14966595735) (lf 14966595735)) (node (lf 7047028805) (lf 117654455763028) (lf 7047028805) (lf 7047028805)) (node (lf 17114587351) (lf 747674508118507532) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 936838887815757860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3457359) (lf 999907975236206654) (lf 188423)) (node (lf 11745452195) (lf 9298086850338686091310) (lf 11745452195) (lf 11745452195)) (node (lf 5436465229) (lf 1022431474018287628) (lf 5436465229) (lf 5436465229)) (node (lf 893003) (lf 5903651739295679725588) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 3187075) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950966112276) (lf 9298194941127789690934) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 135804116066455) (lf 1022408385884373028) (lf 135804116066455) (lf 135804116066455)) (node (lf 111830139851395718072385586) (lf 8117540251321749930004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 1135009369739460666) (lf 5973155865) (lf 5973155865)) (node (lf 12617908384) (lf 9150548943038434689100) (lf 12617908384) (lf 12617908384)) (node (lf 68725987057741) (lf 1044959923018727518) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641238745) (lf 747685503234785312) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319065) (lf 1144034161046044762) (lf 1319065) (lf 1319065)) (node (lf 5302231115) (lf 139646433263700) (lf 5302231115) (lf 5302231115)) (node (lf 53332555800609) (lf 936825693676224524) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162391) (lf 7674737338654227218470) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 8117540284307098763344) (lf 79791760605869320014184452)) (node (lf 15906349197) (lf 1008901980754280494) (lf 15906349197) (lf 15906349197)) (node (lf 1008921229322190992) (lf 828743701940862996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1958059) (lf 7674566191972782178324) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 95666571689989) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277846) (lf 8265069188806141919290) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 103971162662587912732344344) (lf 1022435874480783408) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9224480056518695862450) (lf 8117360108436166410262) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 1144026463994478597) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138553499295948) (lf 666609714825691148) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056411) (lf 7674692299359418548256) (lf 2056411) (lf 2056411))) (node (node (lf 1351717) (lf 136348368306276) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 9371954913417183887446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 123709622460577) (lf 6124985643284297842702) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 7674728336952530599984) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 8191327247407931654200) (lf 548875)) (node (lf 8486322024707295297670) (lf 1144050653250650119) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232238784583) (lf 9371981937213971415130) (lf 52232238784583) (lf 52232238784583)) (node (lf 108203214782563847118798886) (lf 8560036925811680657422) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3506533) (lf 9597722763) (lf 9597722763)) (node (lf 792729753094504590) (lf 9297996782744185028662) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 102762974726248130400632852) (lf 1022425977131155478) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 909359) (lf 8117360107336654782484) (lf 909359) (lf 909359))) (node (node (lf 5704458261) (lf 100064484294710) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124557991190806554) (lf 981886980059775034) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584816600607743361050) (lf 120952923586622) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798679) (lf 7674566195271317061658) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241624097) (lf 136347495596037) (lf 6241624097) (lf 6241624097)) (node (lf 7896134315035445444742) (lf 9371954909019137376334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321431) (lf 6125039685380314759180) (lf 15101321431) (lf 15101321431)) (node (lf 8523849825) (lf 8117540257918819696672) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1597603) (lf 3162439) (lf 8191291220809935880252) (lf 1597603)) (node (lf 12416524453) (lf 9371783754641110941742) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 1135043453861691492) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121032805) (lf 8560181040999756775438) (lf 8121032805) (lf 8121032805))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 8265123229802647207990) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 1022413883174158368) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 860209) (lf 891794094777942036) (lf 860209) (lf 860209))) (node (node (lf 14429905047) (lf 102260219002885) (lf 14429905047) (lf 14429905047)) (node (lf 2072765) (lf 9298276008120105762874) (lf 2072765) (lf 2072765)) (node (lf 53332555817037) (lf 1022438075651555408) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121147449) (lf 8191246166121964421146) (lf 8121147449) (lf 8121147449))) (node (node (lf 14966546575) (lf 1135024762768031830) (lf 14966546575) (lf 14966546575)) (node (lf 99135754527527676485877828) (lf 1144031961552699476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 53332690051161) (lf 7305703363693911605260) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 8560280132286187012132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3342673) (lf 999917870841004094) (lf 1237127)) (node (lf 12550758539) (lf 1116988373153251374) (lf 12550758539) (lf 12550758539)) (node (lf 6510223437) (lf 1022408384407977998) (lf 6510223437) (lf 6510223437)) (node (lf 811083) (lf 6936669407425293664276) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 9372080996614564446262) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1022431475628900388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007251) (lf 8560280123490093989908) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 963882476215304197) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 9150566957436944203852) (lf 14161584323) (lf 14161584323)) (node (lf 6241820749) (lf 639588117061419020) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933528) (lf 8560036935707285307424) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1843361) (lf 1035951068523839584) (lf 1843361) (lf 1843361)) (node (lf 13758980291) (lf 1135043453861691476) (lf 13758980291) (lf 13758980291)) (node (lf 6510288977) (lf 1044912086343729164) (lf 6510288977) (lf 6510288977)) (node (lf 3293463) (lf 8191291208715307974694) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3391835) (lf 8560289163674697580624) (lf 1646727)) (node (lf 1062952877965000844) (lf 9371954891426951331886) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5839167571) (lf 1022424877485293588) (lf 5839167571) (lf 5839167571)) (node (lf 1663147) (lf 8560009907512451268628) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 927837185984806917) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9371873833230728282170) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 1022435875017654328) (lf 123709622509721) (lf 123709622509721)) (node (lf 991349) (lf 8117414151631694954518) (lf 991349) (lf 991349))) (node (node (lf 981886983751221386) (lf 1008919575154917454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 112163408068740) (lf 1135020364117213262) (lf 112163408068740) (lf 112163408068740)) (node (lf 69825498701915) (lf 8117234002149041668108) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054703836) (lf 882793492458749984) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 92370051022980) (lf 139646903238756) (lf 92370051022980) (lf 92370051022980)) (node (lf 121510062301387) (lf 9150621006130030886998) (lf 121510062301387) (lf 121510062301387)) (node (lf 1013431976446263456) (lf 7969660050658608447502) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162407) (lf 8117459201921619902512) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 8560289150480558047288) (lf 1138821)) (node (lf 3825541159) (lf 1144052852273938439) (lf 3825541159) (lf 3825541159)) (node (lf 52232104501263) (lf 1035951066443448416) (lf 52232104501263) (lf 52232104501263)) (node (lf 135805324288199) (lf 8560081961807954444302) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403045515) (lf 3424615) (lf 10403045515) (lf 10403045515)) (node (lf 1071952929991475342) (lf 8265069186607118663734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 1022439171270885398) (lf 1761367) (lf 1761367)) (node (lf 8523735119) (lf 7969822183543728963604) (lf 8523735119) (lf 8523735119))) (node (node (lf 10000416900) (lf 1008906381149601846) (lf 10000416900) (lf 10000416900)) (node (lf 1126003273486450842) (lf 9371927876426256826426) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610379350171) (lf 1022425980218163268) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130791) (lf 8560009910810986151962) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241624077) (lf 138547525812308) (lf 6241624077) (lf 6241624077)) (node (lf 8486466157489704943750) (lf 9150621001731984375886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 122610245099727) (lf 720652910354235404) (lf 122610245099727) (lf 122610245099727)) (node (lf 1024121) (lf 8560280130087163756576) (lf 1024121) (lf 1024121)))) (node (node (node (lf 172037) (lf 3342663) (lf 8560262131081817030716) (lf 172037)) (node (lf 15637881001) (lf 8265060175009817395246) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125297862) (lf 9372063008604333998182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136904835915945) (lf 8560280120191559106574) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593105863934074886) (lf 3424627) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12282388627) (lf 1008906378800791606) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 1022424878290599968) (lf 119311441748119) (lf 119311441748119)) (node (lf 958563) (lf 999880487445446676) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 1008908580172857402) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672815) (lf 927853680135880780) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718605909) (lf 1022438076188426328) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121032793) (lf 8191345245313766752282) (lf 8121032793) (lf 8121032793))) (node (node (lf 122056529363094) (lf 1144031962157006934) (lf 122056529363094) (lf 122056529363094)) (node (lf 15638012103) (lf 1144034160575987796) (lf 15638012103) (lf 15638012103)) (node (lf 53332690018385) (lf 8191147079233580695564) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 8560081975002093977638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 139269) (lf 3473749) (lf 1044957166320730174) (lf 139269)) (node (lf 12684976269) (lf 8265105211006091182126) (lf 12684976269) (lf 12684976269)) (node (lf 114912858316945) (lf 936826796073680910) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958125) (lf 8117261028144852451348) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 8265060181606887161914) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 1022420480646676518) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 6789122477532624715798) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 1008918475643289676) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 139103322218715) (lf 8559928838321111941132) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531562716496056) (lf 7674638256163890004000) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2617548835) (lf 1135030260326170720) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 8486484176279750525014) (lf 14698537163) (lf 14698537163)) (node (lf 106389051217826615441096736) (lf 8117504218126684389388) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440925) (lf 8117396151526836600880) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1646725) (lf 3539291) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 9150620984139798331438) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1022435872601735188) (lf 6107619411) (lf 6107619411)) (node (lf 1024109) (lf 8117306064141126238228) (lf 1024109) (lf 1024109))) (node (node (lf 10403094675) (lf 1008901982968873006) (lf 10403094675) (lf 10403094675)) (node (lf 12416639145) (lf 1035930175722389562) (lf 12416639145) (lf 12416639145)) (node (lf 136904298930329) (lf 124807186726972) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564565) (lf 7674737329858134196246) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241394715) (lf 1117005966212005966) (lf 6241394715) (lf 6241394715)) (node (lf 56630687948871) (lf 963883576666538062) (lf 56630687948871) (lf 56630687948871)) (node (lf 52232909938767) (lf 8117243009348296425484) (lf 52232909938767) (lf 52232909938767)) (node (lf 9335178535360133824700) (lf 990879885126254624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 56628540203047) (lf 1135033558256893957) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 9372062999808240975958) (lf 114912724033677) (lf 114912724033677)) (node (lf 811043) (lf 8117243010447808053262) (lf 811043) (lf 811043)) (node (lf 3440943) (lf 8560226095687728234544) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 999902477678002236) (lf 1138823)) (node (lf 7046766629) (lf 9297978763947629002798) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300615) (lf 9150621011627589025888) (lf 114912858300615) (lf 114912858300615)) (node (lf 9076843046387410583718) (lf 7674692289463813898254) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 1008906378532257846) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 65426915254343) (lf 1022424877887946778) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040911055) (lf 846758097967349780) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 1116992771199516677) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 9371954898024021098554) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 1022439174357893188) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783959) (lf 8560081968405024210970) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797015) (lf 981902375437156438) (lf 10805797015) (lf 10805797015)) (node (lf 5973286983) (lf 9372062995410194464846) (lf 5973286983) (lf 5973286983)) (node (lf 14967070927) (lf 8191075021639542636556) (lf 14967070927) (lf 14967070927)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3457357) (lf 990899676335603774) (lf 1220741)) (node (lf 1433771) (lf 8043708253324154880046) (lf 1433771) (lf 1433771)) (node (lf 8781650092566125265038) (lf 1022405085738827788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117020816129196200) (lf 6936651393026784149524) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (node (lf 4094107669) (lf 9371954895824997842998) (lf 4094107669) (lf 4094107669)) (node (lf 119311441649815) (lf 1022438072430329888) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 8191246162823429537812) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 1116994970222804997) (lf 3825410069) (lf 3825410069)) (node (lf 12416589985) (lf 1117004865827668044) (lf 12416589985) (lf 12416589985)) (node (lf 8389369947) (lf 999917872787210328) (lf 8389369947) (lf 8389369947)) (node (lf 113643491687329514818043960) (lf 738678303980027936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1318945) (lf 1117012563281772634) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 1135030259721961556) (lf 14564335817) (lf 14564335817)) (node (lf 53332689952801) (lf 7969840193544191967244) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 8560136018197622521894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204817) (lf 3424599) (lf 8560226107782356140102) (lf 204817)) (node (lf 15906349233) (lf 8265123225404600696878) (lf 15906349233) (lf 15906349233)) (node (lf 123709085556881) (lf 720657310883774484) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941675) (lf 6493974571253223391252) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3441023) (lf 14026940559) (lf 14026940559)) (node (lf 101717107859607) (lf 9371864826031473524794) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 1044959919260631078) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 7674593214670058078230) (lf 2056371) (lf 2056371))) (node (node (lf 6107127827) (lf 1117004866700378188) (lf 6107127827) (lf 6107127827)) (node (lf 55530505183301) (lf 9298194953222417596492) (lf 55530505183301) (lf 55530505183301)) (node (lf 123160135155916) (lf 6124985642184786214924) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007707) (lf 8560081971703559094304) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1144037459715145824) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1008923970986836054) (lf 1679437) (lf 1679437)) (node (lf 123710025179345) (lf 8191345237617185357836) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 936845484885524528) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3318163) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 9372062977818008420398) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 1022439171136667668) (lf 14698569923) (lf 14698569923)) (node (lf 8389501005) (lf 8117315071340380995604) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 1135002771930857477) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 8043744288718243676218) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 1022431477239513148) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16913465589) (lf 8560262110191096102934) (lf 16913465589) (lf 16913465589))) (node (node (lf 4093861901) (lf 1144027563506122757) (lf 4093861901) (lf 4093861901)) (node (lf 127007083520195) (lf 9371909873022863589454) (lf 127007083520195) (lf 127007083520195)) (node (lf 12913153249393756520526) (lf 6493947545257412608012) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 115457101795695841518534718) (lf 8117450185926272122912) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127004935774371) (lf 1144040757645852677) (lf 127004935774371) (lf 127004935774371)) (node (lf 121509793800333) (lf 9150593986731289870426) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731139018789) (lf 7231844330904412749838) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260721) (lf 8560289146082511536176) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 1044936275599540280) (lf 548869)) (node (lf 8486285992611741450374) (lf 1135043454599921784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854107422429315212) (lf 1144034160576069722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 107598678076771388835266596) (lf 7674584203072756809742) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3391845) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 8264979114614571089974) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 1022413882503069718) (lf 48933972254741) (lf 48933972254741)) (node (lf 909415) (lf 7305703368091958116372) (lf 909415) (lf 909415))) (node (node (lf 1220629) (lf 927841584031383557) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 9298122885732774887482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 124807723647038) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800679) (lf 6789122479731647971354) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241394709) (lf 123154362794068) (lf 6241394709) (lf 6241394709)) (node (lf 127007486173379) (lf 1008919572940324942) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025195727) (lf 8117261023746805940236) (lf 123710025195727) (lf 123710025195727)) (node (lf 1148555360443678942) (lf 8117504229121800667168) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597579) (lf 3195205) (lf 8117459208518689669180) (lf 1597579)) (node (lf 12416524455) (lf 837765194913890350) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 9372081019704308629600) (lf 114912858267791) (lf 114912858267791)) (node (lf 57731273498665) (lf 7674728318260832927758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13758472331) (lf 3539307) (lf 13758472331) (lf 13758472331)) (node (lf 1450129) (lf 9150548930943806783542) (lf 1450129) (lf 1450129)) (node (lf 65427317907479) (lf 1130524463084568602) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144045712428351662) (lf 8191201126827155750932) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282159251) (lf 1144014369836744758) (lf 12282159251) (lf 12282159251)) (node (lf 1548475) (lf 9150620990736868098106) (lf 1548475) (lf 1548475)) (node (lf 9224371956382669815962) (lf 1022439174492110918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 972862187813453850) (lf 2039929) (lf 2039929))) (node (node (lf 14966595727) (lf 1117010364258517078) (lf 14966595727) (lf 14966595727)) (node (lf 5973352521) (lf 1035945568885194836) (lf 5973352521) (lf 5973352521)) (node (lf 17114587343) (lf 8117315066942334484492) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 999889283538468900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3490127) (lf 1044943972181000254) (lf 319495)) (node (lf 12550791339) (lf 9371873826633658515502) (lf 12550791339) (lf 12550791339)) (node (lf 5436465225) (lf 1022435872064864268) (lf 5436465225) (lf 5436465225)) (node (lf 892971) (lf 6125012668180596998164) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 3219847) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751540088852) (lf 9371981917422762115126) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 9076798002144061571270) (lf 1022413883442593828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023669) (lf 8191327227616722354196) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 1144016568860000314) (lf 10268893333) (lf 10268893333)) (node (lf 12349472928) (lf 9298122895628379537484) (lf 12349472928) (lf 12349472928)) (node (lf 6510321741) (lf 5903597691702104670220) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 7231871362397781671968) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813465) (lf 123154228609120) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 1117019159478976596) (lf 6107537483) (lf 6107537483)) (node (lf 6510321745) (lf 972854491232059404) (lf 6510321745) (lf 6510321745)) (node (lf 3211543) (lf 7969885243834116915238) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3277145) (lf 8191327260602071187536) (lf 1187975)) (node (lf 846773498378748044) (lf 8486511175887282241582) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1008921229322158224) (lf 846758100450377748) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859787) (lf 7969714097152671875092) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 100064618266629) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 8486430117691059191866) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297584074776) (lf 1044959919931719728) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 8560081966206000955414) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 1144026464464650316) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342723) (lf 981897974504915022) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 2056379) (lf 7969840204539308245024) (lf 2056379) (lf 2056379))) (node (node (lf 6778298403) (lf 138546787418117) (lf 6778298403) (lf 6778298403)) (node (lf 100344827939109294114947084) (lf 1117010363385938006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1013431976714764496) (lf 6493920524759159963662) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 8117450194722365145136) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 8560262128882793775160) (lf 286739)) (node (lf 1384489) (lf 1144050653854679160) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 9298276025712291807322) (lf 44535523106831) (lf 44535523106831)) (node (lf 108203214782563297027211302) (lf 792711603903922190) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3539301) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082866342) (lf 9371783759039157452854) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 102762974708232082422267924) (lf 1022431474689376278) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523735143) (lf 8191147083631627206676) (lf 8523735143) (lf 8523735143))) (node (node (lf 696341) (lf 963870381587218437) (lf 696341) (lf 696341)) (node (lf 103916399648923) (lf 8486484160886587736122) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825607806998102042) (lf 124809334456382) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798647) (lf 7969714100451206758426) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093812749) (lf 136348368306260) (lf 4093812749) (lf 4093812749)) (node (lf 8486430125394151096454) (lf 1117005965339426894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140202833862863) (lf 6493974566855176880140) (lf 140202833862863) (lf 140202833862863)) (node (lf 1040505) (lf 8191327234213792120864) (lf 1040505) (lf 1040505)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8560226102284798001212) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 7600977388355065577518) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 1144050653250650212) (lf 122609439695047) (lf 122609439695047)) (node (lf 7047258185) (lf 8117504219226196017166) (lf 7047258185) (lf 7047258185))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 9150566945342316298294) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1130500274231050272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7047094321) (lf 936830091722735636) (lf 7047094321) (lf 7047094321))) (node (node (lf 7896026202252887867526) (lf 102263507550266) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576148527) (lf 9372062984415078187066) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725987057755) (lf 1022439175163199568) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440164409) (lf 8117504225823265783834) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14966513807) (lf 1135024762902249558) (lf 14966513807) (lf 14966513807)) (node (lf 13490512069) (lf 1008926169741606996) (lf 13490512069) (lf 13490512069)) (node (lf 53332690051153) (lf 7674638245168773726220) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 792724798043455526) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3375445) (lf 1044953867785797694) (lf 1368199)) (node (lf 12685025451) (lf 1135002771931168814) (lf 12685025451) (lf 12685025451)) (node (lf 101553310987325458780586000) (lf 1022424877082640398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811051) (lf 693635710636474388) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 7600977394952135344186) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 1044959919126413348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007219) (lf 8560289130689348747284) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 963882479369502796) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 9298140910026889052236) (lf 13624729795) (lf 13624729795)) (node (lf 8389369941) (lf 7674485122781442850828) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 792721499508572192) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15100813465) (lf 1117015861816655968) (lf 15100813465) (lf 15100813465)) (node (lf 14698520779) (lf 1144050653250650196) (lf 14698520779) (lf 14698520779)) (node (lf 53332287299617) (lf 8560172032700990390284) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 8560262118987189125158) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3440987) (lf 8191345279398627213400) (lf 1187973)) (node (lf 1062952877562298508) (lf 1116988373153382446) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107603027) (lf 1022425976996937748) (lf 6107603027) (lf 6107603027)) (node (lf 9224444023323630321834) (lf 6493992585651732906004) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 95663149137925) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 963872580610719802) (lf 3825655849) (lf 3825655849)) (node (lf 136903762043081) (lf 990893079735795768) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566565) (lf 8191201127926667378710) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813717) (lf 113258623959118) (lf 2214813717) (lf 2214813717)) (node (lf 112163609419908) (lf 1144027563506171982) (lf 112163609419908) (lf 112163609419908)) (node (lf 53332690001999) (lf 8191020978444014092300) (lf 53332690001999) (lf 53332690001999)) (node (lf 1139548161054703804) (lf 891800691847708704) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368103) (lf 139647037456484) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 9298194958719975735382) (lf 114912724082829) (lf 114912724082829)) (node (lf 1013430876934635680) (lf 8117234003248553295886) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227943) (lf 8560181059691454447664) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 891816085010497596) (lf 1204357)) (node (lf 7046766631) (lf 1144052852877934716) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 1117015860944076896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108608413863) (lf 7674674275065304383502) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3457383) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 9150512902146787754038) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 1044959918186889238) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523735087) (lf 8117396136133673811988) (lf 8523735087) (lf 8523735087))) (node (node (lf 10201768068) (lf 100064484425782) (lf 10201768068) (lf 10201768068)) (node (lf 1126003273486385306) (lf 8486511182484352008250) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 121510733439131) (lf 1022431477776384068) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 8117315074638915878938) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478164998020239933460) (lf 139646903238740) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1646665) (lf 9298194954321929224270) (lf 1646665) (lf 1646665)) (node (lf 140202699612375) (lf 7674566187574735667212) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389599329) (lf 8560289137286418513952) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 303109) (lf 3457353) (lf 8191345264005464424508) (lf 303109)) (node (lf 1400875) (lf 9150503890549486485550) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 9372081023002843512934) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136355080093896) (lf 5903633724897170210836) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11745239183) (lf 3473779) (lf 11745239183) (lf 11745239183)) (node (lf 12550824099) (lf 8486511180285328752694) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1022425977802244128) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 1044916484390240276) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 102261292744709) (lf 3825410071) (lf 3825410071)) (node (lf 12685090993) (lf 9371873843126332932172) (lf 12685090993) (lf 12685090993)) (node (lf 6241869909) (lf 1130524467245318232) (lf 6241869909) (lf 6241869909)) (node (lf 8121032761) (lf 8560280126788628873242) (lf 8121032761) (lf 8121032761))) (node (node (lf 122056529363086) (lf 1008926172358901850) (lf 122056529363086) (lf 122056529363086)) (node (lf 14027399365) (lf 123152013983828) (lf 14027399365) (lf 14027399365)) (node (lf 6510338137) (lf 8560081960708442816524) (lf 6510338137) (lf 6510338137)) (node (lf 3195149) (lf 7674674288259443916838) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204805) (lf 3490133) (lf 7674737355146901635140) (lf 204805)) (node (lf 12685025445) (lf 9150548926545760272430) (lf 12685025445) (lf 12685025445)) (node (lf 123709085573321) (lf 1044959917650018318) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941731) (lf 8191048004439824875540) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 3359103) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 8486421110491804434490) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 124805710331942) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023603) (lf 720658407912374294) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 112159112331340) (lf 14564139161) (lf 14564139161)) (node (lf 42336097181763) (lf 9150593979034708475980) (lf 42336097181763) (lf 42336097181763)) (node (lf 139103053766861) (lf 5682263784414951669772) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121530463204868280) (lf 7969786161343779700768) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11208532131) (lf 1135030259721961479) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 9150566962934502342742) (lf 13893197963) (lf 13893197963)) (node (lf 123710025212121) (lf 8560226075896518934540) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490077) (lf 7305757426680649449520) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253521) (lf 3162463) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 9298194936729743179822) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 990873288526495764) (lf 14698602707) (lf 14698602707)) (node (lf 893005) (lf 6494001592850987663380) (lf 893005) (lf 893005))) (node (node (lf 12013707411) (lf 1008901983103090734) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 1116994970223018042) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570696) (lf 138001326260284) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 958565) (lf 7969885235038023893014) (lf 958565) (lf 958565))) (node (node (lf 1812111373) (lf 1135020364117164037) (lf 1812111373) (lf 1812111373)) (node (lf 98530627489893313900199942) (lf 8486466157483194499150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69825364451415) (lf 8559964867118130970636) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 999887084515213344) (lf 2089087) (lf 2089087))) (node (node (lf 88858040197222780681601030) (lf 1135033558861054054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306960662733) (lf 9372081014206750490710) (lf 130306960662733) (lf 130306960662733)) (node (lf 1892579) (lf 6125039686479826386958) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 8560262124484747264048) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1044938474622795836) (lf 1204359)) (node (lf 7046832169) (lf 9371765740242601426990) (lf 7046832169) (lf 7046832169)) (node (lf 122609573945547) (lf 9298194964217533874272) (lf 122609573945547) (lf 122609573945547)) (node (lf 9076870067985174806694) (lf 8117414147233648443406) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 1450159) (lf 1116992771199762486) (lf 1450159) (lf 1450159)) (node (lf 48934106488855) (lf 1022425977399590938) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911023) (lf 7231970434992514236436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044238889312262) (lf 1116992772072472630) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 499771) (lf 1035930175722520634) (lf 499771) (lf 499771)) (node (lf 9224371956933029675210) (lf 1044959921273897028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783927) (lf 8117396139432208695322) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797007) (lf 981902375571374166) (lf 10805797007) (lf 10805797007)) (node (lf 7047028807) (lf 9372081009808703979598) (lf 7047028807) (lf 7047028807)) (node (lf 17114587355) (lf 8560009903114404757516) (lf 17114587355) (lf 17114587355)) (node (lf 3227907) (lf 8117360116132747804708) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3490125) (lf 999906875724562494) (lf 1351813)) (node (lf 1400995) (lf 8265069182209072152622) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 1022420478901846028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117020816129196200) (lf 7674521155976508391444) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825508373) (lf 1135007169977810998) (lf 3825508373) (lf 3825508373)) (node (lf 135804250415255) (lf 1130524463487221792) (lf 135804250415255) (lf 135804250415255)) (node (lf 811091) (lf 8560181044298291658772) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 1116994971095728186) (lf 5972893717) (lf 5972893717)) (node (lf 103366442483872) (lf 1135019264605585484) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555767885) (lf 1044959922616074328) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775456473) (lf 8117306070738196004896) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6509830169) (lf 1135026961187028997) (lf 6509830169) (lf 6509830169)) (node (lf 15638077641) (lf 1144037459110920276) (lf 15638077641) (lf 15638077641)) (node (lf 6510338081) (lf 8117414146134136815628) (lf 6510338081) (lf 6510338081)) (node (lf 3260687) (lf 936839987327385638) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3473751) (lf 8191327255104513048646) (lf 598033)) (node (lf 15906250893) (lf 9150566940944269787182) (lf 15906250893) (lf 15906250893)) (node (lf 1008921229322191048) (lf 1022405086275698708) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1958115) (lf 6789122476433113088020) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 927843783457488954) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1022424879364341808) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859795) (lf 8117315072439892623382) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 1135019264605519877) (lf 6107389979) (lf 6107389979)) (node (lf 55531042054213) (lf 9371981929517390020684) (lf 55531042054213) (lf 55531042054213)) (node (lf 138553499295962) (lf 6493920523659648335884) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007675) (lf 828750296527601696) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 126450683117573) (lf 12013854883) (lf 12013854883)) (node (lf 51132458639373) (lf 8486511197877514797142) (lf 51132458639373) (lf 51132458639373)) (node (lf 123710025179297) (lf 8560280119092047478796) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 990888681219276848) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646745) (lf 3342687) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 9372080992216517935150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 1044959918052671508) (lf 14698569875) (lf 14698569875)) (node (lf 16980484301) (lf 8560036929110215540756) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 1135002772535476270) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 8265105217603160948794) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 972880880249536572) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023543) (lf 8191345243114743496726) (lf 2023543) (lf 2023543))) (node (node (lf 6241345549) (lf 1144027563976278094) (lf 6241345549) (lf 6241345549)) (node (lf 118211393167559) (lf 8265123242996786741326) (lf 118211393167559) (lf 118211393167559)) (node (lf 12913288357932669026390) (lf 6789095450437302304780) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1148555360443678942) (lf 8560172043696106668064) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 127005875314855) (lf 1144040758115811430) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898132676) (lf 9298167939321234718810) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 107598678076773038304280644) (lf 7674566188674247294990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 8117414170323392626744) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 8117504242315940200504) (lf 155659)) (node (lf 8486322021408760414342) (lf 1144050653250650117) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898083468) (lf 9150621008329054142554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3424613) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 837769592960401462) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 846759199962005526) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040495) (lf 7674638249566820237332) (lf 1040495) (lf 1040495))) (node (node (lf 172051) (lf 927841587722567734) (lf 172051) (lf 172051)) (node (lf 94905178124558541550600218) (lf 9371909862027747311674) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 118753900298302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800663) (lf 6936696432321592819738) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093911053) (lf 126450682986501) (lf 4093911053) (lf 4093911053)) (node (lf 127008023044291) (lf 9150593980134220103758) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202833862875) (lf 8191048000041778364428) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849849) (lf 8191291205416773091360) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1335443) (lf 3227973) (lf 7969930291925018607676) (lf 1335443)) (node (lf 15637749927) (lf 9150422825756193669166) (lf 15637749927) (lf 15637749927)) (node (lf 131406606508239) (lf 1135033558256894052) (lf 131406606508239) (lf 131406606508239)) (node (lf 8121032807) (lf 8560172033800502018062) (lf 8121032807) (lf 8121032807))) (node (node (lf 13758505101) (lf 3285391) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 9298122883533751631926) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1022439171539320858) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7315726417) (lf 8560136008302017871892) (lf 7315726417) (lf 7315726417))) (node (node (lf 14429642899) (lf 1144014369970962486) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 9298194943326812946490) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1044959921408114758) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 990876586591371290) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403111055) (lf 1117010363385823239) (lf 10403111055) (lf 10403111055)) (node (lf 7047094345) (lf 1117010363385823316) (lf 7047094345) (lf 7047094345)) (node (lf 9371954918371161194702) (lf 792710504392294412) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3383707) (lf 1044925280483262500) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3178833) (lf 1044949469739221054) (lf 581639)) (node (lf 11745452171) (lf 981880382318870574) (lf 11745452171) (lf 11745452171)) (node (lf 6510223439) (lf 1022439170599796748) (lf 6510223439) (lf 6510223439)) (node (lf 909387) (lf 6493947549655459119124) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3375485) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950563344404) (lf 9298276005921082507318) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 8191327264458147414166) (lf 1022420480512458788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056437) (lf 8560262109091584475156) (lf 2056437) (lf 2056437))) (node (node (lf 12416393367) (lf 112155823800325) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 9371909871923351961676) (lf 4765294659) (lf 4765294659)) (node (lf 8389402717) (lf 6124958620587021942796) (lf 8389402717) (lf 8389402717)) (node (lf 136905641107641) (lf 7969741125347505913888) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319057) (lf 123154362826848) (lf 1319057) (lf 1319057)) (node (lf 6107553867) (lf 1135033558256894036) (lf 6107553867) (lf 6107553867)) (node (lf 53332555735073) (lf 990868890009976844) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227927) (lf 8560181054193896308774) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3342681) (lf 8191345275000580702288) (lf 1253511)) (node (lf 1062952877965000868) (lf 9150593962542034059310) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1008921229187940496) (lf 1022420479438716948) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859755) (lf 8117288049742616723476) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 139646903238663) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675685179542) (lf 9150512904345811009594) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709622509769) (lf 124806918291512) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131109) (lf 7674674279463350894614) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111115) (lf 113258623828046) (lf 14698111115) (lf 14698111115)) (node (lf 918844288368394372) (lf 1008919572671791182) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072701) (lf 8117414157129253093408) (lf 2072701) (lf 2072701))) (node (node (lf 10773348921001831055364) (lf 138547391594596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939107644646129676) (lf 1135024762163855446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1013431976714764448) (lf 666610814337318926) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227941) (lf 8560172052492199690288) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3178809) (lf 8191345261806441168952) (lf 548899)) (node (lf 2751782949) (lf 1144052852273938437) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784527) (lf 9372063002007264231514) (lf 52232238784527) (lf 52232238784527)) (node (lf 131407277777095) (lf 7674638246268285353998) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476770955) (lf 3359079) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866318) (lf 8265060179407863906358) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 102762974726246480931749908) (lf 1022435872735952918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449927759) (lf 8560081965106489327636) (lf 7449927759) (lf 7449927759))) (node (node (lf 83572884127876) (lf 963870384741597238) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 9150566947541339553850) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350227) (lf 127550328954942) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986667575) (lf 8117288053041151606810) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241296397) (lf 138546787287045) (lf 6241296397) (lf 6241296397)) (node (lf 8486466154191170060422) (lf 1135020364117344334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321423) (lf 6789122472035066576908) (lf 15101321423) (lf 15101321423)) (node (lf 8523817057) (lf 8560262115688654241824) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1089541) (lf 3227975) (lf 8117540273311982485564) (lf 1089541)) (node (lf 12416589993) (lf 918829987132964910) (lf 12416589993) (lf 12416589993)) (node (lf 131406606491847) (lf 1144052852273938532) (lf 131406606491847) (lf 131406606491847)) (node (lf 7047258153) (lf 8560226076996030562318) (lf 7047258153) (lf 7047258153))) (node (node (lf 9961593089371192508422) (lf 3359091) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550856883) (lf 9298140897932261146678) (lf 12550856883) (lf 12550856883)) (node (lf 122610110882003) (lf 1022418281220735008) (lf 122610110882003) (lf 122610110882003)) (node (lf 663601) (lf 972858889278570516) (lf 663601) (lf 663601))) (node (node (lf 1253401) (lf 963872583764852794) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 9372080998813587701818) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321755) (lf 1044959922079203408) (lf 6510321755) (lf 6510321755)) (node (lf 8121131113) (lf 8560226083593100328986) (lf 8121131113) (lf 8121131113))) (node (node (lf 87971266216078) (lf 1144031961552699397) (lf 87971266216078) (lf 87971266216078)) (node (lf 14027399367) (lf 1117012562409111636) (lf 14027399367) (lf 14027399367)) (node (lf 6510338141) (lf 7969786150348663422988) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 7969786164642314584102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3391829) (lf 999920069864292414) (lf 1630343)) (node (lf 11879669901) (lf 1144009971320127534) (lf 11879669901) (lf 11879669901)) (node (lf 114912858317001) (lf 936826794463068174) (lf 114912858317001) (lf 114912858317001)) (node (lf 614443) (lf 7674539170375017906196) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 7896125300132025040954) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1022413883576811558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 6125039690877872898070) (lf 2056439) (lf 2056439))) (node (node (lf 14563877013) (lf 981896874993221637) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 9371927886321861476428) (lf 14161600707) (lf 14161600707)) (node (lf 8389369933) (lf 7969633027961332547596) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521802424) (lf 7231916398394055458848) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15100813457) (lf 1117015861950873696) (lf 15100813457) (lf 15100813457)) (node (lf 13758980235) (lf 1144052852273938516) (lf 13758980235) (lf 13758980235)) (node (lf 6510288929) (lf 8191246158425383026700) (lf 6510288929) (lf 6510288929)) (node (lf 3244315) (lf 828759092620623920) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253509) (lf 3473755) (lf 8560289168072744091736) (lf 1253509)) (node (lf 1062952877964951692) (lf 1135002771931299886) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5704933443) (lf 1022431474555158548) (lf 5704933443) (lf 5704933443)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 963865983540641797) (lf 1812127763) (lf 1812127763)) (node (lf 8120639543) (lf 981886979388637242) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043033) (lf 990893081346408504) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566549) (lf 936831191234363414) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214813709) (lf 1035941172919189582) (lf 2214813709) (lf 2214813709)) (node (lf 1630279) (lf 8043744299713359953998) (lf 1630279) (lf 1630279)) (node (lf 69825498701911) (lf 8559955859918876213260) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054572732) (lf 936836688792502304) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 30239724216359) (lf 1117019159478976517) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 9371981935014948159574) (lf 121509793849485) (lf 121509793849485)) (node (lf 827491) (lf 8559955861018387841038) (lf 827491) (lf 827491)) (node (lf 3260711) (lf 8117504237917893689392) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 936852081955291196) (lf 1335429)) (node (lf 3288670245) (lf 8264961095818015064110) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465358) (lf 1135030259721994336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9076870068535266394310) (lf 8117396132835138928654) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476885643) (lf 3506535) (lf 11476885643) (lf 11476885643)) (node (lf 3288719401) (lf 9298086854736732602422) (lf 3288719401) (lf 3288719401)) (node (lf 52232775721031) (lf 1022405086678351898) (lf 52232775721031) (lf 52232775721031)) (node (lf 7449731119) (lf 8191183112428646236180) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 1035927976698888197) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 9150593969139103825978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733373595) (lf 1022435875822960708) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 7674638252865355120666) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020239933452) (lf 139647037456468) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 4899528773) (lf 9371981930616901648462) (lf 4899528773) (lf 4899528773)) (node (lf 14967070935) (lf 7969714092754625363980) (lf 14967070935) (lf 14967070935)) (node (lf 1024097) (lf 7969741127546529169444) (lf 1024097) (lf 1024097)))) (node (node (node (lf 565253) (lf 3391821) (lf 8560280145480326545468) (lf 565253)) (node (lf 3959808043) (lf 9298077843139431333934) (lf 3959808043) (lf 3959808043)) (node (lf 8781587041621250719886) (lf 9372081032898448162936) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136355080093864) (lf 6493929535256949604372) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 13892722831) (lf 3506547) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 9150593966940080570422) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 1022431475360464928) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 8117450179329202356244) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 102263507681338) (lf 5972893719) (lf 5972893719)) (node (lf 12685090977) (lf 981896874993287244) (lf 12685090977) (lf 12685090977)) (node (lf 68725718605901) (lf 999917871176597592) (lf 68725718605901) (lf 68725718605901)) (node (lf 8120901689) (lf 6125057710773940551712) (lf 8120901689) (lf 8120901689))) (node (node (lf 122056529330318) (lf 1035947767908483077) (lf 122056529330318) (lf 122056529330318)) (node (lf 14564270277) (lf 1035951066443415636) (lf 14564270277) (lf 14564270277)) (node (lf 53332690018337) (lf 8117396131735627300876) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335877) (lf 3539285) (lf 8560226106682844512324) (lf 335877)) (node (lf 11879620749) (lf 9298122879135705120814) (lf 11879620749) (lf 11879620749)) (node (lf 123709085573265) (lf 1022399588717477908) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056429) (lf 8559982885914686996500) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 3383707) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 9150503897146556252218) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1022424878693253158) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056419) (lf 8117288050842128351254) (lf 2056419) (lf 2056419))) (node (node (lf 7969822190145161576596) (lf 1035940073407561804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55530236715075) (lf 9298167931624653324364) (lf 55530236715075) (lf 55530236715075)) (node (lf 139103322218701) (lf 5903624713299868942348) (lf 139103322218701) (lf 139103322218701)) (node (lf 1024123) (lf 8117360113933724549152) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 1135030260460388448) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 9298140915524447191126) (lf 14698504387) (lf 14698504387)) (node (lf 123710025212113) (lf 8117540246923703418892) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522845) (lf 8117414165925346115632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384593) (lf 3244383) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 9371981913024715604014) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1022438071625023508) (lf 14430134467) (lf 14430134467)) (node (lf 8389501029) (lf 747678906165018644) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 1116988373152940037) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1135009369000935482) (lf 16711622839) (lf 16711622839)) (node (lf 1008925627905540248) (lf 1022424880169648188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 958549) (lf 8117504223624242528278) (lf 958549) (lf 958549))) (node (node (lf 4093861909) (lf 1135020364721520718) (lf 4093861909) (lf 4093861909)) (node (lf 98531217785703672605851654) (lf 9150548944137946316878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69825364451407) (lf 5903651734897633214476) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523800639) (lf 1044923081460006944) (lf 8523800639) (lf 8523800639))) (node (node (lf 88859811084653856798556166) (lf 1135033558256893959) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1008926170010091610) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859779) (lf 6493974567954688507918) (lf 1859779) (lf 1859779)) (node (lf 3522863) (lf 8191345257408394657840) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 7969876248729490063420) (lf 1597575)) (node (lf 7046897705) (lf 7600896323561772761134) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300559) (lf 9371981940512506298464) (lf 114912858300559) (lf 114912858300559)) (node (lf 1908841) (lf 8560136005003482988558) (lf 1908841) (lf 1908841))) (node (node (lf 5167489035) (lf 3441003) (lf 5167489035) (lf 5167489035)) (node (lf 11879702697) (lf 1135007169977679926) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470535) (lf 1022431474957811738) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114718415) (lf 7305757411287486660628) (lf 17114718415) (lf 17114718415))) (node (node (lf 118207768879251) (lf 1135007169977434117) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 1116994970223149114) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 1022431477910601798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781975) (lf 846761396502233114) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595739) (lf 1008923973201428566) (lf 14966595739) (lf 14966595739)) (node (lf 5436416069) (lf 981902372551442516) (lf 5436416069) (lf 5436416069)) (node (lf 140202699579599) (lf 6493992581253686394892) (lf 140202699579599) (lf 140202699579599)) (node (lf 3416479) (lf 8560081973902582349860) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3408207) (lf 972886377069330494) (lf 1613957)) (node (lf 1532075) (lf 8486430111093989425198) (lf 1532075) (lf 1532075)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 136355079848104) (lf 8117243013746342936596) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 4093943829) (lf 1144014369366769718) (lf 4093943829) (lf 4093943829)) (node (lf 122609976631447) (lf 1022439171941974048) (lf 122609976631447) (lf 122609976631447)) (node (lf 811059) (lf 8117504222524730900500) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 1135009369000722437) (lf 3825475609) (lf 3825475609)) (node (lf 12617973936) (lf 1144026463994544204) (lf 12617973936) (lf 12617973936)) (node (lf 68725987057749) (lf 1022439175968505948) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775456441) (lf 8560027928508030550048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6509830161) (lf 1135026961791287386) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 126450683117652) (lf 15638143177) (lf 15638143177)) (node (lf 53332555800657) (lf 8191201122429109239820) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293455) (lf 990883183661137958) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598041) (lf 3490135) (lf 8560262136579375169606) (lf 598041)) (node (lf 12684927117) (lf 9298140893534214635566) (lf 12684927117) (lf 12684927117)) (node (lf 8265082710607389065360) (lf 1022413882368851988) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056431) (lf 6936696429023057936404) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 828762948696850582) (lf 7896134307331279798330) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769429) (lf 1022425978875985968) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 792716001950433302) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426299748362) (lf 1135019265209892940) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55531042086981) (lf 9298276018015710412876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1135030266232520908) (lf 6789068428839538032652) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072827) (lf 8117396142730743578656) (lf 2072827) (lf 2072827))) (node (node (lf 12013887651) (lf 126452763508836) (lf 12013887651) (lf 12013887651)) (node (lf 59928551661581) (lf 9150593984532266614870) (lf 59928551661581) (lf 59928551661581)) (node (lf 123709890961617) (lf 8560289126291302236172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277089) (lf 1044931877553029168) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646761) (lf 3440993) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 7600896327959819272246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133264076869) (lf 1130531059751780372) (lf 51133264076869) (lf 51133264076869)) (node (lf 2072813) (lf 6789194534027151147028) (lf 2072813) (lf 2072813))) (node (node (lf 12013756563) (lf 1135002772669693998) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424628641944) (lf 963872581550260282) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1117015867454455960) (lf 1022435875286089788) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121147495) (lf 8560280124589605617686) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241624091) (lf 117656670355540) (lf 6241624091) (lf 6241624091)) (node (lf 127007486189767) (lf 9150566958536455831630) (lf 127007486189767) (lf 127007486189767)) (node (lf 12913288357932669026382) (lf 6936669403027247153164) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 140204511772910) (lf 8191246169420499304480) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 127005875298467) (lf 1144040758250029158) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 9371954915616207143002) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 107598678076773038304280612) (lf 7969714093854136991758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 8191201146618365050936) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p27683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x396c0ba8d8c9e0308dc8434d8b9e02362c0ba8e58a31b0934336518b88e615d42834843915a210a8c4ceb51b9606047bb4dc1807600e401f8ea91ed606046e05187a30a36440ba8f06a30b05b40c08d7ea3070ae437151818eba08dc1968302a16b1fd440d47f3a16a1b0a140c6910e1a07cc3f98280a2ff083c66d517d85ee0b828bdc2f70689224e17b87170e99210644988bf108122264568888a2f3163c2f551778d1a18223d6c8bb0f5a018a8bac7df038145ce44388bf119945c625d81b6a2df05042e783a122a307048a884e4a2db21843e1c8c30f8545ae2798080a2d3225443748b1919622c4361514fa29e1f1a431c86311761ff63ee81c08a5b14b48b447bf8ffa21ec3df4b49975a15245a451698a6e14cc59c48f592061e2c47a516781da046a8b0c76122c245968b285670ad215ac5bd5165a2ca2e2c2b98be2a2cb15d42bb8b70a2c31d8c3b0916117fe458e5be857917a145863b1876122ba457e5ec856d170545762b7857116dd456e8ad915d16ae14c45dd515d8a5214ac59e515b97fa2d3429e8bb0a2b330945fe857517c1455e382870d1595202e45f880aa2ab1bd4459c8bf11661b0a8a9c8bb10c51ee646187b8a2a3218c8a7c8bb0fb944f68a7913d17ad453e2ba85791701453644a881aa2970cb456550ff8e16129c87f86088f6b23143da5149859e43a2071c15301c602028a3c32f0662286a8a2c3bb0e95271e426848a938b27144e38080a287422440447e791761f9a4f6c9eb13da02028a0c0db010144fe0aa808090e31c1c2ba84730a0e21c4440881d11be0c1c324877aa27b15dc5bc513b8ec61a7c1e987850da6147289cc2b7056a442a85fc761217d207e40f882310e544de3b087190d321dfa88ed11d0efd216e45f885aa26b220442250bd8eba057429c90bca267208c40f5131853a0a3244ac8ad112944be2c88782a1f7194487d881aa1ef1d7419790f6a25b4294463512b88e6159c28251238eca448a880c5f1220144a633286dd0a45449e1b98608a24b06ac149512386221b343b651219d62060c7b9511f87920ff2887c3b9010141ee3b29079062e41ec15a82b7221d1ebe3d78062a0f31d943358249049641e2409c87b1025447636a831091432284328510d8aa61dbc365851ca0971d9437082b5056e443429248c98906412a3cfc79f1191446e05d8438a223444442d486991ae21a288cc765055e0c4227cc765055e0c4a27ac4f500fa13e288bc7650f094456193855c86331d9418c51138e4604ac17444cd839606da263c4cd0da6131a888c8bf11b50f561ea83d1005918362f8860c91370f2440b477d8e361df20e6c1cd05ea0d023d3c7a7113619423d1c7a310e121ae465886aa21f0f64886c3d70059442e1e783cb0059118e231886aa21319fc13351078c42182a86dc5f70bf200b2848c4750b2e149241dc8ad107522762ab9090902f1a0486d47f788da14c428247f18e4604ac17142838be2194444e879f0fe2224446c82830c1a104c3bd47a18be2205c40d879f0f421fc444888a10506183420886508f4b1e943fb47f38c161fcc882c8bf1125440e11b827ca107420c328510186e6183287fc895115a217287ec65110de43ee45688a0a1f3198c32f8310a13b42743bd50f7855a0c0a87ac237055a0c2a879c4750e46165c09584ce9ff71abc3548ffaa1e321a446b88c68feb22b43fa40d781ae03641a250ef84061a7410350ed809a080c34e90c6a1d71c5c17b8750a1d30bc403188110f5f229c3d7461186920e32144c04d0c220a2410250e7807a08840ea81eaa1cb11d428f40f581ee03d4371411580760452871c6d50dc21312870c4af096e1b8a867c6150766433a86fcf6d073a3dda7bccf791f020e5c7be4f79873a0e8c7bc442d885a43741c8838f08420d241fe50dd875a0ebc1fe442d885a41d286dc765047e19b286cc69b079219b279bc211042e3cda86bc211043a3d2a867c04d219d435602682250101043e079814d021d434e3b180a921a308ec34083cd0cd9433e103802b071d433602783b301013e2635586af1f11432e079810ea19302a434082668fcb23143f250c5809a4312863c221009a075410350c5840e005c04050c3809a088c104482b918620aa860c7610e2242fa40ac45901011ad63ab8815103a1e9c3d188c710e2141c28486b50c861da285fc6a10efd42f618486c10a1542ee17d82fd010142e61de8080a16f42dc3b488c70f4e205445783030c9a1b0a85bc6410c8a1b0c18190b5916622fc40c50b382d2427a858c0f1022542be03a84f6a15b20f432887a3114542ae23584d3094d42a6351843ca14f058c0b3802ca14b235c40a41f985620bcc0fc82e0a147070c09081b681d3071c07444638f3e236222ec45d00f2118a83bd0770a4942861c1802ca13f1d9411f8325062942768458306a137043424550998eca0c9c3b6865b0621425e3e388bb0f7542563b183cd0a45424e3af867d079a1dcc3658522a12319f43b8508f8ec611d42c983d30a3942363b184750b260f4c292508b91b242264658816a10f0aac18150858f72230c4235083919622723c1c7610f0542063ad846d0a66141283fc349075a0da246ac8d711a941f63d188dea0f7148c3708316a0f3148c83bc47b08fa00b283ac34d072541ce38e87848c6f15b41e18373082918d631a807f0c6d) (q (ReplayFast.packedGroup 6 0x1d4233426184c219b28f5c46b23d548662358488a42f08fc1885215843243a2909c151010146ce1e691b2a4231144907c5510bd148361a58366a4171c6434c8784a4131bdc459520790462122902c8890bf9480e30f874aa403143c37151ff8d3a185a8fec10d0646123c8fdc76910aa23428fcc34907151fde373847309ae1fda8fbc55723a547d634c8719076247ce1df8616a3e313c4318874aa3df089c10151ed86461da2414c3611052018a8f5c4d7094d47a61d883b30e95479e3d188a28fef0d7c3fb51e58df246a48f1c3bf0e9d478622b85ea839f073c85d51df846618e28eec4a710b621b28edc14d022147661228310a38743c428451858c4644ae33c912aa0271cdc3999012a017470c80547f78a6246143fb51d788a2155c2f451d591b221ac3fb50f1a1e21da23cec7c30f39474e33e876a911f11441e4843285431c2c46e888f11b50a7e150829f0101223e44a885b114e129c30f84d10ea514ae29583c5111d47463508782a39f1a843c251cd8bfa472e2448855111518de33e85550ed511062208636a3931c6c85f51c7908621ba8e2c67d0ed91df634f877ca3871cd483751c18cfa1dc28d9c5510a39163634f858d0f0946a637c874ca34b11b48c8c3c70a09462e15282a301014616244917d90a221b28bbc4750a39459e1188638a2570d7c2fe51278cee1da288ec2310c79443638890ff8d3e1e1287ac6610869434e1a4838ea1931e6c3ce47f7878a1fda141c69705051e8634b87a0a16f1d5c85b50bd8566469283ec5f121fd41de1e290bc90e31d744384f018ec641da46bc03921a5232e01c90c8850317c414048c58e16449a461c763221922fe3b0911c885b013c21646378d1e18da45dc5f120f922e63ac91b2916f1b4c8c848b5830a46a2457c183230922b63ae8f009157010c8b348a78be245da452c2af22f922863ac918a911f1d6c8954885865a43d23fbc75b0fed0c1e3ae83068bfb17bc2fe46098be218220f3c03503cd0d8e01b836286c300dc1b040a38062028a08dc04302350476021811c8233010c08c40ad808202b2058c041016102be02080ae8167010405941f7808a07da0fac04503e90dde023837686eb011c1ba460b8be2182a41bc8cb106d213e465884e9103232c442483591ae20d2418c8d7111d1fbe45387ee8ff7229c3fd47bd914e1ef2417c8a71061004645d8010904f22ec41347ed91761fb23e3c8bb0f8d208e45d882e901b208c40648079046201a3ebc8230fad217e440885e90ab220442a483d910220f23eac8810fa9221e45688a0875722b41d5487d915a22aa400c8bf1001214645f885090f722fc4434821904221f2414c8211051219e4108866909720844254833904220ca3f4c87b0fd1209646288248f37230c3cd4875918621d23f5c8c30fd51b0e45c86c2914722dc361489f916a1b0a41ac8af0d85194645286508f63228c32847ab913e19421d5c8350755018e3d880628f531eac031479d8f52018a008c79d002146761af86790de60f9c04e826d03c6181284ec3310d2a1d640ae82372139441e34285f1220d0c0e3ae830286171d7418543058eba0c12184c75d06111da63ab87688ef71d643bd45098eb61422286c75b0a1914163ad85048a0f1d6c283450b8eb6142a2ffc5ef0bfd180e2f786028c0317bc30046058bde181289dc5f7233943b62cc913a8efb1d843be428984460a22110c22121d943be02690ee8c23013c308489d8ebe2272848c763212143963b190e4821f00ec08750cf844e433a865c03b2195080e0268202840b01341024207809a081a105c04d04150e3e027838e8727013c1c9438d809e0e321c5c04f07150e460278390a0eb013c83a47818ec21e023bfc7610efd1e163b08784a0e71d848394209809a0822290c7630a41147e3b1851e8a4b1d8c292451d8ec61472291c7630a45424e2aa90928edf1d7c3b740a9807202a20f0c5f903c10d462fb8350822700ec08940bd809202f230ec5f50c3942c601d90b0825b012c09641118076044230dc5f50c3518662fa86188c2f17d430b41eb807a07aa1b3c03f06cd0dae01f836a86d300fc1b4436d807e0db2188c76506210c4e3b28312862b1d9418a43178eca0c5a3b9c75f0ee51dc63af87708edb1d7c3b6476b8ebe1daa8dbc757236d46d63ab91b4a2531d8c894507f807e41fa3cdc79b00210d3e1c785f7069e1b8a8dfc6e3020646ea8dec66704960924371902788ee11e40164f63a04e3d8c2e58f64a04f17442e79026a377199c332809b21b541f6346860a908b1d6434984170ef641f442251b98d921b443a551b78eb61d7458851b58eb61d6460851b38d221c143bd51b18bf2199c0f58268a35f17bc2f88c26a35b1c143838bec9ef73dec2b8856f16f13dee5c4857917c13cf638a84c90d961d3a3aacf7b0bf63cf23a9c7530d8a1d528d5cdc71d6206047b9519d87620edc1a8516b89e245aa5a6d19d167a14d45a651a982da06046c251a789e617aa8d2d19f004e03e410282e8a347468c0c281891ad9468e76481811bb546866c98e61031e3dca755cde71d5a1034755519f80960134174519d8a9614e45d842f98e2e0be409082e2a3370cc41968924a32b17c4348870d2329466638b917ca32f072c1a2519583e6182a8c9c3dd1291464636584b30e9d42061e39080a31f05d464b50879e06) (ReplayFast.packedGroup 6 0x461ca80111b26020c0828f6d072e3dac1cc8f6f07e6038414a845f06ce007c028910e820b00446c992a91ee20d5425a84bb020e04121adc0ff011a0c340b54357912a227a082c0111b26020c22f803902090d560088d9301060a549548f7108be0e5495984fa820f03540db4105a19a08cc14a834481070e547bb90df074e0e8c7b78f6b07e64aea008c3950f36004479d8395045a020c7b58369005607aa041c083013a0a549548f7125660e7c7b792a91ee2117c1ca84ff0bbe4682058c0ff0dc5020e0088f3b08be020c7b583a31eee0444116802703d5020e22f8395022200a41b4401180224ae4730401186aa027408291a100223dac9548f71072a4af42ef83f108cd004604e810523421ecc9548f71072a0e5c1cf92b11eda3dbc0088df9084a45c2028c233068900461aa87b3013a04148d080831e86074c02e805900a2018404282750162079c083835706b600443dbc7b70145020e9548f7108be0e540268227010200646e08397073e3db47b78615071e0e3424984bb0812109476a80831bf11f9e9548f71073e121c7b785df1ee51f8e1ca801f06d11ece86f8f7707464a9c7b54355872a0d543cdcf7721be0e8c8674355a57239849568f6b073e3dbc06d8df9010a0e5c7b6807725523dc422f805d072a0d541ad80a30f664b0c0768ed5057a12ec7ae874909f50d569568f6b073e3dbc06d8df9010a017402c805100c24b1c0f392af0fc61f9c075879b0f6e0d5405152c7a57239849568f6b072e3db403b92a91ee20e540e98f430c2a0af47ae92c58e9218f2058c39f1ede0e5c7b6809d25523dc402e83950fc61ee4058840923424ac48b852af80ba01840f387e70f6e028c1aa92aea5870e5c7b6805900a20e541ab879b03a63d0c95fc6150c714ae622f8114a56f124c27b52ada5523dc422f839506d20db401483491eda0e647b7845b09fe1d247ae82bd25594abe22f805900a201840f387e30f3604440838e60a5530e847b5839b255121e63de887888bf0e5422f8f7107360e847b690cfa54a3daa309c08d0151183e07a811288bf0e5422f860f0c263dbc1cc839f1eda3dac869838506d12a765d3878d1755184e54e814f0292183c3098075072a433c23383f31ed60e5c7b68421084a06da867c07b09e618fa54ec14f02923b54307845f02aa3d7403d8e610c26364c8678f6d072e2a747b550cf881210946fc8085219d2a76730839506d200ac95f4613872a3ddc86f83a31ed60d2495c83668c1f117c0aa8f5d02923b541ca92af1ede4adc7b583a3072e3ddc7b683910c1e18543098f4305ce0b3c0a78e6100ea11942ef85db09e63dcc3c18487153a1e3455052c180ea118295bd2b70056053c73081551eba01ec95fc2bd03d63cea95bc39506d14abe1ca8399073e3db48fc8f6a88bf01d41ca84eb255e4adc22f8f6f07320e7c7b68f6b25770d241b352af829e4aec7b592af1ede4ae61f883f323414abe95784ef00f60e541cc83a71eda4ae47bb52afa5763dac1ca92af257b3dbc1cc92a51ed94abe2758075255d4aee27584ef00ea01ec1ca83a3072e0e7c7bb8f6d1ede119495cc3890c794ade1ca92b708ce3dba95bc39507320e7c7b6838306ce3daa058c0850161020e02f805d11561f243de80af010602146c980a907ee0fec7b7839f1ed54ad620483950bbe0fdc1f88d931ed60e5c7b684251bf2021495a807b029205540a78ed51eba3984867838909de18f295acdf9072a4ad427b50cf80be017407680af0f761f1c08c82c9059e433c7a152b5810a017c02e849309763b5405787bb0f8e046c45580eb255945c62ef846500ea036c073917109fa4ace3a48344a5630e7c7b783a11ee2177c1cb8f6d072a12d421090af08c94abe1ca8464a55b044473052ab87324aa67b692a7872a4a961a48368a5471b7c36882e4a5430f4c2cd8524a143409c94484c5024e428294fc22903d54a7638b82e0a21f00fc887529b88ea132294cc47308d62ec294bc7f311594a56108820f1f354a4e06280c31ea54a4604380aea51f03440638df6a51b0e94697528b88e611ac5d95289a04e13228fec6f123f94a1e37084c884ff08dc13f50d3875a434a942c23d0cd94a0e63e82bf19994a060a78114a4ff134c086846b091549f634d81ff0c3949ee34a877aa4f320041615277821a0b0a93ac21b0f5d49ce12290bf0daa0c62938c2af24c2498a937c313062a1b54936c6630efd492633c9248a4d70f141f35269821a123a933d1bd0621499633f83290ed90ba610082e8a4c71c743bf52618cc60c62901c4d12405497e33f925d86561db20f1c1e30bfd496e327830aa4b31aec3bd5257863e22b2910c325242d22fe1939221117e1db292ac71d217d494e1588204a4a319143b4524f84760a3a926c23b0cd9492e2368506a4930d7c3025247861a1b8a912c32102ba4892922d1bd062d43e63c087830daa43e2921c71f0dc549063258504909f213c42c523f8e221e02438c32f06420574438523d853e0a3a91dc29d068548e637891eca46f08fc1a0834306220bf48c586cd23e112a626b84a8a46b135c24452338be21c34459523184960c52917c835118d48b63d687baa45701fc03d84fea453234c3b45227855a0c12912c6b50609488e1128208917f194c32d88bea4431b1436690f90efd487e3508245117d487603c8366a437))) (q (q (ReplayFast.packedGroup 6 0x4ebe291819f0a394eb61b9862320f94eae27b83bb076e0ff28bbc59722ed4ea62ce8780a74f14ec29a8bbaa74b1ebc43284e4a74701fc03d84f682030e2c9b6838e81630404058400f801e079a9c5c34727154e8600e8015029e0eec040539f876202029cec087166d4d5e070935684df17840a984fe84cb099432d826ea737144c2ae539982aa1d2417f514fa29e07029cbc3b906d14e561d9838ea7270fec054539182aa1d241df84faa71f0374054434986920eb41b3538d876e13da9c5c39906e94e261198080a70f04d410f938582320bc4409c8130f954e0e0429381818202ba9bfc08b01aa02a29bec3f301514dee11690cc89fb0eec2f184fca6f3005400e808083b3076415c401b8026006c04053778732102c226537580ea01e427f5373916222443064829808e0d1c4145371846618ea9b7c45722d54db634d8618a6d7023c048866ca2b70eec0a484b909ed2d2620780ae966f1034057477d80720374040441f883e10ac3364361872e0d1c1ba8361104a20b22cfc59f0ef914b6296915b169214fc2a18b368a5b14b48ad4b4d969a153429d854f166d4da62cd851ca6cf127408d536580560e14102536380f601f430a863ca6c3053c08850af80f242ba002c82f0f5e00141ba47fd819e1ff28f3d1e70a150a1604a8285017942e607390b8a6bf021c05648af915e35540b88d60a4bb19fc364925c8bff17fc440c88111214c1e6818171195101960329306a547012c02692a2977f189c5df5353826203b408c517fa6a634741cf8d2e9987330c8bf8ccca6bb050409c8c72a6b700f401c826ca53f17e494f5359829e13fa5f2c3b706d1106e2fa841b17c94d5e1fb80a89987086c10a8cc2a6ab00dc01a8cc8a6a70e9c1d18d14a6a30fec1b5406580360194054534f808a0104625534d811602f298ec3b126394d2e9a58cb9197e16cc65b534ba69634a42db8d2ca69717342dd8d38a69305549a3c3b109fd4d163e4811aa68731f463786ad18bd4d06659816d1935315e636849d18ad4cfe0a58114a67b0c140ca87d510392f065e0862117894cee08d916d09c54ce60798112a66f432c0339308a2c717e48b153358c4e18ac6095333884a0e32998c13302354cbe023804319152e962e78cc0974717d45d286231745108636886dd0bea17dc26584c908420e32675d32f0e661cd4675532f99e21cdc69e532d816e10e298fd31f0b9a171c699531f9a56170c694531ba6364c7a995c64f0a154ca62fc822d03d54c9e8be848aa39b19e41af91cca64b159c2398506a647174468a53218bee0da298fccb70b9632e298ec5f50bee12d41c7531b8b9e1744694531987e20ed41b3530980764c2298bcccd18fa0af46785315829a0452989c3b501c20fcc23353118bea01ac0348638a61735040b9930a8f6703843d947fd8f5a1ff2987cd2f0d5e33928a2c6d10d920ef48a251e98da21b248f4530d82ce058c86d5163845607aa3bac77522ca458a649cd251a721274649530b995235040c2818918fa3124984c0f3260f023486d53058bea01f403d8638a6071b243b5530190e644cc18252ff878e142297ec59d17f54bee1de92f981ce1192839c69f0b4a41ca97bc5750ad62bf22b7cafb0ade2c2297ac6530cb60a3a979c1dd05714bc60a484bb02594bbe1d884faa5db0f4c21c52eb844a081a974c2230462186a973c1eb21ce08b430c52e5856a092418851ef8c3a47bc30b4a2d8896111c51652e38d0209b2952c14f21951b9e37392a4a5c31c443bf522385e6488c11581e0a5bf012c02481b8a5bb05a496dd04b25ad4b661e685510a414b5e0b492d50631412e370904aa5ab19ac124824b1e014b4e1e6851ca5a31be493250798e2e0b8a462c5f111891466370850f0a3241e418c52cf8b2248fa966c6a908294b2e34f85a5222d4b2641888c6a09714941ec904aa58f11d426252c587121c7c26242e583fe0b92961c169062543662fa90d8a57b0f3484852bb82d24a8295cc58323654ad638f8616a3c3221c44f41c983924782906d20d06ce0d2426252b1907a222a957c5870f094ab61548834a557476c3a752a986e641f288fc451223d4a9e36a8316a54b18ac2fe51938c4217f27b5c7430e7a1b8a08fc0270042047c94440f581ea3daa8b8c0f9025a1c8415881ff05c143d609690df81fa03ec371445f87921a8c22f50cf86ea20cc3e04f6d8d3a0a32203c6530cc210021ffc4070cb20ffa7b5c14b02213cee0a3822505b60bfa6fcc3bd08cd1f9e1df92c4887743d421d47e381ce119a3d9c3f708cd1e6e0708464801b046400681f48963194c330840288bf1a04926441b8c422faa1aac07f00ee1192173c62106c50b7e38e8780820b1c8434e82010c31020e1f683f90cd9014617386d505bd00460088f4d00a2039c7b7839f25563daa028c0111e9a4aa47b8845f072a01447b583a3072e0e7c7bb8f6d1ede08c4866803901060414232841b256a041e3408404820b020c22f80511ed60e5c7b683a31eee00447a68231219a00ec7308019073e3dbc9548f71072a11442ed87e707160e347ba84b1226e46cc4ca89670aee2602041c45f00a23dac1cb8f6d07463ddc0088f4d0462433401d8e610072364c1cf8f6f25523dc41ca84670bbe1f9c8c98f7280a300fc0088f4d08be0e5402882310fc60202028c395254a437a00fc4250179) (ReplayFast.packedGroup 6 0x1ba4a1254418d460f4c33646e786be1b9aa1fc08d02d550f610082e0a80b0574a02543b88a216143518432a87302c40b5543780f618faa1ac58925b24f5485354339ffa4c5475153c7a78e5012a18c8690a1550be40c942d8a1650ae32588b2a85314d478e93391d29318e6318834a7d308ec9f693e90442099aa13c70b116550962f886ff27bd504e236868b046e1d7433a940528261adc35f941ea847135c2455421846a221aa0fc75d10da21cc45991330c9a0c2aa02c531280950761e3850aa82714c41e29412a8371964335826ca5ab0f2496a5419807a00e413244a98e0212a2a0bc8050faa0662a0ac3c307cd504e87e9404a8233a8c6de81811ecd503e3488c34a81b06340c78f66a8170f1c28652d588a210e2825d2d520960c5aa04c62b1861501e18c86630cd61e1436985249e333c640ba8db0a80b11b4a005403821a3a8aa00c3c50a154ffe9b580a8a7fb0f2488d51ab8ca619841fe4f03a7fa4ffc0c293ff02f23c0a8d0d1ab234206140c48d62a7ff391c0b98e5aa7fb3d5c745816d1e314fee027838700594fe61128204a7ef13ec97791f2a7eb0aa49ef53f38cc214929f8c621186933be1008f6c85d31c841744ced99de33b441a53ef8c4e30a29f6c26b26fe0a2a9f5c46d0a154fa6135937f249d4f9e0258049036d4f966078b9b0ae62fca9f1cc0b17de15cc5cb53e189f605240aa8050a7bf1d6c23688b0a5b705a42c492daa5ef1c3c2f8837325ee228c16a885f09594f7644a860ca2371a8c88d4651878a1944443913310de41da9edc11703614f6628f852108fa0f661ec802ca7af07fc0f053d588f60f5c28e481588b6205295cc6232329470e23a92b88a6f0f1429b91c2a7a71dc43b786530d8a1dfa461c7710cb2230a9e8c7590d2a08dc1988887103621bc18586c10a15448e33f823f224517fe33886210bfe4f3e3109194a757072c1a1537385d60cfa5dfc62b177d0a0e3ac8282a5ef17c49b950a18b424282922c7652489499e3b2926690530e5c4144005808e00128dec76523790d3e027834ea44b0e949d5505f8dde417a2b7d2f70add047e037811e8fcf08cc3f350138a764892805d013201546c632a91b085bb051c16e4ec5845e3b129cec0c727392cde0638b369693031c5a45367826e4d9a032c03900c907262c781c8a3e31c4c8f852118b0a48429e6c32524754ede1db84fa897b052425e44fd87664eda1e7c15309f9026e1e7809aa2b7176c8ad539984664e629b4c3d326d11b9e33886e6918b1a3c462527d8e4249f2949c0c725254a3e069928e91771c1445d48ab826222aa453c705114d229638b88a4910b1d7444253cb8296432a142c0d905094d3606a934ca3f30edc99043ad875a47e2110c1d5044118461d686108a13057428453c98aee14225dac67117694f1e40f8308a78b118c3bd53c38e4218729e0c3bf09fd44fe117913ea77f08c431f44bd897a04b29dec3bb09f50b7616e82ff0e2a04b29ddc07f00fa080c013812ca773010c09b87aca76f18541c653b5881e02ca9d5c5b3081e11329d3c6630cd610f29d0c0e107ee184a9bec14f274204423fdc6530cc6099a3efc7fb0fbd4b5e38a84cea447036c05e50b9846242e204bc099012e19b290cc0e508cd450e070937c85b30ab416c91430605437632786491086225420a86a90c11417e2a49218a0bb0f0c1f05031a4720aa49174f7b8d961b4c3a748b7898e1c5445b84c49e4b17dc2fa86dd0da2131477dc3af07193b16115833704c90a463dc87c3015e001c08c428b8522198c1454eaf8b4a2b8a718c23b053a4bd41354c698d020ff259cc2af244107e615781f8919317dc03e836881ef052c08890cb01ee148a2a2c31d060903d60e580f50a3314bc9d340f58396151407a8481975a10d62a68bfc81eb072c29380f5020215341e693af0da6072c3c493a9177907e617b82e281370294120809a8203153c2a68b3881eb1d8c0e581c30a4e274c5dd89d70a962d5c1e69177275e2f8436584690dc21b4c36e80f5020215940cf81a30b3a166c28c8c2517122c6434981f909a213dc9d583b1077e194c30b8c17276230720fcc70703f22ae4171833705ee308426b831d021a3a820fcc759055a0cbc3bd88db03f231a47578481116507e60bc84831e4904063b1852703962eec2a58b57079a4ebc36e86d30d9603d423d847d0dc245dc4eb89d30386071c29092d7033a066c0b38b19005a40c421a808102023b140fc8ab9065e23247bd8e31087123264648eb28203275c23290ff184a38c421e834f03f60404319878d184138c6331869b0d46488c3c6874f18412cf67bd8c24886b072c5f08435077a0ebc9d98c21182e18ac26b8efb20de128c82f443580fe1b4c0e58be10a962d5c4eb81c3038e149c59e90dd07fa10d48878b892766308426b8e311ef63b163c08c249c6338c4832840d20b92cf62a5868116ad15160e581c30a4e15142a38541176226444c98b3d0ec60f348bb8ba9275e1b2c36986dd08fa11ec07a93b70a42059c0168ec520631a049d54ec58da615042a38ec516d643fc9da4ec58a8215142a38b3d0a4e15b49dc93b31796136c762819120620cdc80553b98da61b844c989910386071c9dc8081221e1e441de8bcf07fa194c3c253b9845a089c11e81e0a76f16749dac791179d4ece36986cb0e954ec61b9862120f9)) (q (ReplayFast.packedGroup 6 0x271c8198183031a05dc7c78dd929a23cc2a48c4a92382155429387a70f1a52449f4d3a90d8a4fa43b6549197c62d649fac46b09ae472a8e0c4a9065647029f4c6530b3a1e0a8e0c7a70b320ab4381878d0eba12a437493d318322f8c2f7846b23811e9e3c687a717fe4f7638d94908f4f16643c684a90b2a525460c85ef0ce20cac9ee855516b21b9c44187a70cfe3aba3d3d0a514d61e9ca538884a7bb5304254524388ea490a97bc3cd0aaa52848dbc6cb0a393abe14e93e8901707cc40c880b05ad1cb629a872c9a0f11b42358bd09013043441a94bc8b3316543748a850e06166489b8b150c4e202457e84d71a0e47445119195112a2304177873a9a0f135c23586850c4e159483e83731d5d202689b8b150be2525438d8b09217e288c8ca93f5112116663c68b1a89531654404859929aa341c8db82ad0f2612a45fe5241919a231c4598869248146de2ca88091a0e0cb43c994a914d1342e34792f69a0f16548db832f0f26309242ed3dd10b9216642c8b188b33165468594d529ba1664404c79315711666a4a91371a0e1d743748703055a1e4c5f08c1d08d622c4404889129b629a48e886270b3223145c451b7a36e2ae2a6ec7932975536e38181f3232a1cd416b5251a1121e7c9288302a9b3189c442914d2329534e2a68321216d4cae0a3812c8f4f1d745c58a6b046e1e9a8dbc7871575342e8db94d329aa10d42ae8d0b0b2a1ba43c98ab917fa1c0c236815d1166507c40c932a90b31e1c58d44a988da1c0c3749137183a509442c8891117a189ca2e919514d242fc8e8871b0aca2f8426b84a9059e1ceaa6bc5a51711341e39284f50be2341c26b8bdca9a71654a6982ad29ab1e4c58c54d385562a12a65c15d26574cac18554c7a672044c15b8312a97b1ffc161549f879a15548bb51858dd24612a31c1f328b94aa62ce92dc8ee31a7c2d287828b2b1e342ca472b90aa122a2cac72b0b2a11b4a31877129a622fc38e8afd0f0244dc3bf84d70aca2c54341869f0c4e4aa4571477196721cac391949116351cae2ca85350eb60c7439545958f1a1654a65949f28c61dc4a6988bf0e3a2bf423584d721fe1e0489b877f15c61594a638b148ee3532c315949f28c61c94155810d063a0caca5e8770a98f1a0c9d645958f1a527ca63859529a72ce458d54c7a996527ca318595021a0c74155832b0ee31ba433f87710a4e15545ac86e706be531aa65d4cb293d165639185948c2f1c8430b54d1811a4e3aa67c2ab058d532ea4994caa99b0a541758344a9971e3460c54bda26e18d47539315267e0d02a4fd49f0e3a1dfc89b87810d061a7c2b29491297953261e1919ca98f222c4468855100e531aa50c67d2941531e24887370585531638089c6a9870d643fe49c78dd211ac26b8835138d504e1989412a98319fc3b854bf891645f4282511b81761a8c88d866b051d470641a88830dce47045ac54bd97f22df45e883730c4e11ac26b907ca8c71e4ca3194bb8f1a3092a31c7930e3a1dfc3c091370d061a7c2b28c1d0c4e2e24a31949517c211ac26b92a8a8c71e4ca318b391631518e3c9871d0efe1a7c89b8c1d0c4e1e045fe846d0eb6307437f85f117121ba415585a311622f8444888c48f4f1a5c1e187a6a8af0f1ca31472b88da1ba4155872d021a1ca4395848b28ae0b0a396c46d021a1ba4155815d063a1cb4285864f0c961fcc18454b9817606da1ecd3d507b21472a01c323280552de2649349099d52d611b83088e5b0aac374886d10e61e8c42888012266122c16183090e5a19344514cef84760a7467754b3888640a2a58d45d17f152be5ab8443171152b639184750256165c26454438562510aa55c16921c952a62ce91d08a430f4c2cd8520a1cb165c87254a782b24232a10c3890e3e1a6c8f7519d907622242f78679284246723fbc5750fed52962aa91c0a94715dc8d254a18aaa1dcaa39c75d211251ca231c4632321527e3c68bfea93b06dc0d980930179526e04280c1014510d628c8434a9330ecc26354978d96133aa4ac71b0b2b16543c047618ec21a8486850ff8b3243faa49c71d275152462d18780a91f22b4534548d8d921db2a03c59d02d2501aa39d4731161522e1e4840086db0ed41b6479d8f3a046aa44c18d1aed521e9e083bf286d4ab638192ac8a5314a4a43524d8cfe497492650ad876e0db282ed0ad20b9472e374835f23961b9aa43c5692349508e2359422a90b07541345483879a100a1f0c83b07c152062f8868f078e221a094c12908f2040aa3fc72105c151f640388d2a8f7199437150b7855a1bbc85b544782d2511aa3cc551286951de3859106a7fb163c9fe46178d36185aa3ac6ef0eae11aca1354738c9a1afc18150b788d642da94dc4e90e2a4a6aa38c573210151be2fd8362a7d714cc9f5546d82ea3662a35c35f20b951a61d093a4a7fb11449fe54678e26185aa32c5732349518e34b8886a16f1c3c85b546182ba507230ec04d009e1872a2fc1f50fde1f22a0ec46d2839517634286270dfe182aa2dc8890dcd51660198037091d1f8641087e0a84f17c4a135183805200ac8c1545790aa2012a2ac44320b950ee1e6943aa8a72254462526ba56249aaa28c489289f2154451544d903e0c1aa25c4750dc551262c192c6a4d714c493554478b124b62a22c58b025606caa21c2b3005948d62359234a84b) (ReplayFast.packedGroup 6 0x5186a30879916495186a178b26a21b16948864b27964e51843cb8b14a8c714ec8c854618f122ca42c88793247e2c92a28c12105ea0b8a9ebc58923654c9ea2893d68a5314a4086846d264d517615486f71161516e0a9808107620eec21d5451a7ba5106594878d164a50be37c925ea81b0ef48ef53d7a7ba2ca43c48b26a77b11e40b553b58046009c0b5400d8f8e1fb400653ab810a02b2995c6f90ed54bfe3a384b30dc520166c7818f1cb91cae3958804a32311cc2b99190a5370574297856925fd49261d1946ea46f0604a0652258ec65102895c0c7244943b606393b4823f019c08f50318e0e43b25a9c76316a531d6379924897ef160c94d4a6f8de644aa528c2b127ad28de192923691031bc481847038f261c0a401c35f20bd1c0e44088030dce29445fb82c90b3a474490593a90f061e64369866105a614749958527063628dc3818a6f229a309a51bcb5b229a28da440d3dd0dcd1c0e4018703055a1d7463a846b17da220452b532b8b0e47449ee912f0396198434f93a906860d04369852502c64cac559d49d01b206da401ca510dce2f4c9de46e7a77a4eac3c68bf716c62acc40188890dce30ba8d1d1a31f2239a40c78d9aa7572944957c32b249945368c0914d28c5202e156880b23012f4e2c3855317a61dac55a86c50cc24aba5e9c5870ca6196495786d30a391c6638c90be94a34ef45e9846b063a50bc9d58ab30ffe42948c093dd225e1a845284bd3a77a0c74a1793ab0dd21c0c156875d28a2152c0868ab30ffe201441a88550be210d489b93dd17a55146a1793ab17ee2acc3ff90a5225e46043508a30a09b164482653ab97ee1e34a178b4f1566200ca2d8c048e5b1d7439651e1804202f28e0c12d004203e405e81b498eb1ba42f78c7506be19e48e0504d8f021e0c36286530ed9318e2f891e097ef1e4c9de8bf718c644dc9ee86e90b2247443c086c50da647dc8d993aa97ef4ef4631913727ba164489791d10f021a7c36291f717ed318e3c993bd285e0bbc374878d0e061c94156875d03962274608810d156615448e185890ffe3cc48268bf50bce053c2358c62913b0cac44e542d8b1250b2a17c75d0e061cb2a16c3cd0cfa155455a542590da21cc45991330c9a0c229dec79905a54eae9de846b17ad2fde374846d27562fdc2f8853528492fde38182ad17ee29d23d0c1f30f41509623586e90e060ab43ae86c31166227c406886d112a51945ca8a43065a536a9d5c703055a1d745f693ab14ad508e29a8c10a58301f4960541f8d4244baa00c56702ba492a9e9c0bb215141761e1905c8a7b14f45b14bf7865a2fda9dec703055a1d746048a5f2757189c683537190ea15f28c0c2ad23014cee11b8302a4b74224435925aa573158c29050d18ec617d434e90d0a56b04dc99d52a9889210522a2c15d0a89496e92d850ca4f30f4c2c2852497ef05745fb4b33888e112c5994bf78eba1ba42368bf6a3ab47543bd4463982615dc231524d8b12230e2a988c28d4702ec14e86a3249d490e89988e1103a1e8c23985750ef6191c286521f8c4e2312902c15d0a72500246bd36b11ad470644f8733240946dea3988d8a30b0574a16512d846e4f1a891c53528c1304e34985770ef518de2f385e91e620eec03a8461182618da876c6930af21dea559c6e9055a2aca826cf3102aa179a819c07700ea0bfa798c5e7277a17a276ec29d2755341e2f88357232933b644a919498eb17bc1af945098271b2c8d94145828a04b25fbc535283e50bca654bdb846e0f025a9c5f524852d0634e92b4956b46dc3b54ab385de2a3e086831d0585220695c88812309165609182fe85030a0460e43c1860644b43b442d38b2a0f041698793157222fc3c68aba886b1ba4a1142d387821ba43818ab3117e0b4c18d879305de0aa408682c30ffe2ad42ae843517fa1d6c2368a8e956b0f0455988bf0f26274c4eb92a885a70f049728ab3117e1c0c2ca86e9226e43e490f926f041615940ac8ab50aba10d43c98a6917fa30743ad846d249617c40f9886d11663efc16981a91db92ad61e08ab30b3a43e2559c3c129ba2aae1939122951f4ab4676931518e9271e1c18350917b0ef49b847a7809601240d746ff807e00e42024599a4f22332254c4ff09950f062ca85990eba1e341e08abb226e2ad437f84a90e5a2aaa254c3c10b2a12a43c68abb292a2a8c2359137156a189c37f85f10b321d743748ab3055620d4458888311221b9c4628a8f1526155487643c18b320ab4381878d0dd21c943d389c709ea0f0460c8bdb226e135c31a8c130c4e50948268891117a3cc4a2e43c1938e1e9c2368599055a1c0c3c6875d09521ba42f793df116620d444888bd10da220c1e09137168219f419593d30eda149c36287810aca05742834b418e4a18d427a87030dd218ac3738b4116a6135ca2e8f3120990f0623682ad0dd21d7438185ef116621b440c83c0938f1e344e393dd1831271e3d3846d0b320ab4381878d0eba12a437485ef1166206443693dd078311b43af853502ba5184442850b171629ac1e086a324991e9e2cc82ad0e061e343ae86e90e4a1e9c27a89c717fe2fdc6838bd1226e17bc31588b109ae18d444888bd209a52c4798c2cb0e75271e254832b095247042aa85270e4a1e9c27a8599055a1c0c3c6875d292230645ed913709ae18d460985f10c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x16840d94a67809e4e7a37fc66b0cb61bfa404d03306791eae8108ea3090a40ba348c69121691dde3ad846d0dee2022324c2eb053a0d12322c58d1e6117f60868eb68b1b1b4c370945088bf0f1c8c891c7083110b60c08db8861715d4239924324b60c2c46c86490ef50b5e19682ad2206460416b829506364dca1f4c47328150c0e6e285b51b910abe086835f1d39078e1578b170c8a2fec0f1823518461674a544235855e2c5c0f1833114ce0cbc55b845f184219fc195823b0d460a746778b8704d62ee411a83e916a908d63228bfb08be30845dc8c1b055e2c5c2aa949f25ee424c99c8bdf085a0c7408683731d3d078e3228bfb03c6117c61085552209078e5aa86750b1a308c343845f1842078c42a883d055e2c5c11a925f220a1eac36586e50a4e2ee460a82ab021a0d7c1819455091e124440d9133170e1ae423584d1111223843bd8bdf0bfa159431092c5183508d63228bfb08be3084195867f177249741578b17046a08dc533829d244a09ac5c383e988860fa22c6c45f18421eac3bb8a670d1619145fd82af162e1d7433f925f0656441436294a50a4e2ee4456858d182a2d5440d94c9170d4bf61d7838e8f570abc18e8b168eef474432292fc88bf19145fd82af162e0c8422f87ab0b3a524c8e8920b156e299c60d9181046e206c3fa88950eed4e2e15586f1078148260d083449d5f1c2c7574ea78ec651ec29248d78e0a1dea405c70d101519169048ab71d4e2f7c09587231772235c61186451842078c3d1910524be149c36586cd29461fc45c385a1296d482646b8c230e120abc58b832f055a2ee4236875d03c61e8c0ae85352996142c40c86f72855440623692089d4f235c61181e30f460abc58b815d2202228246bc64518420cac9e44645a7160abc58b831f0de20aac0ae86452266234c40ec6730ed119160f187a3055e2c5c18486450c9e08dc40e850b14ce308c23991c917bd20760f187a3055e2c5c2858ea70d7a2e1c9e886a314cd0fa60f1883d013a152c1f1835f18290f8e1f4864307c518ee2fa863a8a6f1d8c46b41e3855e2c5c0f18c21063e14da3bbc68b232a07cc355827c8a6f078c610878918461ddc533823b0a6e07b444b90bf226e1bf460d910718291ddea50881d055e2c5c99d833127bd078ea598c232942207444582af162e5304198832f14ce2adc18e877717f6057418482350c8a19fc1958cef24be0a7460d86e504ce305431081e28eef0caca5082af162e207418e94c12966308c1988a6727da0c240ac87770d0e1d74a528c1516aa17bc37a87b111462e1c23492a0a7db08d433f832b053a52949f654c1a94220741578b17063a1514181830526762fec11a815914ce19fc195829d21264fb613390e727d952cea50881d055e2c5ca59854517f652f619593e8a96752841578b170eba52a489b8c1b0b4616742f88bdf17f61c2c23988a30dca497aa50c2af05562c5a9efc7ab18451ec62f7867907861ec285ac32d230207cc85a827ca7934f2415787ab162d4f2689b8c1b055e2c5c60a86350c420c7480e521784660bfa124c2b504920c6289cc5632341440629a8bb89d5f1a3c88043d787ae0d42753c3c727910abe1578c14939f1bdc08682c6939b153c33d92388a6f1a84898445f8f12308a157c32508be308c1578b39156e42cc29b89cd14cd14de8598bfb1672117c61182af1d5e1a8c33f8b87184215dc29b49cd97f62d5429c8333155630842af8323203114de11f831502b20abc5aa86790dea0c8c29b445f855e2d5445f8c210a9e0c8c91086d521664b2c2af8b8708ba52ca157c765139e27345dc810d242e1b3415386d50dbe0abc89c860f156e205c22f8c23117e1a646108c1b0c6a0c8c3108ea688bf1a0437a85ef047e1d943ac870929422fec29a846d27be22cc448886d29462e1c86c845f29795286a508789184152f653393cf183552c6046802ca8971d8ca255105865653023d5c75d226e52a460d85650b3a4f742d28bfb17be2e1c23987ab156e0ab468586e524be1bc461047aba95216945c3859d17f60f1c9ee8bdf0aca44dc60d875d24aa299c11b87ab0ce230523d5c68f06e617c43d59083220a20fc966d2cd118952a68e882df14ce0cb455b54a7a8c2308c2698bf2a65b06cc04981b6a2bf114c996501fa2ca457a243cea1090e407a9d6c68f27594fce9f98784a39f16448e751eb8e0247aa373cb2f0dce2b2aa48c1bf032951be1e690a7212151962939190a86f18d41df869b286e4fdaa30c4df05a546761e28693294646744374a1994320cbc5135457846e515a9c5c53317714206840853321e114c6236835f0a62123a92cc7590d260f0c443881b11ba4964181526b8ac64da2888d1110ef5481e1af926b18e9217642e84aca1ff4e2c90393768b1b163487f8bfaa8831884462543d81ce11828b9c54914de45cc3b4542d87a614929e2c3cd0a494e2636686c528794c9e0198037092141660f98abe978315d49e288a0977f1b14594c5910f012c9e2c882de8b0b16148d94b258d121a2c5224b15977e2f02586c6270c4230aa580c43315e70ec41c74ae5877a4e2256acb272882518458a8af315aa2c349938b010b2244bc34f923f0a6a2b94592810d232245f421a4b1d8396179a56ad461162a2c9ca1685890aa62f4c56a93d516522c74579836b0a960d7c82c87792075) (ReplayFast.packedGroup 6 0x9c4105863519b512560a686d10d92187c3a692d283e32b540f98a2a829b095c64281f10cce1b7c32a86c919621db40a68cdb1a061cc41888d11253e125416a8c9521624a0a373c6e7179d1cc665886550cce458c133414d8caa32c433385f925a60bec0f5814d19860a74133414da5a617e417d81eb0d921954658876d18be199c36f85f504e2332c188935b054a053418f87311645053617d8cb1029a095c64285f519a61e5c481916b273d32c60a68257190a17d42fc8335105247e466c92d319860bec0f586ab1962333c82c8c2899b305348fc8257190a20a419b833503e21b743648cdb19ca33046888d1d04e628745388a4f05aa4c3c1af8c951472456c6a185bd14d6177c8fb91b31a8229f42998a60998717d453b862114e12e966198ac903e629ea414c65d0cce0cd414647fd864a4f620a6c1f10d921b443a592d304ae053468e932100fa01fc17f414da2c607c436486d10e964b4c12b8c850cce195466187fd10520534133833b21964c1c66047fd83e21b24368874b25a634f41d0803704ae321466d8045066a0cdc6728cc1174a05043fe4ba5974a34f2666c5f70d9247dc1b54cc58c423062655ccab07520e9c6944caba51a34f264cc5f7263132162fa85f925d5164e2fa85f7071e164c1c64927924e2ef42a68c24924f151c2a08bce9207249c4ff81f31205317e2fa8ccc90534a0c681448582c2059486d41f18bea477c1de932903e233140f885f504ae17e4119820727be4b243a491df077a44c419b932923d20e54039931126f64c1488791b1022a49742f593550e4a17e42fb8c9907b60294016882901f206ac6428c5f19b2338494a848498bf4a3c3578ce319ba337c655849d22dd20a662f82170d5e12166948cb71a3e345463780cf028212144144c998bd617b42d4856126fe184c0548583269e317c010812d042e32143578d29196e04dc3fe4c5f98be32ac0b68c98a7bf07c49948ccb8cce19541334cc599961abc66253d98cce1b7c18841f1a6224dec1199305221e4b2499493550bea477c8f483bd072a44c43a4872504ae17e4103861f0cce1b7c32a86c906760cd4188876d03e23354669829d092a0c8c53e8cc7865a2cba24acacb063e2a320f8c6c90caa1db436f86670622095c2fa804503e22afc5628acb151a19c437682ab063e331c67c820f092907c636486550eda17d49ef8c29185e07c433986f127b14f7e37a86710d9219543b693df03e24f629efc6df0cce0c442fa8c3515aa0c7c679829d065a29da9ecc5ed0a4e1b2432a876d0d0a07cc38693df27b218249f6c8910f3e48e29efc29d14f94f660f986df0cce0c449ec829d063e28aa9ecc04519e60b4424a531b979207cc55051318cba4c6c33385f504ae17e4119820722614f2669685cb1a714c6e2fa82570bf208cc103939f281a4c6a9cfc2570dbe17d460f8a6b157607cc66a832d24422c6a98dd2c926521d24333865526360cdc19d8266a59317d431a518fa31e06040b78c588c7708c431d52a3a59223128c7d18f18b932c666285fb19b9150e1f983668a7f14fc2a18b3e84af1b2412b861f196133369f88c2e84af095c66686d10dbe0b8c17090e721624c5a666c2570bea333431a51198caa523212bc2f725a617d431a916305ea0bcc12b86d10dba199c36f86550d92446419b83351982467c987925d04d22844611930b0bae20549d08ea70ac144662fa82f70c6a4b4c8b182570cce446468192831a06199c32a925d04da285459793091a220c04654517f8f262cb267fc70b0c1532c644992d284af32c412b8cff199b1b7c8f191989963095c36488928ecf02e421c425799fe4a8c65887670592199436e85f50c6a4b4c6118cf11a7a1e4c12b8cc10bc217746a0851d0a76303a12bca0b140e282461692d30cca195409f930b23f22f342ef8d1d22fe0d7c697930f16c2034420090e904ae08646664cff8bea0bdc31a92d3262a33fa875c6850d122e5a658c4d121d632c436886df22c6439c17050eb8d92187c87592d2996313442fa8cb105ee4c5431a8cff98fa1e4c8644cb18da21b7c2fa86c90e9e18d498b90b105c5125667d8cff0eae16a42f68cb10a4e03440a08769274a233424a9426990b32143578c8ca6f717d49b9c07900ee18e297bc6350da21b2492152d38bea4b4c315862118654b4e2fa93ef18594b1633286550bee0ed492dc40306d5490e3a783bf22cd478e36885f50d9218d411391e2a44b0efc31c51e3a3c618e28e9c6d10d921d328e3d37522830eec2324c219842078a864c10d179942d685a85d10b9e418a85acf8b0b963e12849c10d179d41f63558ed0a04306046e54eb79d1a1de47404dc58f1a2f2a6dccdc5184736e461181e29b8b371474fc79103c537163c794dc9b731e646104c238f2e30da610c2d31779306e1dd9140982b151c28c854117612fee169823497bf1e4c50845298a8214a22ccc5990ed12ee636286cb03292e1e38d8b28918711d496947d580d6019c27b47318c422b52397c6f923a519ee9ea90a727b1124624887311a151246347837320fa1cbc6854471807a4dea237c2250405079619388c2832b012c02784ce813f04344e688d10faa066404f80a1032a233442888cf11121bbc33d835f22e631d48fe849104360ea40f2846f08e205048644b55853a09a258bc169280e1b5437093f2956f)) (q (ReplayFast.packedGroup 6 0x26763c8814c90f3056c2ce842082b728ac0ad48119a2e0eec9ac47ef8bea4cd20adc15b029a21e415d8c6b0fde1e3c4088c9b254a345c15d8c6b0e6e1512408c2d30dbe1b240ae909915e11fbe3f788790a4e267428c415b829a3a7c15d8c6b02b64c548e947ef8aba3462398c2bb216231aa0adc87908420aec63585f5262227fc68b83bf0fce18e48b38ce903e208341168cdd19ae33240e9815b189a09d43b385db826a0b3c2ed82f10fde20420adc2bb18d61cc464d815b035a322409a82cf270927fe988887908420aec63586d10bea1b24268874f23be0ef41d98d150b9627fc6268731193605748588d1309a21b4436e86670dbe3224265849d06322bf24ffc6d10cba199436e80ab086e169c85884ca90f321e44ff8d1890f321e424088791829267632a930290f3195429393028843108468c8879193626740be8c3e933b346c2108d1910f2326c28186650dba147415d8c6b00761b4432a85f50bf217dc4ce804901164dfc016925d07fa03c4644863b1692133c1d7933296932f442a38bd6933b0aec63590b1037221e633286dd0842147468d82bb18d61b4432e80f318be21e461f9309011a012c027819502d6322421e91170c7645944ce48798842346415d8c6b2796062465944218842346c15d8c6b267e16f465944219a3610845a48d1718960aec63586d10dba1b7c36489ff0a023a9c9d08c3f18be21e46264c5f80921cc2625c493092e312c68948799a3617d42fb88791e4a2dc41c984131a2521e668d8409010a21e42bd4c4b8bea17dc97e4b4988420aec63586d10dba1b7c36492a51d4e2d24615d33f19652d2615d8c6b254a326c0b7855b07ee30fa210c4211a2a346c15d8c6b0da21b7436f86c90b66345c9528b4888430aec6358421196630ac9e58c9a98571b4436e86df0d9205645a4cea713fd29de077863b023527fe92e855c88430aec635842113fb04cc3b3d0b11911108668d8d1501a20aec63581c10fb21f743e191530842345c9b084e3857631ac07580f1191218ec99844219a2a346c15d8c6b074a125431d842101e2322224ac4e328c21392210cd1b057631ac01d865d0cca17d42fb84930c76125c6448d1300960e4c3b390da85770aec0ba8c9b0302125465942bb987e108467482bd0576332412f8cf68e6b17e42fb803929611086210873519651256368865d1a0a067c24a47358e6a27f40c08185187e4e8468c4735a682108621082bf0e6927f64fe89ff19b9108619b8cf684cf1764133434f872a1b4436f86d70bea1b2468b839b08420d3a515c6d10cba1dfa4ffc6af1a2927f619d83351966060c67b42679a363414368865d04cd1cd68b18cc88c77124c2fa85f70932128c68b8af31a25021604285f50bee2d249c08d150812104c77d8d12869f0d3c68945db84260b3c0fa4545821e33a224acd1b04cf1e143bc814c84af1e243c68c2a83e31b4436491e30e9905362a28267029a095c36f85f50bf2488424a820b0bb628ac0f88cd1059a0bbc6418b2d07821cd22edc2670a8a12542fa85f904ae082c0a6832d0c76176c97b82670a8a12540a6832d24ba29f41a281cb0f2e29aa31dccc3092b099c2a2814d04ae197433389ff053a0a344fe84950c7527fe32e86670bea431c94f828c8e6b333c133814d04ee4824625463b99e24c5c16690b11929176e67882cb19b5151692e82571596176c0a683c10a89176e12b8abf029a1b4433286550bee1b2419f8345063618ec3a6874f0c3e1cd4338925d15961bb43cb8abb0bc22a849cb83fd0bb51cd60a686d10d921d3c12b85e315761e5c39a463b84ae17d45628abf1592188c0a683450c6a1e649878a7719d5176e8b98a90860b10042b14267a4ba0c1412b8acb04ae0c1455f86ed0cee18ec4ff826706361b44364814d0e9a1d3c30f85f5158a197433286550bee176c3cb8abb09d22a849cb8aa9272a45cc54883fd0a9a17543b48433119e514c54c45db84ae176c5d2c7971575176e12b8abf0dda19dc30f85f5158a199436e86550bee13a42ed85df15424e5c55493950a3a45cc5588a910a66447c6918373153129de2f18aba84cf1b44364814d0e9a1d3c1df86670caa17d431c822d04cd27fe12b83050a8a1cd692e8aca8c770c140a6825713fe18ec564454584ae1e4c56443058bea0c1424a85448c77339c39a863a860b0c144ffc14d07831b442fa86c924861d32182c30504ae12541e04731807617e42fb809301e600b21e0c65d0cce0a344fe8d10860b497439883c114e229f433b8325145627fc53583052266234c91c854d149d151631a8d10860b0aa4398831b07821b4436e86df0d9215141828a6102b2162475349ff87821cc415483251456497453e8a710cee1bb42fa8a770636199436e85470ed249444638891214a15141828a6102b24a848488a45288229624fec5f50bf2089c103473199e60f0436f91190e6247643fec323063a2cba398c32314f90f063fe83c10bea17e412b8271041607c466a43c1892a0ab42fa85f904ae09c4105873106364cec40d8895232a497461a8cd50bea27f461489ff046e0ab42fc85f70dda19dc1e08527174a429c8944ba584ae17d4605853326351cc60a6833f0d921b440a687310e9a1d3c1df85f522cd18ee6738d110e6e18ec1df8d088e6317d412b873104e22e94381931a8e6312542fa85f904ae) (ReplayFast.packedGroup 6 0xce40d185030da217d436483370e9e18d49a18ceb02ea078c6228c430b66311a291d07f23f21b4436e84c50346132a281c50302ee05d461e4503987205ec6334421988205d4636415f80021cc464c8c9f015619743328437193a10340af84212641113624b85b309c5108664e86650002326432e8437193e47e4650803f0da21b7436f86d70d9201ac8df842103461314653849709c510862d981a3194d057e64e91f919421b4436e85f50bee4e5c8588ca90996320424e8b730c422dd20a5c52f1691021605580010cba19942fa8301010a184486985a10871021600081ef060202142a18d1e810b07bc04280010bee4d448fc86dd0cca148c180865d015610dc0af86d108420f6c0a580c70732068c26585030b52113442488470f8e1ee49ce8b371942320400393668a071b4432e877f0b4d0216000830102be17dc04291f926a21cd428183db08420002281c6dd0da2131436f86c91d4e199432e80ab086e140c68f8d210b26421489545038ece34a469584970a062dba3b3c0c7273a1f04425912b26ee16b469947358dba1b4426286650cba02ac21b8ca1193a327c65184970b5a17945b84085994e34941808d2d0732031c36f86c90da21b7475386650cba02ac21b815f0bee47e49a88d391a7e16fc2c987c1109611341ed80848b27031c94840859a7e34b469c85bf0bca02120afc3010bea102430880650bea102430885f70e6a0dac0a5c301193e037436886c907f634ac0bf817919f631bc8fc814b02be34bc1dc85930e9e4b220afcd290e66187c68f86d10dba1b2419b81a30ea23234265815e8e6b17d42048611081a150e64e842107f6348c0bf8cf90a864c822c9c23326f2476a2a1c3b91a4e09643568cde884317dc1b54367859a4e1a180c5f7076a150a0f7c0ab0002197433285f503de0c041b38593011a450c21c861100ca1b442c983cf0dba17d4000865d0cca02ac046914308721844267842124ba00fc39a85f5000218448fc85448e6b197433280ab08721b7428e86d112d22dbc5bc853b18ee34fc6958c9111561f2424287bd0f0a343456f90ed066205322c9c0010b261cc696293208c77053436886dd0bea184426791650bab45743ba45938156000432e86650bea326421c86110b2601960328d2d081a34922c9c00123f217d430886dd0da213140cd854509c61b4432e87851339138e000852716e2333427145458a8a324a271c6670dbe2de4271832106360c4456f45458a8a125c24c8c8a8a8b34842518c8e89c717d45b98b7516f219dc3768769119e22248c94367860207bc05580010da2197433286dd0bea32fc62e8367087232dc308840f196a47e465c934b098a125c2f58b70884317dc04683fb243a4e4a1e7c04b01f21cd21b3c5f7076a32641b38cbb07e60f3a180c0010602106e1da9320879f063c61d4301833e0c021a7c5f7272d0c06000826784ce4c8215dc5f5172618845c64267877233043548cb683df00040adc0f302b5057e24e841a82b74c8403e8110810b2cc429c8b7c80cb103c2098d1e8003000468c82bb18d601940798c9b02e630aa032c2bb022631aa000c0650002099c6594001857631ac0af8c9b254a345c00083a51a2a42c41a74001857631ac0af8c9b254a317c626815b037601940008d150bae4e8468d8c3f010a1eec8a990b1079d000615d8c6b02be326c952815b087e0aec6358c5f189a030c68b873119120c0415d8c6b18be3134210886103de1f0c000811a88430aec63584e30a8907be02085f50bf2218443287b90f861ebc08e811b041a0b240038207015a07bc66b415f82b601940af85d70baa3454068842109c633a415d931518d5138e68b8d15074a01942d482bb18d61cdc27290b119120c0618086a91a39108603285a910c5057e15d8c6b2162346c0af815b0376322453b87cd10ce0f3e68d8c890c76345c03285a90bea17ac1a784e50e4a1cdc3998ce9117a34720afc15b00ca16a415d8c6b0bbe4d8468a84e301a2453a0adc2bb13fa31aa07bc3bb09ed01960ad86650dba019468c852301ee4ebc65940f7857631ac0c49337187d01960af82bb18d61b44364806526c24aaa032c42102b6144c64d806502be1b442fa86c900424d5c61f816f02f632cc67b8337228a1d342cd83550c7101960ad8421057631ac2fa85f71a2a019465980f70a26326c0d1859b034a165c6448393189a03bc689939d0f761f1c9b3859281ef0aec63580651966056c33280f680cb056c15d8c6b0cca1b7432a83cf1a32148c1fe818901e6019461f43cf9a2a056c21082bb18d6144c64d9323079e164e9408d16879f057c15d8c6b09a20e948dc8767028203bc180849522da4cc2180c5f50bee124c24e93951a25057e0af8cb30602078c15d8c6b2646173c408430182be32cc0ad84210602344c2cb84f51a2e51841e7842102b6144c64d82bb18d642c4644849d174205bc2e6925d187e34541fb8562879f345c15d8c6b0076199436e85f90bee346429185c3130a429a180c15f1966056c2108593263a0ecc1d78d171a3a34542e687ee82bf21e40ad89ff0a0210842fa85f70b3606940cf81a30b2e0e4c6268c9b1a0a3224689808701de320c67b830102be1f3c3e887c70f7a4d9c9ce8d17079e3452641c4211a0a0694626814d0cba199c19c8cdd051e1e3c13b8c4b85a629224ffc87903c6))) (q (q (ReplayFast.packedGroup 6 0x2504859895f0bb200ec01f89910ac217f2157c7890c22279c2f786710802257c3c4803b007e0c74157899088031d543a88789007200f401f85450d02250437f941b080a1004293855108a226fc4bb815d078e4f4237fc941007600e400a8013067246842a88991137e05ac086815d1c9918463c487510d0e1d6401c803d007e18444af89e70bde19c4a0c831b0eaa1514340894104d222b411b866b0dfe206c2008551110e11444df83c712ed1dd67408da703023d32308c789007600fc3aa941913ce0c6c1928941115a206c4448991021a0d7c3088a6e846b1e443c6832b285e19fc88289e3046a4d6c29385570aa617bc338823f12b626ec49e83c502ba4f423b3c10d12911d563c4833312420cc459c89408e731a0420047358a2e05aa2a2c039007a08fc19292e28a87043421a42efa7121d3a082c7350a8a04142a18940820b1ce401d8039007a00fc038807305de150c490810d047633bc5aa89e70c721a04082895f06be3ae2177c2ef065e1ce401d8039007a00fc11d8543053a279c134810d0d02257c1af8ea88ea31e243c889d28e731cd42a18990820b187c310810513e91cd63c482ee8cfb19f401c803f079a155420245fd86be17f2398c62713bd1c663cb8a108923124420247038bde4552311ce651b2e05d47864545864a1512177c2ef2182188a36bd3010a0d18ee733946d1e1d18962a690b68c47150c50889950dee00ec01c803d007e0434191823b0ce60a74134868113d625948b9835f0c231aac74144df8eaa3e4a248c3c908c90bbe177854514120cac5ef43279ac2397c0b78e4a85df0bbc037801900e64954193898d125a242c3ae82ad283e13fc4c191c923a216744bf91370aca16944c084db13120e3c4b3847306e6124481f4327864e137ca0f81e289bf0c9ca0f82d2864f495403780730b5213fc31186250c2218ec3818907064e1c6448c43278ada11ac26f83268c7711ac26f9255125215b489b8939064f4eb419346118c2247244974611a4aa1c0c30846258b4a4742311d255123a01bc0368015003201c403991d1217e44dc38d90c513e20e3c09689a509a616944b983731f8a3bd416a903e8c2347244874327922a1c0c49b42ef85de49cc1779255048a1a84037806d00e201cc89b8783218a4492177cb3914122654037803b00e201cc49282ff05de0c9c4d884fb09ae04347494327924a28244ca82ef00e201bc17f824500760c9c0868e97064a00ec01c8d5f062a3a440cf8622864f2494504899505de01c403782ff048a15941938611007600e40868d5f064a0c54748819b0c47061c72e4327932a0914a55832713860c54086815928510c9e01d8327142204342a68e948c2301c403782ff00e60c948ec86d50dc2132413783408bb314e42a789be8b271bcc8e64545853a50622a1c32b047619fc9ad4063868e018c41992b706e9003e2fd800f2491146611383b3257d0aee15d81c08a0709d414d4481a1de493c10144218e1a341a20dc43f0bc910362b193c50ab9056e60a85190901022e01c808a80bb054c07b405b80b601740ad434f8e120ab418543018bea17dc77d415b82b6046a0afc34706e90466a2f811882b71f24417837480cb0e743d74001800247e400085f7272e00040af85f700ca056c9a88c4882b700040af8065193217dc1b583fb0d52310a032c30100ca00040c0816f18fa056c654430182be0c04032800102de3264990807d0d5231bc8658c9e86030604032415f8002106c00085f70caa057c332925a82bf0194000830102be03440678d2b19c209640c58cfa82bf0004206932100d641fc1a7830100ca00fc985815f08421136651816d18ed10860b9818518b1057e226935d0dba32ac98f86d10bea0f3c265932f24ba057c21085030a9a2f9c5f689a90c4a188c9d2415f889a315c0c2815e889b34cc0c28c7288431b443648ba30e962e9a206c115119200021a7c34f00010aee3ef829a82bf057c69142678f262eea12bc0ef25690196032800104ae106c133425780021b442fa86c923f2108412b840d07720aec964440da3f2103432e91b90da2199436e86df0d9241fc0d0819d034a1dfc26785451d4e10cc0a68a9d0c764f245fd42578002108422691f90da2197433286dd0bee33342ec8785029a0d3c8dc836b20fe46cc2628256889b47e436e8665275e1954364876b069e1b4432e86650dba46e420681a503421e1422684cf029a095e21982568a471aa498745039a561aa46a0408b8bf217dc024808b005a1b7436f81a1033a040a271c7891571113636886dd0bea434c0d084c88843106c00042578bea095c3c4913d1a72350c39986211861103662a86a918a10aee8ef874e83df0b6c642415f9a661274648408588d6123a032c00103de0194042830104cd021664b80ab0da2197433285f70d9230ec8c7817d23f232ec65c8c9920fe4c5465b8437196a4e5c6578751081a330439c82ba80cb07bc05580010cba19942fb80850e6247e464c907f086e148c0af9397216210842d485d90a8a019427144219456053436886c9262a1d3c6758e9e82bf0004055873120fe057c29186651932197421b803f0da21b7436f86d70d92108422685d90a0646fc0359320889b000464c91f90a8605d46228c43089a311a2a1c001193247e46378c7b18e61136206844c8a07140c3988c9923f2) (ReplayFast.packedGroup 6 0x2d7a017c54f005d002e3de882f015e002c1ba41ef80260b6c112814703de01340da82dd0406081c877871321be04b426084bf0dc62d0415c8631048a48f216ec1ef05b6051c112802703ba0b7409684bf0dc501de03c80770c790e3e380868906e6189c304884108290e2e00986d30e963dec11992128583014492982e2857f04fc2de81c085334b649bf426d806600c46ab426b84260b3c17888130239075e13b82751f7d06567088e0904e63882082c29d249e0a2c11087fa814b1e5c5e74029804a00a40b5401f81b6007a04fc68104820294134407380261b543708195138e00b2038c03524e901be09b811a80db112c2218ae2807f19fc132826b03ae07aa01ec013010244fc118874c807712ec9788029071d00e61669352805f14ec5a540198dde14cc87893ea802f194c331826c802b380c13a8f4a802700541f08105002623f4474801700dd004e1ee879300260f743cb8545002a027c4ad92cf12a5005e160809e8027006404f9137002a00bc0368039007e01c403986390532004c0368105005e02f4711801700e2041404f9137040a004c036802f017a00ec01e8e0b1c0e37bc13982bf057a384c70f83351c3100661ee8673002e01c4082809f226e0814017803b007201cc00c892912de0aac18f863912da18841ef8eb51b96063c11a4019813e4f741ee86730d1600bc0398019226e0e3400a806d007200fc038863907160a6630884010c4227c414c89568803005404f802f00da00e401f807313c60a644aa438b802e01c40828205080224e4497837307163f1a200c757063e08dc1ef90451a1e495c20890fa87bf00ec01e827704f63eec7cc8e7d1f660af419a8fb687bb00bc0398019013e44dc1c6801700e20414102801300da02f41f0897713ea279c31c862127ba26ac1b98fc71c560e2e13d9044846b1bc411a4359863e495c315881b0d5633b2160c02f00da00e401f8073053348fc97086530cc2101c20285d708c908d618f8bda802b005401783e112ee027c3cb879312d64b3c4b94015813e0f84082801511fa1e5c3c988f3259e23e2037c79311f1005634b83c300da01cc01783db08c2004c08280bd07c200ec01c803d007e110c00a8c531c4a35347028de9189e08d41ef82bf057a0b0470d8e1500de159420b883f0f3e420c3b48237064a2502037c09f05be027c0378071247e0bfa00ac44300da01cc01783db08c2027c1f08105002e0064038838b241608141c682df002a27d414c8920802b027c00a93dd06b1005604f82df002601b4082802f017a01bc00a8b290e3604b4266438b80da01cc01783db08c2027c1f085910b4616741ac89d3135626fc295886f108644dc22089f486b301cc00c802f0716027c037806d00e21e5c4cf9137138a272c31c83730c42416a14cc1f31f86104c7e54235807200fc71283dd1a99027e1f0823514221c6411a83e11422265404f85490532259204fc235005e25f404f88cf132a20ec1f08a110ce60a644b2844328d627aa14cc235013e233c017897d00de01b401c803f00e201cc4f6829913860f342a88106853317bc11a83e1142219cc3ab81051202515c2a28944813f08d41f08a110ce60414480868b005e25f4009806d017a005c0388073132a027c4a285451672259423082030cfa110c4f5823512ca0f845088757020a240401f85ef0802417471282791f81027e11a83e1142219cc378831f0cfa1da2017c2350ee20f8450887190ee208d437f810512020a5c14c809f128a08dc1f08a11063e0aac33986f111ce00bc3a889650ece153c46688c7271621444008869214a0cb483b83091386056493c908d132a11a44d8810d151e47f4245843502860d6487446ff846a1dc404f8945046a041448083e1142219cc37f89d90ea225943b388c7214a495c8cd88cd10a2233c43e868b00de01b403880730eaa10fc3c986b11412187c17b89ed0ea6265420084d109d2417c4d8476787c208d44e68a108eab08d437f89d90ea225940828901046e0f84508831f055601bc036807100e623344638851214a495c184919b02b2163c0e59445136217ac2688995100627b23a8c039007e1144398c3c90e711c663cb89d88dff0f8411a8718813f08d43b8809f0a8a259204fc2350ee201bc036807100e626544f683e1046a28442a488e7005e427c0ac8323013d1a46239850a8cfb0f8411a854d14210f8619583e10cfe1db21f0c6c507c21dfc331865306564d6a328c18102da35ea315c2370d211846315873087c308d4a178a0907c21e644ec455783e63aba1f0d42f07c208d4038806f00da01cc4f6867f24be0cac362926d26b50f862ab823514122f4c4dd803b007e01c4039863f0ce226343798535021a22744ad835f078a14c475c88530d520f822abc2350aae26542fec32b2099155e2fe803b007e01c4039863f0c56155c20086508aaf08d401d867d0aae043430889c28bfb17f41af803b007e01c4039863f0c5619460868eb88bfb4f7403880730c7e2f4c01d85fd129a266c315810d0aae184629a8eca8bfb01cc03784fb00e218fc26b85fd177e47da2fec03b0ece18ac76345d98eb61942200c23512ca0d7c4ca42af8a6a528a11ac789020a1e3411a88fd285e23e211ac789046a18443aa89e70bde19c4200895f055e0ce46e0835f13210abe3c4861113ce17bc3388401055e)) (q (ReplayFast.packedGroup 6 0x25344458855000a07d44c540058cf22554500894d1116215441e888310621bb42d48031006e262c2a483e712a6191c00240538e2a5122001c001122e000c33c894d10f623344e6400580a6015402c8057006e00cc993848f09ca1ae443280050c4218220fac03700661524042400392aa000c382870b141e2e1c4d4400392aa07d448f80030de6263a001c679006a00dc302888b10aa0b14001898e858b263c33c8037006a18140188719137a0b145078589110620c4446880705e21d4c30f88a706de22ec346888b10aa235401b803305a222dc3bd89a9092e127c24642f1806a00cc1758908858b00d486085ff11f507d64aa8031006a263c38c8c750de626f4441888b1062215400181f50a66283a0fac2f70ea6187c38b874f0d9a1a3430581cf83da4662001c03700661344274848d08d626a2000c91712aa00040e7895d0b0609c48608a0f0e0a19c43008883111a20c4403910703ea0b14001891e858b160c8608a0f0c4219c430088831062229c3829107111a201c46a88890d1a1d642f882d10ef60dbc01a80330dea0aa444f82c5093e0bac4d484e9116d0b4601a803305a20b2c37a82c483eb25542c186710c02220c41893fd0b1625d4a2089a8800707b4001805500ae00d401982c905ee07d494e87eb054e1bd440782f10589160e47d85830aca164450787050ce2180444188d5106222e49e791070662247c0f688a5127d160e2c192cf141d160e47d80350b0626a427486f50b0a17fc48f458585ee04ac79e458391f6160c4de85750396161401880371b9240f41fd83f30bd116161988333127e2ce448f4583a38626a42998a0f288e072c2c4893f2422160c198903112e9160e46d885111ba222401a8037006646cc4c786cb08d21b4c379848d2406180a299c587247d073e01b80330cee1bb44a6888b10aa24ec2c188ed0a66073c26884e9091a11a423593d71331073e33b86ed129a222c42a887b119a161429988831062073c22c81cb0bd9161629391ec839f245c47181cf0ea63dec31c822711ca23c48e1858511de510447548e58ea6187c7bd919511ca24448e18585121a510448248e58e2e1d3c366919891c7245c03488e30c724f3c3a982f711c9242615482c4839f0bf417d81cf102a17b2476c6770dda2534441888d100e20c448b88ed279e242459c87611255160e33b894d10f623342c185272471160e33b894d1116215437681cb128e14cc2c1894e8a6714cc4af45838a9a00dc0199327010a13444a585830bcd24ee49d90c10f12258a49dc9170c42430433b894d110620c43c48685064624ec4e091c3135e1c2ca20860912f60dbca1d493b8cee253443d88cd0a76204a000c959122e25545008677129a21ec466888d100e220c41886ed000223dc3b0893b16724f3c48d4761806a00cc18f94ce800300dc00092390a7626e43c48761140d256e3c48a0692ab50bc4aa889d12b12556a178955255e26e24aac9e1006200d438c898a8c0300d401b86210c01245e4aa89f3122e26dc4b289c90aa6256c4f7867f2655256e4ad878d13f525964ad879113f5256e48b89b712b627bc38893a892b7245c4db895513e62f4c3cc89c887c7112c1f14917922e14d44c3491792aa27cc4ad89dd0bde0c7456a875b25a249944f786e5130e11b44af8b39109a12fc48b46c18d820c224adc95b0dee261a4adc0310066256c0cc87d310a2261c4afc46d28b1256e0ac815d213e2b524abc8511002516436082c692431a043b183cd0aa24a14490495592aa1e5c4e449558f261e244f792cf13f5254e01880372829253601a80370dda18124a4c137027a38fa009c013183512160098484928b004c533467b802619ea4a0c01328dd24f6009945a9273004c96e49378026412a497c013288524b600990a687b3004c1ec4929802651e2492c01327f524860099434923b004c96d48158026205248cc013227d2456009936e921f004c85c490b80264c32483c01321412406009924491fb004c94448f98026499a479c013146d23a60099026853f004c14f41cf8026073a473c0132379232600991b0917b004c8dd48878026462a440c01322d521e6009907a87ab004c1ea48678026442a431c0131e01212e00990d49093004c866402d802600b2040c0130101211e34a87ce90830e5c031483394320ccc1988a8890271bb489348118bde1bd415488b0901707148d3480388f611d41c947fb8e2a4bfa3f7c75b2201140e0628502801f086c0074235855608d2133c2d304cd176e10985da88bf15cc22f430b8e0e0c2a3efc67928d51f462d4901e8f9f1c1c5e047c18eb6515a3c2c6ef21011d9e2a69422882315042084523887e148a3aac6e924691d461e4915e8a631bcc29847198cf2481a37fc32d1015133637b84cc82bf0e5c0af403b876200ea34bc477138d19f63438b248c2303049d54129856604a22ebc75711010a0e38282828b7f1d6c92045458d124aa2295c535280113361558a8e89831bdc93b44bf8dd64ab2254c54d23f9110633a945481c7004c1df823101c5105e09880ed0946002c9a244118dee49fa1c3c38705b510163c489d688031e340f143e18f2e2852035c6f900ce013c025806b0d8a1b2c25443df8ca6196421b43dd809e012c23a92d685bb16fc7c342db8026510c8894245802642ea057c01315c900be0178c0d0a72) (ReplayFast.packedGroup 6 0x4c649f8130930f261c4c4ce6b1b3a05d4789426187620e42128c25104c1261e45a8ecb130b06140c48d6e930706040c28d509303063c6c6497f831e36724bec5ef0be230a24bdc68721d525de8239009059a3be22edc5db1f4d25764ae8ee0873b0e8c1ce905492eb0af48034973961a5024613497195aa2c14a3b8b20806f00cc01b80311ac924ee023893a826304c471a81351cb9259e02380431de5011602280431d9d12461dd8490843f259c10c821f1f5525be4b790011dde0b3c7de496f92de3b9c1658eda92df0b3416a8fb492db16949a6471d8e3a0b024b5c5f7230525a67ab86ad1f25259606780d11fe52556067895492b325a473140d381a6255249fc13912b1034e069893e873f0e7c4b243a7874e3f9c1cb8fec874f0e8c1ce8fe0873f0e7c1d38fe692d3396c3568e6a92cf3e8410d901084471a149d8404d809a088c04047198b7a1c6247bc8f7099510163c88404826304ec09c81311da51fbe02487ee92cb3fcc1d18fe292c71aa4772494d9b6a1aa46d640c1929a37dc0608d8c92bf257c4b180cd018e35124b1cd95018237f24afc0c901a2030c6a6495d9fa20b347ed40659fe601947f4495b9cc61aa47354959827e04cc71c4957809203540404955a5264a3c70749539ea61aa47ad49519d1e1aa4743494f9d1a37942098e84929b03240618d488caf195c502878d1429252e3c9879703c5195e3c487931419124624884668807195c3348402928f1a7430e46ed945a1bb4519493f818a37f249dc0411be124de06280cb1a8901960238064926b03e4096493184e609dc6f1492b81c2119a48fc6af1ba9246e3578ec0922f054c9c649118f1a2dfa486c045008237d2484c5a90f22308a482c945077e47fa47bc1a9098923c614382230405016e1a3805a91df48c401648ed8d4a19b2457c327030e22ba475c32b1db923960bb817b1aad0c9e8c38326801309d400448e3826a09aa20bc1330262396a1ccc3990816105a46bc1e111d1235685f82df03460b0245dc7bb2705209e1188848901f048c40743d782d60f5c01643a588e647748c841ffa4fa0dfc0ff80810c3208cc17043778dee49a2173c867102d004e024801284af0d1c411882705ce0dda037c0ef074a095ca30806e9173036c0248155015d229e07383bd08c122960a984f68e570aac086872b139d228e37b8420911b0574185488b89e60a7c8cb48839106228a444ce4d1e1206046c0488390aa1042103cf731d6205b479341dd83ba081a43dc0ef270d21960b9816d1d91211603f8466907b294c2ba8a5a8fa30aac3e84831865a0cc4548481d82ea05bc730480f8386055a3f7c0d901011fae025804d00a11f4e9ee8bbc8fa30aa45424761809a089c04041ef851607bc0d7442185521082284c68b0d121a1451f418d831a061c734442d885a364c7b0818d1cc110b621681830a111c662e885cf20c91bb62218a3c8daf36fc75281811ed11b0636a83108d7303b41b3406d80da2b4c2238acc8d3f1a7c35786ab1e5d1a7e78b86a91e351a3635790228cf31aac7f8401ba6f2006c0b592de8ce31c54a4c874a8c9f193c58d8abb065a29aa327c64f14460ccc542464f86620cbc50b4647a186078231cc56708e61b5a306c169126d18262de85b51ee1181605588448bab45942ea460380364de40b545fba07a414c2fd8fa48bab17543e88bfe8bb73ad415e90048a0f0aa454641d383a6176a006d08910d6057400685070c9e1b02294c6f70a5110b62168e9a8c034d340d745ff8fde21b22f6c1df0cd9164e11b8331060d0ade15b81610625142673081871ac512561018225044e1d321dcc5d90d7e4f1a1cdc2d9094618321a5c07d24350ba6196823485270aac3814243865e2c62100c201048504de1dc834b06d1046609b839b093a1252037c13709ca45b4037400d8a5e1422004c211001a1eec056800700120462123c14f2719090e34d93c3070a02ec1498247048624bc016812505d1161e198927a8b0b16a42ae45838e122b0a2a4c68d11ad14cea26941c893f02dc0e381b6892f1e645cd448f8f2e1e645fa942f17e51236a2890a3017224ba1f3d32d125d0f8e84b938287972fa42c98b46858b071c0e1808083330f2c1a84035806200d401b80331ce635641fd8e6e800b00041928917285e0c6c002819907c61bc43399239119a0b1449543e3922e50bc002819906361bc42468801119a20720fac6732471066618d8031006a00cc4e8893f05560f8c0cc87d3100207d416343e382b20f8c0ae89a9257a26f21f1c2ab0eba17c4385898f05e3104437b82f0800b50bc1f1800507cd1236378876087cf27441f38930800b245ca1783e3000a24d44f283e78de22734a3e876087c725443cb895c85e311aca274005800a4ac4018803707c50b460708460858b00d40198956839323343b440058ce21802000c955000200144f240598396163c0e480590bd507d637b898e800b00140008789259e27a202cc4550489015e38b82f70e9e1b343a981cb22f6514448785ea80ab13441758752800b2554500800513464f744ad4005922e00144b8898b12aa280402b8a0700aa214c426889510d23abca3889b90b0e474447b81f305be246a02ac6ef006e00cc02a405792aa1e2450040558a9a0212002c9551402256c001c69f225d000648b8955000219e40018a010dda))))) (q (q (q (ReplayFast.packedGroup 6 0x82248fc9df0a9a14ec5b2418f9236063c48f40c78d5e384477180c71fd527067fb86af20cd06467b48f91032239a2419c83313822cb41968ac8938320cc53d49b7a7ca26dc2bb857516ed26de5bf857917a926562fb85f50cca19745804987925e51fa4c0c18502da32920bfc98102fe3c440c58f3282ff05c40bf8f9093033da47918173206921ee43d8981130e399c0b88e52930f27040bf8e42930321ec4ca8183136d21ee43d8e5f13823a8a43dc9951ece05b479046ad9fb240e4356902a90cb21ec4328f1102f239a2432c865030a395243dcf331d9205b47c843df87920f7c1fe463b8c7621ec4c08d77031e390a4c0c17d02f2355a4b4c969139925664b3897f0d5a25644b4c981030206146e9495992ce25fc3568969130e2562465c2b70221008e01181db11951566327855920a1279646a891f02fa1a7a4c5c98b1f25278e91f84f493c30c7458c49df96d614d45c043998776178c3cd40c7818e0e624e4c1e9059d27164b389858d5625fe4c28f9312fe39aa38ecf951c06104c7c041d78e3a1e02098c1d70262474416f84f500f2000c0e5949d029247023c1cfe70d5e415a38ec7830daa4982060c71d018126fe8579140934b26940b7816d1abd075e91f813182624a940eb41318b2204c24dec9bd12a525464a88ee0937b247c0c0891a826313d42c88131215e44348a0455994ca1884531421f843e0d0226fc6af12cd12c6331865303b209a2098c1310e920efc0eb819f226e459c1a2439d82ca0ad401640df876e091406f821f84b20d12098c1d7138a1c443bf8131043e50bc2ce87d5273622d48d58259076e037a10fd42f273612c2098c1d7026242bc30941318e22075c3bf86530b4a44dc13081ab0b3a271439281a9215a26f4a1785590a5a257c0c98037066a0954098821f09be0e748d049bd8ab64cac45a498f937e3dba26fc98f0d5226f426f49c5833e075a4cac191138205e478341d78b22075c8579141221a13d24b6c68104a619b249bcf9f0d523e6a328c651210d075e27a8711215e1f540eb859d217e24dc4b6942f0efe265412283b712a9265627a942f09ea1c443bf855d132a245c8d548b58aba22d2472c9530d3e27140b688e4932b13d4388877f035e052427b83b723ca25562ae91aa926f13d4388859d03ae50bc3bf855d096122d60ad88d490f722d431d81730312355238ec0cf126d177675f86af1d150b3e340825d847a09a2069c95501a508267f782cf018a38b20e9cee31fa606547d881d31f39037e1a1834101be24620ebc59109ea075c2ce855b04121be43b742098b3a156c85784f50412075c5a6817b26fe02a40108341035e055417b812c8413075c0a985dd09ea4e8c85784f70e4a1c44a1789dd034647d41df910d0b3a42fc2ac8b4d11aa49bc19d871d0412265477b8f2d200e09744b7887a932b01b4354831d206d05163578145139105ee4ca817b1ecd0b3e1678fee92c7037c01e494d8d5e258a48fc94d0d56247a4a8c6ab1df11c7692a871c83af075c2c884f492372544355891a938f02a4131936a92eb0cd41e041d7a502075a46ac97511a905164e381451cc525d6357897493bb0eec23349d98bea489429149d3a85e158a4e3c9c7139127367c28e63130f063c6ca46ed8d5e38320ebc59d0b22075c376825906561564296863a8ddb075c2c8910d0b3a1c4485f86ed12da1dfc329855b265614b4959845d130e2352376c1d70b2216748868711217e1dfc0d78653029213dc1df855b035e1174995852d11aa1bb40ca917b2775075e19c81d692eb1aa47fc48d59fde1aac83441d78b221674a17852d0ab21c443bf8699034a4e8c886845d217e0cdc46a820903ae065412f86ed1f5225d475f49cb81b200f2472c9510d5a246a31dc8e50c7527267968ebf02da3e124e3c18502e6393a4e2c69f12a627140b686ab1d8126e6319808083af117419c89c30dda06560eb819513723f72291d30f0a461aac67049c59e2e3a1c0b68f5293873afc6e981751e59254e7c48952938306140c581731c9526fe6e181811d5926ee8108eb4859f3bdc8038fc91c5a04d416743ffa3f226ea012c3ff004a0da24cdc2b103b64a724cac995133636f40b78f20932b05c40c58994930b26144dececb030237724b3c967137a06240c28d5c935326744df8e568ca326a4328816f1ab926fe0c08d889307260c6f649bd9b62060474549bb8caa19941fe48efa5ca0adc477424b849600b24dcc27b1f6126de0bb8f0e828b05e478540f181e20512167c2cf001124ee021893a89f701fc4db407980f201d427d463d877e18f44dbc07b09f526c628a855c935f052449a449189220ffa4d5c25b231925a64b48f8491cb22d4729816f1ad522be0aa82fe864f22bc19388e52912390a4d4c6511c8d26966be81811c91267e18e8323151526760b6816f1add266e0c481731afd266611887ee932b061c6c2417b9b3205ec78749919ae6060471f41d783ae0652083c3c9020d26066b381891d7d259e7ab89811cb50e764b390691dee401c1ce82cd21d1261e78186ad130d0976797902d02fe41a2127c24f04ba19b24c7cb33170a2ccc2218b50931b31a40544193932226344c78d570326399a4c8c991030e060c0c58d6a932350440c281891ac1263e0c892371b3126366c892371cbd262e79a816d1d9524fe0c281731cad) (q (ReplayFast.packedGroup 6 0x43fa003c005250213b4249800712a6196c3d989d307b60fc4136804312a6016c7ad8e5b082e3d3c45583a30f9220bc03280bf0182450420484250d2d01967ad80710f5e3ce410a90e71e81016e33c86ab1cd63df445587c913be20bc70183ff081210940af8f80800f019400285dd13a60fc41ed84ed0f664a04249825f0146001c05f80c9018245046ae8da908121094076805b1b55001e003839f9b6a060474740078266010c01b839f1aba3a0c1d186690f5e1f2408d80070ca519a610a821b1cea439c73646538746010c3d687b68b330e8c3ed87dd104a1eb43178362873f04cc02188ab03021f246d483a300e21ebc6cf821521ce3682051c13309da1ecc94083db0926033c355839f1ade028c0e085bd06b63b32051c7d90fb61f0c3da811b000e028a1cfc133092622ac0c087c30fb207042de8ddf06b750bc9cd425fa502166412f81811c6d097e94086ab03023902032c0052502246c2ac81330086177424988ab0f961f143e487c30fd220941ad86d9011a019405f80d112ca184c12f93930ca5003e0078fe280cb4a0448d80330fb201947f985d10381019635486f900c20e7c33480648df301c412f89368db34a044de435b8ab2124c0029281123622ac3e187d90266177406789bd0d5e1aac0e08d310b7a11c4289939b06b61be4870466987f60d222eec005250213b42ee89530f6619a4843469782be3d42334c6690d563c4a33cc6ab1b3919a63558d9d02ea39aa32dd07d1db11776002928109da23943d985dc8ca70f6c7f1800f126d177632886530bba1aac4ce4653830205bc3558e568bbb1aac6c445999ae21aac6ba4559929a2542283c9ed0f221e5c5b1450392ee1aac4ae4359865a0d621cec1610739138e3ad948089bf0aac283409981321cd2258c2110a05014e27480528923167458b43d187a21a5a233c759233910f638988f287f31bc42cc43ed9716110c5ac439997fe1e245fe426b8f221e245dd426398f2260465e41d38f2e2cba0c7c18f0f22138a0c7cba51595022e3398784800b001498a808b066e001209bc4fd099d022e002815527ba022c9e084ff0776254c06385c911a9022e002808b009213b43a4824501aa036c4de408b800a0cdc0458137031e00140aa84ff076e4f049ba81d3011a184c4c683cd220a22d20c7c08b000a1d2446a891b030a254a09bc08b000a055409b93c112b104de04580050e92063a045c00502aa0eec04580e1262624ac1f6879b10961a5c8bb85a103a602341ad825f04a6078407cc1b727ce03e4016408b800a05541dd84ff0e922712002d281000a00e619580e8800b0cac135803921ca13b42778715068a037400281a50342022c9bf813704c6094c1cc88b50cf246ac3b0828d26990e661cc8425083e1b642674005868a09ac9ee832b007243940ad80dd09de13b400288b50ec20f661458389832a041e14d8a690f1229aa002c34504d64f74195803921ca056c27784ed0e4a124c989892b07320fb41ed83f90812168496f81b90efa04ac25d820d27a64e9c1c490d9000a041c7458feb1fca04341b0410787b20c9408383e3087a193c0628e20820f37b40838eb0887b0f8c3279003208240ec09d884087c71e443cb909287b3011c0208e288713197c334843c84d74a041c480390c7603d413580390bb90e261358039285e521c4f2426b80720eec13585a125be18ec0a980e509fe02044ee87150712068405c8425026e133c24886cb0dc223a432d874d0ec208b611681e0871300e4135863b01ca27741e483bb0b424b7c0a984ff0e5e167c0dc812b096612ec09393a7087a42a445e869b01ea197c3298325096209a47b590e7032a156414dc79113dd04de38a89eb0e9a04dc4f4426b8c7608261dd81e981ca11920e9c1af097206d201cc039033a0d12084c6c5292d041e13b810681d34f746dc4039a7ba00e42cb88c301d253441a240e98072423c2cb88c308ba45dc32c847502c603a46dc876b02121b140cd8153268e133a074d1770cd619642cb847509da13bc1ee83d904d207a40748080807300e48828db88213471ca4388d5238e4a9426f89cd0b92031e0f1878d184100e695284930e4a13b427780c7081216841c483450336056c01c835b011a03743f8832504be1a8c0b5802726f25084106820b032a074c0838df31bda385c704810904d5041e06280b30f7e0a6a01cc493254a031c2048345033616841c4815b07c61aac1f084ef09da1c940e3893d0412119c1ed80390ec208b4083876502ca0c3c186848511ae3daa01ccddd1dfe38cc765901120a2277c01c410780522f9408349ef8f2e29f21f1cdb11dc63a2c1f18e1087131c548d4932b0e5e194c32c8439087a37e41c4937287c70f8c45549ed96ae1e245ac49eb8e2a1b2c4f4d07f099d031e063819b0689031ea1789e909de13b439292a5068a067c0e380f5018e22d24f4d14101ca0d121ffc0db22810af67569001057a3e8a012c3ff13ce50fc01284032871279e3b292468ae31d9418684850dc515ae4f385710ad628ea4f3ca610ad229124efc7c513871ed4a4d49c184ea368a449c3c9235610ca2eec5dd13861abc78c4679879231a2104c8d50ec208b44e08208880b01443b0889287c310141f089da88e33fec33c906a818f1d84063820908e2270635781d2831f063c46a40c791aa27042ee8761018e) (ReplayFast.packedGroup 6 0x2d7a1f1ccbb0b9e34ca1d1c7070e122a8a16ec2dd07450f460b4887885271d7414943c1a94e2eac1d3c4db09a62f321cfc39f21690dd61ba839687470e8c1d385b70b76418a1d1cf8b1f2216cc7c242dd87460b721cbc3970b6a16f47c543a7a0ce1734836439f8b8a17242e08f8286eb16bc1ba42dd873e0b747c643a38b5616c42d68f82873f170c2e39064872f41b42e78f9086eb17042e48f8c86c717042e48f6486c340bc2e78f6686ab14ec5ff43478ade2c6a180ca7906622caa14bc6670dbe121418c42858a5e151c09f426f94fa452c597426d9d1a06046d9425f93223b5a12ec9831c01095e6d28e7b03023d22128c7872975074e0e98e691b3605d478840738b7a01ca125c24b04e609dc6a3424b9382352a104c9311cee09d46f341df947220c456d41d383a639540b78d6c83a706040b68d868207040c124824b0631057e15c81d904b904fe606810b8f1a304207fc66512164242076c049009e10ea072c46d297d032e0ae8532817f0f9c17140a3a116161a031c2ab06624cec89988e10a92160c2c3400785521302002c005000e1b4432e833507821dfc0a68791018d001e1958006808701244e5402580860fb42238b34800f001c002859f067216849f38db909da13bc4434007800a0ce4031800704b24f742b180e9004a13bc08a40258a0e02442218968800f001419a8063004a4f7414280d7009236e4276871509de00f414f86cd017a001c0498318800f035c0248db90e2a13bc01e829f13321fbc36680bd04521fc4010800726c20af435485da804b018c01283b701461c6c3bf949512a9028e01284ed1b7100969ee80a3096e12e42578005067206bc2cb800504b2018c6dc855d254a100c4b486a912fe3dac3a180ff0049028e0028339036e00140258149110d024604887970f222e72048cb8b0f122e22039c5b91f09018e00283bb25f21f8c19c807300c616843af83c90145018e00283bb25f2167c0318090814706dc21589aa812301cc00283bb25f21684002833907764be42cf8db90e2a039c1dd81b727ce1094084803c80e700140a4804b0776221a031c4ef1b71001e0c780e5020d0016003800500e6148c1dd8063285e024405184fe81230eec1374063800a001c0398523017e024407483bb0da21b7436484ef0e9a158c9cd82fb099e018c18040918bf217dc025809080e7001400385f50c6a4c442fc85f7285e01cc048c92d0ab901ce00280070bea032431a40718ad628f2021c44b07d9001e0028091000e054c9e08071033e1d0c3a483bf285e158c0218715285e157423a89e70ec602c41ee944b0ac60f343c087250926066c0e38167080a133c3b0808120fe0a2c039818f020e25bc35780cb01cb193c196833303a5032e76f8fcf11c63eb2039c3f500e60d52064d42f001501c6003809102a601c49e040bf800a002e00585628123001c04893c1014705541a240958b7a07043f0857a80e7108c2f6807281234acc0034071800a274c00292bd00cb50bc2ae40638b3e114c1f0808080bf246c06380398f321e448644007800e00e2023c1e305a61e343e94007800a13b438a84ef000e011c3d980e50412486419b85a107e250bc3a683d10aba2ee44a089c90101011e00289d3000a001c02384b3097250bc0cd840c808f00140038715008e0cdca17874d0aba1b2c2cb84ce808f1564002800700861c54940891b092612d4238833727ba50bc3a6855d11561b3428087cd05c60f8c410818f0af615f42818779081e1bb2021d42f033a002e95e855c800f13bc27680050926001c25c84bb0016274c94089530f6609b41ed83eb07e23de402180c1008e3d6c72d8f591ea23d3c6fb834708260dd41b0882d104a0d8c085862f0145011e33c86ab1f023df4701871d02be270c416404392a60ffc009842b0812010c6568f5b1ea23d3c1a3815f105a209492482511e71010e106826d0cf2032c3558e6b1f023df41b0810b0145002e00289d309da001402187b3000e4a04005839f000a4a0400384b9097613b402187b307b6002c02f83f1074e0fd41f584ef00ca030402381391aba3a0c4a78de504ae22ea023c047006e018c6d48db3068e16f4038406380c606044a7406380c60604334406589760e9c01b84b909de1c54276849307fe004c204820d00ca018c09c813f18c2025473f40659b5236cc12b85bd10ee16043bc8da680c7011c064806303023a0a02fcdab03023a12005c3f109da1ecc25d84b909de124c06786ab00ca0244005805f027235bc75c8def1d9a0d1c20990cf2705002e35580cf006e02fc6ef8dcd1aa616f41cb8413001645d205fc6ab017e06046f784131d9902fe35580cf017e057c0518823052e1eec30881811bdd02fe0c08eb881230fc41f583f509da1ecc25c84ef0e2a0ffc0098409041a024409c813f18fe3a6404ac41f0e8e1fec04a90df03be01ca048c037014602446e640a3808e2102048c16f034e3ca2032cebd03023742021c0052502001c25c8471097613bc2768493137a01944e984710b7a0f6c1fd80911fe625947f680430f0502461ed84710b7a1aa47f48fe3008e0d1c04880d3034e2392048c91b027200cc038c599038101962de9281123604e401980cf0d561abc0e0905b0fb21f7441580650f060fec8564065808e057c1cb84130f5a38bc106895680b7024484840438816))) (q (q (ReplayFast.packedGroup 6 0x11407681c7056e4b941ea819704460adc0a984f90626232c09686d50205064627a80e303220ce423880e3008a064419c8223285e03b40e3819725420d1c34f815d07310646071804501da071c0c88197833a4e8c49e4191808a088ca17872501c603b40e393a301ea103449e81a10609011627a8197008a05a42ea819b01c6054ca178725219603d42ae904f20e2403c77e86b91d91011627a942f0e4a065c0cd819101c6054c865804507e6406c81c8fff1dda1ae47524045914a0ec4a178917032e1f540cd81910baa058c0b383f3067e088c1eb80450486108e14e864e883b1b8489d43df821a2e820cbc4f501c650bc11180f5081a147c2ea90710d52419a0c8c19101c60ce41ef891707c603d423888d5167a158c28b86730e72056418d81bb013a065c3eb86f1245110160838789031e2c6c1ac8c1e87bf06441ef43e38baa11c21efc0e3067213d407a8223067b103446a42238d961b4c3a640e380ba038a0f8ccc5183d038e27a82230b4a166c0f8833f038e067c0d281a302a6038c18a83131196198c33586d50dc2040c413843681c750bc19f8153067a1d0c1df80e3080a26d44eb89a11226276c499853b10e10cf619e942f114a245c2ae83b107bd0cf6a1787250abe14b4182c3f301df40dc80c8f211ffa03bc775422389ea07c40d184d1285e04c42d388a5077e0c14111874d0d9a4b0c83c83f30c9e090a111c5a70daa4b0ca17856507e6088a182c29d067d088e38b87130486084c1114243a03a1aa480b41f180ba04c40c881f11b71084e3c48243031d07c60d28339038e0cf410986a30262169c97a828b03e214dc34e81910aca134445283bf25020c14111cbe317162ef460f8c1908d6088a182c3d11235084e19e821309ea0ce40d292f5285e158c2ae83cd122e0c1219ec33d0426019427a436b97fe057458d433d826206446dc819f0322071c2cd82130a1e14443b192810a4e04c40d1833d06d60d8419c831b0e9a040c36690790c9e0ac648d818f07a20ac45f143d1821a09aa1b5c6d10e261a944b689c686c30efc45241038e9a22943ea86cd2276040a19ec191122e1ce42b142b1977a3094148d0b71635084e19c8191114a03d41df88d4832350bc27a417f8ec6196433083cd27fd055e2378340819b0ecc9b187608187033438c80c2819b1c647c685b91f05025e04b866d133600b2022c2b120f100c63a2873f0dc500460228d9300223b547ae8f6f1e86055c01880cd2291055e7a182131eb9030e2e585b51f0d01be03786c90caa1dcc061815b1a02055c14b83f282af01bc36486550ee6030c0ad83e2818701bc2fc85f7125a44a2037c1570166055c061806f06c20cf48ac94c728060a42037c06f02fe01bc1b09339032240d21b0c15b067b0f44061c06f018621ec18fd0b103650c2e19e81e281e7236481840c382ae030c07983470556456419085d502b21a8c185831f046e0c2489988d303e90c7e41e8a6a8617456429d839881e7030c03780f302b640d2079c0c300de056c7c88191030e03cca1f8dda85232e845de8575175901461438050818701bc9ea815726720a446dc83cd0a3a4f5499c83f301861b4c36593970e950a461f9836b01870d8421187aa80df055c03780b3a85e031a037c0b3063e055c84f80c30522169c0d6843108520fcc790902f1dd6409403790288523055c18f80b3213e030c2cd83f31e423d9c0b78dbd24764d32061c0b3083a030a08cc34f1849030e0d780b3835606a40ab831f0616056408284270eca0f4497282b702ca169c01683d50812112c05983430546080c1918fb91dd60b5414840b3881241247b98ef11c42030c0a081c10fb21f743dc9153270602cc08c8dc7208210bc1c2824f04160652225cbfd17c2309455c8a690666211a213c157063e0c2c082864f07e64062185c1a916720b240ac830b0b4e058c1f9902f1ece3bac70e8141018607043ec87c326a6044c75143f386462782185cb39059210242cd86a305220c8c1858a68852340bc7b381411ece3bac70e80c305220702037c49d00dd0d9e318871306fe47fa18fc31f02b50d3e5fe8be116322ae40ae834e86ab0d54612433da9761e341aa431f863e1d8c0ab8101212a1b2c369860f10f50c7e18f836686172c6461282ab06620c2a18fc31f02b507e638b81f8863f0f440d58157124e4ce4080831f0b3609ac5fd842307e60eb4213829d020a0bdc19e44278a9a2c645c48a69021a0cc4755431f863e15344f0410182022d5c2a58bba86172ff41858be08847121c23f84831d390d861358bbc863f2eec18f8af082af0dd41cf83610b4e10a40ab81af083b42c443d41578686055c1b085a7084e10743af824f06cf4ce40c94363976605ee3c68bae82af0dd41b183610b4e0d0c0ab839f08461074213824f02f503be077836685c71b3c36d82e2884732f42e78d3482af055c0d4837482af055c087834082af0dd41b085a708460e7c229844f02ae09146dc44238326107c1cf436386c2056a0abc33d02ae221a0a3c14705ee24d21b0c39f06c20dd4a52859b08b90d861e88360832306440c18ec886c3108c1b1836088471e443fe441f81c2184a209c71705810b9649782e485230a443ec440f979e134c5fa440b8a7e14f45e7434b869640cc42282fe88070ed41d7835087ff1b9c61b43ed85ea0bcc04043e78f1a) (ReplayFast.packedGroup 6 0x307c5de897d08d61d7438586850176182a06bc75900561a1c135878917c22c6460e91af19fe11ac05dc2ab06ad01ee389801101ae01ec4a3869d017604bc122863106ce47fc30c83ad21ce063c07b8c25182e2cf410985fa825f071c05a810281770fcc7bd818f01ee3094109834f0176056409740f78f1219cc5f18c19177a249c38785ef01ed054e496942c80f7035c1f9864f00f504be206851e81af004409782f70e261d3c3a986cd0c62466417c8761038e035c0da412f80220bdc3f587130e9e1d4c366863120f20be40cd812d910e0d12008c01109e903ee4d280fa824b2ff42b98b88820f2c242b98ae2804b404c5ff4011826250bc0088be3004a13445de8927184a427c58d846b0dde037c46688512135028e3d188d1102501162268cba80571c1c3828bdc8023009484f942f0146157400885a7004a0114351812507921a04083863b10f6096401541258022169c3518025008a4a04092802ba2f6193c0154107a74642bc123937d07f9028e0518025213d028e008859b285e00442b2804507e64a04a1789bf0f120f445f08b190e0e01b4083829d2566246a036c331014622b2012c025002205642b2806d177a2ffc29a924b0f4623440fa942f1849037e19086730dde1da2036c02501be00443ea816500da169c95290af008a0c9405e81530325037e00880250b4e1594a1786a307e6051c383812f025901b61ad8010804b00440d481ab008a144c2cd816902ce146c95290af09a226fc0368be3177a2c6c235802506a650bc5de8c25124e19cc19086ef23f61222012c98d18d200944b4406da85e26fc95290af0faa01b43408c6901be520a0a9c245043d01b60ac81010c26064c8d0825d04be257c4b4831b295e01b433982ab065e0cc491c88c7214a0c2411c80ad0f761ee43e387d926a6399c09981c0829f07cc12b41478f122f82097c399213a041a096c7891631004691f8010824b156c31d825910f50466444881d1b2605b46b140fd935e527207dce5d1b1e05d47824097812e1b5a07bc46b0bad025e0c68d9b030635b203dc18f00f62f846128bbb08d6025a03dc789124e01ea05dcbe1184a2c645dd8c170e1e1d6491382ad08d617bc37987f2812f063c3c487091632523c40c8293182d00ae08c86730732041c3c4853b046a2c6a008c0110e9203ec39e942f005601140a481b7015606cc10f814f068208c430f829527ce025ca5c832504b6093405d864f03ba46842ae876321b2041c0c78405050102ee160848d0b1a0b8c86c926b0051025e022819680f71e245f18291177900ae00883bf09ed004603d809701f601149f3942f00220eec07387e3048a0f2405d8149029e06dca5c8425085603dc0158297102d03de4ba89ab0d8e1b3c3a640bb81ee004603d809701f601149f3942f132a00440aa87410e8e040c19a8043017602e41d89315017a0fcc327802b19ea43d205ec2b725ca48841ea841d005900ae32781248023011400883250681004604b807b01f6011407e812f0292053c0db94b90682193ca17872504b2095405e82bd17ca00ac47880110d5226ea07ec07b01f6011409681b301e203f2096c07b012e03ec022942f135e06dca5c849f0c9e4e8c27b90cb128a0edc05e812587e6406c7748e9b202a128c1ef40bd84b2096ca4581dc80f7011404b82f70e2e01ec07b8097008a02f407d81b3024a0bdc38b807b022203f61a0942f04b2088c10440bd812e011417b871700f602f407e81f880f74f9c03d8152817b1c5c17b8097008a02f401480bf01fb42bc9d181a7128a10ea05ec09705ee03ec02293e7285e0d0412c822324d6221c34083b72915025e02280fb012e055498a833505ee50bc05e81b3025a03f4206887a817b011407d8097028e065a04bc0fb008a025c0f881b3036a052409680d900420a7405e4209881a18ea0f8c09701f601144d78197853a2aca04bc09701f601140d98149285e0d041118115081a147c12c85d503a5025e07d8051214650bc02280970baa087c08a855d234501460498050812f03ec02293e70ec624e40b18167121601440db90a325020d0410f8223110e0ec41db825b053a0f5c01591710d4a025c28b897f2342468c3bc81f080a303640d38051017903ee02292b3008a4f9c0cb815505ee0bec081801301f602dc1228945076e4c541a1942f116a02ec18d93e71272193c0ee88930a4e0ac20eed37f2271040e0da8147036d03ee0cb82f70e8e1d040aa8045020606cc09680fd01f63a9c1f1410387c601140cb8147021e0bec17b874102aa50bc0ee83cd215e13dc4a2949d076e47fc634852708e2246c2ac818f167a0f7c25084a502050776a178563020223520cbc0450689054e0a494b902a502fe9f380be832308240c0824a82a7052424682c1070a185a02ec5f11166509c3828be2808b13d40988153038e011417d894505ee0ceca1783370e8e1d243a088a50faa03d498a83bb00ba06940cf8191062a0c4c477866b083906461dd83f30486193c4ec88d5120a0a2c2ae81dd0ec6480202ec7d500ba24e42ae88d480bb0fcc12186ad0c9e276448d911b22c20f7c87a855909461a347ea404580ba0112071c1fd26d9011607183610089040e339878912fa175a071c0e313c5011627a804501c6054c08183390322067421d83b109ed0646111942f01ea0cf2081c19101c6)) (q (ReplayFast.packedGroup 6 0x29e4036c31d00d908d63c68b9883f31e34595408980ba1e248bf805d0f12022419086f10396195c33987930556281c5058ac9179a43242a6846b01be0fe446788cd118e0bac41d8851100221a41a0834509160b1ca318255049a135426c821900f62944874892908922d841e180a107c904962a68542820f0434a6240f3a1621802044c793173501ee3c98c0e80bb01ec044870f0592072c07984df165e30bc5e7875d0bde1bd43fe846b11661b0c40c88072302017426640f38e1e072c3ac80f315d22c8457b86930af217bc37a82a908d622cc36188db100e1dec1998a29020e0c6c76e40f38eb21c3c156832f111a028c94c8c0301e62e02051c0a3039616249f387130d964f5c09285eb048e4c543a2810301b64dfc1228119075e059c8ff9222824b13cc27881f8814716243b18713039617d48f8860f0146179c2a8823481470b24051408b9766090c530407b81120b243c4807b032e4a2a03dc0890f121c3c0458b2300f62be2045c08905921e2426f86f10e1e0c840cb808b0a760574092408b9766022c60241978e26072c2fa858927ce065c2f585e70aa208d412381030e8a036c12283af23fe186c9dd949c848f0d144538752846b072c2f5871323e21d3c23080db0205065e0e5858927ce13cc278819703f31d1c0964197a50213c4051c4f30396028c021834505f64e444ab8013137901ee2a6807a824b084c06b86430d2103ce40880f2811302240e5802b153e2a2c54b8acb157a11ac379875d055615e4383831d0bde01b43618a1b100e041e32484c081130224235802b0f122a82051c7630b1243d40db40898056267c04487891519022637880a30d761c1c5508abf011219cc2a6810d01be12a41fc88cd06be0bac4288a9109164f5c2688f7a81471e245508abf0117153406f8293119902265588a99157e14ec051946280bb192453e402b8e26072c17b917b0fd60a9415188810e9e1d4c366863105c2514402640118056004445f802b0ee20044092801100ba50bc0f182d315e101760158011020e02240cb805d285e078c16981f9176e0b4c0ae847323a215940458b6683f30b4c0ae8473176e07e42b9808b878e022a0fcca9329b228f20cbc089020e0044015819703c60b4c578859d23a20b4c9f4831b14922a6c8a68bb6832f50bc008408980220224092d42f03c60b4c5d040898056004408392550111022e2869169243d0226a49942f24c6078c34182d300ba2bc4044942f1896078a044c473285e078c38082370eb60b4c5da8b67176e1bac15583c718c50176a17828103c50046008808b020e017460e81e30c4e17c4015849117fa1d6c5f084730e021bac0448ab9055210844588a691122474490f94d6811300ac2488be120e62e2490f889110d6065c0ac927080bb252c008c02b011612440ad87112596041c0088be113a22ff45dd9299024a2e2460e8689234a0f1c385837310de21b41d2845f1086225442d84d5082a151475788c5095a1a9c10a93b909c61eec04482790159004604581f9020e00ac248815b0ce600ac38892cb09220044860923f0aca017430f874b0d9a48820fcc02b028f48fc0fc81a924e1041e89b802a80bb041c0a393ed00b9051e0a387a311a248e20a3c4730a0a464432582351525041e5e88b7d17f24a8c91c408b80560fcc123815b01162f8458c8bfd177611cc155815d05a61bdc0f1810715721c3c06b910d032d041e37b810d05a62ff40ae82ab17c211cc4ea89d1059241cc0928b89032e0f1c437886d01ae039442188010936135426c8545099a48544e7408b80560fcc123815b04ce078c886814715fa2c24578810701162b8a0a3c26703c61c4485f910d048e48fc2b282ab028e037c463824b10d209aa0a3cbad028e2922125c2ab118e429412594b503c60574140c2d3175909ae5298a5b149251c451e424b8556231c85288cd296a05745e88bad25c251d434c8bf8848f1674133923f03c5090e1968624832f04940cb414782ba1ad4a5a4125824a2f82015c02b1556051a11ac70f0bad051e015814721660d5484f8be317fe30940ac84730de21d5c59c922115760a9c38782130c82190c8f342138de20c8c3b485d7118e192ca184209878e43f48c841f183e60a0a0cbcbe117fa0fa45c44147832e051c0158011213e42cc192933902b615741f0839907a201bc2ba819f1d9106360b492df127102ce15586f7031900ae059802a83bb14140b9850c832f50bc200418d88e6035c45040f785561bac06bc75d284902ee0ae83e8812311cc902407b8bde19dc2eb405d9546294c8ca8bdc805736e40158be31636017460f80bb01ae2aea02ec02b00ba004403d8abb01ee309203dc71313b60bdc3a787530d9a18c483c82f9034604b2015c05d00f602ec01585650d0e1e240c782130ef62f8458c8c1d069e237446c859b211202441b990dd07e643da03dc05d00220fcc2b2878917c22c64383806d14d21a7403d8213069e166c868829d0122141ca57924f0786181203dc71305ee0bba02ec07b017601745f18b1b1576307c06bc2ad184a2ef44939475119a037a02ec07b01760e8c3ac83f30f122f8458c8c1d05561a1c10980d717761bdc235805d11b615243518b3c81af307455c8a69291e08dc0f98063103622541cd40bb80221c5c17b87530e9e187c36686e5233207b406b8be31636) (ReplayFast.packedGroup 6 0x1542c881cb225e2ca434186990d420b7c37e805080af18aca6686fe80a304c42f387930a4e19cc19087570002015c46380df0ed21acc0318b69014601b40288a5c8147301c53982370411018e5568a9500da2b0202bc32110d2429402b918114ba518c5204057955a518c54a405580220064015d2cf0b22072c8978b290056198435082df0da601e407e852480a308dc19687a1230100ae2c881cb225e2ca42f385eb0cc21a8416f86d30aa214940b39223036e4b0449a4019802200ac028805517ea2c1c5bd867306421e4c5f9805717b205741e3801880af2fbc2f88bf5160e0c843398b7b1756028c377854d15521da438682ad119e073c41d846927ae2d1c22187df17d10156028802b00221e245bc91ad00aa44f40b98bd7160a015c6098587065e295c1338aa680af065c5eb405582e616245f68b05135a2de43ac8ba90396028c553805527ae15440a484690bce116c1dd82450446222c30f88a314ad01565a28675065e2d141e1844300aa295c0e58ba9135a0a748cb82fd05f64c54081812f021a02047308ead26fe3adc1de86ab13750156197823703e10146015801100c6015c61a8b9d141e2cbc385837300da30442c48055186e189c90f8897112a217c4608bcf07fe11ac37484d709561cec0e5811705d606cc0db8051068901b61b9868f0e1617c42398573078e02ec437886d1086225442d8419082a151446284a7095a1a9c222862927721f0427187bb047202b202ac06300ae00ac0088bcf08d61624597875d142a30d40e580a315960c7402a85270a96179c2f48b6309e2116c9eb82450446222c30f88a314f9015659782ad179e11ac3ae870b0be22e7402a86f7113d01561568bcf08d61d7438585f1112a231430f86f7106a1ffc4268007979e424c00380550915015e008802b00c625ec02b8aeb15aa02cc589806d22fd02ce1b9870b0be219cc3ab818680db015c56a870b0be219cc57c80a30a9a11ac2eb8a8c80af015c03685f10e161e4c5e6846b01130aac0e7406d8f2630ca02bc97b00da022402b80b2830f14ec0e4405786e61c2c2f886732516015c0c341cf8eae1bbc2a6922f01bd061e26f8187251602fc2eb854d1765015e13382f70fd6072c8bd87170e160a8c15284131102045c02b874f0aca1b340e7885c839315cca31818b841243744374187956211cc29d85730de216fc91c40b3864219cc9f18c0b0f0a2f22044cb9717061c2c29d8b6d0dde037c155808880db01b405980a3030e153406f88cd09be51d20c3caa10b120c841ac8a4f0de2265c0e5867317860a74a20834511220bec097879f11021da429385e68167162419086730eae072c0518ac517921c3c15686ef0a9a11ac3b488cf119a231c41d88b3214a1934325830902b24b640d98b5d01e2110c1f2816f02ea316a036c3210ce62e5c0518a9916da0ab4377854d28ea0722031c7890056004403181f9002200ac3c4806312f6061c89e823500da0dcc3c680b31819061e008802b0f12018c11a806d06e615e42c481cb0f1a0984821830105022f2a036c78d1861018e4bd806315d22b540368b11030e2a2c2f8870705522bdc2ff82ae830f11cc1b9857905ee099c57b82a114520abc29a854910de117c44a827b1d5d01b62c48ae915aa0dcc2bc87590396028c1308a8b15ee410c23582a90dee342a031c97b00c60c7489e818703160dcc148806d155e02ce1e380bb10de210c44a92cc80db44f40c383730e0e0bdc13392990542161c0368a4d02ba14d4059418b8e0e302405d909d0f4629d446f826720620cbc56141878e0e2e0484e8a4304ce2a5c1568171865e2232031c26b0af209e41b98063039616241308f7f031605c40c3818320c23cac6e78ebb02c64e849b085ea80c709e414883730af216240e580a304c2018c141429186e615e4383832f2062237446c90dd211243da141ca1b153e0a0614e810d232e4c5475d42798e0e028c5618bc7065e11ac81888d9063a0ab437b947284d72e540518a97063a2dac235870704d60ab42f887590dee10843618a43100e001c175829d232d09ae3108b8e84cf072c14e917a84c309841c990750722200c20185ea8147162402ec1cb22f64f9c02b84f309e2221a015c01100ba028c0158b0717b205745bd83c717ea0c84339801980322eaa015c78917ae44f40b98b790d262c140158aa7065e1c243bd819791b221ac8918ba88147028c5fa819704871e4c5f941978056065a051c789160a090c553878d17e20cbc0514243805605ce3c68bf080bb017400840bb8ae602ea0a4c589241d01b689e806d14bd02264638869119a1d5c239853b2309017604482c900ba072c0a4817307fd084e239815d0ae603dc05d417383f21c3c3c682ad065e2e6444690310af20c7460688dd11b2090c2c490d1107642247ba8b5f244e05bc1e18675088605cc1f2414980ba1e248bf805d01121e243c983210592137c0e58673179a43242a682e907f2192453d40bf8e1e11cc29d815d04250226044805d0396099c5658b9d165e424c5e78c370e421d743fe82ab0e021cb4608858919de29f405f8819107252d40ac92d903662d8c858854b078619d422183e5298a05bc62d40bf8b1221444008435099a149c17593d51e62179c0a480be84cf022402e81f90e0e022402e82350af2091c677824b8f1a2b1a123c78d0487)))) (q (q (q (ReplayFast.packedGroup 6 0x2260088007003201442c78001004e17ac31e808901162fd461b8c11179e02ee380872c8113022494089731eee40740c18eb4811309644b990470d5e3f7a03cc4fb07622bcc9b293e080af06cc858811880774f8404493b50409009e2c780ed0d36163c01792d5111e1d4406f40078002004400c8051000e072c01381870b1e48442f580790c7a4a0401d898f0d52462201dd37f0c2600ea013c58f0d364bb407683d30bea10cc490937f070a02e40838027030e1d8c2f592ef26c2055405d842c800f00440e5801100320144000800722f1008661b86271869001e2c7800702e205242c785e90b1e001c293802102a606d4940937f00ae02fe3bc81d2804318f403c81590c264a94010805701171e3418040578eba2fd461b8c35179e17c402a4021885a02444de831b132a0f4c3b1829513561a0c11b830710361fd4881827f03da02ac9f083b10875001e1e980ed0d361c849fb92ed086604840aa80b9070a0b94083400180220064028858f000e04bc22b845100022d342b0805d030e022c15680bf02fa08dc8ab81f3163a178c279805701e60444013802104163c547a4816f01523692079c87b0c760c6c9bf93db05b1015e9da841f2196082c12b40018022072c0288011003204bc079818708a210fc39280070002163c08185e70a4e062c3a98f7b0c3e49e41a081590eba0c6c07e8a7d14ae293450d8a7500ae11ac15688190dee48ca07ec31b02b208dc18388191002214440d887d112a0aac99c80fd232a2fb461a89f716b62f1c387846b0d0e043403689cf099a0ddc0a7933d18e208640a194c281fb2b0c54f8aa70be2455c07e418b85d6016447f892313f20c7437f4187a28e09ba0a7cb5b0cea1ac2081c58f0bbe13cc9b4814f04460bec0098102829f177c29084f32196114420f858f08aa115c3b0814f0cf608f40c3414f91fe248c4c989f912c2152c0a7418788ae13cc22a87610bbe4da4370858f0cf608b448a417d97da30d44468c08807710ec01d81b0825f00440e5812e82e3163c2f0852127aa0674579843a82a706d40d990b10532046202bc59300ad04be00c8011025e0bec2c785eb09e2202c076812c825f004400c858f0bd6202c02e80ed110202dc08541258d360dfc3189466821706dc49a81b4820f24b443140e38e2618cc07140078d361c4c30e858f0396017402180f708ae114422a8245169a158404585e7017e2454279863326da519c3a681ed084a1b9408a83410636460440c88511002041c5fa928b000d041e8c0881b0fea08dc19685610d2a1c2413e82d9022e06c4309898481ef163c0e5869b0e2618742fa85e90bd6158427883c90ea2223c1228881070a18cc1b4874d0d8e0d044b687308087072c34d87130c3a17d43b183d301ee115c22a82450176010a07bc3d303961a6c389861d0b1e10e42f58433016e22042788385048a18cc111936d03f6054a06fc37f07da04ba048c06314f900be017810b0f1a05745fa8b630e0211cc04887fd01ed02fe1568a7d14ae05c452f408b954e2b2c50d8aaf0662022a017cbf1186e29e40178c0d0602022e0ae884680a3004400c800300a1022609081c5036501463c48089002200640288b0706462be437786730a9a1da4466846b151a1c3c3ab84df0e062c8a028c32100a22aa45d5854d01be231c85291810d462962028c6a30642041c028808b0ce602fa028c1cb024a484402841258e1e0ab40928a4f08d6073c2f78a70824b153c33982e880a3014451c41078642287455082370a9a037c46390a5020e2ac40ae84df0611041e0e5810724222a42083caa10ce611ac254835f157d010e34d87130c3a072c2c783410686016417e8747020613c402140bb93560d12044c01900220224079878922fd022608380bb0f261e245f98bcd186611ac2f8870b011102ee08380110032163c3c481cb0e4202ec3c98bf3179a153406f817d119a2144092417d86421e4c0fa8a7b0556231c85294b4824b05640ae817d181e04945d9417d83660484950847b0d361c849f392a1036a1b8423e80b9016e07fc016412f816e02e4390838506fe12344c381fd0101041e00c80f3002103f6235806c81e7163c02e40bb928e0802059c3c708e61c1c818846311b221ac28681dd02b205e40be8e6101e6364a056c6bd0d6e1afc06b850a81470d7c3d888550ea901b63ae82ab0dee4a5a031c78d14f1015e9138a1a80ab0aac0834051967e20c4a698a9080571e345204019802200642c88051005601545828ae916221a2409884730ae60f1c02b8a29239e482c37e871115aa2cac1b9921f1122225c435913510be143420c84ad02b202ac08b81b880af0f1c2b986890b22482c5938ad515160dcc0f98eaf1122225c435913523221054293841a80ab00aca0f8591259e482c593805517e22f5c52b8bed00ae2a9a02ac50900aa018c03680a30e02487c448889910d642243d2880d01762abc0f982d681473024561815d0176207c442406d940230340368c3080c72e645c08b95152e015e0ae94d880ab297c52188fb00da29d2028c0110032014402a92cf0f262c0a02ad2cf164e1644905941f0642072c3c98a5517d6015c552405180220064028802b259e507c2c8920b0a12072c9058ad50e1617c43ab81310ce6179c293805506e61e4c58785730316464202ac79315cd01460088019259e) (ReplayFast.packedGroup 6 0x1540008011011226b414b850100ba05ca044c05500c6000400880890122140489e81cb011602ca048c501123d0226383805508e6018c280800100220224231808ba4422ce436f808b00ba0244199824a811723fc1998922811325e4280829700ba08d2031c00100c60216008807983964f32031c055000200443c48063048626cc0a6850100bb072c192805d087a4b9415b86a505cd018e29d875b08e6018ca3187a300db23440fa40638ce648e44668b3915321c3c1548703172101760e58325213e0d041a18165021e0a94054856103250156000801100aa072c9e6805118222f5c3838b81236a297c59c8aaf06660aa481888db25321c0c6014055800200443c4805117661d9c59c8bd915621c3c94580550ce6175a02ac5ef180901462c4818c80871bac8498bcf0ece135c072403b854a2022015c325167247bc1bd92e704ca0a8c9df82030c31009e9bf861300ea042a000c0070ee2004400080070056009c5838759285e2bb40868b030b1e072c92f832b23ae1b14366924d159e2bfc0218afb0bde14c4541846d097e2132013c58f039650bc351925f065644148eb86c50d9a4934293803b0086014402a805d08e6018c26b91cb164628943438333004d018e3c68af880bb2a0454387f7151901563c68ada80a32cb457a8ad710661a1c01340438d46072c2c7919f039a0d041a18115110e0bcc22a85eb076250dc21d861701724dfc19390bd02d500ee5878ad115de4fd4585402b800e1dc400380010022010c2c781cb23ae00ac01d853508da50bc0ae86a3063a0aac028872d0e021c9c39483ca80a32d848968a7a8077163c0e591d7285e0574351925f0dca1e3401d8b432826295201dc53508da0574383803b1141010e015850100a2163c0e591d70d46293c59f82370d160c7433a804280a30574343878d285e1a8c8828527153a292c19887ce80570144a1792af005501468828051255e149ca17875d0d4601746078c050bde015202ec46b0e0e1e3452e8c01063a0cc42f7806c805700ac5ec4051a85e0d8c2c7855307a619fc55a40078002004400380510b22482c56a8b27283e2f4c09892cf00ba1d6c031846d0a6a02140448b03144201e454140898e160dcc2b99191074a21bc26b8895144e155c54440858b22482c56a8b27283e2b9c50f8a7f00f3189c374842080c72bb456e8af50ae6487c1e3838f112210fc43594650bc901762c8920b15aa507c5708afb161e0dcc90f870b0c4e225c44a885f11822bbc23586e909ae12ac39d811705d6072c559834480a3001c0008011285e01745758b2d160e2be437484d700a22c4c1e385730a6a0434072405d80220004003942f00ba22743c68ae715ea2b5c29a867f0656119c58f405d800e0044000942f0f1a01445874007800200442fe8001000e004201dc31d05561bdc06b402f979a2ecc5b6831d007500ae3c68bd4800f23ac00340198a6a032a003c89d00a250bc003801914b229ec53080bb149d006602e8019005e018ca02886f107600ac22187df0f1a29b2031c78d14b900be3c68a4a80331e3451a40078cfa006418e82370eba001c33a802f00c6152c5c18bd9181e028c602402f96da2ecc1e1815d005d001e5b08007168d006618e8331046e01e433a801902f624443c689b717aa4964383903108d61acc35f91b6803305741e2853900324f4203cc079010a05743c68535066208dc423853316ed02163c68b4a80f31e3459d40439766010c5e1406382ba0ee202ec05d0a72152c523405d946214d451740518b12154c0e5942f0c6d010e2f785d880771c04109402f8a72176400cc6b30159001e3808b3504262d3a000c0110032000c00c86a300a200040088019165e28a40038b05005e2bdc0fc8ad50be2072c582846b0d2a1c1c3ac858f00ba2a2c9088333162215d43bd945d11b100be2288af70d2a1c1c4a1858f0bea1a6c3a892d5111e0dbc06f8a8b12420ccc58880f70aea2cac88891ea800f2cbc0fc8b2f14522c1457b858f00ba2a2c0038ad503e611ac383875912e217c4a2e8890800f2bdc56c8b050d2a001c5458333004e2c4402181f8804f1c1c2ba91d4800f163c02e81f88003004400080030031000600c86a3002200640288001000e1144013802f08a20ffc1f386751b8a018c0c3843f0b1e072c03c8521083e1e342f38bf11406280456392810076064a03cc3ff00c611441f386751b8a061c21f85df0f1a2fc45018a01158e1c3c01d846b00c6091c18e810d00da33f4632849901e2321a01dc2ad08d61c3c2a5831b2302206c40c810d05261bdc036883b10a2200404282c309160b1c32585f307420bb40a181e707ca1f9405087a8804f0064008800708a20004028802f0022072c00880190002163c013864526d1009e00880190002001c22a84570b1e4f9c1f683450682009c88e845104b2140402884090bbe00ec048833117ea30dc5b18bcf0042135c8058dd9201a3e3c2bf80a110ea1f6415f403b88aa115c2c793e707da0d141a080270636054c0ac8091046e0c1c40d87f500761a54a07403b88aa115c2c793e707da0d1414a827f0156428c096402787a61d8c2fa869b1355001e0008051000e009c09f818707fe05740318dc50d2a14d43e78172804f00440e5801100320144000858f0bd613ec00385e90ac2009c03c888f0112101c1db803b276d)) (q (ReplayFast.packedGroup 6 0x2a69278221051502960c882ba81474cb403940638e46018a044c4250111004639187f100c61b8400840a1928a133a048c08d00e5022e323826880cf353c0338dfe810b02147fa82111f99021610a821d1f5d01ee046816b003a01ca01ec03d1ec901ce9da88fd024e05aa037c4ef09da0202034c6311371019e0c08dea80c704ac94387f080ab01a403382fe80a305048a8402383aa008a021c10d282e130201ecea1030236ea00ac191002900ee7dc901904f63872017c08d062205aa015c11502264a0408f4011899e00369158944800f1574a198dbd02ea3c82000c03d005600045558006800300f4a17800d000200ac017879917aa2ddc4d389a3174e1d6c2b485290dee043423684dd234a1384436887310021f5c00888bf226e2c0c5f5831d0556057426689cf292248cc90a402f8a5e15045cf400d807a52f400687990023000401e942f0f222fca006c03d0056004401d8006800300f40008043005e021489b88bf285e15b43448447297a018c3ae831d055601441e3808b001a21b441f8851082a10441b98bc480a3301c3858072805f00f4a178043000200ac028802f0f222aac03780a2805f16a42d3942f09ea15b426d87011a761e3c55580a3055601ec0174051807a50bc00085a909ea010c2b6802b010a111c3c88aab074e2f34596854108220c74428887f0ba606ec048855500a20152048c5a908ba0cac7b140858f32000203dc4d31a6e0bc2031caf500c62c3a039cbaf180e17c41784043807a010c89b88bf285e0004015879916d22b9c5c9875d05560282036cec31f1606046eb4051a672044c23e9094808700ac01e8001285e1e4424b403d807a00ac021805100da0244039879917e101ce91f90c10b3a295c5eb8073160a0aac18e815d2536207ca5a4073a26e2fb42f8923f0b3a2f5c0398565028e2a9c154870d175217fc8d2406d80861e5c5bc4051807a00ac0218051012244dc03683c7011621bc42180850ada1e64344844700f502169708683008601b4045886d10a210444378843078e44dc2b68447082a0dcc5e3406da26e010c04280430ada1e64618806d1795021689b856d0e224ea4604870b06e602145d8407b882a0dcc6184051807a00ac0218091226e2e542f8870b00f62ba43ae82ab00a101ee2488b810eb6010c89b8b950e1617c43cc8b99028e2a5c1548050807b00f4015890900850036297800c807b00f4015807a80a30bc45b5403d8056010c028803c81472be4589806389a614a2028c02b01222e740318043088e15b459787fd0e4a16a44938bcf081e11ac37b84110e56214c42b8851100e21fc26685d3043206fc0de8c2f179e11ac2238a13141e17bc028870f21d20dc41ae862d075502862f8870b05e1024601587970085018e015807b00c5022e297919081130ebc232407b8f22010a036c70b06e60212031c02b008600f4015806d173a010c859806318224644436885100f501b601580430a8e0294208885500d90216208884f215500ae3b8802a80e716a40a54055979a43242a08ec2805700043c88055005600042d48db9091e44142aa805d0f3201ba02ec5a91b722aac02e406f981e2f34295917d0821015601580010f2200042d48db924be1b2c882855b25424ce402a84f506560f043cc8039165a0c74750405580aa05a495c405d8f322cb202ac23f02d24aec19486e1062d00ae0158791000100f63cb8bf4805750bc000848f000200f402a86a3029a017403782f70fd61c5c34d812501c60b148bd8341025a0954126945114a21b6c159802a80bb1ff426f879700c62cbc608815d165e09bc31c8c1080ab0154247800080ab00f402a806f0001015602e869b024a1c4c30e80550b3600042d4840b0ac64ce49358085072e42bc4ee861300e6468a042c6cb038e22941c5405d8b360f4c00085a925721494369847b00ba01be4be8797179e30d4235870b00a10176340859b07a61d8c34d90d90c3a090411e810680ab1a040b381630b360f4c3b1869b21b208f433d892d0a2a0e141eb83f1086501465978bcf0eba0aac028403da5a200f2028c6f7110500f600090b3007a01540318051213e0564992886d10a2021201ed0b30d46427c9108b39064a4b9402e86cd0daa12540b2800100c616a4044848f0ace16147dc90351206067c0378341068602f417e82a5007902263cb8c10810b0c8c03dc411179d018e2a3852f1821017636a869b0c3a47bc1c2839c80ab0c8c5fa40518646304201dc58903c9009e7468ff7030a3d62001c0031d2a3d7c0c08db6800720140c281891abd00060018aab0001008605f81188007008400880030085008600880430002017459c80210b1e072c9f38055213e0c9401d8165068217ac2f3810f26ae025c3bc842c80432ce43518acb00aa30dc3758bf500a2304423991b514fa009c01084211869009e02a81cb0b1e009a02ec00116720044000805d0f12090c028878900f611cc29d875703ea1e4c4668ac90e1e0aa43818c2c80bb0044000804300ab163c0e593e7064a0d041a18059054a13c448c403ba13e0c940b2803b06820d0c05e891880570f544d54027a7ce1a6c2fa889b213e488459c80270daa0ad4015839c8087004400080430b2243e40eb830d2441010e000808500c60154000801101122fd45ce8573078e28540a6850100ba010c61b408980c6) (ReplayFast.packedGroup 6 0x640cf810f0002162c2d1813f065601041a140198006006417b8022804b1b84474810b2225008e0128003003200042c585a306760cdc1798023007e36e2011c0190002000c012858b06760cdc0e3931502520bcc0d285970b4636e4882925f0ab61b2c366806b01360fec88982c5004600b41bc8198804b000400c812b0b42000c17b81af004204ec195808706850066000858b0b46000c0128151034a0cdc84f81c7020a008402d942f01ea002c019939907c2054c0578019205e015c814405d91ea23fa019c0010006162c012805b285e071c84f8021001603d419b82fb067606942d183e102a601bc7eb9037043a00ca02dc025000600042c58021067605442d085a305fe01fc11981e900bd011601c891a804b00040018025262a16842c5859706564414a1783270ab60fdc02288e5045e0a7417f934d024606ba022c2330c7e01f417f40258002017425c81ad2162048c02585a10b16165c2d18003213e0094092800b00ea056c19a804504c6081c129805b0e8a07bc034839f0c9d016e000805d2162162c2cb8003024a056c005833500b63c0a012d09f000201740d681230b16165c2d18565000603fc79d82ff05460a2c012800b05160654090405d8002168400181af004204fc02e8335010f0a749a6832680bb0bf42cb858b035e1e9c005807502b63c0c06a805b015e051202dc6ab1315015e2e5864e809b06fc0de879c80434c5400140199d363c7c0bc90188023131c027860d047e004436080de8023131c0278100800700049ee812f0006072c0e181c706720084a178019267e0044020d42f053a2aac06380390f321e44419805d063a3a6a00cc021285e04bc0018339039600049ee85970b42067c09a86cd0fe20c4c06387910f320a7402e8c0f17362f3453d8833063a08dc00c4021825e000c0e381c3039600049ee8db900420f84151806f116e21243a94021800600040e593dd1b7203d499f8725025e0ce40e381c30926165c2d0819f034a068c2ae80a90042427c0a9402181de3bac70e90191e42038c11892fb059a0474043884920521f2481287bd166d000e0458021000604bc1a093e701ce000402084eb09ce04b2020c04d0bcd0086000812f0006039c0ac802109ce13ac9f3888680434f7440785eb0bce016c05680fb0e6e4f9ca2281b500ae0084487875315920b2c02088f1050e092441940e7811600040738005068103c615182a50212221a073c00127ba36e4097800302b23cf445b8753101e012c1d9888680eb002c31d400380024f7403a93390682087c19581a90b16165c249939b1b72056c00187250e2a001412f87531ef623dc471851904ad01d603a808b86560d0203ac0010b16165c2ae812f068201d412c863a80eb42c408a81af00ea0a74089406380524f9c99681b7098e01cc21283af01e101360e593e726724f742f5880f01ce018c3b2891d061a0c3c242816102ca1584228845907d60fd440a804d053e19b411481e10d4a1c7c49292e880c74ce440781cb27ce17ac487875300c60964096829d049a096c12a8459075e0ed42b090e30df611d40b1816716a6022c1eb416983360c4a084c3dd0c0502e614e80b9110d003606b800d021105760b49114811302240614159a1624ce40d9412f825e0cac19f4135a38a1db43b7855b0cb24242097c345038e070c0e5800127ba04d419f8159000a04bc45b875301ea066c0d088490192089c1ec41538ffa1e441f94135868a0cfc0d181a5039600040a9828b02b2001409a85190ea505661a281cb0285054e1a2833f034606940cf800103964f7400580f51b72001409a87530a320e22041d2f5010502b60568622829f3bfc0c28e40829b246c45585588297084413a84b103ee1fb43fc41498f261e341ff405b87ee4d5c02d8560828f26a44c4414381d2000209fc0010277162c07441358e2a3dec265413187ba01ba097c0051e79044e8588113156e4782092c00b10f50486092812114f104963c7879514f904863c58a7a804b193c012411f86ea031a08cc5bd0b6a188a08bc0c3018d00960f194bb0fa209440128858822326c42644101a54e0402085c1db2909041e890901880e301c42b58a5b0aee29aa081c2250901040626480d70dc22402015c715005503fe142830a81fb424407bc0ff02fd038e09d80e281e704ac0d740f18e3e0e32076c39d11f1039679b8f41041e3ce2028c7150e4a45dc330866b2956165c46190e508ea124ca5684c9098a0b740d380d3051e04041a4864f207641247b983a100a1038e09a8e3a81c348ac9a490f3115d031674481811b5d02e61be83810d4902ae70180b91f1d01060558d8a80673a8c7eb90191c3a40bc81b8f21006604f402080c504ee4d7c1d4922c802304ac00840df833600bc26440d78d8a1b2c26440a99ffa3a540bb8f1c810708ec054826880d303841de806905a21a9404140cb819625ca004c06d1292097c12e800904ad03361ce92208113036c0d380888197153458a402f8dc211e401740bf824e12f42598571287d022604484c6817b04ac0db40a3a7ce04ac39180a2817706dc0da8127287d02ce0da812727ce078407c88e906a2130c0594077819a185403b40b980824e92059d3e70516078407c8907124a0d3447640ad815a35a40b78e50815b06040b68d82815702ac6ad816f1c8902ae0c0816d1af1))) (q (q (ReplayFast.packedGroup 6 0x1548198613003f470c37d8343017e06da00ec003002a00040048019262a03cc9cc88e48033055411788af02561c8c59c81b3036e4cb406c894521e64ef4267401781c2157200ac0090006000401885eb0bce007c38a82fd285e0bec010804b00b2205400a943d075e4b1c2b040158002002401885eb003e000c2f382fd285e0bec010804b00b23c9440a801d034e049c17b87150e4a16a408780190926030400a8745077a48342b0876308ea0634029944b12d64bcc15c81d9071a07443038035006e005c09c814100ce052c73c40178322029400b8211042e3e5a01bc037018224340728039007651a409e8de10296396201dc06702963d1a01ccf45029637ea01ac01d0002002401885eb0bce007c00182fd285e0bec010804b102a043c02c80150ac2063400c82f7024e3c9438a87452896057c33781a7010607649798501077a483401b861f01821c94293843f0b524f742498775007200ec33e86b1115220dc01a826d22de1de404a844103bd00d64868f4f01ca51a200ac01d0002002401885eb0bce007c00182fd285e0bec0108019034e0304025881505ee1c942d4810f092615841b68501006e00d43559189007a005424081d5007e07043ec8875008241bc3bc857c8083005c8b782771c4d00fe7c78f7d1e7e0e8410b80aa807b00f409c81411d8d00f67c7813d1cd5005600a8037018200f40528017010900f67c790d71efa0e8405540358eea00d401c83a9007645442728f5910c21de49b8403b827a050472d4021898e2fdc02788150ac1007e0108009000200740d384c7006217ac049801f01b610941d78461238601e403140239f2a39ac3bc90c8804300240018001004600841178595036d0086010803386560d0a010c0030002002401180550062179c2f5801d27ba00840918f3b05fe08bc115834300661d940c68165090a0c3c186856107e20fd41f580b2807303147aa40359b6a3a3c0c08f5a8067000c0108f3b003a0004004802302460bfc117828b2066015401885eb015e043c9ee8019029220cc01d403180060074087800127ba006400480310092069c06b84c700661c5417e942f05f619c4264874b005a02043f7847508ee468c8d080b7016a259c0ad84fd00e209cc12b40338002002400e803127ba0224063403180060074087800127ba0064004849300661c94a178035066a03040188375234646844b38779124e2ef412e806d021a09dc7338141002d00c601a801d02ba00cca178563000600d419a803305f60064464801d0002002408781b70046020c09393dd0d0201943b1847502be00c401c864f007746243558774807300740008003001200640878033004600d419a942f01064f7401d8609007100ee14d87970f22331c0c7403986063acc0c08f74806b00740008003001200640878033285e008c9ee842d03260d0c04b8035031a157201ac779285e1ff401e85b5084500ce00080090006007408793dd003200cc1ba91a323421de46104033800600040048023003a043c00c802102460bfc119822f137a0d2c00180010012008c010812305fe08cc1158019003a043c11789bd07e20d0c03f81272066015419282cf013e23a41eb80f907061192010c009036d007600080190012000c00e8049004217ac06d831f064e0cd432881b3024602bc3558146804300640008009004200aca178074804300640048003000200840e980ad0232078c0d987330256048c90b81468043002418f4019801200642f585e727420fdc9bf81b48033002400180010032012406a8021034e035c0198671048900ce9ee811f27ba4e8408b402180320354024800127ba008404e800900060bac84f80fd006650bc17b800b024a056c1ba88650636081c3bc84df177a0dac021403380324dfc00093dd001200cc1fb811e806700049ee8009022d007600481b480330024001800100321c5417e8035006606d404693a1083e230c039801d287d00d60c6909f047e0c9401793e7019a0d0c47b8379110d00ce00c942f00024f740048033036a02ec4618051054a184a019c019285e0024061800305f60bf4000871527ba008424980c9005a012c09383cf012202642808763258e00cc12c80d30ac6029c424847112a6246c09c81c10fb221d41e8857c80670d0c05c824e805b1c540884023967203cca5680a28033000c0008009008e0dd406193a107ee03cc1a540178b9e454403082ba8013005c00c81ab0352067c001810f0002162c2cb82f7285e0bec011855d02b6064c8d08335000a03044b38009064a4ed4240400984be002416a82568047005c00182fd285e000438a8019033e162c2cb85a300460c949728161047e48841a1802f0d9a1b7c15286130aba0f8407682e710ce221c20183652355008e00b8003285e0bdc00080190356067c087858b0b2e168c9da855d02b6008c19a810307b1008ea178105020e055c327815300760a6a00bc0190356067c000858b0b2e000c011872316720bcc17a93b5005a04fc92f832b03d61b2c366806b068638c400b9113110e4fe41c091f311ed00b600085970032008c59c93b50052000c17a82f3035606a40cf810f0b16168c249808d287e007407582db027e1d7c92e9105065607ac29393a10ab60fbc1a18035049e221c05c8289072a24ec063803912b6174471e8e711d82086c02640238006) (ReplayFast.packedGroup 5 0x3c07a93dd0e2a0bac9d984c9000f066c0a98006801f00040048005001a50bc0e581c700060bec00583370e2a05440098011047e427c007819b005e0282009d17707ba03da008c00100120014006942f0396071c00182fb001603d417b833b066e4f7438a815100224e6403d92df015e054c81486af1fad00460008009000a0034a1781cb038e000c17d800b01ea0cec19b93dd02a63f5c35590368017002c2ae819b026200b2006c003000a05440048001066e072c0e3801300221dbc00a812b0019004e00281c70396000c19b815100120004009801502561c8c00694b7238a11d42ad4013800a072c0018001002a005c0094015800a000c00a81511d8a0bfa00ac015220a004200ac0050006072c06e81510012000400880150256003492f4015800a0044001833b066e054417f822b002a4e3c0479108802b00049ee80050396000c063815105fe08cc98a833b07ee0112009d4ad0ab900460008005039603a2007c0110336427a002c0010006002400a8005285e006401940058002005400784ed00061d1c2748005001200ac38a8155003a064c00993e712c50076007800300020024015801509d2001409284ed02aa15740c680f10027000400a800f09d200141a1400f8006005400480010032050c98a801d001e17a445c89c50006007400a81550012000400c8143001e17a400982f311724c549ee937f08a24d3403c801f034e3c0c0a486ab131624fc010401f8002000c00480150286007400785e926fe11449a6807904e24c540aa801305e622e410685a927ba052400f86ab0042033c0a78133057500860118f76803f00049ee80030012005400c8143003a003c2f4937f08a24d3403c815500260bcc24985a9262a08948e188b902920d0c414823b051a197c37d81b3287e02c437e80eb06363db41758027003e105c08d87cd104200843bc84df0afa25f43bb8bcc80433f7c0658fdc803f3b8c71b81851da1003e00e80490002005400180090032050c273800f004204ac1f681b3265a02dc00f80250ac243cc3f38077070d009659c87230256470c3408029004a04dc16d401f8002000c00480150032003c00f81428043003c00a800100060024010400f802a000400180090032050c2ef801d262a139c2d481550926255c9bf823304560f6c1fd88e512a6246c0d38139029a1f2c3e287c30fd220943ec81c1019e03444b2800f1f35007600180150002002400c9315017a4e6400e89c5003a000c00a8001001202f4010c01902864e6400fd3150bbe26f200ec003002a000400480bd0032050c02a801d0bd206d400f841e803b00540008003001200640a185df003a)) (q (ReplayFast.packedGroup 2 0x3e17d81c7066e1c540a8800f0e8a212426390e30096066c4738318802313b4037884b00920654145805c801f1c549d9874b09921b340b440078006001419b800100120034a1781cb038e0bec00780f527ba054417580130022212400384c6802713b400d806e8023000c002833700020024006942f0396) (ReplayFast.packedGroup 1 0x10012003438a8003000a05449ee942f0396071c19d82fb01ea002c008800f000e11d4872819b0991))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27683 : (runProg 6 (evenMask 217) (s27683,get4 s27683 0) p27683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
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
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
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
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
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
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7699 u95 95),(R u1 Z5 1)⟩,⟨Z961,Z4721,Z961,Z961⟩,⟨Z1973,(R Z5825 u114 114),Z1973,Z1973⟩,⟨Z2583,Z6942,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z174 68),Z3763,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,(R Z5421 u106 106),Z1154,Z1154⟩,⟨Z2148,Z6170,Z2148,Z2148⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7109 u95 95),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4250,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,Z5554,Z1450,Z1450⟩,⟨Z2295,Z6554,Z2295,Z2295⟩,⟨(R u57 Z3002 57),Z7294,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4558 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1799,Z5730,Z1799,Z1799⟩,⟨(R Z2426 u15 15),(R Z6770 u95 95),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7472,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7744,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5226,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2008,Z5850,Z2008,Z2008⟩,⟨(R u56 Z2667 56),(R Z7005 u95 95),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u14 Z243 14),Z3806,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u96 Z1216 96),(R Z5472 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2202,Z6274,Z2202,Z2202⟩,⟨(R u117 Z2847 117),Z7132,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z525 79),Z4362,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u14 Z1510 14),(R Z5575 u114 114),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2345,Z6634,Z2345,Z2345⟩,⟨(R u121 Z3040 121),Z7358,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4596,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1833 4),(R Z5754 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u79 Z2445 79),Z6806,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3335,Z7518,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,(R Z7778 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5265,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2032,Z6002,Z2032,Z2032⟩,⟨(R u53 Z2722 53),Z7051,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3862,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1308 26),Z5500,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2233,Z6342,Z2233,Z2233⟩,⟨(R u57 Z2928 57),Z7161,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4414,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5673,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u14 Z2361 14),Z6694,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3088,Z7411,Z3088,Z3088⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4645,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1871,(R (R Z5776 u106 106) u114 114),Z1871,Z1871⟩,⟨(R u64 Z2466 64),(R Z6848 u95 95),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3390,Z7606,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,Z7827,(R u4 Z157 4)⟩,⟨(R u86 Z1120 86),Z5291,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2079 u120 120),Z6124,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2744 117),(R Z7073 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3886,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1389 u95 95),Z5534,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2255,Z6470,Z2255,Z2255⟩,⟨(R u121 Z2944 121),Z7232,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4508,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1734,Z5706,Z1734,Z1734⟩,⟨(R (R Z2399 u78 78) u106 106),Z6738,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7444 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,(R Z4681 u114 114),Z859,Z859⟩,⟨Z1945,Z5800,Z1945,Z1945⟩,⟨Z2493,Z6886,Z2493,Z2493⟩,⟨Z3475,Z7660,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,Z7721,(R u1 Z13 1)⟩,⟨Z968,Z4726,Z968,Z968⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨Z2634,Z6967,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z187 1),Z3780,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1162,Z5428,Z1162,Z1162⟩,⟨Z2157,Z6202,Z2157,Z2157⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7113,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4329 u106 106),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1472,Z5559,Z1472,Z1472⟩,⟨Z2319,(R Z6582 u95 95),Z2319,Z2319⟩,⟨(R u57 Z3012 57),(R Z7298 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4570 u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1808,Z5736,Z1808,Z1808⟩,⟨(R u79 Z2431 79),Z6777,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7477,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7755,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z5233,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,(R Z5856 u114 114),Z2012,Z2012⟩,⟨(R u56 Z2673 56),Z7018,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R Z276 u78 78),Z3827,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5480,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2212,Z6286,Z2212,Z2212⟩,⟨(R u64 (R u56 Z2876 56) 64),(R Z7137 u95 95),(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨Z535,Z4378,Z535,Z535⟩,⟨(R u86 Z1535 86),Z5580,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2349,Z6654,Z2349,Z2349⟩,⟨(R u64 Z3058 64),Z7375,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4613,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1838 4),(R Z5759 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2454,Z6821,Z2454,Z2454⟩,⟨Z3351,Z7553,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R Z7787 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5270 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2040 56),Z6022,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u53 Z2729 53),Z7057,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1341,Z5507,Z1341,Z1341⟩,⟨Z2238,Z6370,Z2238,Z2238⟩,⟨(R u121 Z2932 121),Z7167,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4474 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z5680,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2365,Z6719,Z2365,Z2365⟩,⟨Z3098,Z7419,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z793 79),Z4653,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u117 Z1900 117),(R Z5782 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u64 Z2470 64),(R Z6853 u95 95),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3427,Z7619,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7838,(R u68 Z162 68)⟩,⟨(R u86 Z1125 86),Z5296,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2083,(R Z6133 u95 95),Z2083,Z2083⟩,⟨(R u117 Z2749 117),Z7079,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z384,Z4206,Z384,Z384⟩,⟨(R Z1393 u95 95),Z5540,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2274,Z6502,Z2274,Z2274⟩,⟨(R u57 Z2949 57),(R Z7248 u95 95),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4520,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5714 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2403,Z6743,Z2403,Z2403⟩,⟨Z3183,Z7450,Z3183,Z3183⟩⟩,⟨⟨(R u86 Z891 86),(R Z4689 u114 114),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1950,(R Z5806 u114 114),Z1950,Z1950⟩,⟨(R Z2504 u128 128),Z6895,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7728,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4730,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨Z2646,Z6978,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z208 65),Z3786,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1180 u95 95),Z5453,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2162,Z6218,Z2162,Z2162⟩,⟨(R u53 Z2819 53),Z7118,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4337,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1495 u95 95),Z5564,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2323,(R Z6594 u95 95),Z2323,Z2323⟩,⟨(R u121 Z3026 121),Z7304,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4582 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1816,(R Z5742 u114 114),Z1816,Z1816⟩,⟨(R u79 Z2437 79),Z6783,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7483,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,Z7760,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5250,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2021,Z5866,Z2021,Z2021⟩,⟨Z2700,Z7028,Z2700,Z2700⟩⟩,⟨⟨Z304,Z3835,Z304,Z304⟩,⟨(R u121 Z1276 121),Z5487,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z6310,Z2217,Z2217⟩,⟨(R u56 Z2882 56),(R Z7141 u95 95),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u4 Z548 4),Z4393,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,Z5656,Z1568,Z1568⟩,⟨Z2353,Z6668,Z2353,Z2353⟩,⟨(R u64 Z3064 64),Z7390,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u79 Z753 79),Z4618,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1853 68),(R Z5766 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2458,Z6825,Z2458,Z2458⟩,⟨Z3359,Z7574,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3710,(R Z7792 u95 95),(R u4 Z147 4)⟩,⟨(R u86 Z1107 86),Z5277,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2058,Z6078,Z2058,Z2058⟩,⟨(R u53 Z2736 53),Z7063,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3878,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1352,Z5524,Z1352,Z1352⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R u121 Z2936 121),Z7190,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4485,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1706,(R Z5687 u114 114),Z1706,Z1706⟩,⟨Z2376,Z6727,Z2376,Z2376⟩,⟨Z3102,Z7427,Z3102,Z3102⟩⟩,⟨⟨Z811,Z4665,Z811,Z811⟩,⟨(R u117 Z1909 117),Z5789,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u64 Z2474 64),Z6867,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3446,Z7637,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,Z7849,(R u68 Z166 68)⟩,⟨Z1129,(R Z5302 u114 114),Z1129,Z1129⟩,⟨(R u57 Z2093 57),Z6149,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7089,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4221,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),(R Z5544 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2285,Z6526,Z2285,Z2285⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7261 u95 95),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4541,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1770,Z5718,Z1770,Z1770⟩,⟨Z2409,Z6752,Z2409,Z2409⟩,⟨(R Z3208 u128 128),(R Z7456 u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z926,Z4698,Z926,Z926⟩,⟨Z1961,Z5814,Z1961,Z1961⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6910,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,Z7675,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7737 u95 95),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z5219,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2003,(R Z5842 u114 114),Z2003,Z2003⟩,⟨Z2661,Z6990,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z219 65),Z3792,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u56 Z1192 56),Z5463,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2196,Z6246,Z2196,Z2196⟩,⟨(R u117 Z2843 117),Z7126,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4350,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1499 u95 95),Z5570,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2334,Z6614,Z2334,Z2334⟩,⟨(R u121 Z3036 121),Z7339,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4589,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u4 Z1825 4),Z5750,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2441,Z6789,Z2441,Z2441⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7499,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,Z7766,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),Z5257,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2027,Z5958,Z2027,Z2027⟩,⟨(R (R Z2715 u114 114) u120 120),Z7042,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z322 79),Z3841,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1282 u90 90),Z5492,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2222,Z6330,Z2222,Z2222⟩,⟨(R u57 Z2921 57),Z7150,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4402,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1646 96),(R Z5665 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u14 Z2357 14),Z6678,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3072,Z7399,Z3072,Z3072⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4637,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1860 68),(R Z5771 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u64 Z2462 64),(R Z6839 u95 95),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3382,Z7593,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3718,Z7812,(R u4 Z151 4)⟩,⟨(R u86 Z1116 86),Z5284,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2067,Z6106,Z2067,Z2067⟩,⟨(R u117 Z2740 117),Z7069,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1367,Z5530,Z1367,Z1367⟩,⟨Z2246,Z6426,Z2246,Z2246⟩,⟨(R u121 Z2940 121),Z7200,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,Z4501,Z599,Z599⟩,⟨Z1723,Z5692,Z1723,Z1723⟩,⟨(R Z2395 u106 106),Z6734,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7431,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4670,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),Z5795,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2484,Z6876,Z2484,Z2484⟩,⟨Z3469,Z7649,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3754,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1141,Z5310,Z1141,Z1141⟩,⟨(R u121 Z2125 121),Z6156,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2759 53),Z7102,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4242,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1430,(R Z5550 u106 106),Z1430,Z1430⟩,⟨(R Z2291 u106 106),Z6542,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2973 121),Z7281,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4548,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1793,Z5723,Z1793,Z1793⟩,⟨Z2418,Z6766,Z2418,Z2418⟩,⟨(R u64 Z3221 64),Z7461,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z945,Z4704,Z945,Z945⟩,⟨Z1966,Z5818,Z1966,Z1966⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6937 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,Z7683,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R Z7701 u95 95),(R u1 Z6 1)⟩,⟨Z964,Z4723,Z964,Z964⟩,⟨Z1974,(R Z5826 u114 114),Z1974,Z1974⟩,⟨Z2584,Z6944,Z2584,Z2584⟩⟩,⟨⟨Z175,Z3775,Z175,Z175⟩,⟨Z1155,Z5422,Z1155,Z1155⟩,⟨Z2149,Z6182,Z2149,Z2149⟩,⟨Z2806,Z7110,Z2806,Z2806⟩⟩,⟨⟨Z436,Z4252,Z436,Z436⟩,⟨Z1469,Z5556,Z1469,Z1469⟩,⟨Z2299,Z6562,Z2299,Z2299⟩,⟨(R u57 Z3003 57),Z7295,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4562 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1802,Z5731,Z1802,Z1802⟩,⟨Z2428,Z6774,Z2428,Z2428⟩,⟨(R (R Z3261 u95 95) u128 128),Z7474,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7748,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5228,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2009,Z5851,Z2009,Z2009⟩,⟨Z2668,(R Z7007 u95 95),Z2668,Z2668⟩⟩,⟨⟨(R Z251 u22 22),Z3808,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5474,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2207,Z6278,Z2207,Z2207⟩,⟨(R u117 Z2848 117),Z7133,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z526 79),Z4364,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u26 (R u14 Z1519 14) 26),(R Z5576 u114 114),(R u26 (R u14 Z1519 14) 26),(R u26 (R u14 Z1519 14) 26)⟩,⟨Z2346,Z6638,Z2346,Z2346⟩,⟨(R u121 Z3041 121),Z7359,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4609,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1834 4),(R (R Z5755 u106 106) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u79 Z2446 79),(R Z6809 u95 95),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3337,(R Z7533 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R Z7779 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z5266,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2033 56),Z6006,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u53 Z2724 53),Z7053,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1311 26),Z5501,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2235,Z6350,Z2235,Z2235⟩,⟨(R u57 Z2929 57),Z7163,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4416,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5677,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2362,Z6702,Z2362,Z2362⟩,⟨Z3092,(R Z7414 u95 95),Z3092,Z3092⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4646,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u53 Z1874 53),(R (R Z5778 u106 106) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2467,(R Z6850 u95 95),Z2467,Z2467⟩,⟨Z3422,Z7612,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z7833,(R u4 Z158 4)⟩,⟨(R u86 Z1122 86),(R Z5292 u114 114),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2080 u120 120),Z6125,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2745 117),Z7076,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3906,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1390 u95 95),Z5535,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2264,Z6474,Z2264,Z2264⟩,⟨(R u121 Z2945 121),Z7234,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4509,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1735,Z5707,Z1735,Z1735⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6739 u95 95),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7447,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z864,(R Z4682 u114 114),Z864,Z864⟩,⟨Z1946,Z5801,Z1946,Z1946⟩,⟨Z2498,Z6888,Z2498,Z2498⟩,⟨Z3488,Z7661,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,Z7724,(R u1 Z14 1)⟩,⟨Z969,Z4727,Z969,Z969⟩,⟨Z1982,Z5831,Z1982,Z1982⟩,⟨Z2635,Z6969,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3782,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1176 u95 95),Z5429,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2159,Z6206,Z2159,Z2159⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7114,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4330 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1473,(R Z5560 u114 114),Z1473,Z1473⟩,⟨Z2320,(R Z6585 u95 95),Z2320,Z2320⟩,⟨(R u57 Z3013 57),Z7301,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4577 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1813,Z5737,Z1813,Z1813⟩,⟨(R u79 Z2434 79),Z6780,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 Z3267 64),Z7479,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7756,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z5234,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,(R Z5860 u114 114),Z2013,Z2013⟩,⟨(R u56 Z2677 56),Z7020,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z281,Z3829,Z281,Z281⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5481,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2213,Z6302,Z2213,Z2213⟩,⟨(R u64 (R u56 Z2877 56) 64),(R Z7138 u95 95),(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4381 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5584,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2350,Z6658,Z2350,Z2350⟩,⟨(R u64 Z3059 64),Z7380,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4614,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1839,(R Z5760 u106 106),Z1839,Z1839⟩,⟨Z2455,Z6822,Z2455,Z2455⟩,⟨Z3352,Z7562,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R Z7788 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5274 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u56 Z2044 56),Z6050,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u53 Z2731 53),Z7058,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1346,Z5508,Z1346,Z1346⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨(R u121 Z2933 121),Z7168,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4477,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1694 65),Z5684,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u14 Z2366 14),(R Z6722 u95 95),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3099 u128 128),Z7421,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4654,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u117 Z1903 117),(R Z5786 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u64 Z2471 64),(R Z6854 u95 95),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3428,Z7620,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7840,(R u68 Z163 68)⟩,⟨(R u86 Z1126 86),Z5297,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2086 57),Z6138,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2751 117),Z7080,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z4209,Z387,Z387⟩,⟨Z1394,Z5541,Z1394,Z1394⟩,⟨Z2275,Z6514,Z2275,Z2275⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7253,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4526,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5715 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2404,Z6744,Z2404,Z2404⟩,⟨(R Z3205 u128 128),(R Z7453 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4690 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1952,Z5808,Z1952,Z1952⟩,⟨(R Z2505 u128 128),Z6896,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3498,Z7669,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,Z7730,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4731,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1995,(R Z5838 u114 114),Z1995,Z1995⟩,⟨Z2647,Z6980,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z212 65),Z3787,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1181 u95 95),Z5457,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2189,Z6222,Z2189,Z2189⟩,⟨(R u53 Z2820 53),Z7123,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4344,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1496 u95 95),Z5565,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2325,Z6602,Z2325,Z2325⟩,⟨(R u121 Z3027 121),Z7305,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4584 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1817,Z5744,Z1817,Z1817⟩,⟨Z2438,(R Z6784 u95 95),Z2438,Z2438⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7484,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,Z7761,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z5251,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2024,Z5867,Z2024,Z2024⟩,⟨Z2701,Z7032,Z2701,Z2701⟩⟩,⟨⟨(R Z306 u15 15),Z3837,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1277 121),(R Z5488 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z6318,Z2219,Z2219⟩,⟨(R u57 Z2916 57),(R Z7142 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4396,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1571,(R Z5657 u114 114),Z1571,Z1571⟩,⟨Z2354,Z6674,Z2354,Z2354⟩,⟨(R u64 Z3069 64),Z7392,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4620,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u68 Z1854 68),(R Z5767 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2459,Z6826,Z2459,Z2459⟩,⟨Z3372,Z7576,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3712,(R Z7794 u95 95),(R u4 Z148 4)⟩,⟨(R u86 Z1110 86),Z5278,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2060,Z6079,Z2060,Z2060⟩,⟨(R u117 Z2737 117),Z7064,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1353,Z5525,Z1353,Z1353⟩,⟨Z2243,Z6410,Z2243,Z2243⟩,⟨(R u121 Z2937 121),Z7191,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4486,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1712,Z5688,Z1712,Z1712⟩,⟨Z2377,Z6729,Z2377,Z2377⟩,⟨(R Z3103 u128 128),Z7428,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),Z5791,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2476,Z6870,Z2476,Z2476⟩,⟨Z3454,Z7639,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,Z5304,Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6150,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7091,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4226,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1425 96),(R Z5546 u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2287,(R Z6534 u95 95),Z2287,Z2287⟩,⟨(R u57 Z2954 57),Z7272,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z656 14),Z4542,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1782,(R Z5719 u114 114),Z1782,Z1782⟩,⟨Z2412,Z6760,Z2412,Z2412⟩,⟨Z3209,(R Z7457 u95 95),Z3209,Z3209⟩⟩,⟨⟨Z935,Z4701,Z935,Z935⟩,⟨Z1963,Z5815,Z1963,Z1963⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6913,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3539,Z7676,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7738 u95 95),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5220,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2004,Z5844,Z2004,Z2004⟩,⟨Z2663,Z6995,Z2663,Z2663⟩⟩,⟨⟨Z225,Z3801,Z225,Z225⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5466 u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2197,Z6262,Z2197,Z2197⟩,⟨(R u117 Z2844 117),(R Z7128 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4357,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,Z5571,Z1500,Z1500⟩,⟨Z2336,Z6618,Z2336,Z2336⟩,⟨(R u121 Z3037 121),Z7341,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4590,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1827 4),Z5751,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u79 Z2442 79),Z6790,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3317,Z7506,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R Z7772 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5260,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2028,Z5970,Z2028,Z2028⟩,⟨(R Z2716 u114 114),Z7043,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u79 Z327 79),Z3854,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u26 Z1300 26),Z5493,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2224,Z6334,Z2224,Z2224⟩,⟨(R u57 Z2922 57),Z7155,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4409,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),(R Z5669 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u14 Z2358 14),Z6679,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3076,(R Z7402 u95 95),Z3076,Z3076⟩⟩,⟨⟨Z758,Z4638,Z758,Z758⟩,⟨(R u68 Z1862 68),(R Z5772 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2463,Z6843,Z2463,Z2463⟩,⟨Z3385,Z7595,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,Z7821,(R u4 Z152 4)⟩,⟨(R u86 Z1117 86),Z5285,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2071,Z6109,Z2071,Z2071⟩,⟨(R u117 Z2741 117),Z7070,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3883,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1375,Z5531,Z1375,Z1375⟩,⟨Z2248,Z6442,Z2248,Z2248⟩,⟨(R u121 Z2941 121),Z7221,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z606 14),Z4502,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1724,Z5700,Z1724,Z1724⟩,⟨(R (R Z2396 u78 78) u106 106),Z6735,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7432,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4672,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5796 u114 114),Z1924,Z1924⟩,⟨Z2485,Z6878,Z2485,Z2485⟩,⟨Z3470,(R Z7654 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,Z5311,Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6158,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2761 53),Z7103,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4245,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),Z5551,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2292 u106 106),Z6546,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z7285,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u14 Z660 14),Z4549,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1794,Z5724,Z1794,Z1794⟩,⟨(R Z2423 u15 15),Z6767,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3237,Z7464,Z3237,Z3237⟩⟩,⟨⟨Z947,Z4705,Z947,Z947⟩,⟨Z1968,Z5820,Z1968,Z1968⟩,⟨Z2576,Z6938,Z2576,Z2576⟩,⟨Z3548,Z7685,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R Z7703 u95 95),(R u1 Z7 1)⟩,⟨Z966,Z4724,Z966,Z966⟩,⟨Z1975,(R Z5827 u114 114),Z1975,Z1975⟩,⟨Z2585,Z6953,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3776,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,Z5424,Z1158,Z1158⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7111,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z440,Z4325,Z440,Z440⟩,⟨Z1470,Z5557,Z1470,Z1470⟩,⟨Z2316,(R Z6570 u95 95),Z2316,Z2316⟩,⟨(R u57 Z3010 57),Z7296,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4564 u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1803,(R Z5732 u114 114),Z1803,Z1803⟩,⟨Z2429,Z6775,Z2429,Z2429⟩,⟨(R Z3263 u95 95),Z7475,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7750,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z5229 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2010,Z5852,Z2010,Z2010⟩,⟨Z2670,Z7010,Z2670,Z2670⟩⟩,⟨⟨(R u86 Z264 86),Z3809,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5478,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2208,Z6280,Z2208,Z2208⟩,⟨(R Z2857 u120 120),Z7134,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u79 Z531 79),Z4366,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5578,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2347,Z6642,Z2347,Z2347⟩,⟨Z3052,(R Z7365 u95 95),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z740 79),Z4610,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1836 4),(R Z5756 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u79 Z2447 79),Z6814,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3339,(R Z7536 u95 95),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3686,(R Z7780 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z5267,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2036 56),Z6010,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u53 Z2725 53),Z7055,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1312 26),Z5502,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2236,Z6354,Z2236,Z2236⟩,⟨(R u121 Z2930 121),Z7164,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4418,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5678,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u14 Z2363 14),Z6716,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3093,Z7415,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z791 79),(R Z4650 u114 114),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u53 Z1879 53),(R Z5780 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u64 Z2468 64),(R Z6851 u95 95),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3424,Z7613,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7834,(R u68 Z160 68)⟩,⟨(R u86 Z1123 86),Z5293,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2081 u120 120),Z6129,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2747 117),Z7077,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3914,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1391,Z5537,Z1391,Z1391⟩,⟨Z2267,Z6486,Z2267,Z2267⟩,⟨Z2946,Z7236,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z639 79),Z4510,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1739,(R Z5709 u106 106),Z1739,Z1739⟩,⟨Z2401,Z6740,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7448,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u26 Z873 26),(R Z4685 u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1948,(R Z5804 u114 114),Z1948,Z1948⟩,⟨(R Z2501 u128 128),Z6889,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,Z7725,(R u1 Z15 1)⟩,⟨Z970,Z4728,Z970,Z970⟩,⟨Z1984,Z5835,Z1984,Z1984⟩,⟨Z2639,(R Z6973 u95 95),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3783,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1177 u95 95),Z5430,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2160,Z6210,Z2160,Z2160⟩,⟨(R u53 Z2817 53),Z7115,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4333,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1479,Z5561,Z1479,Z1479⟩,⟨Z2321,(R Z6586 u95 95),Z2321,Z2321⟩,⟨(R u57 Z3014 57),Z7302,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4578 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1814,(R Z5740 u114 114),Z1814,Z1814⟩,⟨Z2435,Z6781,Z2435,Z2435⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7480,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7757,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5247,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,(R Z5861 u114 114),Z2014,Z2014⟩,⟨(R u56 Z2678 56),Z7023,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R Z302 u15 15),Z3830,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1248 57),Z5485,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z6304,Z2215,Z2215⟩,⟨(R u56 Z2878 56),(R Z7139 u95 95),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z543,(R Z4382 u106 106),Z543,Z543⟩,⟨Z1564,Z5585,Z1564,Z1564⟩,⟨Z2351,Z6662,Z2351,Z2351⟩,⟨Z3062,Z7384,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z749 79),Z4616,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1848 68),(R Z5761 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2456,Z6823,Z2456,Z2456⟩,⟨Z3353,(R Z7569 u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R Z7789 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1104 86),(R Z5275 u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2052,Z6070,Z2052,Z2052⟩,⟨(R u53 Z2732 53),(R Z7059 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1347,Z5521,Z1347,Z1347⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨(R u121 Z2934 121),Z7170,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4478,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),Z5685,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u14 Z2367 14),Z6725,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3100 u128 128),(R Z7425 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4662,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1905 117),(R Z5787 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2472,Z6861,Z2472,Z2472⟩,⟨Z3430,Z7625,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7843,(R u68 Z164 68)⟩,⟨(R u86 Z1127 86),(R Z5300 u114 114),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2089 57),Z6142,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2752 117),Z7083,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4213 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1396 26),(R Z5542 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2276,Z6517,Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z7254,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4530 u114 114),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5716 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2406,Z6745,Z2406,Z2406⟩,⟨(R Z3206 u128 128),(R Z7454 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z917,(R Z4692 u114 114),Z917,Z917⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨(R Z2506 u128 128),Z6897,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3501,Z7671,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7734 u95 95),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4732,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1998,(R Z5840 u114 114),Z1998,Z1998⟩,⟨Z2649,Z6986,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3789,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5461,Z1182,Z1182⟩,⟨Z2191,Z6226,Z2191,Z2191⟩,⟨(R u53 Z2821 53),Z7124,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4346 u114 114),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1497 u95 95),Z5567,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2328,Z6606,Z2328,Z2328⟩,⟨(R u121 Z3028 121),Z7328,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4586 u106 106),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨Z2439,Z6787,Z2439,Z2439⟩,⟨(R u64 Z3276 64),Z7486,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3656,Z7763,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5255,Z1023,Z1023⟩,⟨Z2025,Z5868,Z2025,Z2025⟩,⟨(R (R Z2713 u114 114) u120 120),Z7038,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z315 79),Z3839,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1279 121),Z5489,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6322,Z2220,Z2220⟩,⟨(R u57 Z2917 57),(R Z7143 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4397 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1643 96),Z5662,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u14 Z2355 14),Z6676,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3070 64),Z7393,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4624,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1857 68),(R (R Z5768 u106 106) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2460 64),Z6827,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3713,Z7797,(R u4 Z149 4)⟩,⟨(R u86 Z1113 86),Z5282,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2061,Z6094,Z2061,Z2061⟩,⟨(R u117 Z2738 117),Z7065,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3880,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,Z5527,Z1358,Z1358⟩,⟨Z2244,(R Z6414 u95 95),Z2244,Z2244⟩,⟨(R u121 Z2938 121),(R Z7193 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4490 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1713,Z5690,Z1713,Z1713⟩,⟨Z2382,Z6732,Z2382,Z2382⟩,⟨(R Z3104 u128 128),Z7429,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4667,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),Z5793,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2481,Z6872,Z2481,Z2481⟩,⟨Z3456,Z7645,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3750,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z5305,Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z6153,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7095,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1426 96),(R Z5548 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2289 u106 106),(R Z6536 u95 95),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7273,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4545,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1787,Z5720,Z1787,Z1787⟩,⟨Z2413,Z6762,Z2413,Z2413⟩,⟨Z3211,(R Z7458 u95 95),Z3211,Z3211⟩⟩,⟨⟨Z938,Z4702,Z938,Z938⟩,⟨Z1964,Z5816,Z1964,Z1964⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6933,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,Z7680,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7739 u95 95),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5221,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2005,Z5845,Z2005,Z2005⟩,⟨Z2665,Z6997,Z2665,Z2665⟩⟩,⟨⟨Z228,Z3803,Z228,Z228⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5470 u106 106),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,⟨(R u117 Z2845 117),Z7129,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4358,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u26 (R u14 Z1506 14) 26),(R Z5572 u114 114),(R u26 (R u14 Z1506 14) 26),(R u26 (R u14 Z1506 14) 26)⟩,⟨Z2342,Z6622,Z2342,Z2342⟩,⟨(R u121 Z3038 121),Z7349,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4592,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1828 4),Z5752,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u79 Z2443 79),Z6791,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3321,Z7508,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R Z7773 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5261,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2029,Z5990,Z2029,Z2029⟩,⟨(R Z2717 u120 120),Z7047,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z330,Z3859,Z330,Z330⟩,⟨(R u26 Z1302 26),(R Z5497 u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2225,Z6336,Z2225,Z2225⟩,⟨(R u57 Z2926 57),Z7156,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4410,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5670 u106 106),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2359,Z6682,Z2359,Z2359⟩,⟨Z3086,Z7407,Z3086,Z3086⟩⟩,⟨⟨(R u14 Z771 14),Z4641,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u68 Z1863 68),(R Z5773 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2464 64),Z6844,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3386,(R Z7599 u95 95),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,Z7824,(R u4 Z154 4)⟩,⟨(R u86 Z1118 86),Z5289,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2077 u120 120),Z6110,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2742 117),Z7071,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3884,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1377,(R Z5532 u106 106),Z1377,Z1377⟩,⟨Z2253,Z6462,Z2253,Z2253⟩,⟨(R u121 Z2942 121),Z7223,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4505,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1726,Z5701,Z1726,Z1726⟩,⟨(R (R Z2397 u78 78) u106 106),Z6736,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7435 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4673 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1942,Z5797,Z1942,Z1942⟩,⟨Z2487,Z6879,Z2487,Z2487⟩,⟨Z3471,(R Z7656 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3757,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,Z5312,Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z6162,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2787 117),Z7105,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4246,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),Z5552,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,Z6549,Z2293,Z2293⟩,⟨Z2999,Z7287,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z661 14),Z4550,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1796,Z5725,Z1796,Z1796⟩,⟨(R Z2424 u15 15),Z6768,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R Z3258 u128 128),Z7466,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z952,Z4706,Z952,Z952⟩,⟨Z1971,Z5821,Z1971,Z1971⟩,⟨Z2581,Z6940,Z2581,Z2581⟩,⟨Z3550,Z7693,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7719,(R u1 Z12 1)⟩,⟨Z967,Z4725,Z967,Z967⟩,⟨Z1976,Z5829,Z1976,Z1976⟩,⟨Z2613,Z6957,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,(R Z5425 u114 114),Z1161,Z1161⟩,⟨Z2154,Z6193,Z2154,Z2154⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7112,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4326,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1471,Z5558,Z1471,Z1471⟩,⟨Z2318,(R Z6581 u95 95),Z2318,Z2318⟩,⟨(R u57 Z3011 57),Z7297,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4569 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1805,Z5735,Z1805,Z1805⟩,⟨Z2430,Z6776,Z2430,Z2430⟩,⟨(R u64 Z3265 64),Z7476,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7754,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5232,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2011,(R Z5855 u114 114),Z2011,Z2011⟩,⟨(R u56 Z2671 56),Z7014,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u86 Z270 86),Z3823,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1235,Z5479,Z1235,Z1235⟩,⟨Z2210,Z6282,Z2210,Z2210⟩,⟨(R u56 Z2871 56),Z7135,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u79 Z532 79),Z4368,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1530 96),Z5579,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2348,Z6646,Z2348,Z2348⟩,⟨(R u64 Z3057 64),(R Z7366 u95 95),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4611,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1837 4),(R Z5758 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2448,(R Z6820 u95 95),Z2448,Z2448⟩,⟨Z3341,(R Z7537 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,(R Z7785 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5269 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u56 Z2038 56),Z6018,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u53 Z2728 53),Z7056,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1313 26),Z5506,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2237,Z6362,Z2237,Z2237⟩,⟨(R u121 Z2931 121),Z7165,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4473 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z5679,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u14 Z2364 14),Z6718,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3094,Z7418,Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4652 u114 114),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u53 Z1885 53),(R Z5781 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2469,(R Z6852 u95 95),Z2469,Z2469⟩,⟨Z3425,Z7616,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,Z7837,(R u68 Z161 68)⟩,⟨(R u86 Z1124 86),Z5295,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2082 u120 120),Z6130,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2748 117),Z7078,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3971,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1392 u95 95),Z5539,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2273,(R Z6498 u95 95),Z2273,Z2273⟩,⟨(R u57 Z2948 57),Z7242,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4514 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1760 u106 106),(R Z5710 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2402,Z6742,Z2402,Z2402⟩,⟨Z3158,Z7449,Z3158,Z3158⟩⟩,⟨⟨(R Z887 u22 22),(R Z4686 u114 114),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1949,(R Z5805 u114 114),Z1949,Z1949⟩,⟨(R Z2503 u128 128),(R Z6892 u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3491,Z7665,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,Z7727,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z4729,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1986,Z5836,Z1986,Z1986⟩,⟨Z2645,Z6976,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z207 65),Z3784,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1179 u95 95),Z5447,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2161,Z6214,Z2161,Z2161⟩,⟨(R u53 Z2818 53),Z7116,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4334,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1481,Z5563,Z1481,Z1481⟩,⟨Z2322,(R Z6593 u95 95),Z2322,Z2322⟩,⟨(R u57 Z3015 57),Z7303,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4581 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1815,(R Z5741 u114 114),Z1815,Z1815⟩,⟨(R u79 Z2436 79),Z6782,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u64 Z3270 64),Z7481,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7759,Z35⟩,⟨(R u68 Z1013 68),(R Z5248 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2020,(R Z5862 u114 114),Z2020,Z2020⟩,⟨(R u56 Z2679 56),Z7025,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R Z303 u15 15),Z3833,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2216,Z6306,Z2216,Z2216⟩,⟨(R u64 (R u56 Z2879 56) 64),(R Z7140 u95 95),(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨Z546,Z4386,Z546,Z546⟩,⟨Z1566,Z5586,Z1566,Z1566⟩,⟨(R u14 Z2352 14),Z6666,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u64 Z3063 64),Z7386,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4617,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1851 68),(R Z5765 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 Z2457 64),Z6824,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3355,Z7573,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,(R Z7791 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5276 u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2057,Z6077,Z2057,Z2057⟩,⟨(R u53 Z2735 53),Z7062,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,Z5523,Z1349,Z1349⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨(R u121 Z2935 121),Z7189,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4481,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),Z5686,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u14 Z2368 14),Z6726,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3101 u128 128),Z7426,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4664,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1907 117),(R Z5788 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u64 Z2473 64),Z6866,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3445,(R Z7634 u95 95),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,Z7846,(R u68 Z165 68)⟩,⟨(R u86 Z1128 86),(R Z5301 u114 114),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2091 57),Z6146,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2753,Z7087,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z398 1),Z4217,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u26 Z1398 26),(R Z5543 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2278,Z6519,Z2278,Z2278⟩,⟨(R u57 Z2952 57),(R Z7259 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4534,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1765,Z5717,Z1765,Z1765⟩,⟨Z2407,Z6746,Z2407,Z2407⟩,⟨(R Z3207 u128 128),(R Z7455 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z922,Z4697,Z922,Z922⟩,⟨Z1959,Z5810,Z1959,Z1959⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6899,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3503,Z7674,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7735 u95 95),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5215,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2001,(R Z5841 u114 114),Z2001,Z2001⟩,⟨Z2660,Z6988,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z218 65),Z3791,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u56 Z1189 56),Z5462,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2194,Z6234,Z2194,Z2194⟩,⟨(R u53 Z2822 53),Z7125,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,Z4349,Z493,Z493⟩,⟨Z1498,Z5569,Z1498,Z1498⟩,⟨Z2330,Z6610,Z2330,Z2330⟩,⟨(R u121 Z3029 121),Z7337,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4588 u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u4 Z1822 4),Z5746,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u79 Z2440 79),Z6788,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7496,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3672,Z7764,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z5256,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2026,Z5872,Z2026,Z2026⟩,⟨(R (R Z2714 u114 114) u120 120),Z7041,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u79 Z316 79),Z3840,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1280 121),Z5491,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z6326,Z2221,Z2221⟩,⟨(R u57 Z2920 57),Z7148,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4398 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1644 96),(R Z5664 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2356,Z6677,Z2356,Z2356⟩,⟨(R u64 Z3071 64),Z7398,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4629,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1859 68),(R Z5769 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2461,Z6835,Z2461,Z2461⟩,⟨Z3375,Z7586,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3715,Z7806,(R u4 Z150 4)⟩,⟨(R u86 Z1114 86),Z5283,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2065,Z6102,Z2065,Z2065⟩,⟨(R u117 Z2739 117),Z7066,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3881,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,Z5529,Z1363,Z1363⟩,⟨Z2245,Z6418,Z2245,Z2245⟩,⟨(R u121 Z2939 121),Z7198,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z595,Z4494,Z595,Z595⟩,⟨Z1715,Z5691,Z1715,Z1715⟩,⟨Z2388,Z6733,Z2388,Z2388⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7430,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4668,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),Z5794,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2482,Z6874,Z2482,Z2482⟩,⟨Z3458,Z7648,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3753,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,Z5306,Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6154,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2758 53),(R Z7098 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4241,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1427 96),(R Z5549 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2290 u106 106),Z6538,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u26 Z2956 26) 57),Z7279,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4546,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1788,Z5722,Z1788,Z1788⟩,⟨Z2415,Z6764,Z2415,Z2415⟩,⟨(R u64 Z3218 64),(R Z7459 u95 95),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z940,Z4703,Z940,Z940⟩,⟨Z1965,(R Z5817 u114 114),Z1965,Z1965⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6934,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3543,Z7682,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7743,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5224,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2007,Z5846,Z2007,Z2007⟩,⟨Z2666,Z6999,Z2666,Z2666⟩⟩,⟨⟨(R u14 Z237 14),Z3805,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u96 Z1213 96),(R Z5471 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2200,Z6270,Z2200,Z2200⟩,⟨(R u117 Z2846 117),Z7130,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z523,Z4361,Z523,Z523⟩,⟨(R u26 Z1507 26),(R Z5574 u114 114),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2344,Z6630,Z2344,Z2344⟩,⟨(R u121 Z3039 121),(R Z7353 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4594,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1831 4),(R Z5753 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2444,Z6794,Z2444,Z2444⟩,⟨Z3331,Z7510,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R Z7777 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5263,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R (R Z2718 u114 114) u120 120),Z7049,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R u26 Z1305 26),(R Z5498 u114 114),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2228,Z6338,Z2228,Z2228⟩,⟨(R u57 Z2927 57),Z7159,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4413,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5671 u106 106),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2360,Z6690,Z2360,Z2360⟩,⟨Z3087,Z7409,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z773 14),Z4642,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u68 Z1864 68),(R (R Z5774 u106 106) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2465,Z6845,Z2465,Z2465⟩,⟨Z3388,(R Z7601 u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,Z7825,(R u4 Z156 4)⟩,⟨(R u86 Z1119 86),Z5290,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2078,Z6122,Z2078,Z2078⟩,⟨(R u117 Z2743 117),Z7072,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3885,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1388 u95 95),Z5533,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2254,Z6466,Z2254,Z2254⟩,⟨(R u121 Z2943 121),(R Z7229 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z625 u15 15),Z4506,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1729,Z5705,Z1729,Z1729⟩,⟨(R Z2398 u78 78),Z6737,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7440,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4674 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1943,Z5799,Z1943,Z1943⟩,⟨Z2491,Z6881,Z2491,Z2491⟩,⟨Z3472,(R Z7658 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3760,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,Z5420,Z1153,Z1153⟩,⟨Z2147,Z6164,Z2147,Z2147⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7107,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1444 u90 90),(R Z5553 u114 114),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2294 u106 106),Z6550,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3001 57),Z7288,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4554 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1797,Z5729,Z1797,Z1797⟩,⟨(R Z2425 u15 15),Z6769,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7471,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z958,Z4708,Z958,Z958⟩,⟨Z1972,Z5822,Z1972,Z1972⟩,⟨Z2582,Z6941,Z2582,Z2582⟩,⟨Z3563,Z7694,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27683 ok27683)
