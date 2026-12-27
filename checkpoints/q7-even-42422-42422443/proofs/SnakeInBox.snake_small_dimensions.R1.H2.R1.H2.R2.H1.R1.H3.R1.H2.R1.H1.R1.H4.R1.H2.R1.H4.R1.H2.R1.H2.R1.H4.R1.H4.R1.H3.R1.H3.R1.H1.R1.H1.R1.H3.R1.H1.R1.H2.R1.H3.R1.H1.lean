import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s18324 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 6936768482219049484300) (lf 155659) (lf 155659)) (lf 103915996995733) (lf 139103053717709) (lf 3473755)) (node (node (lf 1812111379) (lf 7674584206371291693076) (lf 1812111379) (lf 1812111379)) (lf 140200551866543) (lf 614443) (lf 139650057355316)) (node (node (lf 98967322140834) (lf 999920073890840602) (lf 98967322140834) (lf 98967322140834)) (lf 13893214411) (lf 8389566517) (lf 126457528238156)) (node (node (lf 130304812884133) (lf 8560181064089500958776) (lf 130304812884133) (lf 130304812884133)) (lf 14430134419) (lf 3244301) (lf 1044959919126413348))) (node (node (node (lf 1646745) (lf 6789077437138304417806) (lf 1646745) (lf 1646745)) (lf 3825623063) (lf 14967087321) (lf 3539307)) (node (node (lf 117110136283283) (lf 8191048005539336503318) (lf 117110136283283) (lf 117110136283283)) (lf 1613893) (lf 16980484269) (lf 139651802185806)) (node (node (lf 3825541159) (lf 1153018272770555942) (lf 3825541159) (lf 3825541159)) (lf 130306155323589) (lf 139654554501334) (lf 1022425976460066828)) (node (node (lf 97318524510351) (lf 127558114328680) (lf 97318524510351) (lf 97318524510351)) (lf 8117540287063797563540) (lf 3457325) (lf 140754334122032))) (node (node (node (lf 7453250302387237781643) (lf 1153012773601722382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1414163272302936090) (lf 1859779) (lf 3391869)) (node (node (lf 14564139161) (lf 7674674279463350894614) (lf 14564139161) (lf 14564139161)) (lf 127007486173379) (lf 17114718415) (lf 9371729710346070769708)) (node (node (lf 15637881001) (lf 8191201142220318539824) (lf 15637881001) (lf 15637881001)) (lf 52232104501263) (lf 9335178535360133824700) (lf 1022418280415428628)) (node (node (lf 3288719405) (lf 1153040265822011472) (lf 3288719405) (lf 3288719405)) (lf 122610110881943) (lf 3350935) (lf 1022425980218163268))) (node (node (node (lf 113811198713999) (lf 7674728318260832927758) (lf 113811198713999) (lf 113811198713999)) (lf 4094124085) (lf 9076870068535266394310) (lf 113261241024556)) (node (node (lf 1812127759) (lf 1153049058022850582) (lf 1812127759) (lf 1812127759)) (lf 7047094345) (lf 2056437) (lf 138550143057966)) (node (node (lf 26941055082509) (lf 1153040263674527792) (lf 26941055082509) (lf 26941055082509)) (lf 8781650092566125265038) (lf 9445881521099733975230) (lf 1022439171270885398)) (node (lf 12550840499) (lf 189121973370952) (lf 3440975) (lf 140752723771472)))) (node (node (node (node (lf 1335435) (lf 1153018271025725452) (lf 1335435) (lf 1335435)) (lf 101716973625493) (lf 8523604055) (lf 3514795)) (node (node (lf 14161191059) (lf 7674674278363839266836) (lf 14161191059) (lf 14161191059)) (lf 4094107697) (lf 1941707) (lf 138550948364346)) (node (node (lf 6912598055) (lf 1153049058291286042) (lf 6912598055) (lf 6912598055)) (lf 13893197963) (lf 16980549813) (lf 138552290541646)) (node (node (lf 8707655931444491223180) (lf 140752253812792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12544308436063486623812) (lf 3178773) (lf 1022420480646676518))) (node (node (node (lf 1006739467) (lf 990874390923231246) (lf 1006739467) (lf 1006739467)) (lf 1515577) (lf 17248805081) (lf 3457393)) (node (node (lf 116560313385109) (lf 7674584207470803320854) (lf 116560313385109) (lf 116560313385109)) (lf 11953868503918762827842) (lf 1040495) (lf 139652204838996)) (node (node (lf 3825606697) (lf 855785096081768496) (lf 3825606697) (lf 3825606697)) (lf 121509793800333) (lf 2072701) (lf 140752723214348)) (node (node (lf 131404458762415) (lf 8560181070686570725444) (lf 131404458762415) (lf 131404458762415)) (lf 9003002018649834291348) (lf 3424565) (lf 124809335210040))) (node (node (node (lf 1207006484530044938) (lf 8560081961807954444302) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 105016045559963) (lf 195720855224356) (lf 3506557)) (node (node (lf 102264984453258) (lf 8191201127926667378710) (lf 102264984453258) (lf 102264984453258)) (lf 1035945575462789314) (lf 202317522337872) (lf 9371900847131911159852)) (node (node (lf 3959808043) (lf 120959031181360) (lf 3959808043) (lf 3959808043)) (lf 100949364644899552838074382) (lf 210015244697694) (lf 1022435872601735188)) (node (node (lf 97318524526761) (lf 1153043564893814872) (lf 97318524526761) (lf 97318524526761)) (lf 122609976631447) (lf 3547567) (lf 1044959921273897028))) (node (node (node (lf 927837190414786698) (lf 1153035863346249742) (lf 927837190414786698) (lf 927837190414786698)) (lf 4094074925) (lf 1908841) (lf 1409068)) (node (node (lf 11208532131) (lf 7231916395095520575514) (lf 11208532131) (lf 11208532131)) (lf 14564270279) (lf 2023651) (lf 116560312827956)) (node (node (lf 97318390292645) (lf 1153049059767681072) (lf 97318390292645) (lf 97318390292645)) (lf 1513254010252525640) (lf 17249059068) (lf 1022424877887946778)) (node (lf 12550824083) (lf 14564384969) (lf 3260753) (lf 140752723837016)))) (node (node (node (node (lf 1597603) (lf 5534689832924518449166) (lf 1597603) (lf 1597603)) (lf 134702322458773) (lf 1040479) (lf 3506533)) (node (node (lf 12013756563) (lf 140752253517844) (lf 12013756563) (lf 12013756563)) (lf 175925887434800) (lf 1958091) (lf 126457528238156)) (node (node (lf 95668787273890) (lf 7674674287159932289060) (lf 95668787273890) (lf 95668787273890)) (lf 44535388872717) (lf 8523800663) (lf 138552693194836)) (node (node (lf 1433647) (lf 1153029269363392572) (lf 1433647) (lf 1433647)) (lf 121510599237829) (lf 3326229) (lf 1044959919260631078))) (node (node (node (lf 10403029131) (lf 6493947546356924235790) (lf 10403029131) (lf 10403029131)) (lf 12416614568) (lf 17248788689) (lf 3391859)) (node (node (lf 117657945956498) (lf 6789194535126662774806) (lf 117657945956498) (lf 117657945956498)) (lf 116561655931074) (lf 7449927759) (lf 1884262)) (node (node (lf 11879653543) (lf 8560118009296671146032) (lf 11879653543) (lf 11879653543)) (lf 8707800064226900869260) (lf 208915598835772) (lf 1022424877082640398)) (node (node (lf 7010555477762724118670) (lf 1153035866970128452) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 48934106488855) (lf 3522871) (lf 1022424880169648188))) (node (node (node (lf 112159850864778) (lf 990895281644470286) (lf 112159850864778) (lf 112159850864778)) (lf 105015911276699) (lf 13208400242012188368934) (lf 3408255)) (node (node (lf 102264984453258) (lf 1044939577221775382) (lf 102264984453258) (lf 102264984453258)) (lf 4899528773) (lf 974965) (lf 138550008840236)) (node (node (lf 11745452195) (lf 7674728336952530599984) (lf 11745452195) (lf 11745452195)) (lf 122609573945487) (lf 141304358953151) (lf 1022401787874983958)) (node (lf 97318457409680) (lf 8191327264458147414166) (lf 3227975) (lf 124809335324742))) (node (node (node (lf 11879456911) (lf 8560289127390813863950) (lf 11879456911) (lf 11879456911)) (lf 103916399665325) (lf 15638249672) (lf 139649654702126)) (node (node (lf 8338730055520019054755) (lf 8191183115727181119514) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15638012101) (lf 2056403) (lf 112162668904506)) (node (node (lf 103915460059277) (lf 1153024871048380472) (lf 103915460059277) (lf 103915460059277)) (lf 14027432137) (lf 3383707) (lf 1022439171539320858)) (node (lf 33538930286613) (lf 190221820510282) (lf 3424599) (lf 1044959923018727518)))) (node (node (node (node (lf 1253521) (lf 8191020979543525720078) (lf 1253521) (lf 1253521)) (lf 9002839869819446395028) (lf 14967038159) (lf 3506535)) (node (node (lf 151736094466066) (lf 6936669408524805292054) (lf 151736094466066) (lf 151736094466066)) (lf 13624713411) (lf 2056363) (lf 116562057658446)) (node (node (lf 126455515504802) (lf 1044956070835716132) (lf 126455515504802) (lf 126455515504802)) (lf 114912724082885) (lf 974935) (lf 139653412798566)) (node (node (lf 11142328842871013457958) (lf 1153043563014766652) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 134704738771093) (lf 3309861) (lf 1130506872374657072))) (node (node (node (lf 11476787339) (lf 8559982882616152113166) (lf 11476787339) (lf 11476787339)) (lf 101716906541208) (lf 140752388325584) (lf 3449251)) (node (node (lf 12416393367) (lf 990888685111476246) (lf 12416393367) (lf 12416393367)) (lf 56630687948871) (lf 7449731119) (lf 139654889193596)) (node (node (lf 12416524453) (lf 7305757426680649449520) (lf 12416524453) (lf 12416524453)) (lf 1695823) (lf 9445872513900345131228) (lf 1022439170734014478)) (node (node (lf 8781505959783715618958) (lf 1153049061109858372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122610110882003) (lf 3506491) (lf 1044959920737026108))) (node (node (node (lf 1171471) (lf 120959030902798) (lf 1171471) (lf 1171471)) (lf 9224227824150619963546) (lf 135805324288167) (lf 3539327)) (node (node (lf 778267) (lf 999920073622405142) (lf 778267) (lf 778267)) (lf 5436416069) (lf 974899) (lf 8486430111093989425198)) (node (node (lf 12550758539) (lf 1153030368069730352) (lf 12550758539) (lf 12550758539)) (lf 8781650092566125297862) (lf 140204310257855) (lf 1022425977131155478)) (node (lf 434227) (lf 9076798001593970114710) (lf 3457357) (lf 1022435876628267088))) (node (node (node (lf 14027202705) (lf 6936651393026784149524) (lf 14027202705) (lf 14027202705)) (lf 103916332548268) (lf 128108541313192) (lf 117659824472116)) (node (node (lf 99517413499043) (lf 999903581216423962) (lf 99517413499043) (lf 99517413499043)) (lf 1663051) (lf 9224480056518695862450) (lf 139650460008506)) (node (node (lf 103915728511117) (lf 140750240546872) (lf 103915728511117) (lf 103915728511117)) (lf 712787) (lf 3260681) (lf 1022413883442593828)) (node (lf 103916265447603) (lf 1558297153620230170) (lf 3342681) (lf 6493929530858903093260))))) (node (node (node (node (node (lf 548875) (lf 7231916387398939181068) (lf 548875) (lf 548875)) (lf 99517816152213) (lf 138553297895628) (lf 3490139)) (node (node (lf 10134659219) (lf 6936768486617095995412) (lf 10134659219) (lf 10134659219)) (lf 12819316910) (lf 199018987208746) (lf 112162668904506)) (node (node (lf 98967590576290) (lf 140752253567002) (lf 98967590576290) (lf 98967590576290)) (lf 13758980291) (lf 958549) (lf 138552156323916)) (node (node (lf 130304812884109) (lf 8560226100085774745656) (lf 130304812884109) (lf 130304812884109)) (lf 963886882651390098) (lf 3260685) (lf 140752723410980))) (node (node (node (lf 1646761) (lf 6936651389728249266190) (lf 1646761) (lf 1646761)) (lf 3825524759) (lf 14967087313) (lf 3285391)) (node (node (lf 98966248267922) (lf 8559982887014198624278) (lf 98966248267922) (lf 98966248267922)) (lf 5167947843) (lf 15906480301) (lf 117661971955796)) (node (node (lf 7046766631) (lf 8560118003799113007142) (lf 7046766631) (lf 7046766631)) (lf 114912724033677) (lf 2072827) (lf 1022435872064864268)) (node (node (lf 105015240155303) (lf 17181671614) (lf 105015240155303) (lf 105015240155303)) (lf 9003002018649834406036) (lf 3359023) (lf 1022420481854636088))) (node (node (node (lf 1155085) (lf 6936768483318561112078) (lf 1155085) (lf 1155085)) (lf 1414162721943142426) (lf 1859747) (lf 3416479)) (node (node (lf 972878684850667668) (lf 990893083158052886) (lf 972878684850667668) (lf 972878684850667668)) (lf 127008023109831) (lf 17114718383) (lf 112161729380396)) (node (node (lf 1400875) (lf 8560136023695180660784) (lf 1400875) (lf 1400875)) (lf 100949364644900102929465414) (lf 2089087) (lf 1022420479438716948)) (node (node (lf 401455) (lf 1044956073788506192) (lf 401455) (lf 401455)) (lf 135804250415303) (lf 3375425) (lf 1022431477776384068))) (node (node (node (lf 113811198697611) (lf 8191237152325639897102) (lf 113811198697611) (lf 113811198697611)) (lf 4094124077) (lf 9076870068535266394278) (lf 116559775957036)) (node (node (lf 6375530511) (lf 6789194537325686030362) (lf 6375530511) (lf 6375530511)) (lf 7047159881) (lf 2007267) (lf 139649654702126)) (node (node (lf 11068316686594672508964) (lf 999920075367235632) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 8781650092016033906830) (lf 9445881521099197104318) (lf 1044959918186889238)) (node (lf 12148170915) (lf 189121973354568) (lf 3457359) (lf 124809335472216)))) (node (node (node (node (lf 1597579) (lf 8560117989505461846028) (lf 1597579) (lf 1597579)) (lf 134702591025317) (lf 778327) (lf 3391845)) (node (node (lf 10403111059) (lf 990893083023835156) (lf 10403111059) (lf 10403111059)) (lf 499769) (lf 1941675) (lf 139650460008506)) (node (node (lf 10847144907794660253730) (lf 6936768495413189017636) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 927853687049044106) (lf 16443416757) (lf 139651802185806)) (node (node (lf 8707709976289488486540) (lf 1153043562746331192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 119311307530437) (lf 3195157) (lf 124807321796646))) (node (node (node (lf 1812045835) (lf 8191029986742780477454) (lf 1812045835) (lf 1812045835)) (lf 466997) (lf 17248805073) (lf 3482023)) (node (node (lf 1237015) (lf 990882088041611286) (lf 1237015) (lf 1237015)) (lf 117111747289283) (lf 909391) (lf 1753174)) (node (node (lf 7046832169) (lf 7231952435987167510576) (lf 7046832169) (lf 7046832169)) (lf 130305886822541) (lf 25502392436) (lf 1022399588314824718)) (node (node (lf 105015105904783) (lf 1153030369411907652) (lf 105015105904783) (lf 105015105904783)) (lf 1761367) (lf 3473717) (lf 1044959920468590648))) (node (node (node (lf 147339658756109) (lf 1153018271159943182) (lf 147339658756109) (lf 147339658756109)) (lf 103916399648923) (lf 1892455) (lf 3539325)) (node (node (lf 10403070090) (lf 1153024868766679062) (lf 10403070090) (lf 10403070090)) (lf 1035945575865450695) (lf 202317522337840) (lf 117659287601196)) (node (node (lf 11745468587) (lf 999903582692818992) (lf 11745468587) (lf 11745468587)) (lf 114912858300559) (lf 210015244632158) (lf 124809334915092)) (node (node (lf 97318524526737) (lf 140753059414120) (lf 97318524526737) (lf 97318524526737)) (lf 122609976533143) (lf 3195205) (lf 140752723673156))) (node (node (node (lf 113261375783055) (lf 8191327224318187470862) (lf 113261375783055) (lf 113261375783055)) (lf 8389107765) (lf 860263) (lf 138550008840236)) (node (node (lf 11476967587) (lf 8191147086930162090010) (lf 11476967587) (lf 11476967587)) (lf 15638012103) (lf 2023635) (lf 117659824472116)) (node (node (lf 103915728511147) (lf 855787295641927736) (lf 103915728511147) (lf 103915728511147)) (lf 14027448525) (lf 3416479) (lf 1022431474957811738)) (node (lf 837768498751226002) (lf 14564368585) (lf 3342673) (lf 124809469722718)))) (node (node (node (node (lf 106663500726410) (lf 855765302590472206) (lf 106663500726410) (lf 106663500726410)) (lf 6936804533563976614036) (lf 6376054863) (lf 3408231)) (node (node (lf 14161240211) (lf 1153043560330412052) (lf 14161240211) (lf 14161240211)) (lf 1597507) (lf 1958059) (lf 1671244)) (node (node (lf 1035923583082487970) (lf 7674728330355460833316) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1495239061920104516) (lf 1040503) (lf 126458199326806)) (node (node (lf 26941189349415) (lf 1153030368875036732) (lf 26941189349415) (lf 26941189349415)) (lf 121510599237781) (lf 3490079) (lf 140752723427366))) (node (node (node (lf 11476770955) (lf 6789095451536813932558) (lf 11476770955) (lf 11476770955)) (lf 12416614552) (lf 17248755921) (lf 3424627)) (node (node (lf 14362542231) (lf 6936768487716607623190) (lf 14362542231) (lf 14362542231)) (lf 116561924366530) (lf 7449927727) (lf 139653412798566)) (node (node (lf 12416524455) (lf 1153022671488221232) (lf 12416524455) (lf 12416524455)) (lf 8707854109071898132620) (lf 141304224522429) (lf 1022431474152505358)) (node (node (lf 8781505959783715651750) (lf 1044956072983199812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 52232641372183) (lf 3359035) (lf 1022425979681292348))) (node (node (node (lf 918828891648401546) (lf 8191201123528620867598) (lf 918828891648401546) (lf 918828891648401546)) (lf 105015911211163) (lf 13208400242012120989734) (lf 3441023)) (node (node (lf 102264984453258) (lf 140750240268310) (lf 102264984453258) (lf 102264984453258)) (lf 5436416071) (lf 958547) (lf 139649520484396)) (node (node (lf 12550791339) (lf 990899681972748336) (lf 12550791339) (lf 12550791339)) (lf 113813078204559) (lf 141304358887647) (lf 1022408384944848918)) (node (lf 97318457376912) (lf 9076798002144061571222) (lf 3260743) (lf 1022439174492110918))) (node (node (node (lf 14026940559) (lf 1153043559927758862) (lf 14026940559) (lf 14026940559)) (lf 139100906021045) (lf 15638249640) (lf 102266661453876)) (node (node (lf 1351717) (lf 1153022670011826202) (lf 1351717) (lf 1351717)) (lf 14564335817) (lf 1859795) (lf 113262180548666)) (node (node (lf 103915728511141) (lf 936853188446388280) (lf 103915728511141) (lf 103915728511141)) (lf 14027432081) (lf 3178761) (lf 1044959918455324698)) (node (lf 31339638464533) (lf 190221820510234) (lf 3490135) (lf 140753059471464)))) (node (node (node (node (lf 1384593) (lf 8559955861018387841038) (lf 1384593) (lf 1384593)) (lf 9002857884217955877012) (lf 17114587351) (lf 3359083)) (node (node (lf 151738241949714) (lf 855768601662275606) (lf 151738241949714) (lf 151738241949714)) (lf 13624729795) (lf 1663147) (lf 117661569302606)) (node (node (lf 1384489) (lf 6789194543922755797030) (lf 1384489) (lf 1384489)) (lf 114912724082829) (lf 17114783975) (lf 1022399588180606988)) (node (node (lf 11142328842871013457934) (lf 140750777466950) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 134705007206597) (lf 3162407) (lf 124809335144496))) (node (node (node (lf 13624270987) (lf 1153006176531857422) (lf 13624270987) (lf 13624270987)) (lf 1531963) (lf 140752388292816) (lf 3187075)) (node (node (lf 14563877015) (lf 8191147084731138834454) (lf 14563877015) (lf 14563877015)) (lf 12027664488512367419458) (lf 17114718439) (lf 7600842279266732589100)) (node (node (lf 15637749925) (lf 7674692308155511570480) (lf 15637749925) (lf 15637749925)) (lf 52232238784583) (lf 9445872513900345131196) (lf 1044959917650018318)) (node (node (lf 8781505959233624260750) (lf 8560226107782356140102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441748119) (lf 3522875) (lf 140752723607612))) (node (node (node (lf 5301985295) (lf 999903580411117582) (lf 5301985295) (lf 5301985295)) (lf 9224218816401005428890) (lf 128108608413863) (lf 98967589650476)) (node (node (lf 188431) (lf 140752253534230) (lf 188431) (lf 188431)) (lf 5973286981) (lf 679987) (lf 113261375242286)) (node (node (lf 1417261) (lf 990906279042613296) (lf 1417261) (lf 1417261)) (lf 8191291231262545068174) (lf 140203773386943) (lf 1022431474689376278)) (node (lf 3959857203) (lf 1777753) (lf 3490125) (lf 124809335406672))) (node (node (node (lf 936845489248256140) (lf 855766402504769556) (lf 936845489248256140) (lf 936845489248256140)) (lf 138551150198964) (lf 15638003880) (lf 126455917625396)) (node (node (lf 99517413531813) (lf 140750240301082) (lf 99517413531813) (lf 99517413531813)) (lf 5302231115) (lf 2007157) (lf 9372080998813587701818)) (node (node (lf 130304812916909) (lf 7674728341350577111096) (lf 130304812916909) (lf 130304812916909)) (lf 14430150867) (lf 3293449) (lf 1022418281489170468)) (node (lf 101716973740197) (lf 14832804045) (lf 3359067) (lf 7674521151578461880332))))) (node (node (node (node (node (lf 548899) (lf 7674638245168773726220) (lf 548899) (lf 548899)) (lf 103916265447589) (lf 1826911) (lf 3539291)) (node (node (lf 10403094675) (lf 7674638249566820237332) (lf 10403094675) (lf 10403094675)) (lf 17047216314) (lf 1958125) (lf 116560715481146)) (node (node (lf 98967590600869) (lf 8560289133987883630618) (lf 98967590600869) (lf 98967590600869)) (lf 13758980235) (lf 958517) (lf 116562057658446)) (node (node (lf 6936768500368374268044) (lf 990910677626060856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1744981) (lf 3326221) (lf 1022413883576811558))) (node (node (node (lf 109962438312080) (lf 855766402102116366) (lf 109962438312080) (lf 109962438312080)) (lf 1396180759429398550) (lf 17248805085) (lf 3375473)) (node (node (lf 116558434312338) (lf 1153006177068728342) (lf 116558434312338) (lf 116558434312338)) (lf 5167980613) (lf 138554371571884) (lf 126458065109076)) (node (node (lf 3825541157) (lf 990895283255083046) (lf 3825541157) (lf 3825541157)) (lf 121510062301325) (lf 2089211) (lf 124809334849548)) (node (node (lf 97318524477583) (lf 7674737355146901635140) (lf 97318524477583) (lf 97318524477583)) (lf 9002984002601856041108) (lf 3457327) (lf 124807321944120))) (node (node (node (lf 147337511018506) (lf 855780695753490446) (lf 147337511018506) (lf 147337511018506)) (lf 105016045559987) (lf 7046996005) (lf 3441021)) (node (node (lf 1269787) (lf 8191183113528157863958) (lf 1269787) (lf 1269787)) (lf 963883583378350274) (lf 16040714415) (lf 113261241024556)) (node (node (lf 3154485291) (lf 1153024870511509552) (lf 3154485291) (lf 3154485291)) (lf 100949364581849158054887438) (lf 1720444884563640414) (lf 1022424877485293588)) (node (node (lf 401453) (lf 1044956074325377112) (lf 401453) (lf 401453)) (lf 119311441649815) (lf 3408193) (lf 124809335308356))) (node (node (node (lf 95667176464522) (lf 7969885230639977381902) (lf 95667176464522) (lf 95667176464522)) (lf 8389107771) (lf 8781695141208057757862) (lf 117659287601196)) (node (node (lf 1288081172219478030) (lf 6936768489915630878746) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 13490512069) (lf 2007251) (lf 112162266251316)) (node (node (lf 11068316686594672508940) (lf 140752253747248) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1712209) (lf 9408965512754617893054) (lf 1022408385213284378)) (node (lf 12148170899) (lf 14564384981) (lf 3490127) (lf 1022439175700070488)))) (node (node (node (node (lf 1335443) (lf 7674728317161321299980) (lf 1335443) (lf 1335443)) (lf 134702591025301) (lf 8523604047) (lf 3424613)) (node (node (lf 12013723795) (lf 8560181044298291658772) (lf 12013723795) (lf 12013723795)) (lf 499761) (lf 1958115) (lf 116561923440716)) (node (node (lf 127005338443943) (lf 1153018272636338212) (lf 127005338443943) (lf 127005338443943)) (lf 1679437) (lf 2023543) (lf 117661971955796)) (node (node (lf 8707709974640019669132) (lf 936853188714823740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 119311307530389) (lf 3277077) (lf 1022435873809694758))) (node (node (node (lf 5033271307) (lf 8559964868217642598414) (lf 5033271307) (lf 5033271307)) (lf 466985) (lf 14832836817) (lf 3539313)) (node (node (lf 712727) (lf 6494001593950499291158) (lf 712727) (lf 712727)) (lf 954875284611965122) (lf 909359) (lf 138552827412566)) (node (node (lf 7046897705) (lf 7674674293757002055728) (lf 7046897705) (lf 7046897705)) (lf 8707854109071898132676) (lf 208915598835772) (lf 1022401787338113038)) (node (node (lf 105015105872015) (lf 8191291225207982391364) (lf 105015105872015) (lf 105015105872015)) (lf 52232775721031) (lf 3408183) (lf 140752723574840))) (node (node (node (lf 112711552868493) (lf 8191183109130111352846) (lf 112711552868493) (lf 112711552868493)) (lf 103916399583387) (lf 57731273252903) (lf 3359103)) (node (node (lf 12483518610) (lf 120959030968342) (lf 12483518610) (lf 12483518610)) (lf 1035945575865442498) (lf 1657385142991847472) (lf 126455380754476)) (node (node (lf 11611234467) (lf 1044939578966605872) (lf 11611234467) (lf 11611234467)) (lf 122609573945543) (lf 141304358953199) (lf 1044959918052671508)) (node (node (lf 797232803100295312) (lf 1153049062854688862) (lf 797232803100295312) (lf 797232803100295312)) (lf 135804653068439) (lf 3342661) (lf 1022431477910601798))) (node (node (node (lf 113261375774858) (lf 999920073085534222) (lf 113261375774858) (lf 113261375774858)) (lf 8389107757) (lf 860233) (lf 139649520484396)) (node (node (lf 12013838499) (lf 8560081968405024210970) (lf 12013838499) (lf 12013838499)) (lf 14027399365) (lf 2023603) (lf 126455917625396)) (node (node (lf 97318390292621) (lf 7674692312553558081592) (lf 97318390292621) (lf 97318390292621)) (lf 14027448521) (lf 3514795) (lf 1022435873004388378)) (node (lf 1482805) (lf 14564368537) (lf 3473749) (lf 127558584336488)))) (node (node (node (node (lf 598057) (lf 7231790287708884205582) (lf 598057) (lf 598057)) (lf 9002857885867424759972) (lf 8523604055) (lf 3424615)) (node (node (lf 7748434236364146507923) (lf 6493947550754970746902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4765294659) (lf 1859787) (lf 138552156323916)) (node (node (lf 126455112851618) (lf 8560181053094384680996) (lf 126455112851618) (lf 126455112851618)) (lf 12248998395249496195084) (lf 7986798679) (lf 138552827412566)) (node (node (lf 26941189316623) (lf 1153035866433257532) (lf 26941189316623) (lf 26941189316623)) (lf 134704738771141) (lf 3195173) (lf 1022418282294476848))) (node (node (node (lf 13624254603) (lf 855768601125404686) (lf 13624254603) (lf 13624254603)) (lf 101716906541208) (lf 122060556402896) (lf 3539315)) (node (node (lf 14362534034) (lf 855780696290361366) (lf 14362534034) (lf 14362534034)) (lf 116561924391109) (lf 8523735119) (lf 2064508)) (node (node (lf 15637749927) (lf 855787295105056816) (lf 15637749927) (lf 15637749927)) (lf 8707854107422429315212) (lf 139104664527037) (lf 1022435872199081998)) (node (node (lf 8781442908838841073806) (lf 140752253911108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 103367511432038939215151126) (lf 3391803) (lf 1022431477239513148))) (node (node (node (lf 112161729912970) (lf 8560136005003482988558) (lf 112161729912970) (lf 112161729912970)) (lf 9224227824150620029098) (lf 131407277777095) (lf 3473791)) (node (node (lf 221207) (lf 8191291199919214952470) (lf 221207) (lf 221207)) (lf 5973286983) (lf 958515) (lf 9371783754641110941742)) (node (node (lf 11745452171) (lf 8560172052492199690288) (lf 11745452171) (lf 11745452171)) (lf 122609439662223) (lf 141304358887615) (lf 1022420479572934678)) (node (lf 97318323159184) (lf 9076770979996205891734) (lf 3342663) (lf 1044959921408114758))) (node (node (node (lf 11879456909) (lf 1153049057485979662) (lf 11879456909) (lf 11879456909)) (lf 139100906021037) (lf 128108541313192) (lf 112162266251316)) (node (node (lf 3557138469) (lf 1153024869035114522) (lf 3557138469) (lf 3557138469)) (lf 15638077641) (lf 1859763) (lf 116560715481146)) (node (node (lf 97318390243469) (lf 120959031246904) (lf 97318390243469) (lf 97318390243469)) (lf 941365585509941392) (lf 3211529) (lf 140752723329050)) (node (lf 33538661720085) (lf 190221820444698) (lf 3227993) (lf 5460875833932270125068)))) (node (node (node (node (lf 1646737) (lf 5682272792713718054926) (lf 1646737) (lf 1646737)) (lf 9002857885867424645268) (lf 17114587343) (lf 3391851)) (node (node (lf 1243039680132456466) (lf 7674539171474529533974) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 14161600707) (lf 9224444023323630321834) (lf 1687630)) (node (node (lf 2751782949) (lf 6936768496512700645414) (lf 2751782949) (lf 2751782949)) (lf 112713566560397) (lf 17114783959) (lf 1022413881831981068)) (node (node (lf 11142328842871013425166) (lf 120960239255632) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 121510330671253) (lf 3326247) (lf 1044959919931719728))) (node (node (node (lf 11476885643) (lf 8560027918612425900046) (lf 11476885643) (lf 11476885643)) (lf 1414163272303001642) (lf 140752254075088) (lf 3219847)) (node (node (lf 12416393365) (lf 1153018271696814102) (lf 12416393365) (lf 12416393365)) (lf 12027736550504451858498) (lf 16040911055) (lf 95669054717996)) (node (node (lf 12416589993) (lf 7969840213335401267248) (lf 12416589993) (lf 12416589993)) (lf 44535523106831) (lf 9445872513900345000124) (lf 1022407285298987028)) (node (node (lf 1450033) (lf 8191327255104513048646) (lf 1450033) (lf 1450033)) (lf 122610110881991) (lf 3244349) (lf 127558584090728))) (node (node (node (lf 1216014783430647818) (lf 140750240202766) (lf 1216014783430647818) (lf 1216014783430647818)) (lf 9224227823600260169882) (lf 131407143297191) (lf 102266124582956)) (node (node (lf 778263) (lf 8560289131788860375062) (lf 778263) (lf 778263)) (lf 7047028805) (lf 1666396741098422322) (lf 116559910174766)) (node (node (lf 33538124898341) (lf 8560226095687728234544) (lf 33538124898341) (lf 33538124898341)) (lf 8781587041621250719886) (lf 9445881521099734106334) (lf 1022435872735952918)) (node (lf 483379) (lf 1549287205854937160) (lf 3359055) (lf 1022439175163199568))) (node (node (node (lf 1204243) (lf 7674521155976508391444) (lf 1204243) (lf 1204243)) (lf 138551150198956) (lf 909387) (lf 1474612)) (node (node (lf 810742502202319010) (lf 8191291202118238208026) (lf 810742502202319010) (lf 810742502202319010)) (lf 630859) (lf 1024117) (lf 113263388508236)) (node (node (lf 130304007577741) (lf 990899682509619256) (lf 130304007577741) (lf 130304007577741)) (lf 14295916739) (lf 3326217) (lf 1022420480512458788)) (node (lf 101716973740181) (lf 16980353237) (lf 3391835) (lf 1153003977374351372))))) (node (node (node (node (node (lf 1204363) (lf 990888684440387596) (lf 1204363) (lf 1204363)) (lf 103916265447573) (lf 6376054863) (lf 3318163)) (node (node (lf 12013707411) (lf 1153018271562596372) (lf 12013707411) (lf 12013707411)) (lf 17047216302) (lf 1941731) (lf 1523770)) (node (node (lf 1368103) (lf 1153043560733065242) (lf 1368103) (lf 1368103)) (lf 13893198019) (lf 16980549845) (lf 126457662455886)) (node (node (lf 8707709976289488486564) (lf 1044956072177893432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48933972254741) (lf 3162383) (lf 1022418281623388198))) (node (node (node (lf 1138699) (lf 7674521152677973508110) (lf 1138699) (lf 1138699)) (lf 1396180759429300246) (lf 14967054545) (lf 3408241)) (node (node (lf 116560313360530) (lf 6493992586751244533782) (lf 116560313360530) (lf 116560313360530)) (lf 5704884293) (lf 909415) (lf 1736788)) (node (node (lf 7046766629) (lf 6936804530807277813808) (lf 7046766629) (lf 7046766629)) (lf 130306155323533) (lf 2056379) (lf 1044959917515800588)) (node (node (lf 105015240155279) (lf 8191246189211708604484) (lf 105015240155279) (lf 105015240155279)) (lf 9003002017000365523092) (lf 3522863) (lf 1022431476971077688))) (node (node (node (lf 147339658502154) (lf 8191147080333092323342) (lf 147339658502154) (lf 147339658502154)) (lf 105016045559979) (lf 195720855224388) (lf 3473789)) (node (node (lf 483355) (lf 1153022669743390742) (lf 483355) (lf 483355)) (lf 1035941177416278210) (lf 7047094321) (lf 116559775957036)) (node (node (lf 3959791659) (lf 972881984928546864) (lf 3959791659) (lf 3959791659)) (lf 100949364644900102929465358) (lf 210015244697710) (lf 1022431474555158548)) (node (node (lf 401449) (lf 140752254074968) (lf 401449) (lf 401449)) (lf 135804250415255) (lf 3522881) (lf 1022439174357893188))) (node (node (node (lf 113259362508938) (lf 8560226076996030562318) (lf 113259362508938) (lf 113259362508938)) (lf 33539064504365) (lf 9076870067985174806694) (lf 126455380754476)) (node (node (lf 2617548835) (lf 855780696558796826) (lf 2617548835) (lf 2617548835)) (lf 14027399367) (lf 2007219) (lf 113261777895476)) (node (node (lf 11068316686594672459788) (lf 1153043562209460272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5436465229) (lf 17249067261) (lf 1022420479841370138)) (node (lf 12550824099) (lf 119311441764553) (lf 3244369) (lf 1044959922616074328)))) (node (node (node (node (lf 1597587) (lf 8560226075896518934540) (lf 1597587) (lf 1597587)) (lf 103915996881045) (lf 778319) (lf 3457381)) (node (node (lf 14161207443) (lf 1044956069761974292) (lf 14161207443) (lf 14161207443)) (lf 466993) (lf 2056431) (lf 117661435084876)) (node (node (lf 127005338427555) (lf 855785095276462116) (lf 127005338427555) (lf 127005338427555)) (lf 44535388921869) (lf 8523800679) (lf 9371981933915436531796)) (node (node (lf 8707709976289488437388) (lf 140750240579644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 121510330785989) (lf 3293461) (lf 124809335062566))) (node (node (node (lf 9597722763) (lf 1153003977508569102) (lf 9597722763) (lf 9597722763)) (lf 101716906541208) (lf 17248788697) (lf 3359091)) (node (node (lf 10201784466) (lf 1153012774138593302) (lf 10201784466) (lf 10201784466)) (lf 112163609419970) (lf 8523735143) (lf 139652339056726)) (node (node (lf 11342766245) (lf 8191183127821809025072) (lf 11342766245) (lf 11342766245)) (lf 8117504253868195217548) (lf 25502392380) (lf 1022408384407977998)) (node (node (lf 131404458745999) (lf 8560226106682844512324) (lf 131404458745999) (lf 131404458745999)) (lf 52232775720983) (lf 3424567) (lf 124807321976892))) (node (node (node (lf 94567664820362) (lf 1153022669206519822) (lf 94567664820362) (lf 94567664820362)) (lf 105015911276715) (lf 13208400242012188368966) (lf 3383707)) (node (node (lf 12483518602) (lf 999903580947988502) (lf 12483518602) (lf 12483518602)) (lf 1646665) (lf 202317522141232) (lf 9371981911925203976236)) (node (node (lf 12550774955) (lf 140750240481328) (lf 12550774955) (lf 12550774955)) (lf 114912858267791) (lf 141304358953183) (lf 140752723279892)) (node (lf 97318457409704) (lf 9076798002144061571270) (lf 3162439) (lf 1022435875957178438))) (node (node (node (lf 9731956877) (lf 140752253468686) (lf 9731956877) (lf 9731956877)) (lf 11658900734477227950124) (lf 860201) (lf 1425454)) (node (node (lf 12013854883) (lf 1153018271965249562) (lf 12013854883) (lf 12013854883)) (lf 14564270277) (lf 2056419) (lf 139650057355316)) (node (node (lf 103915460059301) (lf 8560136028093227171896) (lf 103915460059301) (lf 103915460059301)) (lf 14027448465) (lf 3547567) (lf 124809334964250)) (node (lf 33538930286629) (lf 977398781112287384) (lf 3490133) (lf 17181728988)))) (node (node (node (node (lf 17717329960) (lf 7674512145478718750734) (lf 17717329960) (lf 17717329960)) (lf 9002857885867424759956) (lf 8523604047) (lf 3457383)) (node (node (lf 1220629) (lf 6789095455934860443670) (lf 1220629) (lf 1220629)) (lf 13356277955) (lf 1859755) (lf 139651667968076)) (node (node (lf 126455515512999) (lf 8560226089090658467876) (lf 126455515512999) (lf 126455515512999)) (lf 1495237412451287052) (lf 974951) (lf 138553901154406)) (node (node (lf 11142049619144025096206) (lf 140752253845564) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 119311307415701) (lf 3260709) (lf 1022420481317765168))) (node (node (node (lf 10403045515) (lf 8191048001141289992206) (lf 10403045515) (lf 10403045515)) (lf 12416516248) (lf 140752388325592) (lf 3252619)) (node (node (lf 10268893333) (lf 7674638250666331865110) (lf 10268893333) (lf 10268893333)) (lf 1630279) (lf 8523735087) (lf 2080894)) (node (node (lf 11879653541) (lf 7231970450385677025328) (lf 11879653541) (lf 11879653541)) (lf 8707854109071898083468) (lf 139104127525053) (lf 124809334865934)) (node (node (lf 8781505959783715651726) (lf 1153043563551637572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 103367511432038389123694614) (lf 3473723) (lf 1022435875286089788))) (node (node (node (lf 112161729937549) (lf 1153024868229808142) (lf 112161729937549) (lf 112161729937549)) (lf 9224227824150620029082) (lf 135805324288199) (lf 3506559)) (node (node (lf 221199) (lf 1153035863883120662) (lf 221199) (lf 221199)) (lf 7047028807) (lf 974931) (lf 112161863598126)) (node (node (lf 12550758563) (lf 1153029268558086192) (lf 12550758563) (lf 12550758563)) (lf 131405532684431) (lf 141304358756543) (lf 1022424877619511318)) (node (lf 1466419) (lf 9076798002144061472918) (lf 3375437) (lf 140752723689542))) (node (node (node (lf 14026940557) (lf 6493929535256949604372) (lf 14026940557) (lf 14026940557)) (lf 139100905971885) (lf 128108541313192) (lf 116560312827956)) (node (node (lf 10773132750418941878306) (lf 120959031001114) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 15638143177) (lf 1728691) (lf 138550948364346)) (node (node (lf 130304007577765) (lf 1044939579503476792) (lf 130304007577765) (lf 130304007577765)) (lf 696403) (lf 3227913) (lf 1022408385884373028)) (node (lf 93091568025198314593337380) (lf 190221015138330) (lf 3277145) (lf 1152999579327774732)))) (node (node (node (node (lf 1384601) (lf 6493929531958414721038) (lf 1384601) (lf 1384601)) (lf 3825623079) (lf 140202699579599) (lf 3457387)) (node (node (lf 151738242203669) (lf 990876590483390486) (lf 151738242203669) (lf 151738242203669)) (lf 14161633475) (lf 16980484301) (lf 138552290541646)) (node (node (lf 3288670247) (lf 8560081975002093977638) (lf 3288670247) (lf 3288670247)) (lf 121510062301381) (lf 16577781975) (lf 1022418279878557708)) (node (node (lf 105015240155307) (lf 140751448555600) (lf 105015240155307) (lf 105015240155307)) (lf 9003002018649834406084) (lf 3375405) (lf 140752723509296))) (node (node (node (lf 13624369291) (lf 8560036925811680657422) (lf 13624369291) (lf 13624369291)) (lf 1414163272303001626) (lf 1892579) (lf 3375485)) (node (node (lf 14563877013) (lf 6936804516513626652694) (lf 14563877013) (lf 14563877013)) (lf 12027736550504854519879) (lf 16040911023) (lf 9297942734051098345516)) (node (node (lf 15637815465) (lf 990895283926171696) (lf 15637815465) (lf 15637815465)) (lf 52232238784527) (lf 9445872513899808129212) (lf 1022413882368851988)) (node (node (lf 3288719405) (lf 8191327260602071187536) (lf 3288719405) (lf 3288719405)) (lf 135804653084887) (lf 3277117) (lf 17181728958))) (node (node (node (lf 113809185431691) (lf 7305793436785970806798) (lf 113809185431691) (lf 113809185431691)) (lf 1548349) (lf 135805189808295) (lf 112161729380396)) (node (node (lf 778255) (lf 1153043560464629782) (lf 778255) (lf 778255)) (lf 5973352521) (lf 2023669) (lf 126455514972206)) (node (node (lf 33538124898317) (lf 1153035865627951152) (lf 33538124898317) (lf 33538124898317)) (lf 8781650092566125297806) (lf 9445881521099734106302) (lf 124809334931478)) (node (lf 417827) (lf 1549287205854937160) (lf 3408207) (lf 1044959922079203408))) (node (node (node (lf 1543675923) (lf 8191029990041315360788) (lf 1543675923) (lf 1543675923)) (lf 138551150149804) (lf 909355) (lf 138550545711156)) (node (node (lf 94569275629730) (lf 1153035864151556122) (lf 94569275629730) (lf 94569275629730)) (lf 647243) (lf 8389566549) (lf 117661435084876)) (node (node (lf 103915460010125) (lf 8560172056890246201400) (lf 103915460010125) (lf 103915460010125)) (lf 14295916691) (lf 3195149) (lf 124809335046180)) (node (lf 103915996995749) (lf 16980353229) (lf 3440987) (lf 6493947545257412608012))))))
set_option maxRecDepth 524288 in
private def p18324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ae650580a2956f284c2964ab58ad60ea2559c49f0a7115e62bc83dc956300dc5364aaf806e019a545c36b06020d62320c4c30c8129ae26185628bdf111c1c485ef0c21297e119864e94b701cc0354a1b898219024f6c49f080214e2327c3790c870bf41f8463d898210742ae463b85fe0fc21e8c08b015d0e061e883cf070202ba31cc2a7088d18de260855c8c6b01c4035435b89220d6a317c297059118ae17e89d88c3b0bec30e46298a2a29aa311c52514b518862938a8a8c3f02e4117460b895a286a304c07513d917a6321860a8afb193c2be45978c46165a2c1c6230b05174e31185e88ba3188c2e945c98c6e17422d8c5c90b6117ce30485f28bdf18242f745db8c12176a2c9c6090b25181e315861e8b9b18ac31445a98c7216a22e0c5c10b9917e62e085f88bd717042f545d58b8217522ccc6070b31172e31e85ca8b3718ec2cd44dd8c6a13722bec62f09b9120e3108482802f15f400b457b8af6005a2bac575002d15ce2b98016946f129c51b4a2f8986297a320c5250c81274629189d09413148c51743bf8a4e0efa476c12f1411158629285608abf14942af45638a4a158a2aec5250ab91596292856484bb149c12e453d8a4614f2078c44301e1119e21f846688cb10fc2324463887e118a230c43f08c10956293825484af149c12b42598a4e096212dc52704b5150629185408a7f148c29f453b8a4614ea29cc5230a71212647680d710912ab6032803900761272484c87501ae242235fc1c3038a1afa555c1c30dc12aa61648441053a13e2553c4f9012a2a9624b8495008228c2551c91d124e088c4594aa192e20a3c4a24a9d801e001c185434b80e60d2c54e4a9f85360b1a54ec03b00cd2a6e07a816286c7002c184836295330dec1d245b3818208ba259c30106bd11462598517021211422b8c5710b652a5e27e852c8b4318ac2d04a9585fe2762549c37908120fca2f1c62b0bc52a4620485448c97192c307c5c7052116ae07a850504d20764115844903ee183c31585aa951f051c13189d68b47193c2d14a8d823a1e42541ca83002d2a2e0d081a704b92a2600b8a8300952a1e24981888c2b185431c85e0950b18ac30744af895e113a2bbc6370aee005a2cac0170b2a03da306c60d0c721912089c1a3022518c6321863109b9162e31e858a950715fc2ba4a81817602ba1b1c2c906c529fe11286530b5f18e42d74a7d8a0a18ce31c863309b9161e31d85868aff18f42bf45958b2a15d253dc3e30af3005c2bc85f68beb17d431b85e693ab275414840cf81820092066c0cf000e03321d4c4ff0a550e861d084e5075129e6136852e93b7149426189da8b7716ec2e4860494ef149428d84bb0abd285e2918a1694b7296c2af45f18c7217c230ec4ab06ce120c30e83428bcb18242f24a7580f20092539c5c90b75185e315861694e3151c26c823c8bf7193c2d985fb14df099426dc0c713ae08fc24084da8bbb193c2ee4a6d80e2019a535c2b9089d29a623584ca94cf273c532c13d0471298e180832c94c315e400b461d8c3a190c2ef4a5187ca294252fc5270502158a52ec45b08ed15c62b8859e94b713b412a4a598952151230fc61f0905190628e855c8ad715ac3204a5786ce133a512c2fd144929560a9849c94a7149c0a9828109861594276825c949329242f84a5186f60f4a527c52702a60a04261825509da1592526c64f0bf528ce1fa83f308fa28ca25ac4b50a95171632086430b89292e289854887af022c05a41d186fa0dfc00941cf83a2006c0e743d187ae13ac1e84a498c72194a523c309060e004a522c50f095e151a521c13f08ed290618089fa93b70a042af461b887e110c08946038ae2186c241456d8ada180a326c40d148214ac31f85710bf619344ed4a41881a0bfc25a84d109a615144ef83f08bfb190c2fe4a3f860a0c0c0094a3d8a8a277e4ef85fc9477003c065429f807e0a7c0498012947307142654a3788d6114251aca1f0ca528ce26b85449463110422180128bb318ac2ec4a2f87fe127c29f4a2d899628ae32086430c4d243e0968127121d28a64e9862493f7128c4fd4a27815a0eda512c6510ad617f432685710c7e14ac26983f0944712a42a34a21838a133a508c153036d169e508864c8adf15bc2d34a1f8c72185250ec1490331286e0a281c10331286615c8452942f0ff42838538942b17ec32785d6942717ec508c64f0c7d169631585a48af3188c2bc4a0f852e0b1a10ec12f01d20402109c21309ce0872506c13103460442505c089010e13e21dfc1e104a90ee61dc83bf09f1117621f845d0939282607480fe940f084c502c13b08ed280e10b850b0561280614d8301058927fe098812f030d27f617282e7065927ee293814f093927be0a589ee93f304cc01249f7810a028a4fac28309860a124f9c08513e302f405149ef897e06d24f6c17903a927ae21f85250a3613e24f4c04f00a2128c0c345958c7a16524f3c12f01d204522e7c63b0b9d14c62d985b90ae215b431f860307e6134c29844db89b60fda4f2c083014d278e262836293c3193c2d949df8ad619424eec1e10435276e25a82ff0a8a135c1f845c78ade171a2dac6430b6908ce2fd85710c7e14aa118c233003e08c24ecc37707e1275e063824093ab170c4e9c64f0c9927462838540939f0064239c01f03a911c6238802308e5) (ReplayFast.packedGroup 6 0x143c3b1807f013216342c1804500521cec03881a703a5300e1048bc8968312845f784e30a8214ec2188b40980302f45ffc13d046d2ff60178068968310fc2208bfd16820b1a4ffc9ff02292ff625084e317de14ec2a0848d092a2fec09e842506be01c40e981a717b61ef25fdcbef17f52fe65fc82e105be1f9a3c2c7850f3a047c3c847858256048c3c24bfb97b61e7414687b897c30ba45f04bf997b61f7a39fc74d0e8e131c39f4bf797b61fca5f9c02117e52fd63ed879b898e1e6a5f9c023047117261d685c897e302140534bef97b62fba5ddc0b717752f262218bc897df2fa43f685330fe52fb627484f3087e11041ea83d3069a0b1a5f5c43f088604525f4c43f08e12f9e17b847702822f322f7c2a70bdd2f963e583870fd12f8e220839105612f8621f8441077a0b225efc31f17bb0bb41574bdb887e2f6623586b097af02f40544bd5887e2f4e23586a497a310fc235867a8e1f10fc235870e979f1eac147879c979b1ea4147879a979704540d9459b8b3615ca5e4c13902012f1e0918b86978b1eb4147879e97871f4c3f283b10ec12f060a0822e977f02145dec031146129761758a5c8b930b7c19d82bb0b920da22e8c2d5052a0e1c15e83df87be17442fb4bbb8106028a5dac0bb078a2ed25dcc5910bf20f7252ec13514b92ede14b82b0976b0ba41f74bb388be04525d8c13302292ebe04180b7016127b628389ec975b01d40274b158202087409d8462888f0a9c223451f887e147c1bd8b14944f0adc5134b038a26151a548c13516050b0e161851f079d27262888a90936f10044e84893936e224c4e44bab818e240a5d4ca730cb2151a5d3c46b094e28e25d2c28704a918462a3847f0479176e0e28162888f111c18985db0c21041609d810497470bc415a4ba185e20aba5cfc1c505212e760a3823c9737159c50b4b998172050411b4add89ee2e3c56e825a94c70dac5314b9789da08525cac1e113ba085405e80a48bd317a4313454594521512595c2650a5d03de0f980f694030b241628a0116552e4e047808d09f12e46017806f009e01445a6806516fb0c042628b7c866f0e1c03f809c865f0cdc244832e971f079c0ab825a971b0b4414a809b0b820aa25c5c09f171329842c6459d889a042c15f85d50b390f0e22b83c305912e1e03f8b858aea162c04d4361870e0a54154435b86b60d825c1c4bb0ac92c7e00f8b1e896713042594b8189be13ac1d14b7f890a12441994b7d89462c322e0c5c10b212dee235871296f30bdc23c4b77818208da5bac08b15012dce16b857696e3008c0e94b6f8a0209ac2964b6d8912126c0c34b6b894214242a0432786360c9c24e4b69828213625b3c38b072a13e25b2c0910062092c0684b6383ca08d25b0c09109f12d7e03f809a96bb0dbc1624b5b81da0402101c2030145084609d800d141608440804b59825e04425abc45708ed2d5604280a496a7020404d4b51806201422c7c5990b1d0176014805c969f0e541584b4d805e01bc0334a7193a627845384b4b8c0e16dc32a8a70945b28b42954b49827203fa0fbc1d9045607da282c5030a0a1ba2306c60d088d2d1e1c38676968b02f410d478d8f9e1e3422687e696871d6c1d787dc968300840118236948b006c5a04a358036006411c450f817208da257c50f148a28d42574b41803208da59fc14903352cf601082368c5f0b943174b3b81ce03da59cc17501fd2cde3a681f50f012cd613082690cb92cce0d3807103992cc6005804e93b3053c59689d8965f02fc0544b2d89ce096a595c4bd09392ca601880ca964f00dc0654b258a1209cc0f0853b0916096a591c28102a6276c276825c9643160c2c6423f83b6098411f4b1f8032074a58ec15304b90e0e04983830016032a58dc0ad0a321922311c2810c45276625082750a7507760ee80ad0a3208fc14582248a63031c2984549956a1524328856d0a9611f44ec4b19811602c258bc0d710b9192611581d90449152632b86490a921344295453184ca14c258ac50b09f1090e302856d14e6195c1214b1380320292588c4bd0a3e0b0c23044d985ee11ea121c54b0a9211fc26c8242961f142429d4b0d82961272585c37707e515be26182810ac9120e2b7848295b30dac18084bd15b12c260178012960f02dc0574b058a2e18ca581c1e702212c06234846295ff016c25c819a95fb16ec1fa4afb8936062a57cc1dd047d14c6298823e95ef02ec05946238986054c3114af586f60e8a579c1e1042d2bc612480cc882f105c25a4aef83021272576c263028e0902575c14f04a92ba60f084f895cf19442b5852a95cb13f42954ae3807201b2570c14f077d2b7e0ab8add82b2074256dc033009d29261bb8a4895b30b0c1ac4ad78a3612ec2ae4ad5818a0972569c26d0a59292627f8ab504660fc43288ad2876b29241da45c98b92179a569c47d0a892b4623482b708c1169e2d3852c959f041c15b84668bdb0a5c1624389854e0e2418985d90bd92b361ff8ab2959712ec28d82e905ee1182564c4bb0a36119c2308ac7826a11ea562c0d511a52b0e157839e958302f41174893870e224a30cc2a90b82005a309c03700c917ce04585e5817202ba1c0c381001e0b1a1dbc14108f10d2617f83790c2618642fe85e50be60fe41a480e1076d2afe26181b3037205540334abd824615da55dc03700d9)) (q (ReplayFast.packedGroup 6 0x54007858d14c2117c49c82d105a624dc49d831f0559063e1c38c3d065224da0c2c1850916063a0fdc339067a3112070c1fb11060054006800f01c224dc60e8385020207b45c540e19106038445981fb002a01f411a82bd12760bd401280bb0b210af60fd80e11166220c15e893d01760bdc22b4235910607ec00a807d003a006411a893b08ae164649e8589870e2e1222bcc3301c222cc3cb879903f6023400a800d176a0fbc49c83ab078e0f0462189410ae60404503833b0b9e112c15f4235802a01f45c28387127a10b449f41fb81c222cc00787970f320b3c0fd8939046a24dc16d82d9127a24ec05d83c516ba0092070c00f0f2e1e640708939046a24dc22b82db05b224f449d8c270a3f03744a0445781c224e422b845f85d6003c06e8941077a11666048c4088af1e643cb80e1127208d449b8883127a0af61c3801500fa2e1211ac2eb000e00340078c1d03a204040f2850b16ae13e2070c883002a01f4006800f03f6136449e80e1126e30741c2810103da08465c4809c81c300340708015171107ee16a82d1127a24dc17b800d001e307408081e508ae280a070c211066d0056006811b057a22cc00a8927024a04b4485894301c20bac17b82f1127224f449b81fb11062974108c1ed020107ee00a8927025a250c092890b0242247408d800d0f2e1e6422c821081c30054493812d1286046c23d4015846a250c093890b001a046c080811b001a08d44a18123123a0454093890b000e03840e8838500fa1e5c3cc81ed014207ec441845f013a24e42c885f9002a30cc49e4015857a22cc00a8588846b003400380e103a2046c3cb87990b66220c28f893905d608d448e811d121604045ab81fa8b670284560451f8a3e07b4118451f81c20e1415e88b3002a046c03e809d0b2217e428f893708ae24f42c4c3b107b9115e17887990182115c2c4451f81c20af4459811b0f32297449e80c10b120bdc22bc5b308ee2d8c28f40e19766220c22b823103da038449c82bd1166046c0078c1d126e29742e84bb388ae08c40f2811b001a1e5c3cc8089041a30ac27c891d08b3116408a4a5d8762005419b83871771115e11880e112720af4459811b001a003c4a181270246242c48e8209022a220c22580ff188e24f45d984a308ae29725d9c2bd116600344a181271216046c091891d022203fc0a58c350315297615989368ba32ddc49e44578762174211ac45b0229038615e88b3023600343cb8799188e24f452e8235110608c411b81ed03ca008407089430246247408a845f09f2024c06a88e481c30af44598015001e307449b8387066e16442fc83dd057a22cc00787970f320eac1d78b8d1282115c60484f91086024c07088e4846b046c00687970f3202f4505823518562ecc48e4a5d8462139426f87970f3207ec485811d024e247452e8942988f046c5bb4b8d85d60b222c4cc3307c7030417b83ee857b311c0418883023601f4006800f0f2e1e640908125025a24744858943022a116c22c8939172608742858c1d126e0af401080bb127a0e1c5c6830d07c50af6096894302360034090891d022a116c49c800f024a242c3cb879908b22e4c10e850b183a24dc14a81ed0896020c441801500fa312449e8387013a16242e782bd075602ca624c12d1286046c26c4c47924e02e408d8236988b019c4214c43811e00340fd810087c7003c61e807d013616442fc801507c531064218c3f81b6035c459808b11c930f61c28387055a24da61dc02b008d107e28e841f182530e616982ba986f0ba41624c33986625042148944986b1e5c3cc80db1722210a619c3e5185930c6017806f00a130b606c80dd185930be04180b0985b22cc60b88e48ac713042b14c2b8242047449382091215082e50580a483f7082c0fd84f898530b4c19d836885330a641574c2785e60d341de82c487230ca41c882ac984b0a5430c4c2383f60402610c4bd08c527c610389f093e7024c0684035840e27ca019c033006a127260fc3c1182d307617882b098370ff460cc5070a79305e05d8b18982b01bc0274c1389821592538c14714e1286e20f8a1a93ab144c11589d50a8d2dae13b8b6a86af0d4c1ab849c982302040f98098981f0bc423d4c0d9772026a605c00b00d130261aa82c4980f0d545574c05803200741f747af8a1204023d2c7a50f5d2fee0c3818d00ea01425f7c3b10ec52dee09e861e8f4b0a2c3d24741806e28c20f7c1ef0ef61e8c0fa8740968f13cc27182a1070e0e945ea4a8d887e2f5415387c988d61c023d8c7b10f920b643ef47778eee2a343c04b4583ea2cea5a0c06f005e019211ccbe904722d045ed87aa96832fbc5f48bdb167b0a2c3dc4b37966e1e8c1468794966f0a2c14787968e7b10fc5bd41f1816e020c05241ef83e21d0c0f7873c83e307c40f9877c847308e43e1c43f02822cf423b45c9852a1722192c32500a11ece1188b45046d1dde09381230eed1ec617082dd0f8516560738594847312842718bef0a82125c5a08bfb030e063409e8239017a08da3a2c39d06520aca11cc4f50882138c10d8bf30472030405c874506520aba3a2c7b10e9a1d14222873c8f6313cc27183a509d20f5427a821b166e1ecc3aa87b10f6e0ec41c3870c966f13cc27183a517b61f243f38b37168d2fee5e4820903da04e40ad8bfb02ea2f6c3a687270f7a) (ReplayFast.packedGroup 6 0x2b060068b8e9547050423d426784c22a8c2b8826693ab12a413481c513a92a8e07a81470bb52a0e17582c494d3070c534400d8012003406545a78b4e151a228c46b08a1099e0ed8267173929c61ed8b4694bb0b446124349881e0d22426c5131099283e1318a70940f020c5834a0382822de24ecc4a9160526fe08e8b4486c30b541b040f7824a03da0bac07502e91e6605d8798937b0d4452d429584e60a524dbc139184524f609d8c0e8c5312c4314493984ea2762304c1371671044e098811287bf04f4304406f80de0f7a49bc02f182924761728bb6921701bc5fe48e585de2f8a459c51b1705220e24f89b68bdb0b942f6486b85ca283a426cba913ad210e06d80dd1099192e13581c30c962dba400cae71605152e0f2854a8b7316e42b683f684ef09dc58743f5881a0fd2067c13d019d119625f846482eb04dc0ba81d48f330f1c058420d817a02a4106820a8f2f01dc02b470d85e60fba375c49f0a810f7e0178b4d098a019215dc3ad07be0eb419d82ba8bf301cc1a88aae8bef12241af45d1827a2c7c11b45cf80ea023a2d9c0710c25167656484708b1306ac24e403d807e00f424e4585807e0c2a2a5c1e30025117e09f847a88b301e41ba445781d22d621e5c52715d10f0e0f181e5148d0c4e17d8312857f070c26541b989d212720d8c1b9092606c2152c4ad03350a561df85090423122c2a041fb8cb2152a070c6510b6a2be2015c02b0659024622082b0811f00c4027405390d626fc19e89bc8057128c027832e802b00ac00a83ab012222cc00f80b2802b02444598083110600ac00a807d052a24e4029808f128604ec0a0890b124e07cc108802b011e250c14a89390ba224f402980911166020c441808b11ca008c00a800f08be30f42ba8801061a15fc61d408f811e24dc070893d052a24e402980911166020c441808b11ca00ac0118015001e07ec61e830d127e0ca44008235950630ea0fdc0e1127a0a5449c8053012222cc041888300fa3032047c08f052a24e404888b30796250404583b0811f038449e80911166020c4418387054211a414a8939011e00ac011800f03f60b3c26f83a50e1907ee04888b30106220c0158133025e249c485821303e61baa070c2950bf1014e04888b300a6250c17182351279014e00780911166023c04680e11276020c441808b11ca00ac00d801500fa001c09a813b02822474485892703e6174449e81fb013a16342c185971676056c1528c3b05b6200449b832300a50a5604888b30056007c011800f0f2e1e6414a82d505a224f449b8b4f08ae0f1c5c94295812222cc0418883002a00ac15f891d025e242c099892701160a5447242bf8056006c00a8007187e210c03383390786242c09d82be87870f0c49380911166020c441801500fa07cc5c48098857f250c2268a5d057d0f0e61f8843000e00ac00d80650322019c19c801502720504485894301ce16721d8c0d911c90a56530858d18210246048802b00460eac00f829508ae24f2167c2c518420b22049c09316c10a5604883ab0056008c00783b1075e116449c422f8052011a0fdc02b0046003c1c38c3d158224da055c29518710246055802b00360054003800f01aa239404980910b6624ec07085730b9e037461f8941126a210c30981ad00ce301c48e8aa3067224e40a082bf089a250a015c02b010a020c47280d51165063e174802481c30b3c17082d3128624e43cb879905b20b7c49b893d169e0f0c27c402b8bee03844a1822f127a0b8c4418a0312761624171801500fa2e141718015000e003c1c2802b003a0b9449c8b7303f6179c1b4830d056500ae49f808b11ca0b8c00a800f187a063c18688010056011c2c0858516e617ac49c83690672036416283cb1281280e44185f7011623940708943045e24f4171801500fa003c501880100562d5c1768575170a15fc5038c3c96af03844a1822f127a0b8c4418589802a01f42c44a03910603844a1822f127a0b8c00a807d0b1201dc50145f781c2250c117893d05c6220c00a807d0bee16262c489368bef22cc0708943045e24f444182e316ae0b8c00a83e194c217dc1f04b57802a01f400783ab075e0ec44a0893905ca0b1419c834d0aee2e1449d85e7187a0c341b44ac1863e24fa52ec5d5002d280e0038a02940f0c340234a038646014222cc459128108be11785f992721746174800f0bf20b142e88c408bf30f141de851f8a3e22ca2e8c3551282037445983c518590c9603b83248b67001c06e8c3f1282210c1c8c35100e6019a117c01501c2250c16b888314c216345b9858100fa003c11780210182249c2e88937170a0e441c285b28723220c03e800d001e02640f681f3121603f40ad804b10020e4449f45d1802a03844a182d7110629842c6807d001a1114485810103da0262117c01501c2250c16b888314c2163403e85d1116602640f680dd128210a41178aa08ba3220c03e808b11ca02640f680d91282187c2148aa08b670c34156459185ea11ea22fc385070e24dc49f82f106520ab222bcc3307dd08d66198bb481c3220c0708234854b0c3416782a5055e24da11ac07d002a2e14167847a81c3220c007838501c224f41c38c1d126d03861c280e11216220c49f82f7046a22cc04580bb11ca0fbc1e080d9128108d603e8235013207b40f98927057b03045e0423585ee))) (q (q (ReplayFast.packedGroup 6 0xb5602a8b4702b2096a15dc2d50575101e1bc84070c752ee6131866c976b0bf430341e782ae079a4dbc2651845120629184808c73140c31c40ed81da26da5cfc4a113a114b628d852c96e3106c28e8b70956714245594b718aba27d42b0437580420dd259fc50915990dd600c8374847b052411e4b0d84ca1ae2582c66d04ee1a0256cc2610cfd2b4e14b82ae95a30e8c1d383eb055d2a4e284853c94ab0bbc1d34a4985420e9a13bc4a104ed28f621b870d087105a60b48177093928de20c8ad8942707c41e9408d811a02d2426c1471099132617d84c915a20d0a4efcb9301692006254880093af279c0d949c7828e0bec3034947952624d64ef89c8925f10fc23887f29123124c0c5470184662a5237fc51d09f11bb6507859e83ff07fc27c46e5916a036c42246d784ba1b36276856487e728f43154243818e104412183f28d9722444e38387136918ce4ef840d152918462048a488b4f12a42d344dd89ba18cc53986530c21191606f885687b313941ec41cd82620732314c52509862952305c01d16e108b6116825c8b8b031458545b986020cc215ac2ed0569166e063892e8afb00f40654553807a3022296c4bb08c112062508239161911f617782b488a7051c13185b888a3070c25684ce87e306f40c5433584d61a02195ca1315c90b8e1998c0f0669090617183e0845b053c13f41f783ee0a4407981bd0311089e1538312844b0b6c1f0419993ae14a42b489d7033213fc13282218a5a17ec31f421f893606220efc1c3095a090406b8b3e8373147420d856e8337103c54a419993ae1a1c0dc819903360ea431f8a4d0456087c0ef8405083a0ddc54a83f30db61b9c06281e11639077e10f83a90c8e173430b863f044a0ddc11484ff0a520e140ef84c302a6294c527856f049609fc26f850d065615f45ae8221043207c445a41df9166077a112c8b3037a071435e86cd0986054c0d98517020e28da10fc1910386073c5da81c3129622cc1d486470b9a12b426782bf05c208b431f8a4d0c2e169427f8529070a0ddc4a4842f128e0a2c49a840304fe0c340f082250a1a14742be821f0c161b3436583ad08a508962b2849304ba03145dc8b8283370a0433784ad038613fc1bb852b0c8e18fc2d28a4d044a036406b83f10902066a112c3f707e6120462041998372066457081d7845619f20ccc1b90aae15442aa8281045619bc1d486470b9a0afc234863f149a185c2d281c30cfa06640628be2833312b41bb83f7177212040cd819900b2041c08481d71282118c38341d786ee24bc1f98bb908161bf422886ff16221c020dcc1b909fe075a0efc6bd174e1b7a0ebc1df0cd106e60a784ff0a5618fc52683770a4a089425181b9080a155c212855307e22b8417c82310f5212720dcc4ff0a5619141bb81b903b22c142cd82810c9619ba0dcc2250946053c27f852b0c7e293432385cd0c8a0ddc292822715c222cc3768b0503ae097406283f717720be437384c103722b9a113c2810cde155415f867d17c603145ed83f705f227ea112c4ff0a5618fc5268225080a10743158a950df9089627f852b044a18fc526864506ee11f40ec8b05044e166e45986b0844f0a0432582270dad11f637282278c5224ba112c63f149a0ddc5708be30502031449783f307ee1b5c240847d1885077e56985c5173d042e112822703be166c0854c4581020262621c1c30c8e1694620c0df03352e7e1368b9e987f101431545bb818e24bc2dd823e93af275c35b4c3d86ce0c4a120c149048130d601880d09867001c0524c2d8042007c23d4c2b939e2ffa580c4ad0b4a17343058a39020e2c020a6c1e30299309e25d851b08c5304e2608940855b0bbc156462981b218aa1a4c2b9069218a2573c41d182505360a68ae6984b122424d818c92830c044a049d78ace1ad22dcc377018e0bf42dc89d6861f0c3c2674c2384c619aa069c00b01a5305606f8844981f0dc41584c0d86d60c0419940d3801e034a604c09301a5301e00f801903992ff6146882291930a2c411c8531192037c411485381ba036c42948439086231406f882097f702f45aa4be3829e0784138825a95c309c45704bc1815e00643094bb986ee103c17f83f894af12ac52b4bb7881e18aa4b1c0df103d0ec614583b092830dac1af48b992c6037445c43b1876225025dac42512910cae0f081cf139e130c2b78b5509be2ffc5ae8218863b0c74195849c963b0a0458e492f86ee0bf41fb403380660142471c8e301b224ba5d9c137001a04024b5c96b051a24a25d4cbfb006206322f4c5e909952e761c28402972f01d402b4b95890a124419642118422096a51dc00b14752e2634082690cd92e0e00b85eb06d11b060e286c096f308ac3774b6380460fba5b0c077011d2d7647681b30376131609b8b4e836306cc0d884c5155d2d6605d80b0930b04fc0ea403f807e00c4199497d8126032a445c98511160e1c4be407980f20752360c1c30d81079e0f3800d04b92d5e0dd8b4f80e207525a3c03100a92d1651c8b3b8c061892375c3ff0dd52ce60f08b39010a27745a48216967307845ca80ff003e04e40528216961f00fc0654b0789be2e5a57fc0b9016112e655d806d0072096a241c4b9037e05142414af98816237a320c41b0c81112627e8448857f12b415f4ae98f660852573c0f901e1120e17f848315fd) (ReplayFast.packedGroup 6 0x4fc5e646e3887e110c2ba87770f4a044c59b46dd8fce2fbc3ea46d588820bc43e08c1c8da70d3c43546cf97d22fda364c4f30882138c15982af05de0e8a360c7f30e221f82359c44105da249228bc7eb01c61d7a1d9c5170fba0cf43e943af97860ecc1d683af0eb10ece3e783b30eb919c60458bbc8a2f0cfc1a087cc899b1f1426687690f96109428b44cd899a03643e3461b831209fa30bca190a7517be0418a308bd330cc0274529887e11042f745178f8e037406f87570dc21cc2266c4250f95069609881a50c3512f60d386128893048c2ba41b783760adc0db415d81aa035c39540f581ea10fc238815c856f10fc22182238262045207ac0f50ad105862218441006e02140094109849209ea07ac16101ea09cc11c8109091a125421f84710e2a1ef437186f90da61c645478517094e07142db879d0c2e17340d3844f099a1cec15b833d06ca0d7438540f596f2088c11c843f0d9e03d423584710f55088e5bc823901ea07143ca822301ea1c543d5422390a226120b0c22301ea1e8c11580f50dde13d43d1843f09c6058219ac4f50886138c10a82170c121c22111c223066a08e45c44335866a1ae2111c4f50446042424b844904b617a429484bc8bd313d424b81090446112412d843f09c603d410a89e7091a19c436a86fb04721c1414281b2889311242f48671977208e458645e989ea125c2f48ba50da917a607a84f509c6085c0428a31006e10fc10a89e7091a125c0da870504721ae2224c0f509ea138c10b8085146200dc21f821513ce03cc24684970ce206d40de8715094e17a42244161842a085c4f38a0702c1088e21f86b2821310fc22181910232088c21f81090d65088e143878a82c31d54111878881eb1f0c0ae85690dba03d434087c3091a125c11c82311106066461587150f021e7436081b5126e1c9c0b087410d91220e243844109c6285c56682b28e1f11045ef46dd8dba04e45bb46dd8272300c07a84f30882138c11b802101220abc1fd83a28d0310fc2218bb082bb1c543f940f581ea04e45e4820909e6138c0ae8b77074905760ae80f502722f24104870f0dba2ddc4dc415d888603d409c80ff04721f0c2b487f281eb1c5450a87c303321e0427984e30d5205742b482390a6603d41d382070d01057650a87c303321aa43c087b90ad210fc35984a70472220c336869702ba0bf45a24a19840e2f5a50ac7c313a71fcc3e584450f05274617b89cd827e11da382c4430e0926e65f2874e8ea31d8c06a87728e5b1d4406d872c92830a841d2492586460aba476c43f08820f14164485b872e1c5a3e0c3fb055d1c863e687c106221c823a0c48707fa274411c849509e61104271820707462b442198429066624dc3a0479b8f361fb242bc7830f5a07cc3a74851887e11d600e84748eff129c27e8a2c8e2b10fc38a4741891a12541af843f0e2a1f7c3f8873b067e1c2a38bc2ef01211c5623587188e23131c3cf470981062a92383c44302e61c1609b80fe8e072fd43f646fd8efe11143e246f78002026a370c08b0e811b760cc870e88eb006c23a46db88361582116c22d04ad17de24285f68da3281c1e946c58946298a23fc4a10a81067605c8b18832f067423f81968c6f03e425a4633846225e2308c4a104ea053c59685408be3035c42d45ef85ce0b22270c51509c111de21f847688c7119c231829b150515ae328856b14f1142e46485571196036c42b4509949a274c51944e1896228621fac2ff07e912f6586868a841b016410a820d043512d6476846705d6118a230c84f01b6231a1f9c379018e0fe2083cad7020d073603881a50399065649f8851032a249215fc0cd16a2053c0c542a5956e2a52083c4711399016602c85090a16138c26f82a5096a1c441bb84a90bde1c54288840913920fcc32a86530e0616942e685f10c221c5c25e84610dc22aac15f8b0108d21b442318a41020e287437b44618a12184438b84bd09c6138426f8b7d0da228e42348a2708c1184628484e309c229a45d386e116fa1b422f7c509096a016428587110a8615a415284190c2217bc3818a3708e210444e645ef86ee142c27d84e509be0a9c2f783db05860f3c238891d13711846234846b16221c5a2fdc5110c2112d602c84fb10010a9602c85090a160a9402c85090bf61c242068633096a01622fdcae50c7e17164e989d8854b1c440cdc64d0e09016628584df0d6e18dc37e80590e0a066457286470c7e173452685fb0de6276c36d84ad14d21c1c25d8b0115ae1b1420285c517c501660cd86b7098218dc28584e309be18f420e8ae7128201640cc8ae50c8e18fc2d28a4d13c20a9453786f4854b130452082810d8e1b740a281c105491bf628586a7081e18dc27d8700869314541a446378a121ad20cdc6b70a12142c26f819b0e221c0c15386370e122edc50a8c3c8c6f066431e419b833618da228c4510a5518e630584588c6f142c353419b8d6e0cac0cd862b0d25066e26f8ae50c8e2a140cd8405033218dc56b86fd0e0e11ac31c46fd8c7a1bf2175c2eb027611ea621c6470b9a0afa620c543033128ae260835889af0ba416444d18386295a119c4d709a208cc321445194561142439c87301b6237a611c367081e23f2607c56b0a5d192e115864a8b2b04742ca45cf82f2173a604c961110e0e1c4ab463b84ea2e7a07ac0f50cd9)) (q (ReplayFast.packedGroup 6 0x7fa1f3c4bf09010e961bd83e707491cae0428b2886af05ac0bd835686930d2433247239062036c44a41eb801207aa36cc4870a711926038802483d7001c0f54135826a0092256c4ad0956129c36c425584aa07a4065436f86de0db4012434b9142036c41b41ab83560d2c24e421180b2078413982108c6301b4035800900360442106c4f9073e0a8400040e181c22762105c20d00b2007c09c820b042d16b60ec8379015a18c42d686488e3f0214065430f8952051c0e28263141e05945a58625061d1c7631f8b2a827704ec0a082188e3729541d14719840a03f2376c13d0272061230ec21503c604422d2c2b90c3914be09b821482cb051c25481c50dda05920efc2650a5e191c31f85a513c2077a38bc05500ae001c589445186ce11421dac415015a0ed44e44667810a03222cbc9bf03ea165c2c686f88cc3201c4ad831112a50d2633083490ccd1c562798a4900011bfe29286fe89e313cc27584f109ca277a388c7af0a751c3e1798a74854b13fc1524097812e0002231c49108c50d26258834880830c2402046db8a3a1b6a385c05915e50f2e02c83ca842b016410a421b80b2086a10bc059042d1c2602c8b3887630a3c1d84097812e29c2380c28f12911bee54680008df301fc04c46d5862215dc2c0804700061b5237bc8db01b621ba371c0d511b501be1b58a8b06b601bc5bf43dd81162f02073c0e707b91b860c0816f06ad0f5613e827f0496086602c821887830f0457b40b9817202bc05983cd17250cf605f833d07a91b76135826d0cb5185616c8574889f113c30a83428bc70b6417089a8899312ac2e685e306ce13221b1c03706c507061bf80ca82c705140e0816280c70a3c4bc404182aa018c02040eb830a062c075810089b729344f084da88ab0b1416782c908aa0d7a36ac31105b21862369c48509260632364c41d0589189e60786268d67310c5b7461f890a157a1fbc37907ed0cee29c84a104f10ca6194886110c60cec42f460384c621322f5c05913b9179625484ca8b3f13dc1d3458f84ca2b622bfc4df09d60e9a28bc127099b0b745c344bd89fe1c02224c6030b3e2a6a172c2e515a50d3e03982e7069e302c16343dd81ee163c60843d5965e016410543418a46149c13d433d871a0e6427c4329865226b419e89a686530d0419f89a485eb08e420142f188861104584422f89d213cc1ea82e717d9069617a89cc819f03543b74001899a000442d88e5045e1acc17886c9061a1c5c1c280cf0b16112404d8b5f097a01f42f2871a819f000411780cf07ba069423483290d021e142ba82d708661f5a25ec0cf0df21c720d2c43f08e20692224c57f0b161bdc0234329819e133400088e5179908be0678be9099a0004472879b09790696266800111ca1fb2067c0cf099a0004472885b0d920c3438b838505e21c9411787d1034a0ca43b7422f899a000447280cf090e216c364849506660bbc21f86d317c223b428b8736834b133400088e5019e1c94177885b0d9227343f6830d05ae069439b822f0b0215fc5b98449025a1e3c34087a8834b133400088e505de27343f682f10e2e0e140d286e10f1e2f1c3af432996a62c8461d40cf899a0004472885b0e96033c2e784cd00022394194873701ae1dba194c0cf0b9e01d426686b300021c5c1c288e505de216c27984f5005e28c403e8095017623b401287d1023604fc5c282d305ae1f7a067c075099a000417780cf065112f6266800111ca1f6a194c4cd00021c5c1c282f10886182442d81ef013e162c35982ef087e12f45218328897b1e9c14587b486530ca417086e286532cf43d542f1899a000442d88e50e95000626682f10daa0002048c4430f0a18243bb40018002024409186fb06521a0437d432986521e143a980d50eca036c397839d0f150ca634087850d021e2c08d849709ea10fc22181130c3e17cc3bb820504b61d9414180d7034e1cba048c00102361bec24b8487088602445e480ff040a0ca40c587bd0a1e1d8c3a880db0e760e7603884bc86531bec000809108861824340878481231a043bb40018df61334178809100020e7405e8b550eda03540f8875c800302441ee87cf099a0bc438787e717f211043a48b730aea16042c585eb070a0acc186832900021c8a2f5c091099a0bc43878bf90e921bec2ba858b170e026c3ae807d0bc90f7626682f108820b943e0891c81232f6c1ee40018df613340238001013602641c281ed17e602421eec4cd05e21c3c21f84410fbe17ac43582e50c5e247419c82af07560e1418683dc8bd71334178870f0fbe2fe422087090e4e15d400b857f0bd61b7404882b3003a0c34023822f06d2009c39d833900cd1b7626682f10e1e2fe42ba858b0df60e141ce85790e9a0eac36e809b017201f40584709899a0bc43878bf908821d14194874d05660e1438546fb899a0bc43878bf908821c2437d8bdb0fce1c9c3a283290e9a0acc157838505ca1c2e2bc85750dba162c3388b530ee502060408b848e13125c243843f0886046c384812b025a049c09187950ef61e1c07f870713fd1c2608d843f08861eac09081150f211bee26682f10e1e2fe45ed87e70df61334220809105660074011830d15122f3c0ad81d48df70e1453d46f9851e1c7a377c73501be1f92178c2f10beb2f6c3f643dd85be0da42fa83dc85e3133417884770282) (q (ReplayFast.packedGroup 6 0x10cc1f580a107da092c05880cf0ebd092e4f5852509f215443cc846c83f309c40664181871a0e641f680a313ee09ec043822d13d61fcc23885f480530fac01481810462016440881f904e205e440c83eb0a4a092c3a284ac8497016421983ed074e2d341bf824b099702c404f424b806227ca0c1cb67065906060c0802902e2060c40c83eb0a4a11c428d84bb093a2b1c2314181805205fc40c83eb07da14940c082190b3e07945b28b4d095a02c42aa874083030fac014881907da149413d818107160e543f984ad0a9a2d9c5a6824b03d202c43a044ad82e20c743fc445d8a4a309c29684cd08b906060148b4d030605e421983ed030202cc04f41818afe167c40c84330d7a206a0bdc4c7051e25ca014c3eb00522a8c014881907d610cc292817b046209c410281f9043e06045b3855106160abc00780d30f3220aa185c4a30665060602c843307da0e9c1bf80cd016218c20bdc02907da2ffa0b5c627099d00ee25684cb0c1e18b2014c3eb007611c4014806d80b21dbc56440298052154c01d806d07d60fb413d8281016611ec00d806b0e4501b61f5845e807705ac2a985510aaa20641f5843307da14940bd816f0302127403681ff01f60df41c5832f061600ec03d802480db154c2aa817b02de149440c8181093a10cc0b5802907da09ec14080b3013e00ec036417b886605ac2a9802910320fb40bd80590ef618c640f880d098e22e20bdc16b0aa600a41f6815b04f60a040598433013e203440f86310ffe131c073416b8aa6155440c83eb0a4a05ec0b5849d0fae0fac0b9802908660fb41c2806501661cec3cd88168aa70fac45982cb0b3a154c0b984331035154e01485530eae09ec10c84ed0aca12145434757829e1b5c24281888aa722cc01483eb08660fb43ab821903ca154a3abc8b300520fac21983ed04f608b40f48553816211b6032874080530fac2198029030205ec251846d0212092410c80d3055e167a236c8b308e2206a014c81907d611b42cf857f0d7a22cc01485e30aa51af629281090aaa092410c81ff007a27ca014c46d08660fac1f6838502b622cc40d8173182e019442181f3005211bc36a446d87d617b42ce846c8aa722cc5218189049a0332236c39507162064292846d0aaa15443f9855288db17b429683eb08660fb41c28b19103605cc03281f30eae11b448787ca836b071435e4039898606d2004c00900722f2a10fc489043d186630c89728feb10cc08f8385000620343c4c4c7051e0d623acc13716ae073a2f1c2f714090b4623685e313760b444d74619851626322c0c8e701aa22d2001c5810005145e147897683e71d940f9887086b3186439b880a83e70374468406580e219240e4806500d6002c01d81cd859228aa078c1cd14da03c45238358808b0114147851680531e2401481f28dab0b843e58759102a1b543fa479b88de11b43cd87cb8f962e2a415c80d100a207c413c4c7100d209612884f8903f207c06a80d911b9207e45180dd1209027e39d809f102e2076263880c8f3b0d6c17483068ef300043ce84450ef1206e4a489a1098e26722f1c2d30bc5206627187148b3f139c2cf48178eca20e2406c80d01aa036446a46198c3224aa409ca47093920463b7859c8e47210c1478722901f037c40e47e58fca25b4146892c860f13041af835b060e0b222cbc765107e206c416883d0b2e2152406c8fd01ba2272403c89501b222ea402c0d501ba23e2401c8c501b2225a3ffc0d501ba23ac14788f081cf22544588877114e039c45647fb916a0a3c4b547bd8f7a1e9406f88ba8ff30a84000818302e20a6424e47f38a4a15443e2c24509f11d162a68b668cc304fc0124619898e25fa2c0c7f30e89000e33087f90aee18642c080030f8a011c40247c58daa1f143ff47f9900608d447447f385b20b844aa47e585160a3c49d47dd851e0a2c4a14517918222244c1897b0a2e24423ebc52d099b0a6c16241f39152220448984cd122d00a60f980288fab0b9414b8a008fa7049409689188f9f04c401247cb970e1f2c0f988c28f972e1c45547c79192210a3e2c0d50ff11f0606a88bc8f7b207c3d2855710891e3e42e80db11a505460a8814b01fd027e3c785570e450116442895d12a224b426688b68053027c2c685830f7a0114014886710c2133441347bd901e203426687fa8f6b0b042a5474592ba0b744a844cd825a13323a0c7410e8916264fa858905051ebe09b813d04251ea652389e28f4f212c06d88bc8f4b036c06e88468f4721a406d88d68f371d6440880dd10311c8e39d87228eaf1d5c4094795826e04f410c478f8e821c8a2d8c5b10c09183654b84fd0c191af60e186bc8d7707140e186ba8f17016409d89eb08f11e2643e80db102d0186030807a8f0b06f41468aa08c6f13ac31b81d08f0303e40e8477b8a4a02c42a88b928edf17b4162829d074d1da647080db10e91d9606f80db11b91d6606f80db10fd1d5e06d887a8ea706b422b46158b1618523a4c487092a0cc208fc7490ea604ac08f89228ea71d2448d812312611d26090812d0252247a278c3c909e10ed628883b48ae3197c2b886828cb72cd433982630cb51d1644d80db10691d0606b80d510491cee06b80d501b220aa39bc2d90da915c60a38263151e15c42ed473183c21a1a2b1c41d0ac51cbe51f89fa890309d450441ff80b2) (ReplayFast.packedGroup 6 0xac022843f0a3627ac0a58203030207f4058845f184d0116015800500060fb4214839907d610cc2928307008a1544032814a808b000c002843307d610a41f6802b060e011451582c9001e028c1cb8471185e2b840698065030a279c10487f480570fb42148003071a0e64002856707d610cc292805f060e03a4008855100ca00aa008c011067903a62208495039900ae23884c10aca13b4015820701cf2f640fc405f8a4a10fc28d89eb002308040c04003800a10a42928819000600445c88c128023000c002842907d610cc2608c31060e0d6c1af851b05820c24028807500222db41758c2101d2074458a805915a100460018005086613042148c3106be0c24028807500360fac0bf847b085210cc1f58307116613041af82990b3e291410c8af70ace10a42198109013d000e002800309463032001c42907d610cc1f68005021e000c0228a2b0022146c317857e80230fb41f580451456004402f82eb0309017e09f86488023011451584c10a4a0b942cf801100b2086c07d83a71552009402f86368023011451580110c9204c461380648023061410e8c27059e2f6400881010dda05d2022c353031a0792001caf7000a10a41f584330006146c12a857e8007043c40c856708520fac2198005098214940018471008a28ac0b7835708b60b04073827b17422da42cf821881cf1494260881902de2b9c0ad82710ade092415e866f0ffe070c073404586a62b22001c005021e20642b383eb07da1494001852d058230841ab86e1008a09ec02c8ad109ee086452289f8808b10cc573881908520e142928271049209141188b67008a207c3ff882680070014573810f1032159c21483eb086613041c2852502e628ac0b783570c5e0b242cf801115520164084827b046215bc08c811f00061e240224173821e10a41f5843307da00140b98065043d05ce18488190ace0fac292829902e609ec3c081fe82e710cc0b98ae7070a09c4124821d0462047c0018bd90f12270a087c00508520fac21983ed09820c1c1ad835f0a36043c0f28c25026e0bac0128c210396115a087c42908660fac00283070ace2bdc260835f06b6043c175845f043d043e260835f061222cc28d8c210536016413883c313d6074408782828537146c61088b310320e14292810904f615bc122845704622d9c421880d103e1f4c36a42558c5e0a64515418d94560d6c61281370c91062610781888297061412a820281df00c40e040b182621f3c0e5861c805727dc116827a8053121c24b818c800b10a40588029000a0e6405f8c2f072e149421983eb029610fc28d8ac904060b140c28b6d00162d3401580ef046f006c23d809e82eb1f744b7828d1261052e0588029000a0e641c680bf185e0e5c292847102ea08dc5a6818504aa080c2a889e70296033c0358a450fe9095624384970315080e05f8a0b04060cf211bc9f7006e0584333814f077e05f62a883ca82eb11c41f584330162001405f8c2f0052027c077c9f7010a2ca40c2807b01f60092058c005071a0e641f5845f016222cc4f58c2701de2832058c3eb0866001405f8065000a02fc0148c2f016105b65ec881e81632ffc3e34005800a0fac21983ed055205b45a68255159217b4162800b001e0a6c058802b148a1c8a015c02b00a105b615483eb07da00a40ad807502ea05b40be845f0f9e11745ec8237169a165a154c3eb07da00a412a851b09762b243b782c500b2003c0088b150162061422f8a65184e04c432487c684ab00142388bd9103e08de1f680b281a315fc2b2403f948a1f1a002c3ed005200fc0688b19000a0fac40c8237009a09545b68b4d004a04e43e3425593f6033211bc029007e2d446188a4507da2c643e340f78fba261a068c0310926155412a80cc800b00fc1f5843307da2064014838502b6149403a817502da05f43308b5108ba0c3417480d1063a167c168821b169a0094532811b17b215dc2bd85751386179c2cc85cb06d20ca41548a5d000a245444680f71301034603a8b51006210cc29284910a9a00ac1ca897c807f0fac2198029007e06140f280d10a3622cc2368251149e115c5648a3b09721152068c433005200fc0c285e303ca0c2c5ec80d083cb122457d40d1830a0fac1f6800d01a228ec01b81d115a20164080801b155d03460c2807b138612b41c28025023604e43ee835880e31214448403f87d600fc5648a3b058900fe21983ed005201c40bb8137099600fc5d98237042e1c2c0f280d0899701c409b81771032149426581690a4a00f454e80ca89971554066800d15c20402038c3eb148610cc1f6802902b61b4c612830b16322f6403887cf095a15fc2b2839d0b2d01c601483eb184a10cc18583ed163201c4256ca3b055d01c6038859f043629943e34029885200a2174c2e9059511b606982c5159105be0b78aee84972d9c19740298ace00a20c0c0bf157105ee0338740819f22cc26189d680530fb421983eb00520e641c680cf02f205ec050820104e227ac238818104960bc4265424b8a4a13e42a88799169a1d020fcc51708e225320c0c0a1186905ee05189f71776003c5a682c50b3a027a067c029071a0e642198181040e0284100820f03f2033c0bd8487092e06220bdc9eb08e2149427c85510f32092c0bd85808297052c571424b8a2e2532067c029030207e41cc838d0402))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc57b8025021e13640018025180a043c0ea842f00aa18c2012c567004901165ec8174804b01540028003004a10cc4e781cf0166294c13e803f008201140d181a70f3a309c5ff842f0426196c0fc4045939e073c05984c1116615943ce84df09da13ac26281a1085e02541d3862f01e1009657b8003008a001402a8433007e10bc1f683eb00ce01ac13e828300c200940a082130cb601ee1d887ff117d01ae0018055008a09f41f588b3076e20143fd40458006001402a8433007e10bc40c84c114a601ac545832f0c5e0a841c5851b0796019423480450d7e1b74306406b80aa0014217881908660fac001806700d601ec27284e700b2025413f84710b3a2e3c12d82c102b2004a03dc551098210bc1f5852500f620645c78add09f2129412781e9102501ee13f8245027611ea035ca530982149445986d70f3a11d42458aac80cf02c402ac41d000900fe49b84c106be12cc184805480130c0424f8332800b000c21480050866043c6028009017e009417b8b5503aa2ebc052800700ce027a004caf7001100e63b2811f105900260048005180a2abc01c403b84fa0f540a980ce8073000c0028c05021e075421480c1026100260018005180a043c0ea80390a9a146c2a880090e8100e60018005180a043c0ea8433085200e403580670986002c2b28c37035a119c08c80648073000c21480050866159c01c82f707c6046408784770f8e12ec459827f04fa00ec1e5846708c60a7422a403b84fe09f40f0828108ae086201cc003000a301408781d5086610a404f4005800a00e4395803a807310a401d83ed000a00e458c8003011e24dc01f403b87d60014001803b00f61364564801b166230da03dc4290076000c0028937086614b461b800b001e2eb45ac809e807710a40018005126e11c401d8bad000e2d640b6403b97b20d240e28848807310bc40c85670852001421980030a4a09f413f81e1007200ec0aa824d00f60c74068407b8a4a1214248854d030500ee21783eb0ace000c13f80590ede09f40f08429000a24dc2198a5315ee073c564809f027611e201cc3eb000610a4002893708662d1c02b8055172e001c5ac8236800b10bc002803b007213b4275817b00b21c6c3c580d280770e5c10e4039800a10a40bd80590a4a2bdc21983eb065e06dc100876f03c216745ec80cd103d001601d8039175e05ec050838d0866016400185250852159c002820903fa27ac50184a500f60cf4615854d0aa206342be825680f701ec0668bdb103d01ee52784b918562ff43bc4005807200ec2b3842907d62ebc0bd80bf071a10cc0018005087e146c45983cb05061f1c0d387c711660a0c28d843f0a4a01b403d8463094a162203dc135035a01ea036c52d184e04340d6807b031d001601c803b085205ec001806d039e130c0028551160e279c09b81510eb100160e784c3175e00142b2406d807200ec2b38429175e05ec001806d08d2178c10a8731069226dc0e2851e80db00e401d839300bf2f6407b403b80720e340bd805900be081c5d7800308520fac2b3827d0076154403681cf1486294c5588bd903e501b623880e68077000c2b3827d07d610a401c838d02f6016402f82e9072610cc29280110ade073c2ce8702807310bc01c817b159601b201cc43302f6000c21783ed0852159c57b803b00722ffc501842916ee04e42f5818d819a019201cc81900b2085c385821309da13dc0c680390f5e2d3c3e340398072019201dc3ed043e2ffc10f80030ace09f4214824b09d615bc114825f0cde2f640e1803a849710cc10f8a030006159c13e817b00b210bc40c87f31035087e0bd80030ace09f40f0842f15ee10a421982190bc6087c2bf856f039e206c0aa8064843f05ec001856704fa078410c85e300b210bc40c84330a4a0e2c5b387f30a9a279c40d81cf02a61d6210ec433065d084e1098217127a167a0c6c1cf0426085c3f280f30e6215c44db83670d7624fa0bdc0030a4a063405f89f70146003c0438c3707d6159c13f821d067a1544118817a843b125c5ed859d04b6196c3dc417b831a0e341cc80bf0146021c4f58007177627dc10e847502f50876001856704fe063405f80a313ee10a4219800717761f1c5368064801301ac0048066840317b4564418d84620804001856704fe10a410e81cf034e063210ecaf70006159c13f8429043a196c28f81c50cd1087613f8a4f0cde2bdc0e1820383d6147a100c2310ace000c13f842911660fac21983850c3208040e78a43149e196c57b820315621f1a101c7c7103e20145a782e1113221e408d8080840310cc001856704fe10bc21483eb07da2bdc459881b08ea04d455f806b0f8d07fe2438495065907e639d8853113107ae36e866b04d219fa0dbc71504950556124827c8193125c0db40398a4a024c27c80c902aa00dc0f5803913ce084a0e8c52512f9072e52780cc831b2bdc3e34003800605ce2a1816f83321a9a0a5c303056104c6421828f0f79047e06e8870821f008c087411985ee11e4087c01f07dd034e2a8851b17b22682060c0c116c62dda058c433085e18c2032c81f103a011640380dd01aa23aa015c1a3034e309c3ce4003885e000a002c1a70f8d000e2928005098210cc1f5842900060e641c6839700561b14618830706be10fc28d89eb07860602015c003071a0e641f583ed0a4a) (ReplayFast.packedGroup 6 0xb4421f844105d6058401a80f7059a0ebc0848471056e04845ce829c82130bac274848d092e121c2b48565021206240aa40a180ea008e01d80a1177e281c081842501a205445a6830d09e613a41e9848d09ea13bc21f844109c60ce45458b8d1552008c5f5821e81a330c40a840a18076109427a80a10e0e173c0bc827f05360c12050c03b084a050408684f50ce20344274843f08e215a42b78b4117b60282086c14100760c1c21284e9091a13d408685650ad10c1e01d84250609050601d84250886050418384e9091a15a45788564860f07f42128403061a0c1434082d1087e11c43bb850f004608c40f68307169a0ce42ba8b830b161d1c622876a860f10fc23882d1000213a4279844101ee0b1c2ba83cf0e7e162c57f8c4500fa02743b6430589ea13cc04a82f102a100ee01d830903f6100c1c282b70e0e047600087e10e52047439b42eb887e11c4103cbdb0ea1060610382ea80eb07ec182403b830200ec1fd830902f201d423985e8807710fc01d8306830313d4184870702f20f7c0c04309887e0c1e23886c0860b07f4201430380021df422287b88243048409681230f0d04863d581210f210bde21f867b0cfe2f443bf420f800219dc153867482ff0a2c3d64103888605fc107810285eb00043f087830e9e1dd43d681250c2a3042177c0010542274a040c38701010a363cf828d0f750bae24b84871792186a174c44316910b9e24b84f5090e086c0c3865a85bb1d9c06a8754823b1e0c08e879285af1e0c2ca8792812f1edc3dc80970e850b4600082d905b61f62167c43f0d4a2f5425742c598062cda04ec38701390b0624384e307fa185a0f9c1f30ee10aa617a8716843f1ddc10f429d8af21bba10fc00105421ec45c187d91686087a0a0c17f02810a3e000875b0f9a1f64147874685371e5428782188533281c10c428f866e17041b0427d879a0f241e5427b820206120c7c18f01ae03544104257801a045212ac9ed0a0e2b0a127c3ff093e3032125c37b05ce0bb41e784df0749091644789c5070e26ca11ec22b0dd108de11586e682eb21ac0ba8331003a2a7a0bac5b902ea0cc2029c5771706179c0298c29067e219210fc3e104820b6c4d7421d8a2629fc58141e58472053c250807103ca1272075c4a301d503060608c188307060c11e41a186f20682109c3fd173d083613c8a0884130ae409d41f989d207e2100c27508fd0026200800883fb138c2798941000107ee00082a10e9107e627184f509e608320f9c0d50ec107562f888f8838307040e8c8051135070606a88ce836f01dc3cb8adb064d069e275839e834701dc5a841a1895224d41fc419f8952251a0cac70112e9063e44b80db1065063646680db10b1062e46680d511ed060e53981fa8303086413f417b95e200aa0bac30500d105b61a087c504f505760cf81a9093904c609888d901b621b2050c0a10ee5054639d834b01ba203a069c0d310e5052e0458b2880f701ec19740c9891a03220a0c1390e3104ee258844e826b22bc06d88408263037406f8828823f30544a5411984e60332088c4e30db1043e26f83d8821b0924068406380c6253a07bc495091a0d7a03dc2ef00f611f2078ca2314521792074c545099d001600280d901ba227a073c0730c25027e04f80d501b2237a069c0df01ba20ba068c27d04f605fc10c401189422e6a001caf70006004456b847115ae2f6447080dd020d033e124805481830304283827a81830cec13d40b18f4a258c45d40a585ba0b5c4d540a181b2035c438409f914a0374483408995e2015202fcbd90ed1004600880cd083a004460f808904920a0455d866f0006070c3d385d100bd0226008800d083a307c001878f14ee2abc5588abb0036130c0a98bca810f1564412407b865e127c0a5833280db26dc32e826d0d110196032896880d7057439640678946062a032c921089a2562030c1a70c69017e230828b0a1501563c28aa1051624ca022c55b0e8100462108010807f2b1447d401180062bdc008403b82f22e5a015c02b1076036c452402b81ae035441740258f8223ba008c6e31205001648080d511b1000e2198005004a02fc5aa8055000a009405f8c05175e000c05480a500b2022404389eb0232043c0ea8064800b10cc0028025071a0e645d780030a4a00ec20e83eb0ace00fc022855100c213d404381810022078c0f08283008200ac02f81a714861ed43d4405f8e6207f44db807a8057009405f8005071a0e641f5841d008a1544030852509ea06040f0828303fa00441c98003007e00ac036805e808b001420e88b308e20014012803b083a22cc5d7816c807700141c68399017e130404289f7019a003451d80cb03c2291c01b89eb09ae0d72012c433085e00940668003008a301402a8025021e07542b380c100ce184c140803b149d019e0028055000601146028025021e07542b38c170f3a22cc28d806704920a0402c800d0cde04440ca86dd0d7e1ef2033c4c10ade184c1af849506120742022c025000610bc2b38819019a00340338037038201ac2a8815505020e741e586130462006c08884d9184e0112035c025000a01540338037038213042178a3b1166159426b84df15162b42033c005098201540128003019a003421788190ace305c1af879d053e22cc28d8155079608c43e340618a4a13e44f580e8804b)) (q (ReplayFast.packedGroup 6 0x1a64351832b080d020e20e81730875010635a80290d6e010404185fb156a1aac3288419021101061fd86a68053100c04a80b7071e00a402086b501031a1c132809c808306e435a851d01bd00a605b839b071e02540148081084a0a8406680870d2a1ab434480c705fa102c1fb8c2311f21804302869f0bb229cc18b823f0086010433f40878d56102c3498a5f09aa14c4343408188760334150840501ee12ac34983670142035c47f4029816e0e6c1c780950102109406485ed005212ec04340c985ca130404380298d6a00a435540878a3627ac29684670ade2a42014c0010d261ac401484a702fa0322040c0b707360e3c04a843b083a17b404040298cfa140401440818876107407b86ab0002149407f8559010e0f2c27c823102da0234040805481ff29dc4cd899f05720d9c34840f7883a1a72050c2fb187a0d9c2eb85dd068d025604186b5080a0254050841901fd028605086b8812b025428980f70ca2296207bc5fd01ed044601082ae821b2ac40314041800214942a8828309f201041e1854b052e28aa043c0010a4a021a084c4170d39040e2b686571495024634980910d5503fe326869c81ef1a4c32786aa81eb0f5c3c740df800219bc0ef868707960346325867c81930bf40f08ae10cd229e4323863f176a29340a18ad507ed02de20186b5016e0e1434980c901221aac1bd851d14a2281c54c84fb00b214ac33e863f04d6136c34381b90cde1144359869d05862f62048c40b012103262028425083a106c34e86ab06ce193c4e089b10c020b6c2e68a7b038e295a05bc56908760286202802f8d2600bc35b409d89b61c7204bc9db0cdd025635c86970d5e024627e8a5e810715a421d40818056018401f4075838203640e8406d83aa036406f883480d713fc2d3405783321aa2029c82301620a24421404d8812068201dc4b7030500d6179824a8063098c0b2402f944a08cc52c40298a3216b2011c2a70d250006011802f02220004215843309de008c0fc84e909e600c40144001805e008c00082a103fe10fc2718471090e150427984410fb61fb401d83110e4a1bf437d810315a100be017803508661b3a01dc43f0f9100d6011802f006a00ec21c80230fda000415081ff087e1f2402682a717a501361f280030ad100ee01184290fdd00d6011843f13a22f9a018c031142614a2018c0230fd610fc23887ed0fc613a427983cf0fa20eb439e402f8d9e008c21f84710fda13bc0fc8bd5188215a2014c43f08e213bc01181f900021f8c3f6874b070e2f52011c023005e10c421680290062121c271853b000210fc22187e90f760b6c0bf87bf0d6a300c089826b04da0b5a018c029004600bc211842d0e0e00d40f883fd006100d60d28001087e08bc29482b7075e1ddc38982250f1900c6011802f0862097c0de848d09d2108c2ae836501ea12a40b586b4805f008c0148431051a10c4017803105822f12018c181178900be1468325000e27c45e24029804610b40fe84310051008e011842f0d9d00a600082a113722f544974023804608e41fe84f5088600a40178567084a14cc07a803103e20bac5aa8bf117f6007c07f8214806310fc238800117b61f9c3ef874d0e4e1fc41c383110b920b3a017c02304720ff424384e30a7600bc184803102c22d5457880c9180d00c60f883090472081c09f806b166600fa017c023090e138c29d83fd07fe00a401783090e0e08e408c820f14ce215a017c02f090e138c29d83090e0e08e427a803104f208643408001054226e408e4031890e138c29d83090e0e2c945bd82f4805f138c18484e909e613d42778aa7090e138c29d8239006200bc13c403189ea1e545a7402f847213d431081ce80530ffc11c83fd09ea110c1548b9700ae007400d847701fe00a429982d505ce025a014c239172e0c22011c023005e281c03a4023805e07ec0118001054213a4279843f088200d421283d3006200a401d816101ee0b341d7868f0d361c841d982a3054e1cd439982bb0e7100ee24b84f504b601b416e40298052300c17581610f8d00d601781fb0046100c1c281fd006a0c243828be905dd00d61688497090e10fc2218029180627fc5f4812117b629ec3f3403180ea00be0118031177e1b3c212803503e217bc05b8bbb07f600bc01d8bff066900ee2f7802f01ee2cdc04184e909e6125c243843f0882300c0c38057003a0b1c1e78afe806b1b3c2128031177e008c27484f3092e13d42778487087e110c27183d3006a00ec2388609180208544ff812101a20fec054802115520ebc0f980dd0eba09043b1403b804600c45df8035092e121c1628186806b24dc03540318046125c27a843f088600c4338825b006a11c4304821b16f607bc339858f060500d659b867105a200043408b9901222f6c3f3874d01021dca018c02309ea110c01881bd0c12086c01a81ef05ed00d627a84430c12086c118403180462cdc0118035012a028427a80310076086c1748425177a07f42b48403061a013402981cb0c25014e0f684f309d20f4c03e82d1000210fc221844101ee0b341478bb101221cfc2ba80530b16027201dc497179200ea050c7c3166d025627a84430612182410d809503de19f204ac13d09ea110c30484e30f6500ee51a89e8806b13cc27a809505e201aa011c0a1140e00ec21284f309d20f4c050802303f6) (ReplayFast.packedGroup 6 0x194c2d7815b0a862f64237805d04d219f40378191008e049c143829480df112c056828b021501760d8846f095200a428985470caa17342d086510b6a00c434381c50d56105407482e10cae164c14882290ae6161c02b81e104e608540d086eb01e60314056869302c6059c072836700b900a601481b108d201bc34e8b110d6101be0d8844b17b100a60e2815b0952150c20b86550b9a288452b8365036e01bc3498059005209cc37540298a8615a40af8095005106de25486030d0d06c60e285e50b8a18920d7c5670d6d036e3fe80db0fed06ae11581f6834f102c1f941a581c22bdc5038b808193075c06441a1964a049c108419f82c200820cdc41b0246066a088cbaf15ee02d405983a1001e04420cdc37b07ca147420d86d101d5011e0e2804682e305c4050416180122cba01cc471016200e40e1816083330dd421e418996d6049c13b418795c218ca0afc6b509fe200209cc08b002502561f286a680e7124c24580730129049e2128123886210bc02641058386009207ec0ff042d03a625480e881d72e041d082e5079d03562b38ad68193200c06e80d511e1026e0e1866e81330ddc17e8388811310741b5804c80ff23cc06c898a80fb2c5c47d404b8c3e14e2023c1cf004900d606483c715ed00c62548031147100b626f81a6804b02240c487a7117a03744b380250bf2257c0cc894f030e20245788b271476251403e8085110e00d4082804712d2026c2c6802d061a0c445d08956806b062401287a7117a03744b38965164e0214443807d129e2bc44a2800d019a061c40480890bf2257c0cc8a61170a16341c286f903da09a40fa8a89121a0c3409c80fd006a100a023c10512d22514443807f10120e1407580990b1a048c016c5830ba6012c1b4804702be12ac0168b4482470c341888ba312ad04160938123020a2432075c9450236221c0fa890d01d625a409181058ea62482075c945110e07d448681ed070a0af4604810501d62e8a0c3c189030e1e9a044c189004a02244a7419985be0b4c16c896112b2255c1aa83bd0bd906260c4802112c906261e080bb12ce03641e888ee830f1e8405b418380120ff42b3841d086d060613486dd0cfd00a6014843c82ff130c2af417d8836051a064c0c9150105e650d841d02d7000c0a3c021086d04fe20d86c8824b120401a40e1819202d2018c30f0061021e0ed8261095208ac07080d5043900c62548263028e00c40e28aed0bb60a44267812505c208d2026c021086900261f2800307fa141c0048539094214f44f686b70d2619a4187868704e6021a004c56707fa0024062804d0c760844037c0870d6d0136063868680130f942b3806f00121adc34e86ab05fe0132037c6b70d260bf402686aa8013148c1f2836b001227b405b842907f60dac180806f06be17dc4fe848f092604fc5ca416188d61b7a020c3210632010209bc0c70d1503de2108020812300840018021012210841ed8af701ed02461fd8090822f04cc0d8410382f2027a07bc0f70d5e02b457c40f7900203dc27f86a281ef12a440084d30769037e02c8ae8819f1044081862a810f19a402bc9d50cf900860108057019e0ffc34983ff07fa021c34385bb0b36114c2ff86050b5e29cc063856716e2037c13b81dd0cf1037e06381dd0cc9021e34280c70ace2dc435180df081609dc04340cf8042033c02b40df8d1a19dc351837908162c6c2d88642819f033c2b383ff0c462c8c5178537147610742c280de819f0ffc1fe8567006a00bc067867d04d219bc0e78231045606fc493892915e2120c07b88e2819f159c01a8668810f1a3433182fd15fa2bb2032c4530cd9015e0108065019a015c043842508221a1c0638160810f00841fe83ff019a104452586510bfa021c063819f120e2c2c1fa86a308321a62043c6830c561a1202bc3ff07fa1a2c34b86a900ae16ec2298b0480cb00841ff83fd010e015c0328692810f00841ff83fd006a00bc35b80870cbe275433a408787fa01962088a4b0ca217f431586a6806b09d401a402f84e62b040174035958212840a7893917521c4400d8137057d00be3848b24804300840678029005e10c4211809f006a281c5b880b300ca0dd201ac36b14361aac0438689018e05f2010c02f0052108c2188a2f0cde033c56b809f140e05ac010851d006a01961fd831f0d4e1a742078892806b0dd401a8402804310c40598021003e2c7c1658479022e01920b5cad7145e19bc04f836d143602cc05a801f163e003c23c81170592019635881c300c9033e06680290862108c0178a2f02d60f5c1e885f30db62c7c0674035940e02cc0578035070105f6205890682f3184c069416d8a2a082208eca5b035e04720b5c0e701a505a60398aae805f1ad4014802f07f60dac0b4819b0a92103434e402f8d6e104401741698d5202743504165850a23ea0b0c28511f10006000827c82bb000455c4155800206da0a0c00102b900ce0008032827f00043ea412180021cba08ec00103550466000820a8173000405c4113800205a2084c0010dfd03fe000833c807b000401e40df800218a206bc0010795024e0008092819300045c940b780022e42050c001064d02560008aac810700041dc404180021272014c6b5008200a41fd80830a860fec0b78094813b103c25e409587f610ec2028095097a1a7204ac43b0836))) (q (q (ReplayFast.packedGroup 6 0xd41e8804f07ae007c00c8aaf0372106c0e9809b023d00d60028567006a153c20d84f1011a035c1164035940e007400281270ace149403686d704ba096426084e709ee078412f803507461ad411b8087054a08f2036ca53000a1494249856509be00d4026807300d901d62618a10809f107c1eb404381ce000c21a40418e3e2e0200ec01d000a049c4ba401d803a08c201cc2230375007600280391166007402181e1008200dc02780698e3e0862027cae1185629143098153098606cc00680af0229010600e804303c20014093818d0be60a6201cc01d008600145708059024e159c292854f0836024c01c83bf164e0634503819d07a900e620d841d000a2b840a9824d15c6073c2f58baf007100760028ae1003a12ec28d84b4807306d4372401d800a2b840218045039e007420e841b15760f5c04d86e4803b2b8401c84930aca14741eb849b14760074020403995c2073c1df8205007101160028ae102a6130c5ae4043800a078412e8b1d15c201640938525008601cc571841d083e10d457b80748087073c0368741017200e604d8928800b15442aa85570ace001412882490502149401c8b410b66184c1ee80e700a62914026809b01fa080a01cc24904a60a04292804f007217cc5ba83d10e16013458f81d70026014c022403984920a04292804100d208c401c80590126010a034c8430e16075a027c2510492094c140852501fe281c042804d00260104021803900a6210c3058b1f08b2075c079836e808700340904041839e026c05840138142068a002c54302de155c0938385002600540448005140e010a009c1270aae0e1414085510aaa159c2928013002b02540014013809a296c0a88a0700860e8419082ab00820c64123814f02ae056456f80a3013619a400980d701560052022c09b03d6249a021c043022100e61408231148a17441388be316a200e201dc0a90032029c003805117e2067c027861102c2148c5dd8107087a2824202831b06d61a1c12f8171021201a433780450cfa076c01d86b6821302a461683e717b2272a083c161033e10da081c56714350406099812f042903ce09e852e81db0dec08440c9940e2bd2057c01b022d021e207823680e30e8402ac37d17b9014e02980870ad2015402986ed010e15a45bb814680a7053c01c807101e613b412d851d07ae15445278055148a040a00ec6131576039c00e81cc807301c4079814f030a02bc12d8039140e17cc1e8870b003e2b0413d403980e203cc0a78185015e096c5278527019200e407f804d01ce014a01cca4f0e162b040808b150036184c01c40c980e21574079814f024e0614057825b149e29143098130815f09440f481e116b603b400f80af019103ce3668aea81d70b8455e40e5804210f2051c141039d00b628380290a46057405182ed0059037601481610879028e01480a30152003c1bf825480af055421e402995661a4c549805916d6015c1398179019a059409b80c70052197206cc1cf01360092035c34f00d502ae0ad8180810f149c0f24073893201ca037c42d004101ae485817480c3106c035401780de005c46580dd133210844cb4017802e021c0a34017802e021c4cc80d9182e23d200bc3ab00c2021c072899508760f141f2899305a603ac5c18017061a175405540eb810e039421d83e90176266408d864501b2192447a80250be604a44b840ab815630e44c88293055903960438147085a265a030c339010e266432280d9131e23d403085f300a9021e1e0806f8042265a035c51d14a1010e1bd80ea80631a7402186b50c9a00c435b405b81ae0a12018c05b080a1a74018806f0cde106c355806b0bbe17f4327406b8986101417d84ab06860ae4358851b00d501be037841b0d5501be20282fb095601bc35885a505720d0c2f085dd143e18942708193099d01be202851b097601ae26486010c9d016e018869d00d6016c2258385061a01bc355851d012a0dec1e98a0701d6103c0918bd9020d01be22582fb0826145415c8bd90275016e03786b10a3612ec2b7866f00b60bec25581c309a218942d185dd032e2b3c1a2406f85f60c34343806f0cde130c358851b15ae066c3558413099218040d3406f8386052417d84ab1676295a035c0430d6a1a7435383a90c7e29345db4043808601ac34e82fb0062159c60d86a70a06021a021c06b0d3a00c435b80430d4e084c04b40438d6e0bec25582a700de0c54021802913b219a432a84a10b9a181c267814307e1025e014866880df17142eb406b80d6141c27d869d05f600c403786a7010f0a9c18984470bae2f645268c3f01a901be03585350a0e016427d825f0d3a0bec25580310cfa1a9c35b82a70052276433486550ca619642ec86070b52171c18a8143008606aa035c69d0062015c1fe86a7081e2a5430085d9044d0176014866280af097c34e82fb0956015c35b81af0a72128433481c500ba1a1c139867d089205142d580970a362f6202ec9c70b6e2a3a02bc0290cd20624100867d008f021c343403186ce1a72014c0290b8a170a014c0290062011c356856b13b1011e288805d00ae011a02ec0310d69015e136806a808f12a40d881c50a22105407482e104da169c14884d3025a29ec1da40318062016402b4031895200a428985470caa17342d086510b6a00c434381b1038a1aac20a80e905c2) (ReplayFast.packedGroup 6 0x17a009cbe300020f5c1388025029e0efc001828703c212fc4f78101002613643b484c7084e1e8a009c271004a005c0a78be303da149c11d815b01ca004c033800f0b2200441b6834d0ed216fc51d82af02560294530400183c22f8c02c85270106000437b80158bf20392007c0670069001e00581d7030d001600f83d08007001c337800b0046000c0c880290a4e08ec0028015001e07b402c80d701c20364018815b04e22f8c00b80930706032c0778027002216fc2c1804901b50046008826e801f03440074023832200a450d841b02fa008c04f8abb01a5008e1dd800d01ae08c40eb807e800b001431e4021873a014a008c01104da19a2008c01104d6007433e802108221ada010c0210c7e2b92010cbe3018a142435b401184d6007433e805904ca1cc4293825f0052001c002863d0972004407086f700220014048401d8102003a008c52500b203b428e802b02322ddc07e400785020014016817f09be29ac07b86db000e14940d280030042004401f4007800a00b40bf801d14d603dc36d80230042000c008802f000e031c47d402f97561bd404e86f2805b001436d8003005a268a010c005004100b60028023002a03dc2b0802180fa0074066401580420052015c00502f900a600e851d000a15640b5401d80460014276801d163a00a408681e702a6130c28d8039142100a600e84ed163a054c26180230a36291455781e7176206ea00ec51d000a13b4011801d01ea01f2011c0050ac5007600e8abb04b900760a98ae2800f001c3444019886e1c3c21c401594b610f2008c5f90879003e00386b48017001c00c4009806e0612003c015000e0ffc00481030069002600a800700060082003c0150046148c00780070012285c008848500ad001e0148023000e10dc0208438800f003c01180150a46106c00384850942000c02b40078052005420e800f008a106c015801d1862008c291802d006601442ad84bb0016001c3a0847117b20acc5ac8244805b01dc602843c8053003c0118015005227b401d802d0d4e106c0178003087900be21383230d9500b6016801500462b3426f863d001e03545a6847117b22422016c023001e2b3426f8a09002a00b45788560805b008c4f68015083603340928042801f008c00a800f0056127c5668a0913da137c51d8af105c612442af402b80460054016802f008200aa017c023005200b45f88015086e039420e82b5008d00b60118029002a002460d85070182060c072824906ea012c0168b80801f008c00e800f005e002428383a307420154072402f801e00740118015005e0ad40208437083a011e365804580621a32020c015004605e40118015008219043378639020901061ba870c805f008c00a843d005710e420d8002801f008c4f6800f00f610f2007c023159a137c12789ed093e007400a80290a46003c015802f01aa15845ec8471023a2422017c41b016500ae011802b00462b3426f849f002a148c01789bd023a05fa017c023159a137c4f6849f002a03542ae8a3d098601ac087400f86e6137c007855d086e124426180bb05c6302c0a8400f8462109c20d80c3016a109c20d840506e20d94007813f05620b8c0eb8ac905f2222c5ec86990d4605b4352401d804600a40838bbb01ba007450489ed1432029c003839103ae063a00ec015004600a4083841d01ba058400e80230052041c06e8bbb014e001c1c8802a803b01140164015803a1adc00a802f0cf9007602386b70082141c026806f0046013c15a801d1369013e0118481012d013634380410a0e1a9c011801500de010402684a10a7e097c35b84fb0cfa076c1bb851309b9013600a802300de0104283820d056a01344da82a7009d013602e86f08083008c0208015009a2fc44f28acd020e02a41ba83510055013600a80410a0a008c5668365009a0f6c35380990d25017633e82670d85013e34686a90dea0c3c363404d80462b3402082b500de008c36586a68083008c566806f0012010403883a280830024011806f0a72128429e8acd002a041c5dd802d003e0dd405e807906a205ec0314015804600a41fe8b3f03120054026802300520ff400a8b3f031201741bb824300810136345869700ca1aa2023c02307fa002421e4045817e0662021cb61011e301407240418d0a1a2c0678682804706bc0118096806f03cc06f403580621a4a011c12716d619f40118b9f005f276428986a703b2194c1bb8a7c8047049c5b5867d04ea011a00ec0230d4d00660028568802b0494017400d96ea051a002c567003a1ad4132800509f60882002c127000a05cc00e80150a4a00340d286ab018e006200ec0050d0d006605680188037078c0a680f9042a04cc06f40198816033444d8557114100360648060800b049c002801903160064006801d03ae153c292805901262c9c00281270319003600c801d024e159c006801b046e1ad404384bd047a0184001804d02d204c200dc01d001a001445981270982107c5738003009a0db46208363008208f2006c005003a08a4093801b083e003401b8035008500561c28014806b078400e8229008a01a2006c4c1116600d40a9800c806b2b8401a401b800a22cc0278abb15622abc0a984c30366006c12b404f800a22cc0278153098600360dd8075001a088a027c00515c200741148127006b073c0ca4019800a)) (q (ReplayFast.packedGroup 3 0x92429380b7004100060058271001e00045f1852701ee014c05b80d3000a0022007c00104e207840a783bf17c603cc1ce80f70013034c2878a070e15000613881e1001203cc000814f077e2f8c00d80df02ee003c58f8018801f0e7429381a9147600f409c80d2801300041388be30a4e014c05b814b01a500062028271002e000c0a783bf03c22f8c0f685270476056c143801b000206f40e4839d141a06a406f8113053e2c3c02d808b00221adc286813501d216f407580f08003053c13883bf00060a1c0f08be30a4e000400980b7035a0054004800f01f60d5426c8b7708ca148407e401397c600041eb801308e2) (q (ReplayFast.packedGroup 1 0x60008007000a000411881d700121014005807e800b002c000823103ae00242028005001a213c07188c68013002c000823103ae262c07b8988800b) (ReplayFast.packedGroup 0 0xc00e8001012d000e00e80030d6d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18324 : (runProg 6 (evenMask 217) (s18324,get4 s18324 0) p18324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h91 h96 h109 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u80 := (R u16 Z758 16)
  have u14 := (R u32 (R u16 (R u15 Z761 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4037 u14 14) u60 60) u78 78) u124 124)
  have u66 := (R (R (R (R Z4038 u14 14) u60 60) u78 78) u124 124)
  have u3 := (R (R (R (R Z4039 u14 14) u60 60) u78 78) u124 124)
  have u67 := (R (R (R (R Z4040 u14 14) u60 60) u78 78) u124 124)
  have u27 := (R (R (R (R (R Z4810 u14 14) u60 60) u78 78) u91 91) u124 124)
  have u45 := (R (R (R (R (R Z4880 u14 14) u60 60) u78 78) u109 109) u124 124)
  have u112 := (R (R (R (R (R Z4886 u14 14) u48 48) u60 60) u78 78) u124 124)
  have u50 := (R (R (R (R (R Z4891 u14 14) u60 60) u78 78) u114 114) u124 124)
  have u56 := (R (R (R (R (R Z4898 u14 14) u60 60) u78 78) u120 120) u124 124)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s18324 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6819,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1320,Z2391,Z3738⟩,⟨⟨(R u1 Z392 1),Z7089,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1594,(R u53 Z2735 53),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R Z7392 u46 46),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,(R u117 Z1900 117),(R u57 Z2953 57),(R (R Z5699 u60 60) u124 124)⟩,⟨⟨Z1120,Z7716,Z1120,Z1120⟩,(R u121 Z2125 121),Z3375,Z6394⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6906,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u27 Z1344 27),(R u112 Z2481 112),Z3809⟩,⟨⟨Z476,Z7185,Z476,Z476⟩,Z1712,(R u117 Z2788 117),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z7577 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1962,(R (R Z3050 u91 91) u124 124),Z6002⟩,⟨⟨Z1158,(R (R Z7792 u31 31) u46 46),Z1158,Z1158⟩,Z2184,Z3531,(R Z6492 u64 64)⟩⟩,⟨⟨⟨Z225,(R Z6970 u64 64),Z225,Z225⟩,(R (R Z1471 u31 31) u61 61),(R u121 (R u117 Z2550 117) 121),Z3874⟩,⟨⟨(R u68 Z592 68),Z7242,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1803,(R u117 Z2846 117),Z5072⟩,⟨⟨(R u68 Z1016 68),Z7649,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1995,Z3209,Z6126⟩,⟨⟨(R u56 Z1186 56),(R Z7836 u64 64),(R u56 Z1186 56),(R u56 Z1186 56)⟩,Z2222,Z3613,Z6602⟩⟩,⟨⟨⟨Z317,Z7010,Z317,Z317⟩,(R u32 Z1501 32),Z2660,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u15 Z716 15),(R Z7292 u64 64),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u4 Z1837 4),(R u121 Z2931 121),(R (R Z5310 u60 60) u124 124)⟩,⟨⟨Z1088,(R Z7681 u64 64),Z1088,Z1088⟩,Z2028,Z3260,Z6222⟩,⟨(R u121 Z1268 121),(R (R (R Z2267 u12 12) u48 48) u60 60),Z3683,(R Z6670 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6828 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1328,(R u45 Z2413 45),Z3763⟩,⟨⟨(R u65 Z422 65),Z7122,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 Z1617 32),(R u117 Z2740 117),(R (R Z4824 u14 14) u78 78)⟩,⟨⟨(R u27 Z935 27),(R Z7397 u64 64),(R u27 Z935 27),(R u27 Z935 27)⟩,(R u117 Z1913 117),(R u121 Z2979 121),(R (R Z5750 u60 60) u124 124)⟩,⟨⟨Z1125,(R (R Z7729 u46 46) u64 64),Z1125,Z1125⟩,(R Z2157 u46 46),Z3412,Z6410⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6913 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1394,(R u112 Z2486 112),Z3829⟩,⟨⟨(R (R Z492 u66 66) u78 78),Z7209,(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,(R Z1734 u2 2),(R u56 (R u53 Z2808 53) 56),(R (R Z4867 u14 14) u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z7634 u31 31),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1968,Z3158,(R Z6026 u64 64)⟩,⟨⟨Z1164,Z7801,Z1164,Z1164⟩,Z2188,Z3566,(R Z6518 u46 46)⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z6980,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,Z1476,(R (R u50 (R Z2582 u49 49) 50) u54 54),Z3878⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7254,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R Z1815 u67 67),(R (R u56 (R Z2880 u54 54) 56) u64 64),Z5156⟩,⟨⟨(R u53 Z1038 53),(R (R Z7656 u31 31) u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2003,(R (R (R Z3234 u31 31) u61 61) u64 64),Z6150⟩,⟨⟨Z1209,(R Z7847 u64 64),Z1209,Z1209⟩,Z2228,Z3620,Z6622⟩⟩,⟨⟨⟨(R Z330 u67 67),(R Z7026 u64 64),(R Z330 u67 67),(R Z330 u67 67)⟩,(R u32 Z1511 32),Z2666,(R (R (R (R Z4765 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u65 Z840 65),Z7335,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u68 Z1853 68),(R u121 Z2936 121),(R (R Z5379 u60 60) u124 124)⟩,⟨⟨Z1103,(R Z7687 u64 64),Z1103,Z1103⟩,(R (R Z2052 u8 8) u48 48),(R (R (R Z3312 u96 96) u120 120) u124 124),Z6262⟩,⟨(R u121 Z1280 121),(R u112 Z2273 112),Z3692,(R Z6686 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6884,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1334,(R u45 (R u15 Z2417 15) 45),Z3782⟩,⟨⟨(R u65 Z430 65),(R (R Z7169 u46 46) u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u117 Z2744 117),(R (R Z4844 u14 14) u78 78)⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z7516,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z1937,(R u57 Z3011 57),(R (R Z5786 u60 60) u124 124)⟩,⟨⟨Z1129,(R Z7747 u64 64),Z1129,Z1129⟩,Z2173,Z3420,Z6442⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6920,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u112 Z2494 112),Z3835⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z7227,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R (R Z1762 u66 66) u114 114),(R u53 Z2818 53),(R (R (R (R Z4895 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z1002 68),Z7641,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1973,(R (R (R Z3183 u46 46) u54 54) u61 61),Z6070⟩,⟨⟨Z1176,(R Z7807 u64 64),Z1176,Z1176⟩,Z2198,Z3579,Z6538⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z6997 u46 46),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1485,(R Z2635 u49 49),Z3882⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z7263 u31 31),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u4 Z1822 4),(R u57 Z2914 57),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R u117 Z1062 117),Z7661,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2012,Z3244,Z6170⟩,⟨(R (R Z1232 u96 96) u120 120),Z2237,Z3645,(R Z6638 u46 46)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z7034,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1531,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨Z859,Z7350,Z859,Z859⟩,(R u68 Z1860 68),(R u121 Z2940 121),(R (R Z5529 u60 60) u124 124)⟩,⟨⟨Z1110,(R Z7696 u64 64),Z1110,Z1110⟩,(R u112 Z2067 112),Z3341,Z6282⟩,⟨Z1300,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3719,Z6702⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6898,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1338,(R u112 Z2432 112),Z3791⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),Z7178,(R (R (R Z461 u2 2) u12 12) u14 14),(R (R (R Z461 u2 2) u12 12) u14 14)⟩,(R u65 Z1692 65),(R u117 Z2750 117),(R (R Z4849 u14 14) u78 78)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7562 u46 46),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z1951,(R u57 (R u27 Z3015 27) 57),(R (R Z5867 u60 60) u124 124)⟩,⟨⟨(R Z1151 u31 31),(R Z7767 u64 64),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2178,Z3495,Z6456⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6930,(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R Z1446 u96 96) u124 124),(R u112 (R Z2504 u80 80) 112),Z3861⟩,⟨⟨(R u68 Z580 68),(R Z7234 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1782,(R u53 Z2822 53),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),Z7645,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1977,Z3205,Z6090⟩,⟨⟨Z1180,(R Z7817 u64 64),Z1180,Z1180⟩,Z2216,Z3595,Z6562⟩⟩,⟨⟨⟨Z281,(R (R Z7005 u31 31) u46 46),Z281,Z281⟩,Z1497,Z2648,Z3886⟩,⟨⟨(R u16 (R u15 Z709 15) 16),(R Z7287 u46 46),(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,(R u4 Z1831 4),(R u57 Z2922 57),Z5263⟩,⟨⟨(R u117 Z1069 117),(R Z7672 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2024,Z3256,Z6206⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2241,Z3675,Z6654⟩⟩,⟨⟨⟨(R u68 Z379 68),Z7043,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1547 u78 78) u96 96),(R (R Z2717 u120 120) u124 124),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z895,(R Z7367 u31 31),Z895,Z895⟩,Z1871,(R u121 Z2945 121),(R (R Z5585 u60 60) u124 124)⟩,⟨⟨Z1116,(R (R Z7704 u31 31) u64 64),Z1116,Z1116⟩,(R u57 (R u45 Z2095 45) 57),Z3355,Z6354⟩,⟨Z1315,(R (R u45 Z2321 45) u61 61),Z3732,Z6752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6821,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1322,(R (R Z2399 u78 78) u109 109),Z3739⟩,⟨⟨(R u65 Z415 65),Z7108,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R u53 (R Z2736 u49 49) 53) u54 54) u61 61),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R (R Z7394 u46 46) u64 64),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R u117 Z1903 117),(R u57 (R u50 Z2954 50) 57),(R (R Z5705 u60 60) u124 124)⟩,⟨⟨Z1122,Z7721,Z1122,Z1122⟩,(R Z2131 u109 109),Z3376,(R Z6398 u64 64)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6907,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u27 Z1349 27),(R u112 Z2482 112),Z3823⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z7186,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R u50 Z1718 50),(R u117 Z2789 117),(R (R Z4859 u14 14) u78 78)⟩,⟨⟨(R u4 Z980 4),Z7586,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1963,(R u121 (R u117 Z3136 117) 121),Z6010⟩,⟨⟨Z1160,(R (R (R Z7793 u31 31) u46 46) u64 64),Z1160,Z1160⟩,Z2185,Z3536,Z6494⟩⟩,⟨⟨⟨Z228,Z6972,Z228,Z228⟩,(R (R Z1473 u31 31) u61 61),(R u121 (R u117 Z2551 117) 121),Z3875⟩,⟨⟨(R Z595 u80 80),(R Z7244 u46 46),(R Z595 u80 80),(R Z595 u80 80)⟩,Z1808,(R u117 Z2847 117),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨Z1023,Z7650,Z1023,Z1023⟩,Z1998,Z3211,Z6130⟩,⟨⟨(R u56 (R u32 Z1191 32) 56),(R Z7838 u46 46),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,Z2223,Z3614,Z6606⟩⟩,⟨⟨⟨Z323,Z7013,Z323,Z323⟩,(R u32 Z1502 32),Z2661,(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u15 Z723 15),Z7332,(R u15 Z723 15),(R u15 Z723 15)⟩,(R u4 Z1838 4),(R u121 Z2932 121),(R (R Z5311 u60 60) u124 124)⟩,⟨⟨(R Z1098 u54 54),(R Z7682 u46 46),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2029,Z3261,Z6226⟩,⟨(R u121 Z1270 121),(R (R (R Z2268 u12 12) u48 48) u60 60),Z3684,(R Z6674 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6837,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1329,(R u45 (R u15 Z2414 15) 45),Z3776⟩,⟨⟨(R u65 Z424 65),(R Z7124 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 (R u16 Z1618 16) 32),(R u117 Z2741 117),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨(R Z940 u3 3),Z7502,(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z1919 u109 109),(R u121 Z2982 121),(R (R Z5751 u60 60) u124 124)⟩,⟨⟨Z1126,(R Z7731 u64 64),Z1126,Z1126⟩,Z2164,Z3413,(R Z6414 u31 31)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6914,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u32 (R u27 Z1395 27) 32),(R u112 Z2488 112),Z3830⟩,⟨⟨Z493,(R Z7211 u46 46),Z493,Z493⟩,Z1743,(R u56 (R u53 Z2809 53) 56),(R (R (R (R Z4873 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z989 4),Z7635,(R u4 Z989 4),(R u4 Z989 4)⟩,Z1969,(R (R (R (R Z3179 u46 46) u54 54) u61 61) u64 64),Z6034⟩,⟨⟨Z1169,(R Z7802 u64 64),Z1169,Z1169⟩,Z2189,Z3568,Z6526⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u8 8) u14 14),(R Z6981 u64 64),(R (R (R Z254 u2 2) u8 8) u14 14),(R (R (R Z254 u2 2) u8 8) u14 14)⟩,Z1479,Z2613,Z3879⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z7256 u64 64),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,(R Z1816 u67 67),(R (R u56 (R Z2881 u54 54) 56) u64 64),(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R u117 Z1053 117),(R Z7657 u31 31),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2007,(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6154 u46 46)⟩,⟨⟨Z1211,(R (R Z7851 u46 46) u64 64),Z1211,Z1211⟩,Z2233,Z3633,(R Z6626 u64 64)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z7028,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,(R u32 Z1513 32),(R u56 (R u50 Z2667 50) 56),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z7340,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u68 Z1854 68),(R u121 Z2937 121),(R (R Z5387 u60 60) u124 124)⟩,⟨⟨Z1104,(R Z7688 u31 31),Z1104,Z1104⟩,(R u112 Z2058 112),Z3331,Z6270⟩,⟨(R Z1282 u91 91),(R u112 Z2279 112),Z3696,(R Z6690 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6892 u31 31),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1335,(R u15 Z2419 15),Z3786⟩,⟨⟨(R u65 Z431 65),(R Z7171 u64 64),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1659,(R u117 Z2745 117),(R (R (R (R Z4846 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R Z966 u67 67),Z7540,(R Z966 u67 67),(R Z966 u67 67)⟩,(R (R Z1945 u46 46) u54 54),(R u57 (R u27 Z3012 27) 57),(R (R Z5808 u60 60) u124 124)⟩,⟨⟨Z1130,(R Z7753 u64 64),Z1130,Z1130⟩,Z2175,Z3465,(R Z6446 u64 64)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6921,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u112 Z2497 112),Z3837⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z7228,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,(R (R Z1763 u66 66) u114 114),(R u53 Z2819 53),(R (R Z4897 u14 14) u78 78)⟩,⟨⟨(R u68 Z1004 68),(R Z7642 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1974,Z3200,Z6078⟩,⟨⟨Z1177,(R Z7813 u46 46),Z1177,Z1177⟩,Z2207,Z3589,Z6542⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6998,(R Z277 u66 66),(R Z277 u66 66)⟩,Z1487,(R Z2639 u49 49),Z3883⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z7264 u31 31) u64 64),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u4 Z1825 4),(R u57 Z2917 57),(R (R Z5191 u60 60) u124 124)⟩,⟨⟨(R u117 Z1064 117),(R Z7663 u46 46),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2016,Z3245,Z6182⟩,⟨(R (R Z1233 u96 96) u120 120),Z2238,Z3647,Z6642⟩⟩,⟨⟨⟨(R u68 Z367 68),(R Z7035 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1533,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z864,(R Z7352 u64 64),Z864,Z864⟩,(R u68 Z1862 68),(R u121 Z2942 121),(R (R Z5539 u60 60) u124 124)⟩,⟨⟨Z1113,(R Z7699 u31 31),Z1113,Z1113⟩,(R u112 Z2071 112),Z3351,Z6286⟩,⟨Z1302,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3722,(R Z6710 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6899,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1339,(R u112 Z2433 112),Z3801⟩,⟨⟨(R (R (R Z462 u2 2) u12 12) u14 14),(R Z7179 u31 31),(R (R (R Z462 u2 2) u12 12) u14 14),(R (R (R Z462 u2 2) u12 12) u14 14)⟩,(R u65 Z1698 65),(R u117 Z2751 117),(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z970,Z7567,Z970,Z970⟩,Z1954,(R u121 Z3036 121),Z5962⟩,⟨⟨(R Z1153 u31 31),(R (R Z7781 u31 31) u64 64),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2179,Z3498,(R Z6478 u46 46)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6931 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1447,(R u112 (R Z2505 u80 80) 112),Z3866⟩,⟨⟨(R u68 Z581 68),Z7235,(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1787 u3 3),(R u117 Z2843 117),Z5062⟩,⟨⟨(R u68 Z1012 68),Z7646,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1982,Z3206,Z6094⟩,⟨⟨Z1181,Z7821,Z1181,Z1181⟩,Z2219,Z3596,(R Z6566 u64 64)⟩⟩,⟨⟨⟨(R u15 Z301 15),(R Z7006 u31 31),(R u15 Z301 15),(R u15 Z301 15)⟩,Z1498,Z2649,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R (R Z7289 u46 46) u64 64),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,(R u4 Z1833 4),(R u57 Z2928 57),(R (R Z5265 u60 60) u124 124)⟩,⟨⟨Z1076,(R Z7674 u46 46),Z1076,Z1076⟩,Z2025,Z3257,Z6210⟩,⟨(R u57 Z1242 57),Z2242,Z3677,(R Z6658 u46 46)⟩⟩,⟨⟨⟨(R Z384 u80 80),(R Z7044 u31 31),(R Z384 u80 80),(R Z384 u80 80)⟩,(R (R Z1549 u78 78) u96 96),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z901,(R (R Z7369 u31 31) u64 64),Z901,Z901⟩,(R u53 Z1874 53),Z2946,Z5586⟩,⟨⟨Z1117,Z7706,Z1117,Z1117⟩,(R u121 Z2112 121),Z3357,Z6358⟩,⟨Z1316,(R u112 Z2385 112),Z3733,Z6758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1325,Z2401,Z3741⟩,⟨⟨(R u65 Z418 65),Z7112,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u117 Z2737 117),(R (R Z4816 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u66 66) u114 114),Z7395,(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,(R u117 Z1907 117),(R u57 (R u50 Z2955 50) 57),(R (R Z5714 u60 60) u124 124)⟩,⟨⟨Z1123,(R Z7723 u46 46),Z1123,Z1123⟩,Z2136,Z3380,Z6402⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6908 u31 31),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R (R u27 Z1364 27) u31 31),(R u112 Z2483 112),Z3826⟩,⟨⟨(R (R Z488 u66 66) u78 78),(R Z7187 u64 64),(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,(R u50 Z1724 50),(R (R Z2805 u114 114) u120 120),(R (R Z4863 u14 14) u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z7593 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1965,(R u121 (R u117 Z3142 117) 121),(R Z6014 u46 46)⟩,⟨⟨Z1161,Z7797,Z1161,Z1161⟩,Z2186,Z3540,(R Z6498 u31 31)⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u8 8) u14 14),(R Z6973 u31 31),(R (R (R Z249 u2 2) u8 8) u14 14),(R (R (R Z249 u2 2) u8 8) u14 14)⟩,Z1474,(R u50 Z2576 50),Z3876⟩,⟨⟨Z599,Z7245,Z599,Z599⟩,(R Z1813 u67 67),(R u117 Z2848 117),(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z7651 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2000,(R (R Z3232 u61 61) u64 64),Z6138⟩,⟨⟨(R u56 (R u32 Z1197 32) 56),(R Z7844 u46 46),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,Z2224,Z3615,(R Z6614 u46 46)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z7017,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R u32 Z1504 32),Z2662,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z7333,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,(R u68 Z1848 68),(R u121 Z2933 121),(R (R Z5360 u60 60) u124 124)⟩,⟨⟨(R Z1100 u54 54),(R (R Z7684 u46 46) u64 64),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2030,Z3263,Z6242⟩,⟨(R u121 Z1271 121),(R u112 Z2269 112),Z3686,Z6678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6857,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1330,(R u45 Z2415 45),Z3778⟩,⟨⟨(R u65 Z427 65),Z7156,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u32 (R u16 Z1620 16) 32),(R u117 Z2742 117),(R (R Z4839 u14 14) u78 78)⟩,⟨⟨Z950,(R Z7511 u64 64),Z950,Z950⟩,Z1924,Z2999,(R (R Z5758 u60 60) u124 124)⟩,⟨⟨Z1127,(R Z7735 u31 31),Z1127,Z1127⟩,Z2166,Z3417,Z6430⟩⟩,⟨⟨⟨(R u1 Z182 1),Z6915,(R u1 Z182 1),(R u1 Z182 1)⟩,(R u32 (R u27 Z1399 27) 32),(R u112 Z2491 112),Z3832⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z7215,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,(R Z1760 u66 66),(R u56 (R u53 Z2810 53) 56),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨(R u4 Z990 4),Z7637,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1971,(R (R (R Z3180 u54 54) u61 61) u64 64),Z6038⟩,⟨⟨Z1172,Z7805,Z1172,Z1172⟩,Z2194,Z3574,(R Z6530 u64 64)⟩⟩,⟨⟨⟨Z270,Z6989,Z270,Z270⟩,Z1481,Z2623,Z3880⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z7261 u31 31) u46 46),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,(R Z1817 u67 67),(R u56 (R Z2882 u54 54) 56),(R (R Z5184 u60 60) u124 124)⟩,⟨⟨(R u117 Z1056 117),(R Z7658 u31 31),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2008,Z3242,Z6162⟩,⟨⟨(R Z1229 u96 96),(R Z7852 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2234,Z3641,Z6630⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R Z7031 u46 46),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,(R u32 Z1515 32),(R u56 (R u50 Z2678 50) 56),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z7341,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1857 68),(R u121 Z2938 121),(R (R Z5409 u60 60) u124 124)⟩,⟨⟨Z1105,Z7691,Z1105,Z1105⟩,(R u112 Z2061 112),Z3337,Z6274⟩,⟨Z1288,(R u112 Z2281 112),Z3712,(R Z6694 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z6893,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1336,(R u15 Z2420 15),Z3787⟩,⟨⟨Z436,Z7176,Z436,Z436⟩,(R u1 Z1663 1),(R u117 Z2747 117),(R (R Z4847 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z7550,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,(R Z1947 u54 54),(R u57 Z3013 57),(R (R Z5814 u60 60) u124 124)⟩,⟨⟨Z1135,(R Z7758 u64 64),Z1135,Z1135⟩,Z2176,Z3489,Z6450⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6923 u31 31),(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R Z1444 u91 91) u124 124),(R u112 (R Z2502 u80 80) 112),Z3841⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z7229 u31 31),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,(R (R Z1764 u66 66) u114 114),(R u53 Z2820 53),(R (R (R (R Z4901 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z7643 u31 31),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1975,Z3202,Z6082⟩,⟨⟨Z1178,(R (R Z7814 u46 46) u64 64),Z1178,Z1178⟩,Z2212,Z3591,Z6546⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6999,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,Z1495,Z2645,Z3884⟩,⟨⟨(R u16 (R u15 Z706 15) 16),Z7280,(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,(R u4 Z1827 4),(R u57 Z2918 57),Z5234⟩,⟨⟨(R u117 Z1065 117),Z7665,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2021,Z3246,Z6194⟩,⟨(R (R Z1234 u96 96) u120 120),Z2239,Z3651,Z6646⟩⟩,⟨⟨⟨(R u68 Z372 68),(R Z7036 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1535,(R (R Z2715 u114 114) u120 120),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨(R u50 Z882 50),(R Z7361 u64 64),(R u50 Z882 50),(R u50 Z882 50)⟩,(R u68 Z1863 68),(R u121 Z2943 121),(R (R Z5548 u60 60) u124 124)⟩,⟨⟨Z1114,(R (R Z7701 u31 31) u46 46),Z1114,Z1114⟩,(R Z2079 u120 120),Z3352,(R Z6290 u64 64)⟩,⟨Z1305,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3727,Z6713⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),Z6901,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1340,(R u112 Z2435 112),Z3803⟩,⟨⟨(R (R Z464 u2 2) u12 12),Z7182,(R (R Z464 u2 2) u12 12),(R (R Z464 u2 2) u12 12)⟩,(R u65 Z1700 65),(R u117 Z2752 117),(R (R (R (R Z4856 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z973 4),Z7568,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1957,(R u121 Z3037 121),Z5982⟩,⟨⟨(R Z1154 u31 31),(R (R Z7783 u31 31) u46 46),(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2180,Z3506,Z6486⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6957,(R u65 Z218 65),(R u65 Z218 65)⟩,(R (R Z1469 u31 31) u61 61),(R u112 (R Z2506 u80 80) 112),Z3868⟩,⟨⟨(R u68 Z586 68),(R Z7237 u64 64),(R u68 Z586 68),(R u68 Z586 68)⟩,(R Z1789 u3 3),(R u117 Z2844 117),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u68 Z1013 68),Z7647,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1984,Z3207,Z6114⟩,⟨⟨Z1182,Z7824,Z1182,Z1182⟩,Z2220,Z3601,(R Z6594 u31 31)⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u8 8),(R (R Z7008 u31 31) u64 64),(R (R Z304 u3 3) u8 8),(R (R Z304 u3 3) u8 8)⟩,Z1499,Z2658,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u16 (R u15 Z712 15) 16),Z7290,(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,(R u4 Z1834 4),(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z5274 u60 60) u124 124)⟩,⟨⟨Z1081,Z7676,Z1081,Z1081⟩,Z2026,Z3258,Z6214⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2264 u12 12) u48 48),Z3680,Z6662⟩⟩,⟨⟨⟨Z387,Z7047,Z387,Z387⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2728 53),(R (R (R (R Z4796 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R Z911 u66 66),Z7385,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u53 (R u45 Z1879 45) 53),(R u57 (R u50 Z2951 50) 57),(R (R Z5660 u60 60) u124 124)⟩,⟨⟨Z1118,(R Z7708 u46 46),Z1118,Z1118⟩,(R u121 Z2117 121),Z3359,Z6362⟩,⟨Z1317,(R u112 Z2386 112),Z3735,(R Z6763 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6825 u46 46),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1326,(R u45 Z2412 45),Z3756⟩,⟨⟨(R u65 Z421 65),(R Z7117 u64 64),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u117 Z2738 117),(R (R (R (R Z4823 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z917,(R Z7396 u64 64),Z917,Z917⟩,(R u117 Z1909 117),(R u121 Z2978 121),(R (R Z5744 u60 60) u124 124)⟩,⟨⟨Z1124,(R Z7728 u46 46),Z1124,Z1124⟩,Z2151,Z3382,Z6406⟩⟩,⟨⟨⟨Z175,Z6911,Z175,Z175⟩,(R (R u27 Z1366 27) u31 31),(R u112 Z2485 112),Z3827⟩,⟨⟨(R (R Z491 u66 66) u78 78),Z7203,(R (R Z491 u66 66) u78 78),(R (R Z491 u66 66) u78 78)⟩,(R u50 Z1729 50),(R u56 (R u53 Z2807 53) 56),(R (R (R (R Z4865 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z986 4),Z7633,(R u4 Z986 4),(R u4 Z986 4)⟩,Z1966,(R u121 (R u117 Z3149 117) 121),Z6022⟩,⟨⟨Z1163,Z7800,Z1163,Z1163⟩,Z2187,Z3543,Z6510⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u8 8) u14 14),Z6979,(R (R (R Z250 u2 2) u8 8) u14 14),(R (R (R Z250 u2 2) u8 8) u14 14)⟩,Z1475,(R (R u50 (R Z2581 u49 49) 50) u54 54),Z3877⟩,⟨⟨(R u45 (R u15 Z615 15) 45),(R Z7247 u64 64),(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,(R Z1814 u67 67),(R u56 Z2878 56),(R (R Z5154 u60 60) u124 124)⟩,⟨⟨(R u53 Z1032 53),(R Z7655 u31 31),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2001,(R (R (R Z3233 u31 31) u61 61) u64 64),Z6146⟩,⟨⟨(R u56 (R u32 Z1200 32) 56),(R (R Z7845 u46 46) u64 64),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,Z2225,Z3619,Z6618⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z7025,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,Z1505,Z2665,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z7334 u31 31),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u68 Z1851 68),(R u121 Z2934 121),(R (R Z5370 u60 60) u124 124)⟩,⟨⟨(R Z1102 u54 54),(R Z7686 u64 64),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u56 Z2033 56),(R u112 Z3293 112),Z6254⟩,⟨(R u121 Z1279 121),Z2270,Z3691,Z6682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6872,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1331,(R u45 (R u15 Z2416 15) 45),Z3780⟩,⟨⟨(R u65 Z428 65),(R Z7168 u46 46),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u32 (R u16 Z1623 16) 32),(R u117 Z2743 117),(R (R Z4840 u14 14) u78 78)⟩,⟨⟨Z956,(R Z7513 u31 31),Z956,Z956⟩,Z1928,(R u57 Z3010 57),Z5782⟩,⟨⟨Z1128,(R (R Z7740 u31 31) u64 64),Z1128,Z1128⟩,Z2167,Z3418,(R Z6434 u46 46)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6916 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R Z1441 u91 91) u96 96),(R u112 Z2492 112),Z3833⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R Z7226 u64 64),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,(R (R Z1761 u66 66) u114 114),(R u53 Z2817 53),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R u68 Z999 68),Z7640,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1972,(R (R (R (R Z3182 u46 46) u54 54) u61 61) u64 64),Z6050⟩,⟨⟨Z1175,Z7806,Z1175,Z1175⟩,Z2196,Z3575,(R Z6534 u31 31)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z6991 u64 64),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1484,(R Z2634 u49 49),Z3881⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z7262 u31 31),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,Z1818,(R (R u56 (R Z2883 u54 54) 56) u64 64),Z5186⟩,⟨⟨(R u117 Z1058 117),(R (R Z7659 u31 31) u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2010,Z3243,(R Z6166 u64 64)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2236,Z3642,Z6634⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z7033 u46 46) u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1525 u14 14),(R u56 (R u50 Z2679 50) 56),(R (R (R (R Z4781 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z7342 u64 64),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u68 Z1859 68),(R u121 Z2939 121),(R (R Z5416 u60 60) u124 124)⟩,⟨⟨Z1107,Z7695,Z1107,Z1107⟩,(R u112 Z2065 112),Z3339,(R Z6278 u46 46)⟩,⟨Z1299,(R Z2292 u124 124),Z3713,(R (R Z6698 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),Z6895,(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12)⟩,Z1337,(R u15 Z2421 15),Z3789⟩,⟨⟨Z440,Z7177,Z440,Z440⟩,(R u65 Z1689 65),(R u117 Z2748 117),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z7555,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,(R (R Z1949 u46 46) u54 54),(R u57 (R u27 Z3014 27) 57),(R (R Z5866 u60 60) u124 124)⟩,⟨⟨(R Z1150 u31 31),(R (R Z7765 u46 46) u64 64),(R Z1150 u31 31),(R Z1150 u31 31)⟩,Z2177,Z3493,Z6454⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6929,(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u112 (R Z2503 u80 80) 112),Z3854⟩,⟨⟨(R u68 Z574 68),Z7232,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1765,(R u53 Z2821 53),(R (R (R (R Z4902 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z1008 68),Z7644,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1976,Z3204,(R Z6086 u46 46)⟩,⟨⟨Z1179,(R Z7816 u64 64),Z1179,Z1179⟩,Z2215,Z3594,Z6550⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R Z7000 u64 64),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,Z1496,Z2647,Z3885⟩,⟨⟨(R u16 (R u15 Z707 15) 16),(R Z7282 u64 64),(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,(R u4 Z1828 4),(R u57 Z2921 57),(R (R Z5255 u60 60) u124 124)⟩,⟨⟨(R u117 Z1067 117),(R Z7666 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2022,Z3247,Z6202⟩,⟨Z1235,Z2240,Z3671,(R Z6650 u64 64)⟩⟩,⟨⟨⟨(R u68 Z373 68),Z7041,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1544,(R (R Z2716 u114 114) u124 124),(R (R Z4789 u14 14) u78 78)⟩,⟨⟨(R Z885 u2 2),(R (R Z7366 u31 31) u46 46),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u68 Z1864 68),(R u121 Z2944 121),(R (R Z5584 u60 60) u124 124)⟩,⟨⟨Z1115,(R Z7703 u31 31),Z1115,Z1115⟩,(R u57 (R u45 Z2089 45) 57),Z3353,Z6350⟩,⟨Z1310,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3729,(R Z6730 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z171 68),Z6905,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u27 Z1343 27),Z2444,Z3806⟩,⟨⟨(R (R (R Z466 u2 2) u12 12) u14 14),(R Z7184 u46 46),(R (R (R Z466 u2 2) u12 12) u14 14),(R (R (R Z466 u2 2) u12 12) u14 14)⟩,(R u65 Z1703 65),(R u117 Z2787 117),(R (R Z4857 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),Z7576,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1961,(R u121 Z3039 121),Z5986⟩,⟨⟨Z1157,(R (R Z7786 u31 31) u64 64),Z1157,Z1157⟩,Z2183,Z3527,(R Z6490 u64 64)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6969,(R u65 Z219 65),(R u65 Z219 65)⟩,(R (R Z1470 u31 31) u61 61),(R u121 (R u117 Z2544 117) 121),Z3873⟩,⟨⟨(R u68 Z587 68),Z7238,(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1790 u3 3),(R u117 Z2845 117),Z5071⟩,⟨⟨(R u68 Z1015 68),(R Z7648 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1986,Z3208,Z6122⟩,⟨⟨(R u32 Z1184 32),Z7834,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2221,Z3602,(R (R Z6598 u31 31) u64 64)⟩⟩,⟨⟨⟨Z311,Z7009,Z311,Z311⟩,Z1500,Z2659,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u16 (R u15 Z714 15) 16),(R Z7291 u64 64),(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,(R u4 Z1836 4),(R u121 Z2930 121),(R (R Z5304 u60 60) u124 124)⟩,⟨⟨Z1084,(R Z7677 u64 64),Z1084,Z1084⟩,Z2027,Z3259,(R Z6218 u46 46)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z2266 u12 12) u60 60),Z3682,Z6666⟩⟩,⟨⟨⟨(R u1 Z389 1),Z7050,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2729 53),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z7387 u64 64),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,(R u53 (R u45 Z1885 45) 53),(R u57 Z2952 57),(R (R Z5677 u60 60) u124 124)⟩,⟨⟨Z1119,Z7710,Z1119,Z1119⟩,(R u121 Z2119 121),Z3373,(R Z6386 u46 46)⟩,⟨Z1319,(R u112 Z2388 112),Z3737,Z6767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18324 ok18324)
