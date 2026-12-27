import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29354 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408215) (lf 7231979452087373643814) (lf 90119)) (node (lf 11879653543) (lf 123154362826848) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 1144016568389681206) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 16845832248) (lf 16712016073) (lf 16712016073))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 138550545711156) (lf 105015240155279) (lf 105015240155279)) (node (lf 1843405) (lf 8265096221399022469198) (lf 1843405) (lf 1843405)) (node (lf 974965) (lf 5682263785514463297550) (lf 974965) (lf 974965))) (node (node (lf 10182981059645284720644) (lf 927837189676056622) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930803) (lf 15033204832) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002144061571222) (lf 16845471756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164280) (lf 6789149498030877360148) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375563279) (lf 1035930177802911802) (lf 6375563279) (lf 6375563279)) (node (lf 69823216705591) (lf 963865983540707374) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1044959918455324698) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 7010483408616565243930) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7969840217733447778360) (lf 1597579)) (node (lf 3959775243) (lf 1144040758115811430) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 1135024762163740726) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 16845930564) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 14227767301) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 963886874530332756) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 6789095451536813932558) (lf 2023635) (lf 2023635))) (node (node (lf 117657945956486) (lf 918833288956182580) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511025036863824265240) (lf 783720896786710572) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 15234875406) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040507) (lf 7305793440084505690132) (lf 1040507) (lf 1040507))) (node (node (lf 2617548835) (lf 1035940073541779532) (lf 2617548835) (lf 2617548835)) (node (lf 12819308721) (lf 927837186790375470) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 15235022880) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 122056126218266) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3391851) (lf 127556100358206) (lf 188423)) (node (lf 59926672416781) (lf 11543461932) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980237) (lf 9298077849736501100602) (lf 13758980237) (lf 13758980237)) (node (lf 8389500973) (lf 6051171644292049518604) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 138552156323916) (lf 12550840499) (lf 12550840499)) (node (lf 972894631594852500) (lf 9298167937122211463254) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389566517) (lf 6936714440123032567822) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 1144013269854748677) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 94564040228908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150593986187708924056) (lf 1022401787874983958) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 14093884496544902529086) (lf 7231844335302459260950) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413531813) (lf 1008922873689800788) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 9372080992216517935150) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022420480646676518) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 118757993938976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187975) (lf 3473785) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 11677761582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893165199) (lf 927853679464792140) (lf 13893165199) (lf 13893165199)) (node (lf 1958095) (lf 6125057699778824273932) (lf 1958095) (lf 1958095))) (node (node (lf 1450129) (lf 94566926204972) (lf 1450129) (lf 1450129)) (node (lf 93091568025196665124454420) (lf 136353669906516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 9372081019704308629600) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 122055320911886) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 126452897726518) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 1135001672419590188) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567305452923551820) (lf 10067140630) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3514795) (lf 101165136543766) (lf 3514795) (lf 3514795))) (node (node (lf 8486285992611741450374) (lf 1008923973201428566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 954862083760619572) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1130525564072607792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 101166076067876) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3539287) (lf 127554489745446) (lf 286731)) (node (lf 12416524453) (lf 1135030260460388448) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1135019264605519926) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 12617277500) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 11543814188) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 13825065014) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008919579920498832) (lf 963883576666538062) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 974931) (lf 8191020979543525720078) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 963865986829303854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680295) (lf 139653010145376) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1022401787338113038) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 6789194534027151147028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375858199) (lf 1135009369739460666) (lf 6375858199) (lf 6375858199)) (node (lf 4228309039) (lf 1144009971319881774) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1022407286104293408) (lf 6376054863) (lf 6376054863)) (node (lf 3326229) (lf 90170288537626) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 118759604551736) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1144050653250650119) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 138546787336246) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 15235334214) (lf 1958059) (lf 1958059))) (node (node (lf 918828891447050372) (lf 14362402902) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450159) (lf 12483067962) (lf 1450159) (lf 1450159)) (node (lf 46734814781461) (lf 1035944469373599828) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 8191048001141289992206) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 963869285229969460) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 7895990184446622285868) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493385) (lf 1022405086275698708) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089211) (lf 6125012669280108625942) (lf 2089211) (lf 2089211))) (node (node (lf 11476983971) (lf 1135019265344110668) (lf 11476983971) (lf 11476983971)) (node (lf 12685090977) (lf 8265096203806836424750) (lf 12685090977) (lf 12685090977)) (node (lf 6510288929) (lf 1022418281489170468) (lf 6510288929) (lf 6510288929)) (node (lf 3408175) (lf 90170691190816) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3482023) (lf 127558247841886) (lf 1237127)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 954865381624414266) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941677) (lf 81373255860236) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 16912539772) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 13825163342) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070629994644) (lf 123152013983834) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980582645) (lf 8191102044336818536462) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 102263507337270) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 7822257251347178405932) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 1130494776001740822) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310257855) (lf 6493992586751244533782) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 810742502000967812) (lf 116557293060180) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 1135006070465806388) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1130512369261789222) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506487) (lf 7010510435711887654948) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 139649654702126) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439694991) (lf 8486457149184428113996) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911023) (lf 7010510422517748121612) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 1035922481355735084) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 123159664394326) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 1022399588180606988) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 5903651739295679725588) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128795) (lf 139646432886789) (lf 4228128795) (lf 4228128795)) (node (lf 16980091067) (lf 9372080991117006307372) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034767) (lf 1022407285701640218) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 8191210135125922136086) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 1035945570965700694) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 1144013269855060020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 846777891659677752) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 8191210142822503530532) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 104465416306736) (lf 1335429)) (node (lf 15637881001) (lf 136347495727111) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 1008919572671742006) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 1130522266477199422) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 12080701492) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 15033172022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1035941170838716494) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 6051207674188580175886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087250813060) (lf 1116988374025961518) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 17046683748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 1022418280012775438) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933528) (lf 7010591491709087449108) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613844475918) (lf 954875280114745420) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12819325103) (lf 837765194242801710) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862871) (lf 1022420480244023328) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211553) (lf 6936804518712649908250) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3359079) (lf 107764756545596) (lf 303109)) (node (lf 12550758563) (lf 95669054717996) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 139646433263670) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 14496325720) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 1106010) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450157) (lf 139650460008506) (lf 1450157) (lf 1450157)) (node (lf 5704818709) (lf 9298167936022699835476) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 6789122473134578204686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410069) (lf 98962757812231) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 136903762026649) (lf 1022420479438716948) (lf 136903762026649) (lf 136903762026649)) (node (lf 139104664527037) (lf 7010456384819777716246) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 1008919575154917454) (lf 1351717) (lf 1351717)) (node (lf 104466222612656) (lf 9298122879135705120814) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321377) (lf 1130507971080994852) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 6936804522011184791584) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598023) (lf 3473779) (lf 598023) (lf 598023)) (node (lf 130304007577765) (lf 11677384750) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879339946054) (lf 9298122885732774887482) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523735143) (lf 8191029985643268849676) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 783720902222528556) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 136353267253326) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 138546787418202) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 101164599672846) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 116557158711350) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150422824656682041388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402715) (lf 1022420479572934678) (lf 8389402715) (lf 8389402715)) (node (lf 1148555359906676926) (lf 6936723451720333836310) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628540153895) (lf 1117009263874179079) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115941660810297348) (lf 7896044232040197341236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 15235072038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 91270471270436) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 113261777895476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101190349) (lf 1008918473160212556) (lf 15101190349) (lf 15101190349)) (node (lf 1958121) (lf 6936804511016068513804) (lf 1958121) (lf 1958121))) (node (node (lf 10403111059) (lf 1144008872278605868) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 1022408384273760268) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 6789122476433113088020) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612439) (lf 918836587491065914) (lf 6375612439) (lf 6375612439)) (node (lf 12685058221) (lf 7896017207143898185774) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 1022420479841370138) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 108861718052886) (lf 3326217) (lf 3326217))) (node (node (lf 7046766631) (lf 123154228576346) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 1144013269855141940) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 882806688678707256) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162439) (lf 8560081975002093977638) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 122057602613296) (lf 1335431)) (node (lf 3154468899) (lf 139647037456484) (lf 3154468899) (lf 3154468899)) (node (lf 15638012101) (lf 1135023662652096566) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 15235268670) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 12483354682) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 16912449590) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 9371954909019137376334) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 7231799294908138962958) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 1144009971790233646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 138555109113976) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297449857048) (lf 1022435872199081998) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531562716496056) (lf 8191201126827155750932) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813465) (lf 1008918475643289676) (lf 15100813465) (lf 15100813465)) (node (lf 139650796044462) (lf 9297996778346138517550) (lf 139650796044462) (lf 139650796044462)) (node (lf 123160269340878) (lf 1022435873407041568) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309861) (lf 103364428267546) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3506535) (lf 127555966140476) (lf 1351813)) (node (lf 26941055131661) (lf 112161729380396) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1144050653250650166) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 15235530846) (lf 8389501029) (lf 8389501029))) (node (node (lf 927820697673220230) (lf 15033491552) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 13690945612) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 117654455795798) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 8191075022739054264334) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 1116991672560844852) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 810742497637990444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8265118743802991411352) (lf 1022439171136667668) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 139105000063164) (lf 6493974572352735019030) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 88253503491431971867082756) (lf 963886877416013908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103366442483872) (lf 9298167915131978907694) (lf 103366442483872) (lf 103366442483872)) (node (lf 843875) (lf 15235055652) (lf 843875) (lf 843875)) (node (lf 3375413) (lf 103364830920736) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598041) (lf 3375481) (lf 598041) (lf 598041)) (node (lf 8707709976289488486564) (lf 116559910174766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 9298167921729048674362) (lf 14966972619) (lf 14966972619)) (node (lf 8523735087) (lf 84671790792716) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 918828890909671468) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 14227816532) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 1144050653250650202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 104463134605326) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 123154228576310) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 9150512896649229615148) (lf 1548349) (lf 1548349)) (node (lf 6510256205) (lf 999881587292880918) (lf 6510256205) (lf 6510256205)) (node (lf 3260675) (lf 91269531746326) (lf 3260675) (lf 3260675))) (node (node (lf 88859811084653856798556166) (lf 1135023663390621780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 9297996781644673400884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 1022421580829409328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 96768029491236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 123157382692916) (lf 97318524510351) (lf 97318524510351)) (node (lf 1843407) (lf 9298167931624653324364) (lf 1843407) (lf 1843407)) (node (lf 15906709681) (lf 104463000387596) (lf 15906709681) (lf 15906709681))) (node (node (lf 1220629) (lf 95666571755566) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 15435874394) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 1022425976460066828) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 6493992585651732906004) (lf 2039929) (lf 2039929))) (node (node (lf 1812127759) (lf 102263507599418) (lf 1812127759) (lf 1812127759)) (node (lf 1135011022429913260) (lf 9371756733043346669614) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523620447) (lf 972862188551864346) (lf 8523620447) (lf 8523620447)) (node (lf 3260685) (lf 6125039693076896153626) (lf 3260685) (lf 3260685))) (node (node (lf 3825606697) (lf 136348368306266) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 954865381221548086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 1130525564609478712) (lf 15638257865) (lf 15638257865)) (node (lf 3440975) (lf 101166210285606) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 104464745218086) (lf 155655)) (node (lf 12416524455) (lf 1035951068523839584) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 927853678659469366) (lf 5973286983) (lf 5973286983)) (node (lf 16712016041) (lf 1022421581634715708) (lf 16712016041) (lf 16712016041))) (node (node (lf 1812045835) (lf 8925921287) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 139650057355316) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679505) (lf 9298113889528636407886) (lf 1679505) (lf 1679505)) (node (lf 958547) (lf 5903624714399380570126) (lf 958547) (lf 958547))) (node (node (lf 99516071190675) (lf 927837189810274350) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 126458870415456) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1022398488803180558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 7010510426915794632724) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375858203) (lf 1035930177937129530) (lf 6375858203) (lf 6375858203)) (node (lf 4228341807) (lf 95663551856686) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 10335576090) (lf 6376087631) (lf 6376087631)) (node (lf 3227925) (lf 7231844337501482516506) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3490145) (lf 103366441533496) (lf 1335443)) (node (lf 11745468587) (lf 1144040758250029158) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 1144031961552699446) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 14228168788) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524526737) (lf 117660227125306) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 9298122900026426048596) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7010456380421731205134) (lf 2023603) (lf 2023603))) (node (node (lf 117657878806662) (lf 927840488210939956) (lf 117657878806662) (lf 117657878806662)) (node (lf 11511308765289750265880) (lf 6862972516317008347180) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 16845488142) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007707) (lf 8560172037099036901396) (lf 1007707) (lf 1007707))) (node (node (lf 11208532131) (lf 1117004866700378188) (lf 11208532131) (lf 11208532131)) (node (lf 12819308705) (lf 9298086850338686091310) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 16845635616) (lf 6510338137) (lf 6510338137)) (node (lf 3440941) (lf 127553684439066) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3457387) (lf 118760544075846) (lf 319495)) (node (lf 33538124849165) (lf 123156845821996) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480325) (lf 7822347331036307374138) (lf 15906480325) (lf 15906480325)) (node (lf 7315497005) (lf 6124958620587021942796) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 16644087928) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070630109332) (lf 9371954913417183887446) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852564565) (lf 7231862345302922264590) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1144013270325116980) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559979) (lf 1008900880973873196) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376087579) (lf 1022405086409916438) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902398014) (lf 8191075027137100775446) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6641602578041397330052) (lf 1008922873824018516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 954862082686631988) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 122056528871456) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 126455514972206) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 954875277229064268) (lf 14966972559) (lf 14966972559)) (node (lf 1958063) (lf 7231862344203410636812) (lf 1958063) (lf 1958063))) (node (node (lf 1204243) (lf 1008900883457245228) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1144040757645852772) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 127552879132686) (lf 8523800663) (lf 8523800663))) (node (node (lf 102264984453258) (lf 136348368306230) (lf 102264984453258) (lf 102264984453258)) (node (lf 1423171021246464044) (lf 1135001672419672108) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1567320846489043028) (lf 15234940950) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 3547567) (lf 8191201127926667378710) (lf 3547567) (lf 3547567))) (node (node (lf 1035920284480454790) (lf 117656670470230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 1008905279020679220) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 1044959919931719728) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244349) (lf 7010609514903689986084) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 6936804530807277813808) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 126452763508836) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1144026463994478646) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 15235252284) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 11543830572) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 14227767350) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 9298122896727891165262) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 81373390077966) (lf 974899) (lf 974899))) (node (node (lf 954846693886673028) (lf 95666437914670) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680279) (lf 15435874404) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 1022407284896333838) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238713) (lf 6936768486617095995412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375858191) (lf 1144016568860000314) (lf 6375858191) (lf 6375858191)) (node (lf 69823216672815) (lf 7600896323561772761134) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523604055) (lf 1022408385615937568) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 91269800181786) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3424613) (lf 122058139484216) (lf 1089541)) (node (lf 11745452195) (lf 1144050653854679160) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 123152013983798) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 16845946950) (lf 1859787) (lf 1859787))) (node (node (lf 918828891648401540) (lf 737285) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 126456320278586) (lf 11879686313) (lf 11879686313)) (node (lf 5973385285) (lf 1135023662652145748) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 84671925010446) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 98964972716084) (lf 3825410071) (lf 3825410071)) (node (lf 16711622837) (lf 9150368781461153497132) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930389) (lf 1022407285298987028) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056379) (lf 6493947550754970746902) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 1144026464464650316) (lf 12013854883) (lf 12013854883)) (node (lf 12685025441) (lf 954858785225736238) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401457315872) (lf 1022420480512458788) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440943) (lf 91270202834976) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 138550008840236) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 8265096210403906191418) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 5682272791614206427148) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 17046741118) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 123159127523406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 1135030259721961562) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 91268994875406) (lf 16712114389) (lf 16712114389))) (node (node (lf 14563942553) (lf 102263641554998) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 7896044227642150830124) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1022413882503069718) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555360443678942) (lf 6936714444521079078934) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 810742502202318980) (lf 1035944471454072916) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55531042054213) (lf 1144013269854765108) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1022435873809694758) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 7231871364596804927524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 12080037940) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 9150539935839179931724) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718415) (lf 7231871351402665394188) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 1116987274514333740) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 14362116182) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 8191048004439824875540) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612443) (lf 139646903238710) (lf 6375612443) (lf 6375612443)) (node (lf 103916399665325) (lf 6862999539014284247086) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701915) (lf 1022408385213284378) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 104463671476246) (lf 3227913) (lf 3227913))) (node (node (lf 2751782949) (lf 1117010364258517078) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 8486511179185817124916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1022420481854636088) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195205) (lf 104464611000356) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 107763951239216) (lf 1597573)) (node (lf 1400875) (lf 138547391594596) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1135020364117164086) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1022439173955239998) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 1089590) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 819254) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151171) (lf 1135020364117262414) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 6789077437138304417806) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1116988374160179246) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 136354877866086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103971162662587912732344344) (lf 1022420479036063758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933496) (lf 7231952420594004721684) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613441822734) (lf 963882479369502796) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 17114325179) (lf 8264979110216524578862) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862863) (lf 1130507970812559392) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 101165404979226) (lf 3244321) (lf 3244321)))) (node (node (node (lf 565253) (lf 3408231) (lf 108864268189756) (lf 565253)) (node (lf 12550758539) (lf 98967589650476) (lf 12550758539) (lf 12550758539)) (node (lf 927853687049044106) (lf 1135033558256894006) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1663147) (lf 15235481688) (lf 1663147) (lf 1663147))) (node (node (lf 96216999387275) (lf 15033171973) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686289) (lf 113263388508236) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1135023662652227668) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 6936696425724523053070) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 98965107015732) (lf 5972893717) (lf 5972893717)) (node (lf 16711622809) (lf 7600869300864496861228) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 1022421578950361108) (lf 136904298930377) (lf 136904298930377)) (node (lf 139105000128748) (lf 7231817313704694988822) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 29140078338083) (lf 113258623959118) (lf 29140078338083) (lf 29140078338083)) (node (lf 104466222612640) (lf 1008901980485795886) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101272225) (lf 1022425978070679588) (lf 15101272225) (lf 15101272225)) (node (lf 3244337) (lf 101165807632416) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204817) (lf 3506547) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 102266258800686) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920488879339945998) (lf 1008908577555562554) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927759) (lf 82472767504396) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 138552290541646) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 139646433263706) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443416757) (lf 8191201123528620867598) (lf 16443416757) (lf 16443416757))) (node (node (lf 3959644179) (lf 117656670355510) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 9297996777246626889772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107603021) (lf 1022425977131155478) (lf 6107603021) (lf 6107603021)) (node (lf 9408965512754617893054) (lf 7010510428015306260502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724199971) (lf 1117009264881107028) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926681115943860034904068) (lf 837768492777685044) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 16845684774) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 6789194542823244169252) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122137102) (lf 116560312827956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695949) (lf 112156897656908) (lf 1695949) (lf 1695949)) (node (lf 16040927409) (lf 101164465455116) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013723795) (lf 1144008872412823596) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 139652339056726) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1022413881831981068) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 8191075026037589147668) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128783) (lf 927843786745823290) (lf 4228128783) (lf 4228128783)) (node (lf 16980091061) (lf 810743596478529582) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1022421579353014298) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 118757322850326) (lf 3178765) (lf 3178765))) (node (node (lf 3288670245) (lf 123154362794074) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 9298194940028278063156) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 1130512370469748792) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211591) (lf 96768163708966) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 127555160834096) (lf 1597575)) (node (lf 3959808043) (lf 1117019160485757030) (lf 3959808043) (lf 3959808043)) (node (lf 1777865) (lf 1144030862041055286) (lf 1777865) (lf 1777865)) (node (lf 1941731) (lf 16845881406) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 13691297868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 17046683702) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 9298194954321929224270) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 8191029986742780477454) (lf 2007219) (lf 2007219))) (node (node (lf 83573018345606) (lf 1144009971924451374) (lf 83573018345606) (lf 83573018345606)) (node (lf 66524279136281) (lf 139654620758136) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509781) (lf 1022439170734014478) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121530463204868280) (lf 103364025614356) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813457) (lf 112159112331340) (lf 15100813457) (lf 15100813457)) (node (lf 12819341497) (lf 9371783754641110941742) (lf 12819341497) (lf 12819341497)) (node (lf 139653010940118) (lf 1022439171941974048) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162407) (lf 8191210137324945391642) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3539303) (lf 8191327250706466537534) (lf 1613957)) (node (lf 33538393350181) (lf 113261241024556) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996941) (lf 1144052852273938486) (lf 5167996941) (lf 5167996941)) (node (lf 7315693645) (lf 16846143582) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 1089636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 1035945568885227606) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131061) (lf 87970459942926) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1116991671687872519) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 9371756731943835041836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843240088) (lf 1044959918052671508) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1139548161054703804) (lf 6789122477532624715798) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274378863047984037892) (lf 963886877550231636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1144009971320258606) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 16845668388) (lf 811075) (lf 811075)) (node (lf 3424565) (lf 7969849211738563002400) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598057) (lf 3408249) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 117659421818926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197967) (lf 1135009369001066554) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 6051252709085342334988) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187981) (lf 927836090164428844) (lf 1187981) (lf 1187981)) (node (lf 93091568025198314593337380) (lf 123159530176596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1144052852273938522) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 107761669537806) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403070090) (lf 123151745204231) (lf 10403070090) (lf 10403070090)) (node (lf 33539064504365) (lf 9298086849239174463532) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389402709) (lf 1022439171270885398) (lf 8389402709) (lf 8389402709)) (node (lf 3326211) (lf 8191147084731138834454) (lf 3326211) (lf 3326211))) (node (node (lf 127004935774371) (lf 1144030862511161428) (lf 127004935774371) (lf 127004935774371)) (node (lf 954873085387358340) (lf 9371783757939645825076) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 1130512369932877872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 6936804524210208047140) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 12080414772) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101190289) (lf 1135019264605716556) (lf 15101190289) (lf 15101190289)) (node (lf 1941681) (lf 108861046964236) (lf 1941681) (lf 1941681))) (node (node (lf 10182836929063844724740) (lf 837765197128482862) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 16643981402) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1022439170599796748) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 6936714443421567451156) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228079639) (lf 1008908580038639674) (lf 4228079639) (lf 4228079639)) (node (lf 1564735) (lf 837765192095285294) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1022435873004388378) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293453) (lf 6493974574551758274586) (lf 3293453) (lf 3293453))) (node (node (lf 7046832169) (lf 138547391594586) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 102260621656118) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257833) (lf 1044959920468590648) (lf 15638257833) (lf 15638257833)) (node (lf 3457359) (lf 7010609516003201613862) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548871) (lf 3473751) (lf 118758396592166) (lf 548871)) (node (lf 15637749927) (lf 1117015861816655968) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 112156226453558) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129196200) (lf 1022425979681292348) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9597722763) (lf 116557158711303) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 12482723894) (lf 105015105904783) (lf 105015105904783)) (node (lf 1843401) (lf 963883575995449422) (lf 1843401) (lf 1843401)) (node (lf 958515) (lf 6051198666989325418510) (lf 958515) (lf 958515))) (node (node (lf 117110136283283) (lf 954858787440328750) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 136354475212896) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 7231871355800711905300) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228046863) (lf 1116994971095728186) (lf 4228046863) (lf 4228046863)) (node (lf 69823216705583) (lf 1008901980485500974) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604059) (lf 15234973722) (lf 8523604059) (lf 8523604059)) (node (lf 3277077) (lf 8191075029336124031002) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8191210153817619808312) (lf 1597587)) (node (lf 11611234467) (lf 1135043454465704056) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 123151745499190) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 1022439174492110918) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 14227767303) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702701) (lf 12482986042) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 1008922871206723668) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 7231817309306648477710) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 954862085975212084) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 7600842279266732589100) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 1022399588717477908) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007675) (lf 122055723565076) (lf 1007675) (lf 1007675))) (node (node (lf 11476967587) (lf 1117004866834595916) (lf 11476967587) (lf 11476967587)) (node (lf 12819243169) (lf 7896161322331974303790) (lf 12819243169) (lf 12819243169)) (node (lf 6510338081) (lf 1022408385884373028) (lf 6510338081) (lf 6510338081)) (node (lf 3457325) (lf 6125057710773940551712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3539307) (lf 122059079008326) (lf 581639)) (node (lf 90673421238059478307651620) (lf 11543543852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758931085) (lf 9150512904345811009594) (lf 13758931085) (lf 13758931085)) (node (lf 2072813) (lf 6936615359831718608908) (lf 2072813) (lf 2072813))) (node (node (lf 2214731791) (lf 16644104312) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 116562057658446) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1035945568885309526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564533) (lf 7305649321597894688782) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1144013269854748679) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1135001672419295276) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107586587) (lf 1022407285433204758) (lf 6107586587) (lf 6107586587)) (node (lf 14093884496544365527102) (lf 87970996813846) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 774711505958748292) (lf 116557158842452) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161600707) (lf 98962086740020) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1022424878693253158) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424567) (lf 127554087092256) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 136351119769646) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040714383) (lf 8265096220299510841420) (lf 16040714383) (lf 16040714383)) (node (lf 17114718439) (lf 90169349013516) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 94566926286892) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1022395190134030348) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 6124994653782087483412) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813719) (lf 138547391594550) (lf 2214813719) (lf 2214813719)) (node (lf 12685107381) (lf 9298194935630231552044) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 103364159832086) (lf 3383707) (lf 3383707))) (node (node (lf 1035923583082487942) (lf 117654455762951) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687948871) (lf 1035926877187555380) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 15235153968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 7231970443788607258660) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 101166881374256) (lf 1138821)) (node (lf 12416589993) (lf 126452897726564) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 954876376337989686) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 16845865020) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 11678031918) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 14362001462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 9371909873022863589454) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 5682272792713718054926) (lf 811059) (lf 811059))) (node (node (lf 7822230218758660702340) (lf 95666572132398) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 16643981412) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1022408384407977998) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641107641) (lf 96766955749396) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613844508694) (lf 1144016568994218042) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8523341879) (lf 7822257252446690033710) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 1022413883174158368) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 8191147086930162090010) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3457381) (lf 8191210156016643063868) (lf 106501)) (node (lf 12550791339) (lf 1144052852743716988) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 1135030259721961526) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1022439175700070488) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 1089626) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 136351925076026) (lf 11879686313) (lf 11879686313)) (node (lf 5973385237) (lf 1008922871475208276) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 6051252710184853962766) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 1008905281503756340) (lf 5972893719) (lf 5972893719)) (node (lf 136901614280873) (lf 9297942734051098345516) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622493337) (lf 1022408384810631188) (lf 123709622493337) (lf 123709622493337)) (node (lf 2072701) (lf 6789095455934860443670) (lf 2072701) (lf 2072701))) (node (node (lf 12013887651) (lf 963883579015348302) (lf 12013887651) (lf 12013887651)) (node (lf 12416589985) (lf 9298113871936450363438) (lf 12416589985) (lf 12416589985)) (node (lf 15101321433) (lf 1130506871569350692) (lf 15101321433) (lf 15101321433)) (node (lf 3457327) (lf 8191147090228696973344) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 139649520484396) (lf 103915728511141) (lf 103915728511141)) (node (lf 43435743043599) (lf 9298113878533520130106) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 5903633720499123699724) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 17046757502) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 13825245262) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 1144037459110920282) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357))) (node (node (lf 14564139161) (lf 112159112134710) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 837764094731173932) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510305365) (lf 1130500273559961622) (lf 6510305365) (lf 6510305365)) (node (lf 1148555360443678910) (lf 90170020102166) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368103) (lf 1035944471588290644) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 7600896326860307644468) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1130525563401519142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 7305658340891777351716) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 91276186993368266130636814) (lf 102266661453876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131406606491791) (lf 9298113888429124780108) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718383) (lf 8560036924712169029644) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 1135001673023848492) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 126458199326806) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022405085738827788) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114800375) (lf 84672327663636) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214780943) (lf 139646432886791) (lf 2214780943) (lf 2214780943)) (node (lf 139100906021045) (lf 7600869301964008489006) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338139) (lf 1022413882771505178) (lf 6510338139) (lf 6510338139)) (node (lf 3260681) (lf 107762206408726) (lf 3260681) (lf 3260681))) (node (node (lf 3288670247) (lf 1135024762768031830) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 1035926877187637300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 1022421581366280248) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 122056797306916) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 108863462883376) (lf 1138823)) (node (lf 3154485291) (lf 138547525812324) (lf 3154485291) (lf 3154485291)) (node (lf 1646789) (lf 1144027563506122806) (lf 1646789) (lf 1646789)) (node (lf 614443) (lf 1130525565012131902) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 1105974) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 15435874358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 1144027563506221134) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 6936651389728249266190) (lf 2056437) (lf 2056437))) (node (node (lf 3691175955) (lf 1135002772535476270) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 1022425976594284558) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521802424) (lf 101165002326036) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1318945) (lf 963882479503720524) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 837765194913890350) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 1022424878290599968) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277089) (lf 7010609509406131847194) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3424615) (lf 118759872987196) (lf 1155205)) (node (lf 6862972516324592599178) (lf 11543167020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1144040757645852726) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 16846094424) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113811198697611) (lf 15033475168) (lf 113811198697611) (lf 113811198697611)) (node (lf 1450153) (lf 116561923440716) (lf 1450153) (lf 1450153)) (node (lf 119311307530389) (lf 9298194957620464107604) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389599349) (lf 7010483402019495477262) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 1035926879268028468) (lf 3825475609) (lf 3825475609)) (node (lf 1116994424494424216) (lf 810742496966901804) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 1022425976996937748) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139548161054703804) (lf 8191048005539336503318) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 55528894308389) (lf 1117005965339246599) (lf 55528894308389) (lf 55528894308389)) (node (lf 104466222547104) (lf 1035923578652672046) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709958062240) (lf 1022439172210409508) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260721) (lf 7010609512704666730528) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3539315) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 1116994970223067194) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 5903651734897633214476) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187983) (lf 94566925910060) (lf 1187983) (lf 1187983)) (node (lf 33538930286613) (lf 139651802185806) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641470487) (lf 1135033558256894042) (lf 52232641470487) (lf 52232641470487)) (node (lf 1135043461982617780) (lf 103363622961166) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 3959644171) (lf 8926216246) (lf 3959644171) (lf 3959644171)) (node (lf 9224218816401005428890) (lf 9371783753541599313964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353557) (lf 1130512368188047382) (lf 8389353557) (lf 8389353557)) (node (lf 3162371) (lf 7969741119849947774998) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 1135023663256404052) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 8264979113515059462196) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 1022418282294476848) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309881) (lf 6936768495413189017636) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 117659824472116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101190345) (lf 1135019264605634636) (lf 15101190345) (lf 15101190345)) (node (lf 1958065) (lf 103363488743436) (lf 1958065) (lf 1958065))) (node (node (lf 14161207443) (lf 810743599364210734) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 15033172058) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 1022418279878557708) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 87970862596116) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612431) (lf 954865384510095418) (lf 6375612431) (lf 6375612431)) (node (lf 16980091053) (lf 8486313017503677579310) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701903) (lf 1130507970409906202) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 122055857782806) (lf 3195149) (lf 3195149))) (node (node (lf 3825541157) (lf 8926298202) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 9371981916323250487348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757367775272) (lf 1022435875017654328) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3227975) (lf 6936804525309719674918) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 7010609525898806263864) (lf 1204363)) (node (lf 3154468875) (lf 1135033558861054054) (lf 3154468875) (lf 3154468875)) (node (lf 1908937) (lf 117653784674358) (lf 1908937) (lf 1908937)) (node (lf 2056429) (lf 1022425980218163268) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 13691314252) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1369121227842846736) (lf 112162668904506) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14295916691) (lf 9298276019115222040654) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 82472901722126) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 98964972421172) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043093) (lf 1130525561790906382) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056315) (lf 8191210134026410508308) (lf 2056315) (lf 2056315))) (node (node (lf 123156108083344) (lf 112159246549068) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819341489) (lf 918829987535618094) (lf 12819341489) (lf 12819341489)) (node (lf 139653010940110) (lf 1130525562998865952) (lf 139653010940110) (lf 139653010940110)) (node (lf 3227943) (lf 104463939911706) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3309929) (lf 118760007204926) (lf 1105927)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 918836584605384762) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 15571116136) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837190414786694) (lf 1106020) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 134704470204565) (lf 1135024762163773526) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566565) (lf 6125057700878335901710) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 1135006071070359604) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 927836086473244716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150562459341049888920) (lf 15234924564) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2089087) (lf 6936696430122569564182) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 116557158760532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570601027) (lf 9298194936729743179822) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 1022413883576811558) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 8191210140623480274976) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 11677679662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 9372062984415078187066) (lf 14966972615) (lf 14966972615)) (node (lf 1958119) (lf 8191075021639542636556) (lf 1958119) (lf 1958119))) (node (node (lf 11879587985) (lf 954857687928700972) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 14227898452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 1135030259721994336) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 108861181181966) (lf 8121147479) (lf 8121147479))) (node (node (lf 12483518610) (lf 8926298166) (lf 12483518610) (lf 12483518610)) (node (lf 68723570860085) (lf 9298113870836938735660) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402701) (lf 1130525562327777302) (lf 8389402701) (lf 8389402701)) (node (lf 3416479) (lf 96767089967126) (lf 3416479) (lf 3416479))) (node (node (lf 127005338443943) (lf 117656670388310) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284410613892) (lf 9298086853637220974644) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805189808295) (lf 1022435874480783408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473723) (lf 7010591500505180471332) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 126455917625396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695889) (lf 7896161339924160348238) (lf 1695889) (lf 1695889)) (node (lf 1908913) (lf 118756651761676) (lf 1908913) (lf 1908913))) (node (node (lf 10182981044251920580612) (lf 837765197262700590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 16912449626) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1044959917515800588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 7010501419716539875348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563287) (lf 102263507681338) (lf 6375563287) (lf 6375563287)) (node (lf 34638576148527) (lf 927837185984872494) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 1022439171539320858) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 6789122479731647971354) (lf 3162383) (lf 3162383))) (node (node (lf 7046897705) (lf 138547525812314) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 102261292744758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 12348842040) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490127) (lf 7231970444888118886438) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 122056931524646) (lf 155659)) (node (lf 11879653541) (lf 1135030260326170720) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 1008918473160097846) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1044959920737026108) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 136348368306183) (lf 10403029131) (lf 10403029131)) (node (lf 105015105872015) (lf 13690830902) (lf 105015105872015) (lf 105015105872015)) (node (lf 1843345) (lf 8265105228598277226574) (lf 1843345) (lf 1843345)) (node (lf 974947) (lf 6124985643284297842702) (lf 974947) (lf 974947))) (node (node (lf 117110136316053) (lf 954858787574546478) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 138553498501216) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 91269397528596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375530511) (lf 1135009369605242938) (lf 6375530511) (lf 6375530511)) (node (lf 8523341883) (lf 1135002771930923054) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418639) (lf 16845586458) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293461) (lf 87971265249306) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3375461) (lf 104465953177656) (lf 1597603)) (node (lf 12550774955) (lf 1144050653720461432) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 126450683035702) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 1044959921408114758) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 14228185172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (node (lf 5704933445) (lf 116554944168020) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 7305604285601620901902) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 954862082686615559) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 7822203208151649861676) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 1022401787740766228) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072827) (lf 5903651740395191353366) (lf 2072827) (lf 2072827))) (node (node (lf 12013838499) (lf 1135019265209892940) (lf 12013838499) (lf 12013838499)) (node (lf 12685090993) (lf 954858784554647598) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018337) (lf 1022413883442593828) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 6789140497428692369440) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3285391) (lf 122060286967896) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 126455380754476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906480269) (lf 9298086856935755857978) (lf 15906480269) (lf 15906480269)) (node (lf 1941709) (lf 78074720927756) (lf 1941709) (lf 1941709))) (node (node (lf 3288473615) (lf 16912523388) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 117661569302606) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 9372081014206750490710) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852433461) (lf 90169483231246) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 1144013270459334708) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 1144008871808253996) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107521051) (lf 1022408384944848918) (lf 6107521051) (lf 6107521051)) (node (lf 115457101795695841518534718) (lf 6125057705276382412822) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810740302977712260) (lf 116554944118791) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 1008905279020384308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1022425978204897318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473719) (lf 6936723459416915230756) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646727) (lf 3375485) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 138550143057966) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439695047) (lf 954875277900152908) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911055) (lf 6936723446222775697420) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 1035922481221517356) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 14362034262) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653084887) (lf 1022398488668962828) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 82473304375316) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813711) (lf 138547525812278) (lf 2214813711) (lf 2214813711)) (node (lf 12685107373) (lf 9371981911925203976236) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1130491477735243802) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583015338118) (lf 117656804687958) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 1135006070466101300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 16845766704) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 103365099356196) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 103365904662576) (lf 1204357)) (node (lf 15637815465) (lf 136348368306276) (lf 15637815465) (lf 15637815465)) (node (lf 1646791) (lf 113255738097718) (lf 1646791) (lf 1646791)) (node (lf 909355) (lf 1022435875420307518) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 12080685108) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 737334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1008919572671840334) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 5903633721598635327502) (lf 679987) (lf 679987))) (node (node (lf 954862087049461892) (lf 1035923580733145134) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 16912449636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1130494775464869902) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 6936804515414115024916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613844508686) (lf 927853682350473292) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8523341871) (lf 7896044228741662457902) (lf 8523341871) (lf 8523341871)) (node (lf 123710025162959) (lf 1022418281220735008) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490079) (lf 96767358402586) (lf 3490079) (lf 3490079)))) (node (node (node (lf 172037) (lf 3539301) (lf 104466221613116) (lf 172037)) (node (lf 11745452171) (lf 1144052852877934716) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 1144037459110920246) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 1044959922616074328) (lf 2056395) (lf 2056395))) (node (node (lf 5301985295) (lf 737287) (lf 5301985295) (lf 5301985295)) (node (lf 11879686289) (lf 138550948364346) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 8486511196778003169364) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 6125039686479826386958) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 98964972798004) (lf 2214797333) (lf 2214797333)) (node (lf 136901614280857) (lf 9371729710346070769708) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762026697) (lf 1022418280415428628) (lf 136903762026697) (lf 136903762026697)) (node (lf 14020088513050675347516) (lf 6936669408524805292054) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8338730055520019054755) (lf 113258623877198) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295642878112) (lf 963865983809404974) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025179297) (lf 1022421580024102948) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522863) (lf 96767761055776) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 97318390243469) (lf 98967723868206) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 963872581550260282) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 6124994649384040972300) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834789) (lf 126457662455886) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232775721031) (lf 126450683117658) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549845) (lf 6936804512115580141582) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822190145161576596) (lf 113258623778870) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 837764095402262572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305357) (lf 1022418280549646358) (lf 6510305357) (lf 6510305357)) (node (lf 1148555360443547838) (lf 6494001593950499291158) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 56628003282983) (lf 1117009264746889300) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 7822257255745224917044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1044959919260631078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 8560036937906308562980) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 112162266251316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 963882476483821644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 96766418878476) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 1135001673158066220) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 136353804124246) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 1022407284762116108) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 6125039689778361270292) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128791) (lf 139647037456438) (lf 4228128791) (lf 4228128791)) (node (lf 139100906021037) (lf 7822230230848925761582) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001999) (lf 1022418280818081818) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 3825541159) (lf 1144031962157006934) (lf 3825541159) (lf 3825541159)) (node (lf 127007486189767) (lf 1135006070466183220) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 1130507972423172152) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342661) (lf 7010555472807673069606) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 118759067680816) (lf 1204359)) (node (lf 3959791659) (lf 139646903238756) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 116554273030198) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 1044959920871243838) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 12483338298) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 16643981366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586579) (lf 9298167932724164952142) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 7010438366023221690382) (lf 2007267) (lf 2007267))) (node (node (lf 5838921751) (lf 1135002772669693998) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 139653412798566) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048137830297584074776) (lf 1130512367651176462) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9187586568371679461560) (lf 7010609506107596963860) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297089471455625232) (lf 112159112249420) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 9150422825756193669166) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621446862) (lf 1022425977802244128) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260709) (lf 8191201130125690634266) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1220741) (lf 3457383) (lf 122058407919676) (lf 1220741)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 1135043453861691446) (lf 5167996997) (lf 5167996997)) (node (lf 1941613) (lf 1044959923018727518) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 15033171975) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450129) (lf 117661435084876) (lf 1450129) (lf 1450129)) (node (lf 134704738771141) (lf 1008923970718351446) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131109) (lf 7231844330904412749838) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 1035926879402246196) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 8264952087519248678956) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843240136) (lf 1022435872601735188) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 139105000128700) (lf 84672461881366) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 55528894341157) (lf 1135020364721520718) (lf 55528894341157) (lf 55528894341157)) (node (lf 104465954111648) (lf 1135002771931217966) (lf 104465954111648) (lf 104465954111648)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 8191201133424225517600) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335897) (lf 3252619) (lf 335897) (lf 335897)) (node (lf 6936768500368374268044) (lf 113261375242286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 1135009369000984634) (lf 13893198023) (lf 13893198023)) (node (lf 8523735119) (lf 8191048000041778364428) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 837764097616855084) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 117661971955796) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1135043453861691482) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 8191210130727875624974) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 123151745204229) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 7896134299634698403884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389353549) (lf 1022435872735952918) (lf 8389353549) (lf 8389353549)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907))) (node (node (lf 88858040197222780681601030) (lf 1135023662652096519) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 837768493448773684) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777063) (lf 1022420481317765168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 7231916400593078714404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 12080332852) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695945) (lf 1008918473428697164) (lf 1695945) (lf 1695945)) (node (lf 1941737) (lf 8191210129628363997196) (lf 1941737) (lf 1941737))) (node (node (lf 7748434236364146507923) (lf 95666437537838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 819290) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1022421578413490188) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 6125057704176870785044) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858209) (lf 963872583764852794) (lf 6375858209) (lf 6375858209)) (node (lf 139100905971885) (lf 9297969756748374245422) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338127) (lf 1022425977399590938) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 127553416003606) (lf 3244301) (lf 3244301))) (node (node (lf 7046766629) (lf 9060515930) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 9372080995515052818484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 1022439173552586808) (lf 16712016103) (lf 16712016103)) (node (lf 3293511) (lf 7010591501604692099110) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3342685) (lf 7231970454783723536440) (lf 1335435)) (node (lf 3959775267) (lf 1135033558995271782) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 1008923970718318646) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 15235317828) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 13825531982) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369121227708629008) (lf 113262180548666) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430134467) (lf 9372081009808703979598) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 5903651735997144842254) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 837768495663366196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279119897) (lf 6641611587432091074604) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 1044959917650018318) (lf 123709622509769) (lf 123709622509769)) (node (lf 1024123) (lf 104463537258516) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 1035940073407561804) (lf 1335331) (lf 1335331)) (node (lf 12819341473) (lf 7822347324439237607470) (lf 12819341473) (lf 12819341473)) (node (lf 139652943757518) (lf 1044959918857977888) (lf 139652943757518) (lf 139652943757518)) (node (lf 3309863) (lf 118757591285786) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3359083) (lf 122058542137406) (lf 122887)) (node (lf 33538393350157) (lf 117659287601196) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980293) (lf 8265060181606887161914) (lf 13758980293) (lf 13758980293)) (node (lf 8389501005) (lf 16846225512) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190347636870) (lf 15436128358) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109380) (lf 1144031961552732246) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566549) (lf 6789140487533087719438) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 1135006071204577332) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 963864884029079596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187843141784) (lf 16845537300) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544902529118) (lf 7010483406417541988374) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517413499043) (lf 116557292978260) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 9372062977818008420398) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022418281623388198) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 104464342564896) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 123156980039726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 9372080998813587701818) (lf 16040714439) (lf 16040714439)) (node (lf 2089199) (lf 87970325725196) (lf 2089199) (lf 2089199))) (node (node (lf 1319057) (lf 963864887183458348) (lf 1319057) (lf 1319057)) (node (lf 93091568007182266614972436) (lf 126458065109076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 1144037459110953056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 118756785979406) (lf 8121147447) (lf 8121147447))) (node (node (lf 12483518602) (lf 126452763508790) (lf 12483518602) (lf 12483518602)) (node (lf 68723570860077) (lf 1008900880974168108) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389304397) (lf 1044959918186889238) (lf 8389304397) (lf 8389304397)) (node (lf 3482023) (lf 6936804516513626652694) (lf 3482023) (lf 3482023))) (node (node (lf 783718705347707014) (lf 117656804606038) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 954875284611965060) (lf 9371873829932193398836) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266394310) (lf 1022439173015715888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506491) (lf 7231952429390097743908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 136351522422836) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679561) (lf 954876376740692046) (lf 1679561) (lf 1679561)) (node (lf 130857723297968) (lf 122055186694156) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 83418980840614172431630340) (lf 918829990421299246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 17046683738) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 15234859020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164312) (lf 90169885884436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 102263641899066) (lf 4228079631) (lf 4228079631)) (node (lf 4228341815) (lf 954858784151748654) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1130525562596212762) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 6936696432321592819738) (lf 3178773) (lf 3178773))) (node (node (lf 11342766245) (lf 123154228609120) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1135009369000722486) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 15235219512) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359063) (lf 103365233573926) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p29354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x284c50a807d090e120c66e854f18f5334e06f807c96c72ce4486869d0d2a1c4c301860116c52fbe5098a1522852d8e7008e0d19be334c1ad835d05aa2d8c5f78d3e99bf1cac4bf897d22a2337c03e4cd38d521a5453d82f9006e334c50a807d2286337e06f83b899a70d7c5228bef806e0ac41dc80df117a01f259cc90d0d521a7439586951c1a0ccc38a8e010296051c17c8d3f05aa2fbc5eb83b906be0ac459c4cb98d3a1a54388814d0e252d3e1b08b4e921b1a5434e890d0e261c545878cb90c02180c6698cdf0a5645542a8915b140145564fb8cc9090615746394cd38aaa156c8ad89f69973334c34a869d121a1c4c2fb86010e2a2c3c03580630a6a149c0a081470a62359469f8cb908e60f7c71084b119bf455c2a88ca699731ca42cb83fb1c7638ac64484d71971334e39486950d3a243438986030c02334c38a8b0f22aa154466f515d8b2e38ea8aac7290a6a121c50c49f793ee27d403e4c898afa16046444a0193fe280403e515192fe25f48a15089a0be1f0a486d1550e1e38d42fb860104222c3c318862507360ea41d383331c36368c6f385a922b642244868dd3051e0994485490d8e520ccc50c872b20fe45444bf83851219456e241848718ee155c66451598aaa2bda3b6c05d0eda20428abcca7195a155c2408c6685670acc03e51558c4a454e1d3867ea2a318c431290a300fa011c14b4a19942e286403e514f874e1c4a8a6c0d500f9452e2a98cb2a293053403e415f85520eda0aec15f003a05728a3c5210a0145162c08c8aa2870adc15a807ca2830a9489fc6630525132619e913d0a9507ce0f981b88983130434c84c8a1df1ca433690eea27b1f843f3881ca2771ca437986650e9944e639283811045447e375911ea1931c9c8645113a2261d32401c85f100544de41287fca26b038403e51338fce1f82898c7c7225f212441b50d18c2e43443ee50cf8e4a0e04867512d8e4a0afc1bf8338a2570fcc2ef512990ea1f5c3a0c7210e821a2c19c5127a0ea219a892c3690e6b1cac39a50d58b724352891c6e10ca21cfa890c0d30171447e08b8312a23b0f942e7511b811a056a39ac735069d44663b6805c8fa3215c3e847d590421f5288bc49109b5441628d9104a22b176430251138d460d3a888c1490669210e4218616a21f197c3a5510d8cc60a3a885c6f50e9521a61f290448ebb1d7443447658eca219c39751098e5608b41c88352a20f08b431a44318862200a882c4990a01440e34d86af0985440632c907c8e8b1c843a250ff80ea01e40ce50fd8cbe1d42411c6e50e851d863b08822a1f703c40ad4f5381e2048a29dc50b09b514de29b80790a75126e24d849d005114161c481d51ea513fe28286a109fd43e632c87210dca0e2c3a0443190be21ea217c431085e00a287bd0db21eb1c8437086510e8143ce2dc85d2a1e316f433383f30dee1792877c3970e9943b62de85c103c120fe3b2883f0c2d43ae30b886710ee20fa40dc761103543a64358814885710b42158028a1cf00940ad436f86de193412c50e5a1ae21ea871c5bf0b8200a2870c6e30b0e1cfa86fc64b0e71429632790a4a1bb1c843a050dba18e21d23d7c5b90c2e21043ae87a9106621e413a85d3089e1d1a3afc5b90fb21f743ae875f0f5220cc42182750ba6113430b47638ec61eba86cc7ab21af217c41a5055a0aa185a86ac3e50ba5434e3a390c304dd43464248842a19f0afc19c50cd84ea185422950cb84360afc1a0473f8e421cfa864c6cf0e65431e43b8866a18b21243d650c38f5a212443e411d817e02f400e8071023943060ef866903c542fe02581df0cd2423285ec03501de042285dc32300ba1f4c3b6c8470ed9175e1df83f684ff012c2eb827f03c10bfe01c81ff0346071a17ac2f50d360bfa13dc04b040209ec0ef50b990ca1e42077c0ef01da1ac285bc2c1069d028e33180ab0146191c045822f0c6942d601b86cb0d9a0442859c6a30d5e13f2270c4e109ce1ac2858c037028a01f2857c5d90826426a856c1a3038942ae02683c308520fd2854c4590b5a1222853c5bf07b1119e23383c307e9429639582270c69426e025909aa147012c101807ca14303ac084509f81d60514084509d90ca1ec284dc1e3004e0fe284cc04d082601f284bc3a11f5d42562de87290de61ac2849d091014a193c12c5091806a028a847c3a3075a4042843c04b210d42360ff804b0346078a845c27b210942260258203210f078c008807ca10b012c10081e48fe3218c3f850838e521bb484041938682064c3ec886b0f19420633683950e9941fe198833300f941f639086e5071a1d1a83dc41d00f941e6427885f0fb541de074810ea0eb21dc3eb50738e420afc372834120c21d0239ac69b0e6941c6395822706ce0d4a837c721070a196410d874520c20cf282cc5b70d8a18f482c506d85820bf2835c299048941a619582f8a0cf055c1a050658d921cde3938736a0c71b0432083610e5d41763909062a0af1c8482e876510ce415c3ec875d10f2418e3a187450d02181c397505786761a1482b506190f2417e43587d8a0bb1c843eb887506761a2c3a1505b857a0ce239dc7270e7541660db85c88b5706542d55057867a1824397505590d62102829c3bf081a1b2c1ed50518e46055c19e504f90ee21d2826c6cf0e75412e3b0887e88a315bc21183e508a1) (ReplayFast.packedGroup 6 0x24de0db8fc6906b19742f047f98de2148438847af8cc60aa433f444d8dc2195c390838b03aa3af47e6844d0f5d18be41a885f0ff10c8e1918035007618bc224893693ab0cac17d4937806e00ec3538695126e277c4fd8b451266154c4ea4b458a9e281a59dc51d09f9277e01b803b0d4e1a542af89de93df21244164937806e00ec4d389970aa226644998555126d277e26389379322155c4de49338a561312484c6510b9d1dae42b876b00b92136415885f10d91e2e09f807c8e3b218c3c546258a6a01f22b7c86b109a1a42191c71d126e24cc2b7869d0d2a0c8c38a867d20fe38d46f386a70d3a18c43128049008e012c0268d651a46374c1488e2b0a06099c2698908935b20343c0c8650f0115be49989370e3a0c8c2fb86f900c2030406d80df090e11f4241856e8eeb1dd484e829e921b2cec1ae8b548adf38d46d18d01121a15ba4d4c05d013224fe59c8768921b128c71a81370d4e1a542d484bf0bae38ac2018519101f203c42b89038f26065a2b7c3df1c4212ac21e85a918c90c8e19180db01be121c23e84830ade14741ef89031c7638846d18d01087a169449f8c7092071ca42ce48f98aa224fa2b7c7290add0c8e387867d0c0618c431283230a6a16b423c852113124264024804700960a4448688f91a9a35746838d5504ce113c48148f9808e23e468b89a91a3923e6486804b0c4a18c40238291135a26a46fc88f91bc126a626b89a8935b012c3128631008e0a446ed88f91be526a639489ad13de16044ef490d8096011c0248d0f1a9237246e687d989ae113c4d64323864614c4486807c86471be43ec83df1c02379c710890d03f200cc03e81250282051c6b28d3f01ca12c407e878110ca1f3c1918325060e0b3416b8dd305fe36ea4b3cca50abe31c249fc5570aaa31923ecc4730fb2243631280470c62012c14880491c02379c6b28d231ba623e6183826711f11f66394807d0a4e15be2cb8e3b0e5215bc3ec85670ad215ac64647d98fb232642bd8cc28fb315f42c08c868adf1ca42b78ccd191e161c65b456f8e521f6465f856f19291f662b8857519091c7649b85f70c06179c4868933169e1f6438e48ef91de24fc63c8553196124fe2a6854f18d923be6658c750ab232aa38ec69d0d2a1c5431286310e3a1ca44778967131224fc353862f0e562d6c5b2829103c6009c00f8023168a0fdc0b1859d13522ef60a0811a96cb098c34e86950e2a262439486f901aa0a1c03e81250a4e052c0a0859b178237e46f08d5d1b3a37340fc80cd060e0a7419187d10f652d6e34e86950e2a1894318871d0e5223bc4b3898916ca2d6c06a807d0a4e052c5de8bc1978216946d14bc18e523384665857d19812ef65de84631c752ef606a80bc976342e43ba4b65931216dc5e08bb717722ef42b586510dc21d1c43e8849106e15345d6851d0a622ec403e911d08fa2e8a5adc69d0d2a1c5431286310e3a1ca4477896703ca374c69182671bcd26a64d48507193d2d164c4847d00fa149c2cd83f908dd26a6394859d1a3a35740bc8d7e931314d44c1c48700f9259e2db8047009627f45178a1f0522260c32886e1122e259c50481d50ad62fbc2e8493f8d3a1a5438a8e1b11df0dec477893f00fa052c1db493f86f6037c1db47d9969e24cc3ec88ef06f618c4312893f0526035483f493f8e521cac49f898918be0e2c5cc498987020df45e0493f8e521cac5ff89a9187523be394872b145e26241c089668fb324dc3878625169e17dc30185e7121a24cc318832b06661f64477907f2146011c00c8a1f12ce0a440e3891704b207541cd8dc291df18c406d825d0736386a3ecc1cb0fb21cac4c488ef185a24fa3ecc1cb0b6e1ca438e86a70d3a01f4243847d09062d141fd8b5b0fb2044c5b28bc917ee2f5c5f94b6596ca2f5c5b44b5b8e52331c5e48b6116d216045ad4bc9985a2f22663c72917ee2f9c2c08bdc968b1a9c34e8cc702261f642b284fd193d1f6618a87290e3a1cac5a28bc9185a2fdc5f986e10fb130b61ad81b71b5a0e6c6d84bc98e562f640db8dba8fb32f2410b87290e3a30b418887c30f9621ac3f387d911020ce41ad8bf70ca21d1a616cc29185a153c6044bc9857a0afc5e44b4596a62d945a28b690dca0afc3288747062221ec8a2c85f0f89331e39486a70d3a331a71fc6c519bf217c4278690998f140c64f915c9973215c407477d90c61df264fc7291972336c64f857b198d32e665c9145197932e62be858719252f5e37086510a062f5c2804befa1ca1d1a5ebc56507c21d1c87285ce96c744bc3ee4b4f8cfa24da59cc8650ee927662a68c4c93530e145c3497f8a9a276249bc90d12661a9434e86250d2a19fc3898cb9041a038449b897f00fa428c02685e11672287a4c1c4810a5626a42a989d8926f24dc4bfc039007638fc6dd85c31c4125861af835d11a524de07086950d3a1c4c1068cb90e521a94312872b00fa428c00c804d0bc20cac1d382b1074225fc59c8983144624dc4b088e9036e0d741c08fe2967338fc6e985cd1c5525fe106832b0562070a486c9330c4a2d8c486820d0c0619fa499c69d0d2a180420d8710921b2d8c59c890d12fe2fbc3958e0d056e24ca4bfcb6316722434318872b19be383449980db04ba0cac4bf8b4f17ad25fe1ae8a7a92670cac499907f12fa0d74497493392fe0d744994cdf99a2)) (q (ReplayFast.packedGroup 6 0xb8447a892f123e24d42db863904360afc19c81d50dd219543ee875f10921eb449142e180be01b40088323118e073c680889303be20d41bd871f0e5e1904170890b12fa282c10a8d490b72075437486550fba1d7c42489b30f5b1eb441b866104de37242e8444d8bce19fa170c8c70646073c68088930e5e0aec360805f00da00440ef883506f61c7c01b803b0b6e06dc22688fb121e085c19c86e90fae1f6c43b885f05c2213c48286910d96122c263444d8646231c0e78d0111261cbc0db85b70022003432086c100be01b40ef883506f61c7c0348035002600e401d806f042a237c6a487d710ee209c3d08dcd0b92091c313865f0cc210f405d83f70892267c4c7844d1355237e0db8835007230b44c0472f80be01b400881df106a0dec0e7871f0e5e242c4be88e51416352415885b903aa1ba432a87dd168a21242f388370ba11cbe446837b039e00d401c872f11b7129c41682b104b6084c32c86390d82272c44b47c583aa1742397c05f00da00440ef8835039e1bb4887863905760dec38f8897043635243ed885f0f8a1cbc47381d50dd219543af911f11b6165446f472f806a00e401d82b104b618cc224872e9a0300d401c8359193e258448f836111ad327e158826093d319644e5c71f1a0121d601b803b1ab920b6360871f119e235c4728d490c721d923dec69909c61c52397c89b0aae22b2253ca1711e20ac45a28d0f0bce327c51041cf839e1b3416089d4839f017c036801103be20d401c80351bc2073c6ed872f094e1ef41b088f5128624d41c581d51f92090c73447bd806e00e446788f111a6239c1c581d51f920b6478144a780be01b400881df006a00e401d888910ea1b9425388f5125e24d432c8215071616dc0ea90011f9239a42e1823d0ba2436413744a780be01b400881df006e00d401c84a71216282c1c581d51f923fec7348f03047a0b5c7f783a71fed129e32081b705761b04372805f00da00440ef80390ba60e2c25382db06063f42253c5b70e3e00dc01d87bd0f7e21243f3882d10aa1724348848b094e241436584c690eb00e448c8943142e28840db81d507123f22397c039006a37844ae891d11ee235431c81b7042a0d84397824511ee017c036801103be00e42e982651fa11cbe38f87a70fce21cc83145d380723faa0e7c05f00da004403581df106a00e401a8de10e3e01a4007800d0df20dec1c980b7023637e40e786e50ba61cbc1b088f5126a196410a81d510ea3d1c75e8e61030e08fc8694875842a196411d824321a6393c0c38e428e5f0034034805f016e00dc01c88cf11a6239c0ea8fd105a60b647808e871dca0e8c0b68eee8ba701b4008805f007200d46f081df106a0e4c6fc837b0e3e174c485892f11ca282c10a82bb03aa418c32c86e510de21b4433884910be21dc3d687c510ea09d471083128ba701b4008805f00d600e401a8de103be20d41c98df90dca003c08d800d00d202dc1bd871f0c721af42e989cb11ea24d432c81d51be627a4424886f0e5d27a610a85b7006a00ec3d6883704de174411e85c31cd5272e372800d00d2017c05b837b00720aec0db8df31c56243c32c89cb0de227a408b8f4b1d220e741338f4893971af431c85b70e3e272c5a78877109621d43488747091615942c58e3493971af42db871f0d321b2c4e582e110ee212c43a86910e8e12342b28e358af227a48a38a029c5707544464b4f8b6e209c3dc85c705b6179c18a871285c31af431c85b7104e1ee42e484b105c1174e35e86390dca0034034805f016e0dec41a871f0072233c46988e70cb207546f9872f057616dc437886d1092217c41b87c50ba6174418783e10bce170c16b8b4e9c031af44efc63911071c7c39741cf807200d46f083931bf2003c035805f0236003403480b700da00440ef871f006e00ac009803b00de2574441891d11ee23544af86390d7a19641b08215036e1b846f981cf1c0219844a783f7015e3b047618e911d8a3a141cf839b024e10044ef90bb1d7d38860c387469c030dec6e6887710ea1d1c2c289549bf3003c035805f0236003403480b700da00440ef80391232250c50b896b11e228841b081b703aa37ca41ac5bd106937ce7e38f471d7a0e7c0b68fa49bc30ac4113825a9bb71bb45aa4dcd8b6e209c3d085c7048a37262f382990cfd370e7ed8f4b060e3f1a6d8c7bd0f4b21243d24dad9fce3c6c16b90229abb14ac2604d5587ca38926a6c935123e003c006805f002601bc2c885931256058c1fc89291246055c05783e51d4d352610d905a906b17dc37788349a7f343c0e68d1d853209ba68bc1b71fcd343e2fb8d078cba19fa680c72f218e44a23fdc8490ff5331e2be873e993f18e42db86c10e3e00d401d898b193e246410d82bd067210843eb8877104e171421b844913551d963b287d6993f262c48c821b057a0ce432a90d093ab00dc01c89d4990f16cc0ce4c8585961ac263cc72504360df419c4c75910243d2638c2db105a21243de4c65806a00e4152822304b530b60ea8fd08f470914415885f0f452fbe2e88b6306712f2686287dc978341e43484b65836e36aa5adc1eb1b9d24fe02e893f0139277e4ef8035007239040648eac93bf00d401c89de96ab197c3a64b4f806e00ec7828f210b9a3c8a5a2c035007219fc314825a93bf03140618e5a889b085431e81b70899) (ReplayFast.packedGroup 6 0xc40dc43cf80660f3a1e8c03307a102660168098813700b404d409d805a027208cc041023103fe01780fe816300fc05841d9808607620ebc04303ad0406017810087a700cc1e940fd805e03f21f4c04507d10fae02283ea87cf01141f343ed808a0fb23a1c7210e8517462dc85d0904b21ac414476f90ee1dba3ffc87710611fd643b87fe8eb3211c3ac47ed908e1fb23cbc8470f2d1de642387788f6b211c3da475790ae1d5a3cec8570f391e0e42b87828fcf215c3fa47cb8fce1f2a3dfc7e70f7d1e9e3f387a6900f2094403478f904a1e3a41ec849108520ae42f885c8f77217c3dd481f90be20aa3f2c7e5103d1fbe3f287ee90271f944094821904220f23dbc8210f6d1e7e410879e8f3320843cc47eb90ca1faa3aac8630ea91e6e431879a8d232154348484590a61a423b8c8510d211dbe42586908c2f211430b405d8ee201723b4c76f00b91d9e3b4805c8eb71d9c02e400b8eb6002a3acc75900151d5e3ab800a867b16141c3815706761a3c390833d0c2a1a2c307874710f2205643588150a950ce6392833886831c941a0433b8e4a0cea19fc725067d1d1e39087468a971c8c2a545c78b6e171a2e4c5b70b910f0e02683c28f83011c3e04bbd80922ef26edc7291bb52d563948b5493ab1b344ea4f01808e4482191c72706453bbe11191409dcb1ca487e4ec58e52443a761c729221509fe100827e9d7f07fc85f4ebd8096430275bc7272099175e02685d686df089c1b74ead80923d4a753c72721bd3a4632b90e09d0f1cac85b4467809a119a742c1ff215939ae01b909e9cd308148574e5b806e4282721c7292101077e02581de83c3012c0f041e38096078a0f3c04b03cd0fe602683f887fb01341fe43f7809a0fda1fac04d07e90fee02683fa8e9f1ca43a7474d8e521d323a8c7290ea11d2e394874a8ea71ca43a941e5809607920e2c03903890d5e3958356815300d405440a5806a02920d7c5c1035d0f1e2df83c6821f00dc087410b806e042a084c037021102ee02380ba817f011c05f45e58b7a179271ac03720ed047e024811e8247012409141218092048205ec047017902de02380b68173011c05c40a7806a029a055c0350155043601b810c8237012408d4111806e04422f1c5bd0bc517862de85e08bbf16f42ef41c38072070a0e5c0390395071e01c81c6839300e40e443d980760f621eec03b07b90f6e01d83da87bf00ec1ef434f8e560d3a1a8c72b06a10d4e395835286ab1cac1aa4e2b8e3e418a39cc7270e711cce393873293d3011c4f448df8e3e237a00cc039003131963248c649c43012c8764df98076429a6f9c03b20a5373611f823b1cc91d563aa800a9b932f2413a4d5d816e023c680c0910c6931d67c58fab02ce3b2a616c62d046608c4358849f893e12840144bef8c5a18ac04b90e2942f19442e847fd8e42195c229874720961ff24f4c0d508b61f0222bc22301aa036c148908d04b50f0e22b83c307ed277e34b869f0e211f0604880b88f73011c025829089ab0aec39086c5036e0b6c3df87b90fce21dc44088550f821d1c34884d50621263e31e81b7048924ce2bc85851995237e391872119b5236e37886610b7a17dc895484f8caa1b843a348418b8218b40e3825a906f108c22945318d9614c438a482d9db2099c80147e18de21b2c28e87148f5b1264262471b8d9624ca38cc7190d261c6a312c5330c49073e0e78ac08033019400c81c68ecb3adc7a081791f050b8600a801702b5073e571855315f9017e037806d007200dc034806b118e017c3d785f7039e0b841ac8d010ba70cac17a42e180de01b4034806b00be1ebc2fb81cf2106319446382e10ba625f44ae8a0b142e085c1c090cf0fc21f9c63a45d38c82420c2e9821711961d9486788928ecb1af438f87648ba701bc036806900d6073c44b42e191ce235c47288f111aa1af41c090f713be23920e7c2a90cc608b41c89087051d017e463803700be004401c806d0646073c17086cd0656275417a82b90d46077c1ac83710e2620d42f387ad06f6376c3e285d30fae23dc1c089188faf0e141be896a8f8b2354467837d11ad1eb638f84a70ba6085c19c87dd109220dc44687ad12ba282c3afc5b90ebd1eb62db8893117e1d7e32a86e90f89174e320871f006a00ec4be88fb129226042db86bd042a075432a86e90ba220c4419887710d6209c42087d70b89129e47388d5119e235c2dc86550dd2075410d8bee85c30c8c46381cf1a020b846ed84a711ea24bc48f89430c721af410d872e894f0c8c1708ddb118e073c68086c1094e19042e9890b12fa285c10a872f870a27a22e9c8c70646073c68082e1094e376c0db872f0ebe23ec48c83810ba51d7e3d6875e8e5f0c8c46381cf1a020b8425388f70646376c397875e8faf185c2108437089225c23afc039036e3faa253cddb039e1c7c253890b12fa239450b82b1168a0e1432c8d0f0bce352450587dd0b721b8442488370ba207544ae44a78d82376c0e7803500be004401c806d0c72129c0ef88350ebe233c47d8919121e0ac412d83810ca2084c4e5475f839e1d7c3d6c37d0716262a3afc1cf006a00e446d44a791ee376c0e784a70e5f25241c2896a894f18e43608ddb039e00d401c84a7105a1964158825b0426272c0e7894885c3231c19181cf1a021c7c02f801100da0dec44981df106a))) (q (q (ReplayFast.packedGroup 6 0x164487e525986e60da452782bd14a5495e2c990fca4ab164c6ae52538416072a927c6b314c21af43628a67249e293a928c41907b1136e34286810d061acc8a288030622136c18a85090e29493e1b98736a49b085c19c524b8c9646c2924c6cf0e6d491e12c825f055e0292922c5b714c1444e357923722260d52921c4990a7d4906412885aa47f1b041ae8882a47b154452e4ba78aa22e9a3e5c75f03aa20ec3e58312a17317fc85c85e4a477180c02f807c990f037c64341b985ae06e2384c13f0e1a1c2408f80f581ea03cc35851a9810a033c84880a523fe02dc214866f235148e60ac910b016d48de163823106a948d607d832124671f543c3523188020eec07e921f079d48be2e681d88f3704fc101833483af1e6c0eb8263016d48b622183d8a4570324016804101ca48a63b392278f0203f2912c023003e0582338c6770ce218d2911c6cb0dda1c4a910c6930d42130a8d4c64f2351487e3f78788a43b052c29f521b81e22ef290cc4050ed512de19383ae888f11042238634896712cc25b86b0a42f039407e5215834e071a3bdc1ff03bd016602c805500b606e43cc87870ef6484e07d800701314846275811ea41f03ac085520d81ce03f2905c45d09ee0fd2904c0870149481e049815aa40b1e643c35203877e0f6a900c081016147fe04280cf01711d0682790750e811a1e343868d23fb43748fdd061067147e604480db014947de10381c6a3eb155c55d51f38922123465551f18e061dbc42c484d909a1712345c68b0671372e7118dcb0b9a38ba8f7c4ad01f947b632086bf1105212e37090f521ca212a8f5c6a30d5e14025a7c40d169d47a6415887aa3cf06840dc424f849e07128f2c1470221478e1138352a3c3035c05551df827a04828eec0d10179476e043815aa3b319643a351d786ae0b2409150ef872e08b487786a306ad46562469194a34b18ec8d251d58ef21e128e9c22d06ad473e88c91cea3a31b643a151cf902214528e6c0f1023d472e15d8310a393045c18851c78da61ac28e2c64d23870dd439d48778cb221da8e0c6670dee0fcc2ef51bf836e1b142e351bd871a208a8ddc615068146e61c78742a36b0e3c8da51b786ba21428dac6590e8945061b3914090bb0e4c1b4916510ba1cea8d9c0dd033946c636883730e7546be1c1821b10ad46b6111825ca357088c14951a9844618d28d3c52b0e2146961e685c888ab109c32d8454a347075488f51a1885e18d28cfc7cb0d2146763b186169e97147436584990de21f8428086b106663d2a8cdc6ed0e9d46660428028a2ab19b48aa510b8722442a8cbc6ed2325465608b850d09b5464e366832b0e29464609d811a909f213c8c7d0e50ebd463637b85e0a3171ba40ea875f226344c4187518985820d4264fc65b193d461e1198352a21708b48855185842e0d7c8965183815e196c1385181862a1f828bfc2bf223d45f603d80770a8145ee1df84c4a2f307548014837815e196c41b5177908a136a29dc1170dd6123429d5175822e445a834c6cd20d145ce319825ca2e3045c375911688a7109c057865b08a545be15f833aa2db0504090516b82ae3e728b4c20303c9459e03980770339217630c862110b94596349869b0e9a18a41a7516387b213028b0c4990985457e1ea84bea2bb0b0417c515b868a05728abc13d023545561ca8752a2a301c42a051478cde18d28a0c227069d44ae16086b0a253023c05f5121844e442a88ec231222708cc24d510f811242420dfc1bf04b1442e1b28e86a1fb1bcc332874aa1270e4484950f786561c4a218c43109b513661f084d8a1db179c28486fea1c3436c44150df877e0fd2869c883224e0cea422c8071089432e24c84bea18f05947b540b3845e02cc14950c18236007405f50bf872a44ea85ec20503bd42e60d581dea16f03bc1728108a15f0f3c3f7805ca15b023405b452f8d9614bc38a50a981d2046a822c4612089429e07890a1827e046a84fc6b70bd21c0284ec427092220cc41c90e9226e201c2a5845502f2137a115c293052a08ac0f15097828a0422849c22d069d420604680bea09303bc08447b79f8a3f0437e8fb2853b1da43db829c9e0b18ec7824bd797ae412283cc08d017141de376874aa0e714ac38c50678dce21f443d912f1006212c26c85e70a121c62831c66d1d85416e1ca90538cda1d42826c1571f3d412e37a8e42a003035405e4ffb8cd63b0a7fbc64b0e653fbe06f819c9fa319ac2c9874a9f073aec0b78e9c9ea7081c0e542ab855e0aac03e4f4b81e6046a7a4c0f102353d0635c85110dfd3c8e3b487b7053d3c8636487329e0b0f342e24f038a1e1bfa6f0c21b06813576376866b0e95352606980bc993f085441e4bd7a0561bf48234b4f877e0fe250bc50d0dfd135637184d493131b145a744a78f8a129a49fc72117ad2426016893e89931c9426448778e42434a0c9c7250325115e0238d5c85470a8c22b486b890a2622432c1432179028e01a80a290c700d4849485f8dce447242ec7292225215e392906690ab0e0483944518ca61142429c5b9142d213e390884e8f7b1a843de48518e4a3522425c5b9121121263248c9e908f19246f041f3806207ca08ec0490239210e1be90ca90471c844114831883642a2414c3a3212d17162db85c481f700bc07d45cf8b72173a0ddc031037506f601881bc8373) (ReplayFast.packedGroup 6 0x7b46e74c6783f607c46de45db8822176a514c2671a3d28460a1811093cb31ac63485e918cd043e075810e93af396c03182f2809f04ec02749d18b8212ca4dac5bd160624ee2f48b00926335bc6b482d71a4d249e02280411aa5221e34f86ab0b7a16fc281850108ba0fda442c5c11083082c0e348219b2a12bc6cc480d88c647fa3b6c5bf07b64a1c6fc470980d201cc06d80e11081177641087688bb716f42df84e507f113ee447889100f90ab615682110cfd0bce01b82f289e7051408844bd85fe0a3a259c209038d127636285c305b50fc67128e2d09a6356a179c0eb010e438a001c04100063a72028c76d0a25001630c86210525000e6918d21008a010c76e8ecb00a217642ee800500061c4438984eb0e11000e00180431d961e6c7688d211a46011476e80510bba001407a85d91dc60bfc76382f31dbe1bf449d928b05ae042474542f380863b2c6908d23008a3b7402885dd000a03d41794005808a3b740218ecb00a2176477185dd000600146918d210d361b2c3cd82ff1da23b1c1f88edf096612ec76d89311d1501460218ecb008a3b746918d2100a2078c01181ab093a13cc84d811e893b011476e80431d9601440f1802305e63b7c8468ec700060014365879b1da20fc477184130c090fc63658a110dfa3b6c49d84bd05ae3a2a179c141242101460218ecb211a3b1c0228edd00f601dc0288edf09d60fe4012811e80a3010c76582031da2081477180770006142437e871912760b5c745804f81d20422001c0451dba3484691800500061b4c27d80f50236010c7658d211a46011476e80050da6000c27981ab09d601dc4da81e28007010c76580451dba000c179813f0282426c7688edf0bb21bf47714003800a0b342518003009e0bcc08380511d1620343c080fe85e70bcc00286d300863b2c0228edd1a4634845144051800a128c0278051027a050475d8edf251a1462179c2f3008a3b74208840d00f2001436984c50932127408f42f380f2001436980451dba348c69080e905e63b44172888685e700140228edd082201ec03c80750da60fc2002c0451dba37cc00292031db500161798e8b1be6011476e85db09d63b7c27b8ee1099627940218ecb095e2214002892713ae274417f8ec70b860b5c7718ed10e161e6a4ebc0490b4e3aec09e80df00fa428c0ff8ed105ae3b1a002c4af09960014001804f00a20b3436880ff13ae1e143c487ed10260f3c2ae851285e737cc0228edd0bb613ac76f89e500863b2c71a82f305e21b347638ed124063b6c5088ee3040a4452508c6fd0b8628426f9c045081e3b724e8c005009e014428983d1138f1fb440845db8bb601e409045dba51e3b7c0228edd00863b2c7348ee30bb6047c09d813f1d163b4438c86fd095a27422edc9e5008a3b74012802301d20fe474585db1be60f6c76d84af13a2271c37e85c31da20bbc7634df380863b2c3cd8ed10dfa274425783db1db5176e0228edd00863b2c2ed86930d9a37cc9418edb1d8e12bc2e189c6a51f011476e80431d9639a477189e50282104408f853d01d21b346f9870d1d163b6c76882ff1d8e24c616b85c3126127960218ecb008a3b746918d2113ca050427584111453047c01280f50bba0fe21f8c0431d96011476e8d231a420fc40f180230356221e279811e87e33b7c0218ecb008a3b740248d231a4217642ee928f1dc603d437e811f110e0fc403e44f389e613ec35849e580863b2c0228edd1a4634844f284f309f61ac407a81ab136a078c03b811a936b011476e84f71dc2348469184fb01ea3b7c0218ecb07e6176494790fd1dc626d437e90a11da126d6514858d136927960218ecb008a3b744f285dd1a42348c94bc0f50245279676f80431d96011476e8b4f1db64a5c8468e691d8e3b8c2e189c713ca1434508509b80f201dc84d52979cd24a5c09f8718a52f047c7348023252b1c64949c20303c54a46074813b023d4a3e2ec85dd0e214a360218ecb008a3b746918d210b42169c770840f08ba482c27b846707f6009401385d90bb6047c03b807103be1224323867f04ee49f2945c13b027e3a2c16b8ed0a513068c0e152878d9e3fda942c0d921214a0e0e382ff04161782940c2c704620d3a85ec5e5217a177a92dc64f04bd2eae376925a96df037c07083b4964f2c9c5d581b716dd49fe06890aca4fb19ec33a863494ab29742a8855714aa297a93dc4910a953b961c98ee4a4d741fc03e86030e3148f693c8a67247a49ac52f523da47a49e632283690e7149de2de86f7238d49d637a92738cbe496a8e3c499238d48f691e8a66a4e3438439f526f890e16b4242907f0e31002e3f7800a90bf16e442f526d848a299c935ca5d0aae29562408a54a4d31544533526787e6470493185070bca2ef4102802303bd499609f8120a4c70fcc37b84fca24716148914cc78dc6331a481c76b1205496e1c9874ca4b3055c79b4a61a266220486e4a4fa482171a518c5550a9a297c1228a668f63032c14d809916721ec2122c2450e63191439c4245a4be29842db86c914ca1b4452786cf14b2493c1ac873124b60dd41b492591462294c31e8217036e498c41387a10b8e09142f385e90532341c53152638e4a493c3b7848f14b9498686e860f067112963dd882b19be0b742528702a4bf1914399525d8cbe3b0a92dc6db14c61b7436c8a5b14d2)) (q (ReplayFast.packedGroup 6 0x16e437481d5263d4d9604480a4a48f491c043825ea6c7036405553618dde1782873c02121cd4d7e36e850d0e054d7603d853c8cdf0a3c146866f20f14d6e1478f01052d4cd6163933506ad43ce32983e5213a43ca9acc723091e15ba3e3c21b057e0754187826f218a1f1a9abcfeb048639e20dfc225037d4d561168e86a6a7420405f9351811e0d529a7c1671da94d36932812102760be28b7c2bf02ae12445e0916ea0c71644831534b8cc60a94324867f04b2179c0d886390d7a171a9a4c5bd139a438a9a3c48724114d16441912722594d0e1af8a3ca33b109c8ce9182a683192499fc22704b14cf699a9236a2630754898933b8bd21d7a992c8670c1e4c9269fcd3f10694ce611186490c691a262c281570e8a1d0c307860d0d12132299bc88321b646f2975ce2b21b646d292dc6590b1a02bc9758746a3ef193c92d91f704b94cd600f802302b5438687090dc930712144c15333a47e449c8db524d857a0d6c926533186321b7c38044d58b6e135291dc601247524fe2dc893ea59b101c96649ad826626b2857c401215d0b960a282e49be7186c6f95235826248d285cc6a3217142762c1909c985b1cac6164a618dca29824e3c403138d4c562059314a4e31b64938522b825248aa8c8c0e923211f2e37487ca8d0f182c34351958dd64652995c2bf26554c462059310a61b04c49864cd38092334a1f4c40907d14a3e069928e855b1924156532f825e03f2643c143190d48be0f8922e837307d40dc532d8af246f28fac55123e9427e36d909e906f15dc41b52f984164c6a971c463200148b620e922c8bab104c2ea52cb86da4be2216c42d25c533761048cdca563081496551e78b664ac20f5c1eb23cd1c2630d870890bf194c42f520f81e62ef2905c40f241548060619200849f081c12748538dc2214a421c7251085294e91e8a5298c7021463152038286483a001c03f0005437e206920298d3033c634461d881a437a1e1c40f07850c8e30e83229d7f068c75f45d7881a175a742c0391d0929861c08a61219d4cae10b838106714c161629304a653102c950c133254146b615291ac88a7160c22953278dda3b12992d07506714c8e303860923f945261069148814f0f6401080a6a643081c0e149c7825a0eec26983d1138e145298fc56f0f860c3a98ec0db01554c6e20c8604a6330104096876a851308bc1448d00a62f03542319078a3df039c09991eea62b07f4989c1390ed54c4609c86fd0a314b9606c92e4a61f034c856530d85ae04025d8cbb1032d4c2e21a8488a61318643148258a0f7083c83d5307812a024c31a45d58baa117c1fb52d181b64b42982c2c300514c0e01381c48ef7068c3bd530188c64bfe06a84888853198421492fd8c8e18d2669c13d19a5422615f831321120ce2966d2cd079d4bee37a8b54a2571cac89550c984f2034c22b47bd89fe1bc43de84fc992b103c1fb4c8d992a32342c18cbe992b16242bf8c94852b1914864428d852a18a414652f99d0e1b44310873aa5ef22043a252f585820d9483452f38bee1c62970d2e125b94bb61af8aa6a5bb4b7457a52e1a5ba4b8497652f18b7e0f6a975d2eb031d4bbe0689078a5db4b7456c52eb8f1e21fa89fc2a9227d4ba696e8caaa5cf035c972c08721214b7696e854d0aa22b8a938c6b524e14b8e04f80978452025a42ac21b10a94b862ad8afca5bf0e0454552dd960e485e2aa8ada9023049c90b4517a232204428b52db8102030c04d52d9888e029296bc017001e051c20d807ca5ab104403e52d3881e11841fa49ad81fa26b428a52d1888a0292967c46304c3035405c425784ae188413052cd938e144a965c5d903c54b2606b80a4a58f035c84852c58106026a47cc6f50b2a23e2961c21100f94b060a690a2a57f1e440cb52bd810a033c05250998416426295dc66b0ea14ae60438862a56f011490c52b5801e005c03e42ef801a005403e40ef81de042a171c2ef05c61ac2919d23302014ace21e809aa563106c06f848887830f041ec52af821242d407752ad8de21bbc1fc50af808a0eec8574cdd85c6071a63bc2110c090bc663b8cc90aae3372172c10d05ca0bc4358520d8cce1782045c12f24190226044808b0c693fee2748ffaa55710641ed528983fe4a22914c02f24510fa61dd85cd07d13fee0a091cc98c7033c8484967806a035c03e445b88b6119431a48f98cd61d4a477c5951ff50a0e14188ef12ce156c2ae8c62850723e447741cf839e0a0c954855f15714aa656c82838aaa155c55a427984f20a0c31a52a7828213a408f52a580861da63b487d506414a8e0738133095a4a8607e89ad0a254a7e23583f4837b07ac0d081bca53b11ac83c529b8932147436584c4a53312243238448a0f7038483d528f84fa078400f80baa51b00cc2039118a387193434b91c2a517134c6af409d81920272941c08d21c536a66d58da91bd60b6469752139a5204cc6cc521185aa04c407d4d95829a106c2a04b5b9b2a2d6c6db4d37826e04bc69b5115819e021405b509b807200d412f4df38c5a1ab42e0869704ba09641798df29dbb0324734c083013137e62e091f69be70be40e34dab9b5634c41698d2a9b570b5416b8daa9b2b07dc0f88da4936b26d45824d278ed61d9c3bb87812425348e00a806101490bb617689d098d71a5c39d4c69810a02ea633cc671bc6) (ReplayFast.packedGroup 6 0x13345b88b75057e0e0419d8689a26622043444b7597ce0dc45b04b7186b213343df8381265644cc440868915f92c9e43c905f164e2a025b6c2230cc60a94147460da26622043ef881b092215f43a3860d0a952c9e1ac932b06e2292a3ccc5010dee175a266c6df0d6a4b720ecc6bb099906ee3cf879903b2427c0dd47bf8d0e0dcc3df86b70d760a545f047bf852a1a1c3df837306ea0d641c082bf0dbe498441587bb0d221a1c18c933105b6179c58f8b26899b0d6436f8381057e4e6c930882b228a1eec343831926620b74381831101ca102c26692a08f7f0a541b98a7287e70fcc28346878d0e1efc08786df0d7214441ac8381057e498441586ff0bce4e6c246848f27fa2db41b88b7116c232f410b91c114c2194466a4b718dbe1ae41c082bf2736123c9fe8b611926085c32b8a6096db1a1c3df810f0dbe1ae4288835907020afc930882b0dfe179c9fe8b7727f62b3632487ae8d0f1efc08786df0d7214441ac8381057e498441586ff0bce4e6c24686870d220dd41b98acd163f19143d74acd963e2dc410b8a610ca2195c5ba91c116d91efe56683590d724ff41c086df057e0d6457e8479091e2b4c34686570b021efa9ffc481039d4f3e32b85810e8d2b3623c864506e60dd435c83590dbe0afc9ff932b0fb61eeca00831905b606dc56693cf15ed500653893cf14ed4ffe52093cf14754ff636f92dc8b0f195c2c38746a7f70cdc1bc4b778dbe0afc348868716ed2e8e32c8ba2a5bb0afc1c0932311064b749cf53f984460a429fbd2bd0521178637b86690bc1094603980710669092612482510c692e8e32b8ba2a7e7088c9b686490cc61ebc12c87b927e54fd61cc83b0a7e7082c4c153f1877209ec1d953efa7d22bf42af848115714fb61dc83b305520e62942c3152509215632c8854a7d7155455253e9821e2a428e5c31923954e7e99190e0a5bb219c3079075219d043e08792dd273e0e4c584539f821e1ae436f92dd16120e549cf53db86e61b4439b539f954e2bd45808a5f0e4a0afc9cf91aea5bb4b7493c93daa74b1bdc9d253e7889a1c02086c01702194f260798122a763192433f5369a6e24da29c7c57f27914b2e3268738a50b07341875195a32a162c40193b0978f1eec16d431f88e64e3a087c10f15210436031810c821f0c7c087885d25b92cde10690b0821f2c2496e92cb0df20c7c1b49281094619145e387370e6a1a6c0e48233045a0d44087923d071640bc7f58f1f05b22cdc9ab823b250a4042965c31f25964b729f2c329064e120c03e53e3829206729f0c03b006a11229bfc38b27391a1e18c8381057e1b6439292610d0e4dfa18fd2dd0c8a0c7c5aa86930e6530ae10b8a60978f19148d8837505620ed41d88149066a0ab610493090559256e0ea87db228a0c3a18fc31f1611255e2f387ae863f4b7455386b927b63094247864523622f1c4ab895b0e620d641ba8c2b063e2d0a9efc48f091a32da9edcaa70db21ae49ed53dd804605629e7c381057e16049e753dba7962bd29ecc69324bd46562c59194a7af210c5b1875ea7ab1ebc146820504554f4e1b090e0a7a3107424451ed842e0d7c8f6912706713b4e392821708463b4a9e7c48f0cae1d1c43c868d279b0d6439c53cb8b0a4f2286cd0d904e94f261bf82bf0e4a123c0ab93710a9618543088bc110ad4dc61bf82bf02ae4dc2964c087259147f61c790dc8f7f21e43a34771857a1b64348c3850cb2086c8fe431f857a085c36c87210b6e18f40db87710d2227bc3d287bf226646fc4c7824705b60ce42f985f101960c7c1c2829ca78f41d4413537982ae1c948d793710fb64de42a553c59032114e3fd8452a707109c9c153c38c5209729e0c65924e14efe324825aa77b195c2c6873ea1db47048769262a777192412e53b9854209748ff91aaa76f17a48df472f86be085c320872ea3db0d7c8f64b5f86be2d7a9dac64126654a3e100928ea767034405c53b190f6208a9d7c22326954eb681a90390dfa408a9d5c6f50d612aee55d83cd16014ea610b9344a74f00e401b82fca74b0fcc85e53a38cb243829d0c58b196d0f7e20a83dea73f123c2db8bc0a7371c849cd468d8e4a417c346539d8cb24372930c7db24c14e6e343869119be44cc930c87b24c11a1e3098686993332642c68585191d326666685831931441e3319106a73340d481884af1e354ce63319338a5bb128c96e537b8b72109c9bd5397894a21b29cad0371daa4e4e0c38f64a72302bc76a468d8d1a15ba9c7c06f007600d40349298a71b19942ef44ab8dfe12ac2e2538ba0ea1a36309868d06714e260ab8afea70f155457f51c985761bac8e453858dde177a9c1c65b10794e06025804d0bc94dfe36f82bb094941e683c8292a6fb039c07d536982ae4da29bbc5b926ed3216012802719094dee329883e942f1ae450b535f8d724d7a9acc6b926b1285e36e8a16a6f3184466f53778dce337a9acc5b90db64d629bac6650de617829b9cbc923054dc63928817103a337c89986130681129635c84a4a6df055c264509d87ca427442f425f8c3e18cc12f536d807200d412b4fad82ae2bf27bdc021004a058a79ccfad1ef605f479c4ed38c8620f2759ceb31e7a061c7db4e959da63d8c0ba8e949da705c40b68ed2a6d7089c160836b06a94da62478583084e152a9b3c22d06a5474e1cb91d2a63f)))) (q (q (q (ReplayFast.packedGroup 6 0x6a413b81de84a7094c97250d18242046c37880f49e0b105c01d804701a64522736c1431cb538c616483569bfb17a40ea8e6c978f2f1c4364d95845a451a6c1c66304460a949fb825c9a4703949144cdd884a20f219dc387067531e631e93b698e31c8c9bd4bed8e56441a5f0c2312669161e3718586863f120418f4ba38d8646925b9c6c31e092c9e31e91be95d7069c66e4a3180624a924adc63d237e06dc638481d8c8e19fa40bc2bf12b61512404c21b21a21512344c3b9064e1a2235cc41d2601184e3b18808867f205c40e8cdf2266184c19f468d84364dcc2a245f1a33e0c4226cca6f0abe2a02087cb7509b21c9415f86df021e1a342f8831914de154c53b45f18a1a123435c84a30df217c2346c4d9021e1a34578855f156d1a360878b7514ea1a345f08aeb142f4f64721468d86b20d6c39c864d147d13665ba810f0d72128c36f86f9057e1c94593848d0a1a136418c85f1a6be216c2b78dfd1c6205349ae833489b32e8c5ba8a81164e143424685f116ea1ae436f82bf0e4a3a9c7fb83590d26390c518837d0a8a1a343ed880110b64ddc66f8a170b6e179c26c8bec946328c45b94b279746043c57885f11d4e3fdc1ac86931c862bae08786b90dbe2bac2db8b27057e1c9466f87db0a8a296a5f0c10f00162bca5b4c35b16d12dd65ba84a327b6073a5d1c55b0bc12dd692584a309024b82593c48d091e043c57349338352079a42ac2070771136637990fd271a159426c46a986fe0d0219ec2bf06fe05941a0407580ea4542087c5f10dea0cf42668b55072a23bc25192e115922974057810f0a22128c37c93db14ee400418c8edf1b2a3b4219ec33d0a9a043a19ec5550be2164437a86b90dbe0cdc8aa88ef0e9e05741bd86a9067a2b4a354c2bf0dbe123c35c8725048a086c0ab88571b062f022f8c00b15fe002c2a9854d1586178624093e88a93075486c933a8a8b0afc63c44cd8b2249721f9c21b06710cf62479368843f1bdc1f941bb877e0f62050d05f21d245aa005cbe100161684266833d07022f8426688790142417c10f8afc81430afc36f8be10016133458780a10a9221ec53387250d6e16dc66f88550a8a2bf2050c4cd001616845f0833d057e1b7c5f0800b099a2c3c35b85b7054206ec392887b0bc22a0466f848b0d520284571854d15f9028611186630f72193c12c81c104ba02849b686d3088a17c2354cbe1039e0a840dd8223057e0e045f084cd161e21ec8a2864904b206c42f08a8110fa27bc3548b2715811aa636f82a10446097495e866305220734187831504b242340e08d230da64db42f389330d3a1aa406d85df05f2103c5ba49338542088c12e8259257a198c14880db211a02942de80888bc31aec18c84cd00162f841c086df057e21ec8a2882b061e4cc438181cd0bce143c5788b0f0bc2427c58a48b38a9e2b022a4d13926fe15ac5db44cda73613342a48a40899b002c2ae84cd001616845f0893311664b82499c551157122ce35a800b0376152457b8639116611cc4998575159124ce52e800b0b420e0439e833708e62b24057859d0732400476b48b395ee22c432782b1037e4db4111825904ba06c40e080a1013e126c4598827209e15e489c48b38da617241e485f1898e11fc5ba45498aa2002a266c4cd06ba002c1e7c55114ed0ab633091a084431b4c25f84c307ae2dd210fc2bf1496085c42b41d9880a240a005c1d917460ab449982bf0dbe0e0435a85572736128c0dd8725148622dc45982b10c922c042db86390a92297c11182590362161489c887d10f621e44f78cdf20be171c2e48497092a215c2f883cf0442087c0054549857e1c949bf885510fa152443d516ba376152a499c557099a0d749cd81bb0e7a0cdc94282b122d64fcc2408199126629ba8b5c33702ba0e0439e839922d54a162408a38855b2e8c1568af4a4c3068c42042ada73606ec15682a91482192411193f304b2097403b80710332120405283b9003e0ca40e342ad899a0d749cd81bb0e7a0cdc52082b126da4fd415688b10d1229da5d1cbe1160e4d0c5f081bb0dbe4d2c5258ba30c920ac41c0873d057e0cdc331822327e6498412e8199090221ec95e93ed228a4a141484ba38c920ac423c8be103760e0439e86df057e0cdc9fa8ba3062a437443d914510560c3c53386df03aa2c54587865d0d6e4f9a9a5d34307020afc10b926110f2417c42b52618b0a44e22a4ccdf0a9249829a1cbe115f907669a581d926854d2e9e58be127de2b629a1cadb09022ad20ecd3fb15ba2b6c31d86b70b6e2f840dd83810dbe1c940ec84cd268611e456286570846437443e89ef107a4984109934b14b1076631d85b7086a2d7432481d908f206c464186570846437443e89ef24c2171c4ab8baca7f74fec9cd8be115c64f2e36f86b927954fee9cd8be127de32aa9cdc35f0999189e3138448a4c31c9432c821b107947e635d933097c306ec3984b77822e32f25bac10700f92dc61e484c6964f1adc31d85c692670ca49f647bf820e130a344c32913051a1e32481d98562095c8fc825883770d640ec84cd0f7e2dc40dd8b750ad62c9c89c41bb86b20e0415f86df24c220ac8a287bb0d221a1c18c86bb26620b7416d8311061e07c40dd8787102106ee0d081ba867b24cc89c433b8d120cf20ecc359099a07643df8b7116ea055c3df81d906b2) (ReplayFast.packedGroup 6 0x19fa3a7c5910e9d456620d89830a81453620d914c9fdb3fb480c823d1cfd451e9f48b04a2234fa44e050ed86c213ea317c51d0e211146228862f10bd43ae300860300f93d5e08b8f56a1d3195c8a350d58cca1bcc9c050998bee4e1282ac64120a9422601c9098a0a3012402685069fa30a8412d4f0384f2115a65ac38f24b532c605280ab0c920222655c04d25a93296319862127c132860688c9f84a20eba0c9c2bf032531fe1b4924884e732e428c426d84e6183c1364baf8caa2eba637c6590d0131b632093d298c30dfc8bf4c4b816e42b48c34c4982ce3b5a306d1df076d0d062be84910c1a02841a088790c1e1d1a429d0f521ca214a0afc39502bd310e371858b0e8d309e3428882983b045c8444b5d8dce2d7260bc6e10e8d303632092c2902f1ba440b4bc98436460c5e4905097f71c94441886f10ce4e2c9984bf98b6e18e48758e00939716f4302468193961a0434291fa8d03437434089ca976b0d7c9954baf86fa15140ea8bc904dd2e9610191109743084419a4b9f84321dec0ef820305ed2e3610581c4858f0b1c118835696ff3d940b68ed496eb3b3c0b68f5e96bb194c86a46d3810e00a2368c37525951a3e991939f264a220a2a5c219007200dc17d421996ea08622a4ced11ec205b47d943638e4a1b4210cc6d30a92086456d855115b10b8e24881570a9508661b1821926021b4c35986931c863f445aa84cd1d8a0dec2b2868f18862e7c63f8c7d05c63032347c6d315b2109c10c86931d8a15942668e4322b2152431c871f06c64c042db86d30d662d743478aa096bb2e345d28b7f02ae1b7424891ba9033449c70046d18b061a3e0ab842726621f7440c868f235d152636886d318321b443698363189a0afc5d08bad06fa4c0436f821b25d208648ac86b30d263f44641865b015e152465a90fd0aca16446558ca323e64de2229c5770706055c21384530fba20645ae468f8d1e152a5d0d28504312d762a5868f1bc10d8e8b282198da608641b18ae492cf1b7478147e38caa173a2f0c5b70bc112ae32491ac892f069411a43638da208641b18b1c892b0d941aa436384324e1a171c6dd09220afc9bc42198432161424b82190aca4c048ac86d10d321a4c1718c29176e162c2c690f9197a324c43e9267225e4cec66a42e3892e0b8c10c856526021b648ac86b30d321a4c31c896706c612542c5858d17f23074607887d10f6499c4f7882b184e17a42554363a2b218e424b82e30432159498086d90d661a64349858b0b1a0e343f18baf1742499c5da85e906c643d23f1d30105c608642bc93e90b1a162c8ac85650db243e443e887b225e20ac99d855f15f21f8c876847318dd1f8e2408c60892f4c04368910b0fc6442c17182192602259c2bc93e90abe125a4b3d301114b002c54748a18aaa2b9a171c2190da60b8c2b58ad885c74c0410c86d922b21b4c5ae88a1114a329460b90f905c6259a452c58504310b8e43e887b225e20ac99d82e311492d765ae86d314b12fe632c91fc96bb4c0410c86d316ba002c2c28c1696bb0864369910b0b0a31224b3c5850b1a31fa452c585195122862c2858b19411f8e62b800b18511d5e28893e88bc318f464f42198da21b4c0e793012696178410c46158902029224bc481187912565fd910b17050d8e43e887b13de20ac25542e38b1e43b210ec00b15310866980821900161b4c5454219843208749a586d3189612541ac836316920ac417184790336066462193f3171a02f405785b11dc112568ac86390da61acc24a436384321b4c1b18aa0892b4cdc5fc4363a60208748ac86d90da60d7c7008867209e4b7c3a1421d8da21b4c9808219189a002c60c421984324d2c10e86d30da21204658421d843a1b4c3688219044e0dac9b5934b19621924158934704b908768ac86d30da208645ae863d269632c498086d90e4216dc8858bad0cb246e410a887d107a12046368425195508669a586d322160d949b4822704322ea448382b10c924d0412e82e30382066424289668433456498086d926d244841bd874310f21d7470090e910fa4dac0a88227046e18e419b87210b6e1b4c166821d092a2b641b188a1114a2b143f182192705125634b86950851087636886d3039d086630a8219043a152c24a84970ead4da63698a3d0da21b4c0e786d315b2442c8ac8639066e1c842db86d326d221f45298215270611cc56253698da646d48de8b7ea5d31b4436992e8a6bf143c26e535da21648f29a5c5a10da21b4c970534595c2153457d53438af246d299ac35f25b91b360ae9209044e0972171c6cd0d321a5c34a86930c920ac49b683b905c60c9c19493091306121433f93810c09415610a90548d171d143a1860f0d154cc610d93828d130ac41b88688a19f1bac9c747d38f2e1f4a5e0c721057e2f048675301a6021b3457d53018d9a1b4c57085550d9a1b4458c450b891a142c8bb52c3842e0d7c9a251778e4a0afc08b86eb22ed064e08b8192a13b1b9c84e52a58dca4b728acd1590da62b72942c6931c8543b6359869921d9499e3339266a4bb19e431a516587260d948b251bf8cda1d328acd1590da22c3a8ddd3710a954696552810f151d17d629586cb0e2917762ee85f4a34310441fc519f85624eea8b5d1d51021455620e92c2a2a33b840b68f74a28f1b6439f510785761b1c2b750d98402)) (q (ReplayFast.packedGroup 6 0xbe46fc4451825e03ea181c205230d07063848dff1536070418185bd0b8223cc0e0837b0f6638f4311862d053a2cba0e0c1c118621c2434f86970bd61b6c38985e70f7211448e1837306d22d1c5e5898d180111460e086db0e121a7c34b87150e2625ac4b7861b1876180c4358c2f08a2302c241923b0a62156c60d44518d3e1a5c38487130c061c544b5896f0c3621ac6178c3b0bce16f461a855f18361f842988c232476114423e8c148f731a7c34b87090e261c544b7861b0e760ee40a5861b01be48ea36dc5eb038230c438486230c5a1ab430d86970db61cec61d867f230e082c12c82f7168e28ac5e546db9c320e7c0e08c390bd64b7c14e918703d2082c36d835918621adc2de8c350bd225a44b687091bca37fc6dc8dd11b4238cc06681350f7230ec31c8e0110de27bc2e28407146206dc79147b98f7230c236dc3590b7a070461a86db18621adc2f485091b721bfc42d875d1c0230ec3dcd1c306e62d1c0db8bca8bd707043dc86970c361cec61d87090d5a170470582b1056a2d1c0e2836105ee2f2a0e0c1c10bd61ee61ce8e188bd718b431185eb128a17ac3e881c10bd6246c4a3839112ae18b431185eb0f720ffc0e087090d5a1a5c1bc82fb232245fc4a049578382246c4ab4947928e255e1b88a82928f188c30d85c1171a19fa4a2c291053a1ecc71e491b8bd6251448d8391156125162f587d18f661f424a0c9311ae60a1c6b74931806e17042df808d01d600a248dc2cd0c5a17ac1ff81c10e12186c19b837925be221414e8fd112364e24498491b8e12013c4eb93891add1f46311862d051e0a7470b47b38c36255a2f5c94714d10ffe30d86970e650a762de85c1053708140f141c1928e288c0e08e0318d60a6c356862d06aa1c246f5829d06321a7c2de85c10d2e424c0f38bbf0e2a370490d9152853b1c2414e86ad21262de214ec6ad1bd616f434b82f705f24234517429b8e121ab434b829d1aa20a6c8c882f88537246c14e8d5116f22f6c1548dd7053603346c8813d023603c45b48d7085371c246f5891b16f20a746a882a91bae07e45fb8bf10c721af45ed83ff0f664ea414d43ff8e1237ac5bc82a91bae07e48c88d31026225144a087d10f0617ac3b583251c0e0ffc37c810f139603fc03b80e3023517ae4a08bf10bd61daa14ec91b0e1237ac35685bd0b821a5c0208307025637040f181e7050e422c84681e9040a344c6eb82f71c0e031c4a08bf10bd60a7248dc7090b7a1704166891b1b82078c0f38287211a01dc6898da9215235440bc8e5b1ae1246e3848deb06320b342e083071aa2246c08d80770276071c6d5491b859a1c246f5869f0b821a5c07480f11b5635c444281c71c0e01ec2e68e0509d61c5c66c815718b907060e089470d5a31ac534909312362a0a5b4c15717d1246e58e835d156124364868c5f16d22fda0e0c9470e121ab434b82f712361ab40e08ab1212629a26f9cd471abe17346a941c1838237cc34b861b0e762c726f9c35f149907062de86970e121ab417b908d05f218b40e082b11be60d548c88d6f22ff4e245584d6f9ad635041838d6e923716f484686230c5a17040328047123607141508290945f46445175153860e3542635c61b18d528be6a883071b81251e4a381d5144716f458b49478b7a170413188f383ce3742384c7091c7a1c24311861b0cfe288c47947c78dd219541be87c691e708348bf814d066a1ab48a9862d07420d3c14c86970c361cec18a82b1056e017c20d9143143228bc4799331128d288e106915322fe053435685bd0d2e0cac9d382b70836450c5118a18a2a71c248a9517f8e121a5c34f87110b7a45fc71e53699b3634e467d922b1ab5387670e8d96a3f710142018e2e9c3b362c2e68d9e9043208471e4db38b7a17049494ce395ca2c742ad8b08977738742e18db2904337442e68e2889e7208469442eb85d613ca5b3ce3d1c3e170c6dc47098e124d1c2de85c10422078c311862d0c361a5c1998b6707420e6c3dc82910e76035491d4b678b7a170410881e30c4618b4597c2a9051d1c269a3870f165e0cac1998885083a2d9c3848ce31c311c265dd89190e1236e2671c67d04ca37925b3c5bd0b8208440f18dd0965f4d1c316861b06560e841cd888504b22cbc9a3832b110a0ccc38785bd0b8208440f18b671ba236e420e81d5177624643844b6798624d1c316861b06560e841cd8885179609646dc81b7168d2cbe2de8ce317ea47ec5b3470996f2246c0db926b0e122cba9a5ca4d15620d7c58e493182ba24c26d8c7a7048d263659393c72499251e4a38db113190bbe1779090841f107c10753478422461a107c20f13954cde2e091fca2a7188c30d9152921b2434998c36106be2f6a98dc5bd04224c6a174c1c505d20972992c20503c135b66b48d6d047a33aa980c41f13954ba62de85c1056a0aa40f052df8c46186c33f52d58d3e1a5c38a52cb86e20ee2961c44507b10ace2e08039040e0acc0e244eb8b7a16fc27583f89b8b36942e18dc496cb12e492d4a2b86c22d92511ca230bd228aa66dc54f19b54a1601881f512054a0e6dc8de5047a33fa933c2051c41496e20b92f0849b170412691fd840e07128fdc1b71b7136c615e86c5042e06dc4c78db105b546b6003932e9b9f03c49414a299452373a8c3c41d139545fe58d8b110bd22c5a8b2c6210c52) (ReplayFast.packedGroup 6 0x1a7c110803118d62cdc38b4031a5d2015c61781370b7e387c20a83d9086a1aac34b92f10986128c61185bd005a03248c88887169e2de4597876712122ce411b809b25b64cdc0418b470fa236042d4803098bf317c6f142218d5617040f48b5b0442071a3b5c02d12121dac11b823d0eee3a149628d6898d733f462fc5a9090226d201fc5bf082a0f642de8045007e345462ec4730bad30e6016876b12121ddc11b823d25b63a146854c358c5a188c14c829119ca33c42d482670902297a618c481117130be70f84150d561a5c97884c300ae30c468c816d185d30c670f84150d561a5c97884c300ae1f446bd8165185f46446ab4c23945e387a60dcb1515be155457c4c158c361a5c605c73325c100c62de8d7b1ad2350401881f70082014426584d3169e35da5fbc2a5016d2fa602b81371c3e19f45df85bd089e33e4022840312052f2e6728ce90fa22da25dfc0cd019233ca5bcd1fb1c46102c7134b6982ca33aa5a3ca29124e347c68c8d0b19ca341468a840b026e16a40fb80c909a60142597c0450086371a576c1351be928a6018802d19dd25a665785e919592346717928b1c4d22866af84051aa51f9e546800b154502c64508af080af015c0588da08edb084485840b181621d362d989d6889f11842eb43f181ae25ba058ce1f01620fc42df869708320f6433e8a2f01be1a7c316861b0b7a113c38a92f908e6096c9418a3a889f16fc20c83d92556084498d832b165d0fc670f841525e21aac34b84c3028600ec311861b07e102c601d86230d56186c34b841525e2113c261814301620fc66908047228619fa058c44f1a42037c20a803b25e21aac34b84c30286011c03e81e90b7a16fc1ec84810c361db491d92f90cfa28bc225869f017202f403f82631c8607042ce83f119f636d46ef823d0f61015e70f80b10e9a387c02b841525e11e760f6823f04ce1ec23beca6b001629b23b9c899118a002c44a40579c3e015c35586970986113e06f8c0a87e3112c2ba8c9880af387c51785bd0896175c056803b0286015c02480e917ee2fba02bce1f16ca16fc20a83d9086a28bc2de844b0bae1a7c355850300ae1ddc96d8cf9089e1dcc67d40579c3e2d942de844b0bae16fc20a83d9145e00ec3be848107e21aac34f850315ce2ba42b48e2519f6015c716477d96ca16f42eb86ab0d3e140c3b9c5b10b310fb62d8891a80af030c0168cb90286037c01f80ad0c4618b430d840300ae4c641f68d4f05da428c6a28d4703421dcc33e82110522352c12d807d047a099c46847739a8e1e746af922f04ce09ac5df40578286037c25185c103d201f4025805716b6319c15881c480af015c0f484030b7a181437c8b690a291d362de844b0bae1a7c35585bf1b2e113c6cd8415145e4bc41ec8ced094610d401680c325b61ddc3c18cb90e9a2d946cc84032322350c28184d3263204b457681e90a2a17bc37c89cb1b3d1d3625186ab0d2e34a426188110b5a2de46a140b19c3e02c43a68d97081a437c2de85d70d561a5c22e8d9b030e350c275919109851d3670f85bf082a2d1a0f0c779013102c670f80b1179616fc20a92f107b2128c21a8be925b61ddc3b987830efa48040f087e70e9a2efc4b483a51bc925a66ec8d331bda09349868dae8e9b1a7c311837b071e1d340e047e797d216fc20a83d9086a4b6c3b9877d2402037c34f862312d20dec1c781c10ea616c43f3496983c225a45148bbf875a0e8c6ec4a299baa0e946f6496996ca07845f485bf082a0f6421a92db0eee030c01683e1007628a46698968945300fc0f483ed1bba0e9470741e197d216fc20a83d9086a4b6c3b9877d2402098c3bb87831672030c01692f1094600fc05685bd0b82099c5df8a2903c2080c0ff81e91bf636dc1f6930d1c5e2d9469d4bbf882a4bc406f83e10d561a5c20281fb0ece2efc07c84c3181716cc3f34bbf945e00ec2de85c1177e302c0248bef01d2079c6964c0b98162d944b4c415110e16fc1ec80df0fce11c42d88968977f04942df841507b2037c7a48c0b16ca1f9c23885b1177d302e2de85c11a5a34940f08203025634ba5fbca2b01be1a7c3558b6509fa16c40ce4bf1824e348a5f4ca2f19fd2f2e2df8419168f0f6406f84810fcf2d1c0ce43ed88064c4a058c5bf082a28bc97883d919da10d401680810186026c3bb87730efa02c413183ed24ce362c133867d1b190fb63c187e7094600fc6cf8405179636645b28d291022350c1f68d8f026207f43b543ed9b66367c20283e11c3a0fb426592649797101401f86ab0d2e142498a84c31b1e0bb46c481f7263246446a14bbf8d3e1aac27e8a2b12d30fc456343dd8d5616fc34b83dd12d20f625bcc4e90b312d1e01d86ab0b7e01e403b806300e2052c9788b4707b12da62698d62968f0884597c6ab0d2e0f5c2618143256a0422518c6ab0d2e130a517c5bf082a4b0a1f8c3f1145e133c2688d52945f388c26b8d56945704f48e646d3809203c43694a238b5a275e06f896f829606724b6c0d7033925a620b84c292af050c0ce49478d3e1aac4a2c049009a140a4a0c047233124c60a3841b0a7d246e0a18fee916747d44598b0691e72bf42ae8ab88fa3011c49846d38b8216fc01a86d28f73080413e8e208f67020c06580988e1307ec95b46db850242b2228c0e708a117ae108870f230d09363568697049a))) (q (q (ReplayFast.packedGroup 6 0x325201fc085007e3c04003403f810a001c33e8463007e015c0b58d8080af1704003824f010a112c2318461007e03040b587b900021a7c311862d0d5a16f46b58d691aee0fa40d080570b9a1fdc3a983571ae62aac3cf81c1070a48ba02bc281016d00fe00380c11afa05a405b82811c2500c61dd83e6800f03346f240019c3e015c0008007145e2efa003c0571c3e00c45b28c2307ba001c36d8001086a496c25185a5013600fc67f876b011607a40fd81fd03ee0ba46ea409b98461b6c70f803116ca0f7421a925b0946015c04d876b19f6176c67c409b80ae24240b68e1f0062105c04d8e2509d6356a04dc5db1aa63fec6bb403f80ae001c2d28e1f00622d94611803f07ba1b6c097802f086a496c25180450ece101467f876b0117022c3bb8783102238e46b18ffb1b09022e02b8e1f0062496c2518b6507ba10d436d800719fe1dac2d280010b824b6c04e823700fe2e34941407f9b02347c98b8e36807f387c018925b09461b6c02b878101162d941ee843500fe204451780070062015c6758ce90b4a3fec67d400780ae1b6c097802f0002387c0188b6507ba10d492d84a3145e2efc04d8007007e1e443c9807f19e61c2467c403f80ae387c5178001177e00fa04dc0571c3e28bc0008bbf0db604bc04d81d9257e015c70f803116ca00045df86db025e0f7421a925b09461e0403f810119ea0b3416b888519dd076602b8e1f00622d945178001177e1b6c09783dd086a496c2518cfd00fe4afa04dc0310bd638f203fcb390f0246b404d403f8db604bc0cb403d819a065a000ce1f00622d9420b803b01c219f40008d3b000e34d401e81fd03e234bc9608d2c807b015c0008e1f00622d9401e8d2f026a308c67380c9005a19f469d803f008a076201ec0571846387c0188b650002339c064802d082e0f7433e8d3b01c210d401d8f052292340c024803d009a4b6c6928d350eee04a490c4001807e387c0188b6507ba308c33e80570d5a16f434b80010192031467e8ce5089e1ee47828cf919e2093417d8cf50b9a33bc16b848117d500060008057025e00fc5d840079c3e00c45b283dd0b7a3172000ce1f00622d941ee8c230b7a221c3e8800118ba33e2000c8870fa2088402b812f1c3e00c420b8b6507ba19f421a925b094600ec3b592db013601fc0008007245224240b888a1009213ac87180f11aed22862de88a1089e3412484c0311c3e16f4514844f121235da514cd150bb6346a484c5bd089e4c5c71248879c3e00c45b283dd184619f421a925b0946015c01d8cfd0ed64b6c6c08d1f008e4c5c6e78e3702e2357a3e8c04500ae04bc0178e1f00622d941ee8c2301c210d492d84a3082e00ec202822117e21d9c9148781000e040404d82cd19d237e40248cef22924c3467a42219c3e00c461180e1082e00ec0fe81f703e2088467a92c119e1088670f803116ca0f7433e843500ae4b6c04e8237266e2d6c3dc8d0a807f387c0188b65184619f492d84a300ae065401d85bd0b4a00fc023844f0f723c141268b5b04424c5c6e78e371c4a10149b442219c3e00c45b2867d007e1ee4782824d16b616f42278b2f0db6015c0978e1f0062308c33e925b094638f467f8d851c520324110403f80ae1b6c6118e1f00622d941ee843524b6128c44385db0fa200fc6728d090ed7032404591d5258900fe70f803116ca0f7461184170cfa015c01f86db025e038421a925b094600ec062876b009205045f7807d01c607a407e92290f0a1de496d8cfd080a33e2443c0570b4a38e23e8c6db1c3e00c420b8c230cfa038492d84a300ae00ec2ed8ffb0ed6339468f8d151a0a101491581fd03e234449608d0c8ed71b6c70f803116ca0f74611867d086a496c2518057018a1dac96d87770f0620446b1476b924e33f467c8ce9080a2fc40f892e919e11b6e70f803116ca34f2110c4050441175e20291188b9f04043c092be8b8b1704633824f16b50ba6316861b0b82369c17489d0865b034c36d429d9b662cba110c0e7245100c635586971c3e105497884c30b7e0f646118057185e00c414e8483044216a4618832d139642c496a432d9c3e015c2d48cf1008619f467981ed177e04dc1058a2917d2240c672840304ce0cb467c422180ae308c018867d177e0a74617802d04410cb62df841507b2188c31685bd0bae113c238829114bd08862f38057026e387c20a92f1094616fc1ec861b0b7a1a5c24084730e66175c59785a915222c045658b0716061ba432986390d7a171441387ff0ba2217c2e781d108060142018c5bf1c3e10541ec848300ae30bc09b85bf1c3e10541ec84350d561a5c97884c318461a7c2de85c100622efc11081e31b6607a438b8c6b18be0cb44438b4f16f2249c3b587d118710cb670f84150d2e08842de85c103c601dc35592f12152130a110c031185e1aac34b8e1f082a4bc426185bf07b2308c02b869f044233cc61a8c6b008e02b438b8bcb21620cb4027422198ce015c6118bbf185e04dc2df8e1f082a0f6421a86ab0d2e4bc426184a3007616f42e0802d2322221c5a78b79165e1d9c4848b39046e026c96d807f01060884871810501d607246b642218b82019402381c5168d00c66178c230b7a4ba41108049009a251c46088bd115237cc46884d30bda00c467c4221a5d230bc35586971c3e105497884c30b7e0f6461180570076) (ReplayFast.packedGroup 6 0x27e43d782130aaa273a3d7c7af118d1fb63728bc08f5f1ebc3f647f59d4e24823f6c7ed1d4e226a3f6c8c306120da444b800b11251ebe46388bb118607c43f683cd00d600dc01c803b00da1ebc46a810f11ae442c1b4833511a60c647898fdf05b2407a3d7c89327b61fb408783cd00d601b419a87f50f5e247a3fac03900760c640db8fde8fdb084c4e789510612002c4ba87af86d2424c185c69b0e6d084e185821311591dbe885897886170a5446342138aae084c185848113450c2e109830b0902266a185c21309021adc2db83090db21fdc284851b061621644338703062a319414a88d9134e38ac2f889208617264c1848721209e1fd44cb82530922445c3a1876f06162532109c7af11361fb42f38b1f1022084c2ae89fa8fdb319410987ed11760c244708955001625e4885892b164e49048fc481193e2084e45d863b0fda1adc18486d90b6e1ebc390800d002610942a787f70a12204411084331362195c874855710fa21ec50386630c8a20f4415872704261bfc31a85e90b7a280a408c06b00de22ec3f6854f0fee14fc24c85090c761adc18486d910221bfc430885913de413c2e38557140e1b3c4228a030b7a1bdc4ac8c650016238c4bd81b7225624b2422d123061120462f385e92382280a3fbc0370076130224ec49d20b11fb63d78b0513461fb42ae8a248fdb1b3c36d47b98aea43a23d7c7b90bce191c3d747d1a50e1f423dcc309250e31943e88473250e1fb41f487f71362238c32b87b9043224b4110836124e11fde943803b08e61fb435a86d9006e1fdc37f850909811fde2398859209e154411090e9135d1fb636c80370076281c50988ed136e1adc2ba90e910fa21ec4f7882b164e1bfc4b3893d0a1227b410c87ac8fa32c14512855113f11b6e0358037007601bc36d47b980d600dc01d806f0982131c24092428db7130492184c686130c2436d88ca8f470dcc2e947a18b6e38fa3cfc491108a45c2262c06b006e00ec037869309891c261b381f68db713ac72144c58d421bd429f84c48dab06040bc8f428da73ae40be8e8e8d2b00dc01c8ef11f4e0b647d845f1806e00ec10c854b0a0f1abc26344eb806e00ec25dc6930d42131a25ac6af09890c26184908311950f762f3898c872f433c08b84da83e30dd40f84309872e0f741cb8309001e00340ac4309872e0c244ba84b5138201ac037854112a20dfc25d904b137112ee035800f023625444e7850f022e0e547b344b592a201ac0079063023e26e408b925913790c261848423130a258c582906313d6283c4fc86c3219d108e44b810f11250c26035801300de16842a08423061212d426583f509d6043c4a784bb217e257a25dc511097513ae037801309960fd42888973072a44ec4c084bb87ca410a25ac4b5209625da184c42311de0c244a9810f12ed0c262118511096a25e42b389490dba01ac00788ef023e01a4036806f072a44ec843898122ea045c4008f671eaa0c249ac44b58a22043c8268954884715344fc4397872e232a1f4c6390c8223921cbc39721dd0f7e4aa892b063227e21cbc06d0cda0e5c116801107be0a5c89d81e287cf259449e831914490f7e007911a87bb25ac4ed8a27021e262a1e9c5210b690ba64f1857d13e9094e4c9857d132d09362db883f0f42263a110c22113e215d44d74245933215ac4cb4239928624b42b5892a844315ac2c089b083ef0a849b641f18446193484d41bb881a06ea077d1e5043203ba0ecc4b509761ac2080d14715b5038e2a88aa4813b2a9404e8aa701c61b3c2a88aae81c70274553854d1541027604e8aaf0d9e2a8455284810177154c54e409d95521c7c349809d1562086453686b30b6e4fac55086cb155a2a942668b55150a2a8c1bd82bb06321b7c08b84910be1027604e8aad0d922abc36593eb1541027604e8aa115521b3c55786390db2086453680bb153e195c9de858d10fa49c44f7835906c228dc9d78a5309020e3c0578a9d08461ff205dc6cf155e2a9423985571539027655484a30df2086453686d50da228dc04e863d0cc2198c32e8a9f048a2aac552821518f231c4413409d95521b4451b863d043229b40db87210c8a16dc3678aa10d2e1a5404e867f08f2120424385e724a62a7c54e83df19622dcc32b8423079a209c7318fd7047220fa04ecaa90da228dc31e821914da06dc322873906b21b3c5508299055212041228a9d042a1e8c5d1405380020f24355861b0d2e014c04e87330b6612fc9ff409d80a603044b7800107921aac30d8697097e302a04dc3710211021601a85c10b7e250203fc6230c3643ac33f4053800e368201fc62b0c361122003c0c9018a00fc672800719d22da498b817119f5001e064803f000e19f467e80c519ca1ee4678805319f2173404280471b9e01fa042c0010b7a00e450585c319dd01fe064803f000e03146728ceb02d233dc14092e302d633ea01fc0c51a4200fc029c46100ad00fe30d8007007e094c34b873b00020f2402382f30d56131c98b86d302a200d404290e301c61ee433e85c1049e031434f85bd0a0e026c225807f00a6349469c8d2b1a5a34d42e185cd09ae3312029c05300aa000425880fd0efe1e143f887ed013a329c659855707a5027600083c917760fa46e2407f9abe05c403f409b800e021406080bb05424b92045c6e5057e0d0202bc5bd0b7e)) (q (ReplayFast.packedGroup 6 0x1a443ee86d90dc243144758d3f11cd094e1ac831f0cb20ddc1b688d70436298446a424583e209144674247870a0f8a110c3610c7e16dc0db822120b210dc21e8db10c2d08861b0863f104e20bc41f87a70876091a109c1f1111a084c1108888848b43e446a4221848a08844978e2b10ce413c87c895c844301ac034806d00de43b410a865904421c84035806900da01bc7008bf910de27bc129843920b213ea129ce0110ce413c87c886f0f4a088410a863f048e06dc48e4245842607c43d0824505b6233a122c21304421e8431f8659048a23944be821506be0c5a122c7a104a61af43978896842708dc12980350072084c1ac88488427084c122831f0cb2097c110863f21c21b6437186e512a6258c01b803b25362542122c6bd0d8224ba110c21303e200d401c822109b2091447f892111b2181c1c284d48c0f266c31c81f111fe00d401c933309ab211c4b84245848a120426a4245848a097e18f838504be225a18fc1f11119097e01a8039108d091612286070c7224bc01a847303e201ac034803900da01bc240890b136628042ba874510f2417c3d1884712f909161228481125a15444954245806a00e436082450f5e21e43ae888306b2097c18f42458e5a1b64122460b8cba4262122c73f00be091226cc22104a51356470855111c5094e0f887a104a60d641b8870907d2233c3e283e3843631ba129c037006a00e442482f511aa0cac26c422184a6088218bc3850d01094e0f887a104a60b6e48588fb11ee1af430542538c821cf432c8215112e1f5c11cc35f0d010886109822100da07c400881df0e5a01ac01b8035001e004c01c803b00de08e441a805f0c8e264447f89211336267c94d838b0cb20d840db81d5023e264c1fc8e611e8e3f2477b8fc709aa3f341cf831707c648ac7d2423983e2211412282391c560aec18c836110da219c3dd904f05b643e40db890a848b273c4d184810fa108864088213047225441b0864103e2088424089a311fe1fdc32c851b04a649c2110c3610c8207c411089a311fe19641229270844338ac433904f08e61f444a7822121d108e6320873d03e201ac034806d00de23d449c89210cb2120411c90ed24e1211635a86c112712046396805f0c8e25323d7c1f1273a437447f865708e624023d1c385236d174e01b803906b2174c4b047a1806e00e410c836520d91cfe323864911b11c6e41a8a0a89b3086401b803500721364005870920da212446b470986e20d9446b44d9806a00e4475830186e22122109c555115907c610981f083ef0aec3d041f183e207dc2aa81f103ee157c4cb421383e21cb41808212861330ac48e43018c8e017a0f8c8c703e20da4884800f001a056a0f8c8971126084c0f8830106124194476430983ee136436185b70e360c2437280370072085c39f893d06b606dc5e0870909523bea39fd06504251366109906514250c06184838103e2084c1ac84d9265644cc440830114261ebc87a8a0a86030d64184932b0fba27bc3ed82bf07021b940fb82130e4216dc3618cdf091a123c18089ed0de2017c32389a7079a2dcc38485e707bb086487b430184260c0449583dd163d1c6e10980370072174a384c8ed127a4cac9e3905883e307c4463460b8dca4cd226cc21318ca23b4252c6451e410c0601b80390f4507de109806b00d201b40378301102225740fb89f7250e266c2a7887513fd0ba60e6883483ef0c0450983090dca0c0417488e50e1207dc1b8897d06b224bc36092dc85d3084c408803b006e4a6c180830910b221e4174913910ea1292174c30905d2182c372803b042600dc94d8721108a38ac15d86c110da337c245871b09b10ba618486e50076084c01b929b05d21cfa42cc30920be1d745da8e2b108920464e2830186022044451483d8dde17dc388481190ea084a180c301114620444ac89550a9e2534943855112c9204645a83090dca084c3658721102221e441e88c7250e22b42a7889a907b16dc01b803b0d7a38042a88359098e122c357856f274e0aec49548118076084c01b929b09b11ebe2fb8b1e8edf192c89243018426228c43a8301042600ec01b929b10ce413c26cc30909b2129625289e10ad6277226cd1bd061112962b8857d13e10c06109803b006e4a6c433904f0612254c748894f08e62534180865112be1bbc2fb84a512b2153c4aa44a58d96469a180ccc712a90b7641a88e684270c2410987af10221ad441e82dd060225440058975221624947158361036e0c6415d8bc686030c043d7855512a90c0641e87af00d601a4036806f060243b488588110612002c44b430186121c843d788110db20b742db800b0d6a380443688590602337c247876f0f5e204435a83090db20b742db87211c0221b442c830119be123c1ef430190220c5416e87af06121c8436c883d0b6e129432086b50e5a0ae4180854b21c2195c491847309b1216640882dd0f5e0c24700886d10561b6435a87030eae1ebc396821327fd1296715836106320aec9cb42dd907a0c243d788110d6a1b64109872100d600ec036885910da20ac4308335138a2574497831906c21c0c3dd83190576129416e84af1be121864088213221627144ae810f12f921663d7883d0c82204435a8e2b11060d7c422c92f221625f241ec83d0e12222241ec83d18ca235a41ec3091022002c63288d49023) (ReplayFast.packedGroup 6 0xec01b800d04324e9c35784c7114506ce12d82dd062a094c01582131c0221b4433882b20ea0ba4184909f063e06cc122896a8367096c129802b1c02219c83a830910da20ac16e831500da07c400881df0d7a151436f81b30e010c7e0f8890f0a8a257a184c2db03e224442a2896285d3003416d802b043207c436d831f0ab625442a2890485bb096c0068039006e0bd41b883590056094c18482e905b90c0616d810f11850ba6006854b0d4607c4109837b07062d5448c42dd90320ce216dc1f1111a01b40f88011001a077c10c832b13aa1a8c38988350072003401b832b05ea0d6412d85e7117e224c137c75f16c6151212dc069112d094e0348897001a00d401c83011112094c006826f0656275415c800d0056096c4ae837d23da17c44e2426f80560d7c12d895d0a8a44cc43988830d6a283a12dc1f11215094e1f4802a80d70afc4b540698f42003202fc6190c4d00ae12988c680270df4999400fa49a06dc83a8988801b0034129805f0c92191c30c888f0056084c0f8806b00d20044036806f03be20d41bc8bab123228b44788a1913560b6c510400d8426232c009825b24e61a8c1c9800f001a056c1ab8ca504a6073a12dc26f09d649ca009c02b04a6004c13741b3842607c448c85e70bd24dd4487401386f2197c0f88069006a00440098039007601b4037864905622d1412d86050c661bcc85e90fd08ba0fd426692988057094c10981f100d20034008806d0056017c30c86470366250c49e88f512424c9c5d581df106a02dc6a6855d125906ce129805f0c3200d401c8849042606cc16e8a2d11da2eac1ad898685bb084c2e9836111ae2eac47841b384a6017c3238035007221240f8801100da077c41a81b312ca23dc46a895d129a257c16dc71f042a195411041b380da07c400881df106a00d401c884904a606cc48a88ed142628740ea893683670aec03681f10022077c41a825300be186401d803500722124109871f036623c446782dd11ca2eac0ea84a71f8e170c7fe41b380da07c400881df04a6017c30c821300d601a401a803900de06cc50c871b12162eac0ea897d1cce3f1c11e8316836700e468b402b806a00e4424825303e201ac007801100da00ac49c88eb144a0d840ef833512c6283c0db811b1b8500ae01a8039109201ac036802b066a24744698253127a01ac034806d00de43b403681f10022077c035800f20463ffc183811b1ec900ae01a80391092094c0f8806b001e004403686bb0366077c19a82db05d21314939802b023625f44c388d712920d840db8dc285d301b403581b3066a00d401c884904a6003c00684cd0902047c0ad82e906ee0f9c18c83df0aae25321bbc00d03e201a405b8f5f1d9e05e47c842db80da01ac0d98335006a00e44248037007601bc16d84cd0a7a0ba44498319203e3c3c81084af11450ba612988c706c2222216dc06d00d60cd416d806d00d60cd4037854120460c644a88757206906ce01a80391092084c4788253042628b41b0806b00d200e4036806f12d60cd418c8fdb036e2862015c1f1002200d401c884916aa0dec035800f023601b40ef82530056259447b93b511a900ae00681f100d202dc12983190dbe043c01588ed119e0d745ba8ff51d9e1a5413383a5201500ae15e872506f600dc01a802b007200ec1ad924d1b8639c480f8f0f1bd23fd47678f5f0fb606cc11e8cdf00860204072900b077a1d541d2877f265e3ec216dc2e905b50db68078e6f04863f6218fd11114090c5e10d8bae861307c410d8217119d094e25288c304a60a54451425384a609be10988ca84a72174211424d8c8a197c33f424583e20044009806f24ae199437990fd0b220fd485e4241843241b2109c213118e0934122831f006e00d49ed8253048208f473a8e4906d209bc0db82d712fa39cc1c2839b1cf109be18f86590612247a120c245049a094c9ed831f042a00d401c8e650482223c01c8fe706d20c7c32c88bb112e09bc1c282bd0e82097c36486d7131109be18f88970ee2230a129c03500723732126c24d04de0d64129906527b601ac03682e9066a0b6a174c03700720b4c16a8efe85b700dc01c8fe105b23c52137c24d06b2094c83293db063e091410a865903e2004449789390e6e1b3c492891d21f20e2c43e90c5225e09c499d80af126a4654491865d274a24a2129c213118d0936109824d04a6284a12fc2bd0d21094e109824d04a624f418f8245007206dc12f8fd9073a0e3c7f5425f80723f9a126c253048a00dc01c803b049a419439b8e091fce3c6c81886b30d9e097c0db8925079a1fd212fc721125e283c4e282d705a21b6425784a923e1093618f8659048a08541298369049a24bc4be8385249a0af43ee8691218a1b64370826f141e0ba4505424d83e200440068245046e1c8418f8659042a094c1b482350e4e223c31e8039036e09347ec8db9084249f2129d3db063e091410a865904261e844b28a61130d091601a803904a6212416d88eb0db2084c47285b704a6097c9ed88d30e421cdc12288790d9e2374470848f220e235212fc0350072097a16dc253042600d401c906504bf212447642538426094c476864904be017c512425f842600d401c825f108e261a12fc6d906b20c7c1098691057a0dc449e425386ea094c3228359063e1964469836911ae0e1410d82bd10a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a6160892f12521204553492f85822a74160892d8aae2a92495c8ff155524a616080e2924b153454749238aba2a1a490c9191531247e54c8a91123315445474911922224641c3891d86fe2a6a48cc911122a0dec35191be922b0e0c1bf8a5092230b043518a8507120e345298e431561243e44c835f1191242e2c992ba91430d7c10b8641184e0ce23a7c8a1090a121c3a780b9056a0eda215c42b2149022e0ab808a921316d4482c14901be0b7211cc2170471240610b835f14c123fe8c790f891f703ac8ed4805808e201207fc12b01ca0b5407f4517881607f437e851691ef00bc693427fa6064942124c1a304fe012c20c8e85049210ac1e048f5829614e236ac1670da923c6011801d046906b635881ad0c691fb62db87ec8597007c16548ed8356078a475c54f15fd239e7d0903f02d23f0a46ccaa702ae2bd246ac8d511b2330c2bf8ccc835b06b411a82cb803a0b2a472c04b040a01f2471d2491541003e15e835b001d238606983b491bb0b240ad447b88f611d403e48d98b0a4e8246bc5850b031634564457d8afa1604563449d86b6127239fc73f1d8208f472248d58af215cc2b68cbe91a7062479b48cf87120e0c1c78c0091972e6c1c68b7a918f4a240e582a7051d230e372830e89b7136c26f48bf8dda376c1cd8714893b0af44c6924d0bce1f743ed871913de1eec18a849c91772ff40ea8b94850b0a144f48634916b1b041ae92a4915b3f8c80e82d71e2d228e16181c48f4316cc0cd8199090a1e82450c487090a02e438c867d076d207e0ea86550712086c15f8dc910ad1c0635884bf079200022e3c6b7103e20ac2e3870103620c5417b489b86321b7c381489783be080c1028712852f4d6c04682968423082c10882fa85a32cd41af8bd2859f0b3c1688f189127147428d8b04911f08341048256911b0bdc16181de91130394908408981124b62443c0d12539108e1ae8422910b0e148ec4875876221be10382f690d71b94378851d0fc2126403683150bce0c44089893e8e8b15443a24861881e118497f474590fe15ac3a2887510d621bc43f856b0cae1d0c41186e310c121d6437856b10fe19444118c3290d721bc2b5887f23a215444358c3690df191439982190e7212942b5887f23a21f7c368836910b121ae2b5887f1045218661088db182521665248a7f249a2ab2328c651182d211e1b48ea68e0b1adc52787048e471c8c66e48458726376a420c6cb0a5620fe3768714905f394c73e84d31cf510be164842e8863162c08b8431105d161e1c58586905f162c83e48198e1e0ee240bc5891dc120460f6830700ff0b5491a400d801a01fa402c00d22991fde00691588feb003487547d7801a32aa344c00d0d110ab600682ac8fa300349f247c5801a4d223d9c00d13051ebe0068cd28f4f003498247a3801a45223d0c00d24d51e2e006926e8ee3003488e4757801a444a24fc00d093d1d560068c2c855700341554625801a18923a7c00d10d51d060069142885f0034217442b801a10aa24dc00d093500a6006802880fb003403e458783aa161a39fc23f04763902397ce75047a3f9a393c6ab16e2000238dc7292755161e5ae90e50b0d1b162db86c5057615ba384c6ab0d421a9c34c92968db7003420d91348daf3e0c0c281731e89064e1bf81928d93034c650450b8ae6142a21dc0eb08751a561c491a286ef0ddc3bd42db82960b6a01dc0c90075088638f822081df051c07746918e3e41521a0c6e306811a061c18bc88c9b4e1c58e462f8c92360a313c72b1b29185e09e819c8c13194c84e46078afe45c21bec37d102d03ee09380fa81cf039c908424581aa0912018c401006101a616080688c0b1bd43a745fb843245722f8c21922550bde10c82f685fb086417e42f984320be22e9c0411ee9170e10c88408a970ac41b3934089f31c948b744eb8e46467226fc38326f1136611193b889ab0a949f944c58dd244c2254c2192699129e362895a88ab00cc85740fb81ca03ea21dc1431cb6442c0ac40bb954a02ec550443988723efc7e1818b1d7510e621c903f02e63b8221cc17702ea3b6221bc3611505108e3ae905f057a48fc304833887d3124426f84550ff620121f3c6c90e750f8e1f1855112fd0f8e4df855b13f9069e24c851d034d0f7e25880e5024e48c21e8c6930d32140a1dec11707ca3dba1bbd08d0bee2b3474242fb84320bea1b5c4e922d90c7e09f811b024213e407a43098c8e182c41a85bd0646343c23f90d9215649f2180c5fb1a0d0ba611f87b28173003483f408f93d202f405c8489011e198c97e42dd801a455216dd0ff0a7d07660a381d901dd0ae658c8abf0aae2bea12dc3bb08020f42129d2d10981091623080b880a304b42d1805084274c740528255011107c624c86f1167506ce39582c124ed069e36584c280df01bc66d8ce080df1574584406d8de21b2c317406b854246ac1468ebf261101a610c836b05ed00ee5d88edc807308b414740378c9a095c12e81a5038d00d600680e120f64524389402b801a01243c5401184320e8417a82f9040e069c0e2400d842601a4015800d00d6262a006c00d00560ae42a58219274e0e9c1cd806d03e200440ef82db04a601a401a803900de44ec3028893057e23ec4c28709155617a40ea8dfd1f9e08f47f8402b84b600ac0d98359006e15541808954806f) (ReplayFast.packedGroup 6 0x27521ebc49b22be00a2120c219098217ec12084c307ae0c9c1948771093607141558087135d0b3e45989810b362dfc46f933d16124b845c482cf01d6013c0ad9207011a47dc5b28a04859f130488183c921262c1c5748af5247a29e458086e309221b0431c91b90b6e21f443d89ef19be0b3c2e44b8991f6021c4c0933d25c222cc2cd84c107aa00a4078872b235227525b2cb89160d295e113919e930323540ae859b16fe260446c8f9693032dfc4c08b8d16ca295c5824b8d960e4bb45214b8994f20d845214b7f8b362cd2109c0e104251446288850f15ad2dee48882f884ab002c52842138426095488784468d433e140bd8f42897f1a8425f422585621924424825d111e08940e34b79955e2a041ad8a4a968f0e341c38a8492ab25545a34b71922a294c1c78b7096eb1b8c3728a8c886f2c7421b8a4c96e7036c90449558b4616947dd48cb92aa232a5b8c38915352da61168391227d2d9615889ea878f105420783c6905b19044164b6386be15d25aec35f06c229b210ecaaf043a2c625adce330b5236825a3cfbd0b5240ea5a2d05f0eba228259dc7f50e212cde241847f00f92cd659a8fc30b52411a59ac5a30b4a3f02567cf1d204a0b5c7f44a2994522c6a566ca6f0a9e29da530cabf0a9e2bea10ec21d1639295e5848a4f9522002c5534a2f9d16099c7834a2994522b92516c6470c6608cc2248483212123ce07b82c711e60d5a514cab1021e2a6a047c0d5011d289e7b88f770b9a3d624a8d2251ef603c44a84a258cc64f52510cf2d1d4205b47be4a1d8cae49c250cce9d04ce3d62509c001081210047134a0fa2664bda506cadd147a06dc539481f815e207a505d061110920b631c8a44801f18f400747c190422832219c7c104f10b2e1658432860b0c1478a426983023ad2132c82d04ca09a47654a099412282c0bd817f1d39282e75581851e6d282676c8f6b02f23e724fecad515a22a7c0058a8887d70eec20083ea93c727f46ce8d670306364a4eac9d513c64542503c0f123b515b62b68b090b0a2bd22b6c56d0af22bfa008c39d0021281674a8eb293ef45a44fb408b8702022a426c6391099280e37390f28233049c08c465b828625b213fc20b04fd01460208050806b106c01a44eb8cb613aa500d0111f1e060c80c49ff9b46361c0b58e3a868b0d141db49fd93fa05ac0bb8d7493fb38540b48d7e93f73eac7ac816d1d9527ce1c783871195270e252851d25c11dce3b98ba9174e2eb22baca49146e002c51a43e387c6270c504855513e515a664c85690af22b522b4c5690aea2bfa3b9c7730a9a156c5db4773976615545dc46198d961c4a25dd2ad077e12ea2c0c773119915f6646857d0b010a3e30c8621051d27e6547800b15490b9e17a82e705f127de3bd81e705860bda4fac8a3039527c600f81a910c527b672a8e4d02fa39724c8c9ed132205940b58f7493db3e1c7a2817d1f8527ae19583b893c705d40b88e9c93c32b145698555159127761bc83b893b705744a949d59e8a3f0c0c38eba939f0a1422b49c58e76073a185c30b1511270609781351e29264679b81711f411b5639d88b28da71b544c886d292cb259479c498796fe3ee24bcc98712f1253e4a78fc4937f03140648e46937b22c445c8551119126e660880af170926de7d98f45060e3eaa058c0b115ad26ce09381311ec126c625292e0930f261c78482d31df126be327825c935704a409a8f60934f0c34183902693470cac17b499f8cda02f24cdc49109bd26661408d48932f265c7c38f4502f63efa4cbc9971f3a05bc79b499782d2431a234c4691e05264e0b38ed892d7186c79088b28ecb1d944b5816702ca3a624c7cf0d0962404a4a9c953131e2646755816d1e6d263e0b381651d39256e4ad8f8e931717fc03e4989894a22ca476c109255e0074848803e9023039440842fba11a23b417d48a391460be2479c2330051228e45182f4916722cc4798af4921f243c445498792f20b6416a8fd28a7b019c031853c92cb25940b881651f1926160a68334930704d422a498194f22c1c1ae8aa692ff007c0e342558496095431a461f8c3e45ca4bec619278525ee20b83d8839306940e449799faa402c16b8f0a92ef04a422a4975829a082419a47278d2e1c9a283c69b0a0d08d69ee823492e70fdc4b8c5bf190925ae752816d1e652596795816b1eb5258e0b2816f02e23e6a4a8d30700511f360fc82d512a1075e0eb87cc92c3012c100807c92bf3b347c781791eb925767d78ecd02da3d724adcfaf02ca3d7236bc6d71db23efc0b68f6a92b305e4741495586fe2e222b0c5430ac1254e7c38ebb02f23d122e7c12f0b9d13e637584f8909b380435e884c92a304c49198324898f08bc6808290881b0134206807c8233039408c43f58c3a0fd41e2c3c5098d253e7bb816d1dc5175e02285d6929b15fc59449498aa22bfa43ac32710e9250e7fc81ed201909ee0d1827a92830b5416c8fdc8e13487c12d44f189e21c2249ec1352509189e10081de885f0e448498627250210ba49cc42526dd1b5636986d502ca05ac74d46d392721b5436949399d3e3c9c0c38f84926f45ac04c436d86da1cbe6e6872e926b043c562430b959e1d7c52b42e785ce0c2a494ca9d0a9e2a921b9c2c112522abc34d8ff7154a0dcc54e48e38c162aaa1b9c3730aa6238a497cd6119bd)) (q (ReplayFast.packedGroup 6 0x1a943808947132a234402585bd134a26841f1850d1b95015e1ff84010c462ff42d6841b0c36121c23c867f00ae4ffc28d852d05662584311869f0e96070400083c90b7a38e44108b671912333a200cda1001a0c0c5fe847900ae2cbc8c3820b0c4612042f5869f0b5a1d2c2d081cf0a3615f400380011c4a36d46fb84011279112600380011c52260c6ff43e7800e000471289831bed0f8e00685bd13c90f2e3528701039d0bbe23c859e849f012c2e0824f01610a7600689b4836b038420d87a2806b0f2c6de81f91b7d00ce5558a4706be2c52006c035006616cc30d8f21137a003204dc551116100d634b869f0e2a0034031801700660ea419589d11122042414e400d8066026c0a580df0d3e1a5c01a800c81374b5401980df0136106c05c409b8066052406f82dd13bd00ce019869f0d2e026c33e8712813700cc0da869f0d2e0534387820d01360bb40708db3006a1f5c058c001079216f45b387c08137026c30d8697036a0534019800107921a7c31586ad0b820bbc17e824f0e4e1124058803485df026c0da8033041a05346fc80e1083613ec14ece0b1a7a0b646dc403381360ee419581b5029a00cc00083c9007e036c04d861b0d3e18b435289d104b223b404d81b50c3600cc00083c9007e036c20d83e70e4e0a741f180b8853b06d43878db318ce16f42df85a10a42468414e8a131b4213cc69e40338066026c30d86970da900ce40c869f0d2e0bbc38981b5000200cc2de85bf0b4214848d08a13053a36cc6338da1000e240c09492911ac5206639386970c36026c4e242ef813620640da409b81361a7c34b867d229d02c660580008137188c30d867f036a106c00083c90162051c4b5803f0906180c17792d7013502c630d8f2101622f024b5c96b016306d431185ad20ee186c790852b0b7a16fc4df91a10161249e49380010066240c20088b79aa605946bb44f3800200cc003812f120502c62de81cf183602c4238857d1aaa27820dac1b525a90f2e0f781ed1ba906d66008001079218ac352861b0e0206d422482eb96b626ea0dac61b036a1a9438082eb07ce036c0a28c010d3e1a5c38883e305b907462d48e2e836b2d6c6108a311802000401985bd15b62c0445b8b0309e60f2c003832b1b66240c4e88a79152207440da8da49377000455d8ada932b00044ca89bb079a279a605c8bd114e0f3444e4aed98162bb46cc4c219a6e484a279c001079213ca60bc20b05ed302e09c81371b1d300630d8f2117fb1a9438093fe92d32c149f489688217005c031810a97f3188c30d93470cfd272e033806513952fc65f88d8f0256350a5f8c129026a353a512c6230c3619fc9a383b6800b0014512423d9cf23fac11e90108ce719cc92e4bef825604d47a24b65803a048a4a1cb6512852fa676882671ff10f5e1eb817302d23aaa5e9d1e101564d8c12883b697973b9c0b68e8a9443071c12b42ad8cc2116431a415b9442056c75881791e75056e0b381651d25025604a815a8453007c00a801d04520ab25e4c6490cbe036c9b249a7a006269c7b54bc780f201ec19a407580ea25ba5e0c72725c1270e06b93e292ff095c25e897f016d068e0d181de937f14844e145c3937e170c72f497389322ec48bd84fe84e31964138426b84ca40447f9826b1d9913d61d587308603077c18081e689df13d42778972977f17649924bbb97624582044c0db011103de25082c901ed2ec634986990a012ebe00f90908bfb17f49b0498b8a4e149403e45fd8bfa262a4a0c9411dfa0b4c78849f195d60d520d1c1a313e1283e28d910292e7104c4b948e3828641221f9c385141e0fca44dc3e107ca238a391c6bb11351c5e284871687f316e432a8722804f009c1fc41f78dd607da5d5c20900552ea633e87188bff19a414942af855e327a1f7c66707de17f49c241db8dde17fc0ed920c83bb07742ff9360974f0dc415589ea97471b649ce45bb85324ec21fdc40f07f5124e2dd849319bd2e6e3518714972b40d47b284d1206d0d0615e8340867f1c9419f47018d3e1c024c2c98507652e2637582bf19bd282e05c83b890a30e1450588508ee31abc3b840b39d7a02ca5a7c2b117190f168d08b4f07891a867bf817d1e790b3e35082cf1f792dfe2188f8103123c9a3cec0810f392d960f781f91fe5170e4df80c31d7506960d285c293030ac49d847718ee20d5a380c6970d5a1aac38042358412070a049c09304691cee39d870702f63a6a25ec22309791ec60fc87b091bf032c0fc82e8869348dc1a4823301ee00a2385c70b1f411dd64f4867b0cea4322385c70b20311cee0bf87068e1739fc79290370e1640aa174c23f0eea0ba2385c0e723aa0ba2350c2cf0d411c1e76b8f9b02f23da2362c4c1082a458a20cc41911c91a46122802125a5151e2a381691891151e7cd81731d510b3e16785468b930aa4987454792c63cd40bb8f3089371c2c38386b0886305f40c18f3e87af3e1c75d817f1f7d0b3e0b481651ed1090681f816f1ee900ee01d86970c361a9435686ab0d3e1cec38092e080771cc446a89810b362dfc12088df16122ba45838af5221248f432c8a9107161b8c3a3887909221cac9708757059e4a443698117086246a479a8f431ca235642a381370d2200ea167d2210be22c043628a78848326042cd88b3059e086499e92e1048203ac1eb808d1d5a) (ReplayFast.packedGroup 6 0x296c52989150a161b2c0ee8a630b72122c2488a5c8917045c375926d14be15cc52982bf0e4a493c2b791770f86142424541dda49e294c5288a5b24da297c2b9850b248a1b2c0ee883489170c4418a883e83bb199437681170dd60afc39281cd18c21f0c3e4856f100e122c84a81ab03ba077c5df83e104061c5c26e450b94a249b452f8a53249e2964922850a84ab0954532484985622124984862c90431dec446481986561aa2132c26520211f6632088828faf0864378832b23261c4c29387f487ff0ffc5bc47c58f8a3bcc74181811dd11f163e28e8902ce3baa3e2c17502d63a0221fc443087e16f23e0c1d1218209a23cfc2030cdd1dd61d9832d07711aae3558990859f02ac16742f3a07e3efc0b88f6a859f233c46541d1859e0bcc0e8474f839a20d466a474b8be227a4777473b8472121c242850d14151c9e2bf858318f91c6e36f91ca8e1f2ea41dc4091812216f2279c4f315391c062f384a68d9b01cc10386cc83ef12340fb46d5951224d454f46b794b2294c0878a508d632bbc5468ad7021e2a8a356c2510451143633e850c8d5742b44ea46a985624b2a1a2c01d21410a2e800828b050908a61a283b8800300041144671800219c2339c0010ce5022600080888d4b00045e441ad800206b2156c00105591a8600088e28d3f0004824449b8002126a34bc0010ee9084e00082128cd300044a8463f8002273a234c00108d110be000842e8857000421544c78002131a142c001050909260008248863f000418f408f8002023a31ac0010e35076600081d881df0004077462d800232c2315c00121a1188e0008bec8c37000498345f180024ce2144c001051110a600084288bd700042f8445b8002116a13cc00104f10b9600082e48bb7000493e45c58002471a07ac00101e9170600091a8888f000422344578002115a2dfc00110c9028e00080a289c3000427045bd800218d22bdc0010d61151e000872b1e9514f619383290f650f2e1e58ae08a7707544fd450d87421c6227cc8a515f513ce543800b157d11be2c28af888ab000437887e1063e06ec281444985761a52219c11703aa3d42218c3650bf51006320863f14710ffe5ae8a3706ba28ca1fbcead0dad0fce2a582b106ce089c4f883b8829f041c0a741458002051485b849a87d32f140ea8be487cf0f8c579857f15fd0f8e2c2858b15cd0f5e6a4800101a610ca1e5ca8b00162a821ddc08d247102ae39e89f2815302ac9b1807301510c0e4a98999132d0c06350816b02e23cba0e8c2cf03a22dfc4b18f308167304c5ee8319193902a695e80a901560a3400f80b285e705dc5bf426984d20bcc0c1817703163a7a179c2690a8e3e140bf8eb884d30bcc18082691f010c060b581751d450bce2a38fbc85db247455842eb8d362e6a174c37b07ad0ace3138300853b19641f9429182a21cea127c227145908e63d0874e841f4f2425441dda1724e120e8c16b0861072615f86a8838315cc29d412986ce295a058c66903b90216375879e80a3134402840578392231a029c57b07d100d61bf84f8800f190411c4001806a00040a580071fdd00fe5278b04806b1a9438080071829003606582e8800f120400085b307fe0f2a000c00d0b7a001c025804d1396000470e88c08003001c00685bd000222f446285e91181000600380b10216128c0248053001a272c026804b00020f246af8e27025200d421a803f0b8a115201ac007001a272c03080150002029467e843d1139001e6d080010792070401f80db006a106c21a8057001a16f42df80850162051c498854100fa128c0f4829d0b4a11cc64a800709d2013c19383e6800f16f40e085bf00020f240068057007e02c417980350836051c2a084a301b601f40f48473192a001c21a81d117e2115445b41d1801a06d45fc40b180ae1c9c60a4085800e00041e481c1007e036c01a841b086a015c00680b1028e24c42a0807d094607a404285a503a238dc2ed84e91c4e25dc6af41d1800e00040e08435006a16f42df85eb08e637fc64a813508aa38a2042c0010792070401f8057006a10d420d80b105e6003449881d1041e17ac04283b883a3360457a81650a86357c2748e36810b0d640068057160a00041e481c1007e0bcc01a841b01b6051c03e85410c4618b42de85bf041e23942f5847307fe3254512837b03a204141b88365010a0a445808b0715ea2b2c5218aa714be1adc3208bfa83a307a4003804f17e2249a058c00d00021c9c8be85410162050469d8d5f02e20f7c71b85db1c4d070602b83ff116502c60069300806b015c00685bd0d4a1c0401a8b5b12d100d601a86a50e02015c0068d9f03a2040201ac6a50e02015c00680010b7a16fc058843508fe11cc33e934706060fdc5ad8aed006a2c149f48caf190238a41dd845507ca001c9668d9881631a9438082eb00af003400083c90d3e1aac02b804b009a272c0e085ad20a214f42518727049e10d401f8da10b8a112417680b0849f015c0e085ad07c60004159843d19fe015c00689cb0c36188c026824f0cfd0f8e311804d0c56011c23786ab0d3e414400689cb0092357c68f8e270fb238da0e0c00d1396013402480010d4a1a5c4a38701090207044ca88d107c6157c1e6925f14290f8e00b8015001a1f144e985e913910ace00685bd134a26842f4899c83830134024800d1396))) (q (q (ReplayFast.packedGroup 6 0xe9418488ef1a923ee476a816703550c261ce8395074a3ee4184832d1f3205947b280d316ca02da184cfb9269e0c220e0c5510022055c3968163057e04341d0839d07260e94394837b0cbe0cf458286b5169e3e643ba81c0867b0ac4008815702c60afc392839d072a0e9414c837b099a11e46a4830906ba0d7c19e821b1bc21f743ed90c523062ccc5ab8b59041e1bac08b84910d6a24ba19ec157164a25345948b2b084e1bac24886b523750c267cc8ead130d07068698f99130e18dc33441ab82ba3e620b1c1631232058c008810d07420e741ca8393074a0a641bd82b1067a133423c8d49061215940d58b8317022df459081570922109c10b835f099106ae0d58b410382303a0d5c21b02ae0ff41af8b3d03562cfa1fec6810aae1204601433d984a2e145a1835f0d0230442ab8473180d03d607a8bbc835712440d543099a921cb418485b522da12141588ec50e821a8c0a382f907fe2812184cd49183e30444dc881683830d7c9c841aba306109c40a87a882c702ec54c401187260044542410f8dda06aa008c0110dda04341d0839d074a0ac415b82b502c6043c0d5c219232e228c38981470fe9058e312870e821f0ac408680111ea60e4c1d28395073a0e840878aab21161bb429782b5056e058c00883a10dda1c541c9809c82c712944c5916d02c62dac5ea8bd116622f3c0ea8655042a0704309856e82c7058c0d583611732316c62881d5036e045c7a341ab85761ba42dc8b2316a62d2c5a486950e3e123488387c282c7370c0b181b7164610cc5a541639176313c08b8f50821f1bb42979327056a0adc25285f725e61e2c4c5809386120a0a008c3a1073a0e541c983a50e52197c1588011155643f4379833d021e4dd42f285f902c6119c339809312a623c409141638de6197c2f290fd067a13dc4ed410f8de6197c87e833d0e524fc40d5801f0046058c4a984f1013a15ea008c2b7072a0e4c1d2810f099a00445c7811707fa1aac8b685b487fb0e541c98b8f0b960e943a485930c322e2c18183e51ef60ff47b84011821e172c84585b9056214ec1d0839d072a0e4c1d2829906f6075435885931a920044275410f87262ab435b85cb21160ac429d83a1073a0e541c983a50ca6075432a8fab1ff20c6435c82150ade1eac86b875f0dfa40148b689fb1eb20cb408746b996962cc408b820f1eb11ade2dc82b10a760e541c9829906f623bc6a484eb010a00462e5908b05620e841d281d51ff23b2c4fd8319015e46440088bcc89d72e5c5a88c4518aa085432084ea8d633eac803816b02ea3e2c3ba8eca8ca72e4c2a88b908c331ca42c88123013a03d22e8c201104114ee05d8393155d0cf66a480d3016e11ac00f90bc821f05947c5410d872a0e4c1d28049008e012c86a810d155623f429d894a821b0e841ce8395074a0dec329889521aa0a64086810f06be0214158804b008e012429d88e8821f174419e89171226043c92489068ba3286c50f810f2492273219ec21b057e1ba40ea86550ade1eac3d4914520be0c4c6f0804b008e0cf2086c2bf21aa012c02384a5021a287c48b86e903aa195410d856f0f561ea48a2905f0626378419ec33d02f23aba086c08506ba1bb437c82bf008e086c35886e90f8e075432a856f0f561ea48a290d720be0c4c2e88de10256179c0fe83250e2618643e782190f0204349be816512b11ac686a88c08ca701241d2839d008e261a297c5310a5e1d02168c65305a20d841ae8b4c8ca7315c5b0835b17cd12c607284b101f918f61b3933e8adf0ecc1dc837b1a39159e72e8e5702d239da288c0f50245142e392880889bb2da44f4862287170e2c37293a2812344a404880be86fb2a841be8adc894f154c5474363957e154c57d4275952e1fb4586425598c22a3a126c36315e9077641d87cb0ec605e413a40bb852a02ec9ed864510ba129412a81dd0de644ec721837b035a086c36884dd094e179c126839d0e7113765868a7f149221641ad898d0c7a06dc3ee85e70f4a41ac12644a7894e2a4c0878adc894f0df40878a6b131a28d21beca73131a28f212ac0bb27b6191432f885d094a02745568a8514da2aac8e2873705760c6489d8a3706b20e7455487010cfd02ee42e84a504aa0a540808481142e02ec252829510ba095408084cd0d62120432281ad122a4f341658a8b151e154c54342cb84361b9c0ea8c1c84ab172c9ed864510ba168416592871d6e09541ac81ad12520df42528a6086fb0df4547854f150d0df61be831915990b2e42e82cb013a497a165c4a5268a0b2c4928a8a8597043c1658ad88917179c4c042cba7b6043c53986bb0b72217425282cb158a23bc28886b10922159c8bb42cb8b420afc9ed82cb14e60c6439886d106b228f456e85e9094d0b2e32985b90b964f6c32286cf250e3adc8e2835904aa06b41be854506321f745198ed314dd09561548b1f072a416c35c800483bb2c4c54a810f15bd06b6529808514d2295453384a504a902169368a5f14ba021453284a524d10216042923d14ba49b452f88ef0dea1adc24c92690cbe1ca43679287238a4f6c322857b12e20b2c0d6408594a6294415f926d14be1c949278a5b0ae6045c0ee8a650a1e122c8b68d61010a2972245c1dd14ca49b452f8a5b0a1e29449368a5f0ae6294c15f8725247a493c52e815d02ae35e404241dd94a2) (ReplayFast.packedGroup 6 0x4b8425293db0da201d40e590171fb212b450641bd82e63ebc08f81bd1eb904ce0b98faf023e3d7409981bd81ca04d2099c1731f5e01440998e6f01ae196c973808712de0586368825325c104ce0b98faf110e3b34099813587da3c32099c0f902c205cc7d7811f1eba049c02880fd0f0a1de406f840f08ba4c2c96d402788262efc2ec8026824b118c047411f827a01447f740e985aa403a02ac25712fa12f2028c05500a2405c09982451e19014602a80511eba379c0de8faf026a04bc8068f0d01d209cc02a81bd1f5e01447ae812f1e1a03a4092811e837b06f42d78a01032a01540288f5d241e0b9494892651e1a04c480642e580aa01447ae8de70a3613b4271857b043238d4786813110524032139c51b09da138c1724055872e01542d99016848b014419e405580a23d7402a830e83d710744724055872e015428480511eba01242d085b11212406c20581eb09964a8c8538f8e83d701449328f5c80ab01548f78f8f037b0e5c02880f11eb9029e3c9831d04e501561cb900d037a39bc25685a10f12204c988901b0f0a1e5c0288f5d027a035c02a841d0f5e23940f4820b1fe63f6402182d7251a07ac8098237088a029a02ad00d037a39bc0288f5d095a16843c488130fca015404984cb14563e3c2d085b12032158421a92bd03023b320dec4ad0b421e2440993110fca1e143cb8779037a015406480c301263ebc76684cb0b621a4480c84cf202906f680d841d00a23d742d081731f5e04f42d880df0f5e03c4472901904163e3c7f985431fb21584734856305ae06f421e8243109906be0fe85d681e303c48ab405180a20e5a0b0c98f0946437a028c5a10b6216cc80c901700a2404c203843280a316c480c85b3202e16846f3843b077e0144786817d07fa3e3c205901b245a175430d8187048a3b32028c43b077e16c40898051089e4b4c37b910521bd0146766805102f23e3a028c43b01be050c20681e9077e01342d990170b6240646f3920301d639b425184551cde00b406180510816406c484922d211210642ea861b00521e9c0d782f7068e058222ac445259110ee2d890190b66405c2d09015080610ce1fe8f0d016b061c0be8ecd1f1e49fc97780b508750ff626884ad01ca4a821cbc1731f5d0cf68c88f5c862f117430e42618aea29320b9c19502e6256c4ae8f5d02e24c5c80c417382e640640ba816b1d9a3e3c07890a1011a0654114815882e709840ca83171f1e4c5c7668173202242848ad83b8862f0c5c19e84f7202a132c1879017080616a4951433d824609860788f8f02ce3b3423180f11f1e059c766801d04c10c5e1b58141203205ac7a48f8e861f464478643038606329c2af8cd08607155c8a540018c920002168c2bb0f9509b609c851684cb066c0cc807c83e3148437881f10ff21a644a28719090a121c05c41f1894a4ffc378852109020c8c36585f5093209940dd845503e1099624c86cb0de214840a287ac83ef12949ff41ab96e209920b1c04912a50436376801116a902ce2db86bd0069028654c8b1d15e22b4c2c38b14812712b428940859d960c1c74e4011821a0e8405086ed0a5e028425286ed0022058c15f810d07420e741ca8393074a0a641bd80930166021410d91af0fba1f6c86291830356485c92a810f0aaa31f439386eb022e124426d41ab90061bb40d58adb192e23bc6ae8cc10aca0e5a0d5d255190606ac28485210c0e322a0d5d2550dda1c54359810f219e322a042c395010902ce1bd83a507260e541ce83a1021a00440b180a1012602cc5d982d10e1d043e29081aa8167004410d837b07260e541ce83a1021a058c0508093094a0afc14c80b3199649541818c9281670dec1d28393072a0e741d0810d0022058c05080930166043c28481f704da0b4629a85330e8109b62cc932683ef49546ae8adb196e159435f93df22ee16dc664410f8a1a0282059c29911de02cc8cb810f035716442da410f991e2f8c1ae868c81670a6429085250a4e323c1558b5f0d19024e2d084a5057e0a640498773043646bc3ee90c523061544141854d08e6320a049c5a1094a1dcc25282b1056e0ad408782d1264e16843928299062e151434687db016623bc0498be5195232ec0fb8cce81671664648898b25e5028605d839503560dec1d28393073a0e8400881630142021414c88ef067a0afc10d91af0fba1f6c8629145230602cc13681d51936199433e918c84db0afc14c833d235e1f6c8a2821b0fba43148c180b3193a1b7c0ab831304da05b40ae8f788167327436f81cd0ba202cc187433d857e2edc649821b0607460c1fe87a8814306ac0088163057e0e54181866b067a02845db8cbd19ae2ddc21986eb1f5a210c3ed91450d2a132466a83e121fa495c2b2935f1995132615f8c610d2a073466a86f30bc9028619e8303035600440b1839506f611e40508cc10a9e11cc55b40a182ae0afc37581170afe1244050878d0f8620040c683110c0e13242d48b04899312442bf86fb0a1e137c5dc443382c60cf40d58011057e0dec40083fda0be3eb46f0433d873a1cc2184d2490a6d0c0e05d839302ba0e941ca81ab02c600441ce829906f63eb41818085057e086c1848de08607083c18143098fba1f6c86291452306322c64e8bdd022e1c6a0e0c52d0a521d020d5c011038206ac1af82b1148106ae1ce83950726)) (q (ReplayFast.packedGroup 6 0x20f419985e7160618ac49f417396122a4402c8af50ada14740b98a790576145c0d684dd0c8e47d228bc38d0dca145c8dc887b228a447c461918115d105ce2b6851d15220cac0b992f522161f843bd9191035a2ba42cd85171ead147613992e08a2f07340ea88351605001e488800706e5144e0db85b48a1f157458a41e195a6470458a405984e62c1a004c04103ea0b5c47b80fb00b21e1400481e089f7394c723816d1cbd01f63898715041614d4132807d07710cfe1058264826b13c427d85130dba1ad42878a91057e2bd446c857f092200d419f81348a1f1ad436e865f1302179c28785510dfe216c3ae8e0115ed13ee27d8513960a154457d44fb8d6a13ec3ec8a430a1b154452044fb90ce41d427d8a91230a290a27dc8710ec2219c83a886d10561ad436e865f0a1e259c38185e7062a13ec0d685450a1a004489d8a950bd22a4a286c81d124513ee82d815f0aca16aa278c4f115e2143427d8ae88a1b13c45788481156e155c573450395ce2ba42a88af089e302ec27844fb8aa22b9a278caf30fce129457742a5854a088c9df44eba4f213aa277c4a514fd13ae572864d094a28a2271c65d13010b8e2bf82e28283163c0a0926289b7089c923933d0d9a071a1b4c369094a0e44116910b0e6a0ec41da8ba5051d014e029925509b5014e84180531882120426dcc5909c6315a029c1ad09b6014c5ff44dba64e1bb43948591063e136a029cc47015e3144375811718ae226c02944e3a64e1bb439484e3188e11cc2a78c4089c71684225831f13b1136e62c8559189901e6948916d02460484260802500f20f6218fc6cb0b32126428e806d0fc220f418f8503232613ba262c41d1301113606a863e86fb19842264363a51208f21adc44b015e167c9a98e9a836f06dc28d93fe836f49e40db41418b1e05020dbc35b099a06dc28d8521145246942a9848109e50d6e290848106c606de28d81b7099a2b920dbc51b036e2b8c24092a8836f146c0db86d1147906de28d84db27b608dc0db81ad163e179c93c837c836f136c290851b15c2148c28f8a730db214241ad8aa1108e2a2c55a8add06320aec32181b7098a1c1456f80650c8a179c683435b8db20d6c2c684791589137e35d86d918d9136e28d838d1515133e314862101aa115a264c39122160a8403585c100a90d6e1ad8850897f070403644bd857e0ce20e0c4990d961f840a281a6802b00540e04265802a099224fc0150e75126e00a87d688f7005429e41b5802a06d2227c0151209111600a85fc887700544c54433802a2e9a1a4c015069110be00a87708857005459d403b802a00ea20fc015166d106600a88f287f3005421743db802a10aa11cc01504710f3600a87a0877b005436d42dd802a0b72173c0150ed90b8600a87f6855700543fa422b802a1a220ecc0150fa106be00a87b282c700543d14159802a1e2a085c0150ead02e600a849e813700543aa407d802a0aaa033c0150c49019600a8740805300540144063802a01f2030c015017101362ce84fe8097061479a404983b20be2023c6f1137e464a01bc6d90d1d006e7ff8307204500661338050802f08541fc4015802e232405d84a5002a0da42c04015802a005c464801b008e012403392491d4e229c45e83db113a0f341708764802b005c464804d00c6018402580150036011c0328067073e0e941d192491d4e229c08588bd07b6029444e83cd05ce00dc27d8019111625e439f81b71cc63f943ce8fca809b011c02482e11411005e04d8895009a056423c889f002e23342c6804902c6182c0f888c1077a22a20b1c017119a16340ac80470b022da40b18ee082b305642d8809a82c702bc52a409b813622e20acc2e1008e058a00bd0d511821cb403180610096005c00a8047009222541158a5503aa10641bd8011072605640d7819d13f506be44c90d51182075432f872900c2012c02484cd090222a431682cb022e243c7278f4f1e52237c0d74419a1aa230444a822b14aa07546ed92fb11521064485889f140622c220cc8a9118a018c0258067117214fc28790048457197c86a804700ca0aa41ca822a881b126c5d0421fa44213040dd84fc840b3efc7ce816b207d050637b866721e247049c082050282148c23d4141881a087c0a091c10dee199c9c0841f21e2081423e807c881b126434c91c108e619dc3998282835f0afc3e381af23150ff6251855b02010e5e5478557150d0db632c8c42867b1f7443e868a863b13fc5d884990f32432a187cfb31f2605ac81542e59f7e264c7ce427f81a2255a139c4a501762c2401f84a518fe0402129cf6302ca3eda122c38d152106f636991910f8903d607a84ed22d906be2f385ba82e70d9416089a2826b184493d4133827a464408d82c505f1047e34984be81d31c2407e40b591ae2bfc2c18ad480eb118c97183950b3901460b98faf023e3d74028807512be3e3c0be90191bce43fc092407582e63ebc08f8f5d00ea40640c38ecd016a3c34072818920220e8c806927f050e3fcc1838943073e03a491a407580ea4c5c766407582e63ebc09a81731f5e047c7ae8185211e40340959011073e01d425181bd0266405407c80fd0f0a06bc0438a2304a506be3bc802f02e63ebc08f8f5d025639bc04080c325b624dc95981af086a08dc1b6901304fe406a03ac1731f5e480c786805122ce) (ReplayFast.packedGroup 6 0x261a013c01b206a000c7b280751e360394093804109962e542699033005e03f43c28027251a0912013c0031eca01d478d80e5024e00bc07e87891026006c81a84d320662e542658e0d00b614640228fb900be408c9d681f903de104c8078fff08ce009c13b867280bf113c81c81fb075a403a022c195003640d40018f6509a640cc5ca898702ca05bc2358f99205e04b4840402f803640d403a8044803707b42d9841b00363e640018f651c1a05f40bc82c5206d006e07c805f2062115473a80ef0162006c21a84430836037c0a5806303d2000c7b280751e36049c01781371daa4e54061818525b61394817877720660e8c3c192b701f6029c81c413780063d94706931725de49fc2329037050a01960c4902e803739d420d80df0296018c0f484cb00063d9403a8f1b01ca049c14184a301fa1dfc3c2871d0f6a0464032805101960a7c397820903fe006a02fc0f9016201d478d80031eca06c473a805f087a0f7c81984e510c24e5202fc0b101f206c421a83c90996000c7b280751e36049c02f84b107be1dfc81987f109ca40dc7619395026e15a20d8c0031c1a288c2e09394826f112c2308031206503be8329249083615040a580f8816302c41849065016302c498b80031446261a058d03700063d94058903309ae140a058c07501623ee42d2803e8163106c0a5921d01be09cc03186cb09760fd41e2845f03b61114058889680eb07b403a8f9907da03ba03ac1ed00063d940be817902f601d481b412d93320a1c09b805081df07b481b80eb1cda000c7b281871daa03441dd409383da04b404980ef1cda06c490140ef80063d947cc80ef04f109262d1903681df07b42d882488127092c077851b03da09340498ed4849b40dc001939281df383407781ed24063e640018f6509ce09e2096c1ed00063d9412d824d1f3204b42d7827982fa40da096ce0d03da096c25c8417028604b212dc25b0006092c5d8903703da3d9439b817d1f32480c18e84731165096e001824b206e3d9412d817d1f31096e0f68003049613fc901831d08e206ea125c3ed03d909267cc81ed00063d940bc895701a23b5203aced5205e16c403a4245862e40c210fc003130d07b60018f651f7207b407cc00301f24c5c4c341ed82ca3e62096c24501dd03e60018f651f7205c481b4045895a3c6a001c003206e01147dc80f9206a169c096803e819b03240668e74825b011400185b501f3486c0228fb9000640dc0b58f98808b0314022800323be40dc2d0812d206a03e48c88f1a8363086486540f98a8603e425691ef15b21e2410f87e5086a158209bc1ed1ffd04b68b681b7018b04f47f740a7841636b2049c0d112dd000e001813d0b623fba022c0f11f31000e7dc800306d616a481a400381264994022903301261a440229033026e40d40968fb9012603140019291014d04de02290331ff63e6420880931f72059c95381b11da901161b58093252240d42018fb9008a024c0629265014d041681181f50209029e81a8f1b095a3ee401781371206408c7dc8137032e029c2e74105820a3f9a049d19109d240d427b90331f7203142d48f1b206a100c7dc81370996024a062c0c9018a39d44068ed4825b0efc905405d825a134c8189039080a00b40208249201e09e412d89c70fd21fbc3f883eb0062172c2e685ef08963ffc125805c84f3010481c903109a604b4124900f0a12101401682790fe2202c28a93ad0be61d6c06483ad1f7109e6124900f080a00b41f580310b9617342f485ed08963ffc8e7824ba51e030c76a4249880a00b406581fb0ece1d6c8e787eb0fe2096c2f483ea819b383406680c5201e3b5495e8c630c9e1104125845b04f231a2082d0231c1a07bc0fc81fd1ffe403c81c8249004a0412162c1251da9041693092ab04920b1408282f8877f100c2039033077e40c21adc32710aa0bda16fc4ed0b8909ce20d85b311e9087e24c821e849b12e490142458a721bc42a0403d8f2a00f20d4c3bf0baa48b495885d903520f0c2de4093901e024a0d8c025253d05ce3838115822a06040be8e96822b3a8c0c38f3080b301c43e0403f807e05cc0d6403f822a2a9c01f8b090e5209cc02c908320960e543a58b8d026905ce01f8b091522045455382bf00b205cc58190fd0aca2c0435e81b115d21bac4cd8af48363016401f8b09160218e42db8115154e23bc1268aca82e70454553803f16122a44139817315d223bc565881f15e905ce15f837f0cbe045c16587cb09162e3208ac03f16122a4493983930d461bcc37a8b0315d2045c08a8365221612a44fb85050359045602c803f1612211458286b524e61bd457486f316062a4438f8a7905760c6408a81ad07124c7c2488af4822b00fc5848ee521de4c5c5b4403f82e609148a38b05007e2a9c39e835b14f204542b691d0822b016435a887b10f21eec8a2882b0eba38ac521854b152206c415d83190e3647e439182df022a045c994435b820200fc553873d00b20b041b2910b035a2a4426e81b315d212a42c5811715ea0d6c8fa8473159513765488b0303aa147a0b9c03f154e1cf40b9403f866e00fc28e86f9070e0cdc39e805909ba2ba42c586e30e8621f443c89ef20be1d7421188a114f2290c195837105622c041d893af0731147e582893b10a5145e2fb806c89bb2c1437883230d96126444987e100da)))) (q (q (q (ReplayFast.packedGroup 6 0x14a060c55d1531014e252855d163a213c58a404992562ac201ac323094a1bb48418ddb108a0dec01a83a3073e0f3406085e70bee014c06680dd035a2aa404e8a85146e20fc0738a6d06e6012206ec0dd0aba00fa06ec1ad01b72a6406d8b14819b014c21a803501820f346ed839f074603943248687019a097406f81a512de20fa060c65f01ca207406040b3815e4332029c053006a0f346ed83a3108a02744eb883e80a700d41e68ddb07461bb432f80e5094a014c05940db857e086c06e40b381b60afc059821b1bb60dec06085e70bee2af406ec65503aa1d7c0ee93d681b703a454340c1806a0f346ed83a30e32488c20d91e711de23d2059d0830359014e40e8603083e14c4970403581d22114252803500a6036c0598c3d0182157c56c40c1908a129402986ed0bea0302059c0b301d200d406e40e78bce17dc5938aab104e1ffc3af40dd908a2a7206dc845094a00d402980e906620ccc0d780db0aae154461f40db987a03062ae8c528167211425280350aae014a01ac84501ca129401a835913d60ee41ff83330cbe0394060403581d2420c2528035016603e41418ad9021e1afc2af8c05173a31cc55b85450b6e123407387da816700d40748845094a15542a88557156a03bc06d8ab705e202cc603403581d21bb476285651bb60dec84184a501ba03e4141810f01f647cc07e8c7b18122ad42db86c3006903f61818553084a24e42db863b18322eb4307850a81f72adc2a98ca281f3129407480db116503760748845210612945db8cd1185215143ed914501f203bc65e80dd0e9e318207cc5b705062b6408786c3197a47cc07340ef8dda3b1419185950b220c7a06dc6cb0a5622fc24f40c1a762030406d82dc81d3039432f8483103a180403086ed0c06107c298848113610396086800880ff039403f40e78e4a2e2206ec3890595033639486a481830cac1124075868601d2033c46d00cd02ae31884ce811f197c4c040858762000c1d94075869a0d22033c0d308d101760428ed08013000c02e8009056e0ad4033807522da0aa42cd86aa80eb01745d4406780ce2ea202ec333074e002415a8003035e0ef401d4009856a0ac415b84a509361bc421d8009074e0e84030833308561a6c20783d100360ffc853835080130adc15a843b1751000e03a83ab0006002405d805d1532023c5358361056228d202ec07501820e941d680dd033a04f44ab83ab0006002405d805d01862dec81380ab05aa3c7a055c0dd204e3dac801812b03de0c843e787811112255c78f408f87560eb41d2928122420b048fe82f680eb01d400480c1123d01d693c8009153601d415480aa80eb00241d583ad074a0ac49ed808f1ea601d453540c7950a2a641af8a3481872a14535835d1531023e9ed9249142100260048143018246ca02ec201075a0e9489d80bb210a0bec15083fe8013031c1d583ad074a03a402e84312502023c001902713663dac4d390d90c4e09f4066835305423b647f592e71cf24d5c0618008811f03c4047405d855213d407483ad074a409c1d5801b035a03a406380c107560eb41d280e701de0b545ea8bd905aa01745ed913b210a45e4555405d85aa0654372932d0af221fc3c780f92006017418381d523be064455590f1015e2f3207cc299039a1dec31388771fd6008c0cf821522ae156c0dc8f6b240a03fa073c0c705aa04c40d680e9018203741d280f901f6039c3bd86271fd6008c0cf81f522ae3dac44487850f0e1e5c3ea81b9064a08dc005890c81cf0b54098900300ba07bc0ea80f123be455c7ce801d01ce02dc3c38ed90faa0c940058bf521e202bc5ef40fba276421480181d517e62fac2a883e881f303a41d583ad074a03be2e8813300b903a615483890359031e06380c101ba185a066c77b05424a22063c3a51e3e3b9c1d683048183066415a81ae80bb01747b540b1a04e40f437e9040814f1a6c25a408f86a20b248ab4075928222b2032c3ff0035017e88182f880bb0c1c801405b843a2d8c9a540458236048425080f30c6900c62328285099e116a017c69d0d4e1402013c1ef03420b4c0f987d30641006e00d8003019a3ee2001c01b018238340018ed50186031c73a900f0cea18b42208212800738342e0801b1cea032c80780031eca38340139037074a0192013c4630b6243fc047401b808a000c4c3805b2066103c01880270b42037c2448435005e011476a801b00063d9403a8f1b01ca049c07e81790f0a3e643bc92db1cea021c0b092e680b700c402280270b42006c81a80031eca01d478d80e5024e0104201802f2452087c06f805b2062006c81a80031eca134c20180751e36039409389ad246203a421a85f327a240e2018c01b206a01d478d84ad008a000c00d90351eca017c81984d3089601d478d805d130e037c0728127008248a402d90310062489c3f9405f804e006c81a845d04910176022801b206a000c201903308ba4e52022c01b206a009c022824880b7105402e4045804e011402d903280bb07a4082814900c5016e00d903500063d942d080751c1a118c8ff81251cea105420e939900b9011601385a11c1a103c0924027803640d403a8f1b004e12b400d903500063d9403a8f1b01ca049c70692a101fa101c2058403077e1dfc8189039206648b438e85d5023206a47ff830d060e40bc811844d089e) (ReplayFast.packedGroup 6 0x4ae41d1871904160d2c47d9069023501f61a9835507460baa02ec069021a035c113872b00fa4dac1aa869b0d4649e4350805d014a0084053807b044e0d541ec809e814f01f49b59237038e4d0204fc0a7039d0176034822700fa0d5435182c922ae4dac395869b0d4249e43578353074648dc884810d0c9e027c26183db0c7a3afc0e39167222a006c23892d113c206b4057805c80fb043403e807712da043424092c880fb043406b8227257201f447d8431023e008c0e3405d9db63b4476f805d1d1612bc16a8bc2823f476c086407d82920e8c1049121066901a608680d7044e01f403483a323c644844ba92b880d3052c08680d7044e047c99f806910c60dbc95c864f004200741aa897b0212141c0e7411f8296043406b82270e56047c884835326d60d5488a877b072625bc34d86a30d3e06dc07381ad0036014451783e705aa40aa08fc10d2592052c08f407d82960434113807d06aa4b2408fc48112d901f608680d7044e01f41d191e315d64ae203ec6a30d36129408f852b0a6601f499f864f039d047e1f8810c82374cf40e3411980e62882087cbd70571043611393ba81db39ac84b80ed06a104160a382b5077903fe07283b681fb13cc56140fb85aa036a07cc0ef03ee14ac2528323090207c42fa90732442047c300860325220f0407c81af0cee050c0a780fb0be2188c4ee40fb83ee17d4295922120e6180c0d781430c02120408f83c1064619c407c884104720ee41a1839881f307dc33e907281df0cc419981ae80db15440034009800e120401f8551250e292a003c473000e0a5457e40079482190456480ef15fe195c00380db06c238ac433904f1d222b9c0048afb24e212042b4400989321b2c0d386f100da1f841918144800f03bc5648647000e2bec00484810656343c2b487e115f20fec573859710d1001e56480ef15fe195c52080070c821c8432386d901f22b9c2be8e9124e221f443d835906be2a94395910b267a06b45478b9f0b0e2be432e8af70b8e17842f384210bc616f430e824e81f32bfc07c8aa512022a3a07cd10b036606b45478af911fe17a457b40ef9482037401a8afb01762bf42d080ef0d6a2a3c2cc8c0d1dca2a92077c0bb15fa00d457d86b5151e1bd49398c0d1549036e05980db090229ba06dc0ef01b62a02059c03f016603be277806580ca039e53b92791502155c537855101bb120401f40db8aae29da066c551007d0196032877d1505030691084c10376177a032ca7700ca29c42398a6f0176155c5404065818229d4213803514fe033453e86f31c8649cc0d6806514d9033630485e914f50306266803f017602ce1e78a8080cb4f14171405386f20192024c0bd0cc2115a006c32b01ca00341dc8085079a00d41318399123610c2006c26306560d94006871901ca00d41cc83b70472275a006c37106ca0d642f385f7006a129400688cf0092036c416824680932ac454d826f162d003602980491312459c1318035007e0394239864723ba343c0f2800d15362b5458b8577015e07542ce8ec8801b459c13180e50c8e343c0f2847323ba00d45b8803f0af202cc1d1839f00a24d0c4a1801b10fa21fc897878f001a02bc133830b200e179c2cd8719090610ea006c195031e3b2c7688191001a2044723865b145d02ce13181aa809300d4029804904c603940598399153a03041db40b384c600d45b880e501d202cc54d8a8315860aec32380e71a1e179c58b875f1622462c4198315104a08a459383f3149902ce0748263006a2dc401f80e5094a15e405980cd0ca221ec8a280ef15822a1c0ea8a6f05764bac4618a39062a0372077c035007e15e41318b710ca221f489786e10646129423980e70bce1d7c3f1830b15320f942ad8a8d15161bc40e040e781ca11cc01a847f0906400403082290e3226fc8b6859b0da5033607480b30af203942528b15157a29f49758a4706ce0ee4060c3310666107a059c57901ca12942fb865d103a138c5608a6f25d628e2029c049006a0f340f88481156e2b0c54e858b0dc60e3c32c80e90e8e2a1c537887b022e0aec8a283130d2a073441a8abc8093098c01a80e50092014c1e681f1090a08e423c84870732400403081590e3208a48b686d280a70124131803516e2129401f8053018215e432c855d15322c5407386ef106a21f443d83dd039a43143fd9145150202cc15d81e1223e2bc2060c03511d5014e32a8035007e0394024826316e2129406081d500a615e4073887d10f643143fd91450166033423b847d00c21c644b783b707720e641b289bf0aba2bc42248a80819b15745694053806a12940374049806a10d419184a50bce17dc02980cd007e0304024850f0caa1d7c41c90d7226e21ec41b80e7149a2b54094866108fa18b2073c57920f903362fb8263079a039c06680ef148d039e01a8399047103360f883cd0bce098c01a8b7101ca03a406680e7146a03be1f98b730251039e15d82d12316045c18a8a3f01bb0d9c1dc40cd94660d9c32484db07e5014e2f38035094a085402983cd03e2037432c80cd01ce2a1454c8a9301d2088453540cd8bee03942528b0b162a088453e80cd155503a607280cc81cf19643af90d710f60f9c83e40dd842a17dc01a80e5094a2c5c5588b1d162219541108a83019b0d944f540538bee179c131803516e2129401f80c10ada)) (q (ReplayFast.packedGroup 6 0x1bd435191d30366077608f91df1411073e01f86a3039e0774036c06d034507862ae8e2b0ab600220eec6f51dca166423981470a9e05ba0edc315063202141b280b2839f0e4c8a041b3836642041ab41cb83c60a5a0e2c073054e41e2044c6630c92088c04482a4838300349ae41bb837600fa0bccfa11eea05e477041bb929205120dcc23f01061ec20d9c22d225101b601f806d020506c638a844f0e21046e18082531f2d0196032811a80a7019402941af80ca4d2a02dc06500b5031e03280c68187019406141ab80ca2482050c065014106a6032821c834f01941ff403380ca00ca0d2c065086d068e03288b28343019415c406f80ca01ba0cec06519c5063e0328a66831301947d6417780ca073a0b9c065163105be0328afc82d70194525416980ca2a620b0c06515e105660328aae829f0194571414d80ca2c520a5c06515a5051e0328ac0828b019458e414380ca2e1a09ec065187504ee0328378826f0194596412f80ca2c3a04fc9ed025e05ac04f412f9ca2059472b4059819626a202ac20511ce05dc0c18f86808b04dc13481d100aa016410c820f008a1bd447c8071133e1d4a02cc9e304d2170402c8567026e01548c48219059a07448c8812d1f7a3e6c78e80c908a204bc3c08791032e03d44aa4059826e015410c89e304d207448c88059027a083c07a856d01aa118423a90b305fa2eac17c4137827604dc0bb81831efd04de7da816b1f29016613492bb0ea219b402c80bc80ab01944f182690b82074402a814323361b2462580bd026e0ffa0a1c9e304d217040a1805580ca44241ff82a100a9050e13488e104d207445b880b7003a2ef42da8955007d04ee09d902c827b09a40e883b51e020074850808482773e5c0b48fb6826f23e4107812324ca0abc00e8bf7075d04ae0a1865b23664eea08ac3650051044603284810571043e33184470955040e03292e0820315c406f40eba18609c200bc643002d00260048a38806300c41454001800210a423e80a481d3423431740a7858e029c1ab40df87024cac830882281770344504407d8d2e400403e92ce8173210c89e927a813b055c1a0409b813609047e1409b831205dc7a24063883a037c031404b852205cc0258ea880cb026c074864b013a46c4032409d817606b404d80b90db21cc41ac825f013a03a693c8100817702ec05c84a501d203ac11683910edd00260048a3c81d7026c05c80eb007e1b642528b1f08e64a1c2f386d507963d048f487b8820302e405d84a509e5027693c809d1fed03ae05d80b9094a1204074c2a906d213ca05dc09b0172497c93c809d00161b3c25284a7079502e614a80bb09d5027e0b88e4a8137026c3258739013649e4252924b14fe4a1c1ac837501762b845248aad15f62c6c363848f042e09d204dc2950136129457d409b894a2b842528553157d01f6331811480d701ec039821100c60b9c60b404d86520c9c0314029805201ac04a82190e6e01f4160809b1d0e021443a8b6f06520b7420f91650006013204dc09b005201ac03e809f074600ea04fc09b005201ac03e85fb123600ea04dc02900d6025410c8737013e01f41608479090a120423d85b50afa0bdc132820b021d0256177859a80d700a416083931dca021443a8b6f065211ec03184770b3101362da88b2805349d403e809f00520b041aa804d01be121c23e80951e9201ac2ce831c80d704042ce8b34809b0254160802906aa3d2403e804d064e0d6c2fd83ed24063fbc23c831c809b0254160802906aa3d2403e81af00c6103c23b804c8053025416086330466089c11880b9013603840358063038a0f1c17b82fd00520e84075918881370b043148621012a03a4081809b01be0e8c0318c1722c9026e160821901361bdc31486210206027c8b28c770771040e20e867e81d3025407481af1fde0ed2074c09500e612dc0ce847b010902561948085012a08b4055834d065210c409d814312a5025616083550e560ca421881430452176c194843102060252053c2330051027e04f832f0bf6050c074409f8656027c03e82ab0e31027e06f80e880fb0b0403e906908360b0403e82f9029a0bf4104806301be20140d782190e560b8429f84e105be275203ec219028e01f420f81af0e6e22ca03ec2c1190e0d6a035c20d10dd001e0038ac280d3000c1d4819b074601ac5b8812d02220e8c1d4800302924d9c116812b00fa01a419a406b8752006c1d1819b0006386c04f92810222036c0768f1f05b23fac11a820900d6029a088d28126aa0b040d68c4b173e09aa04fc3a90036000c02883a303360524088832b013e098411f8e79258e4b9c631801d2142282204fc14900060ea40cd83a302220c9c70d809f00d7170403581ad034609aa088ce1b022204dc2e0806b035a09ac10181a2826f015412b897d111e06b43bd897f04d5044606d805302221294753924904122f4c514823d0ae9044600d8053249204440e581319e3e0b647f5412d968e0bb2095d367045a19ba093c28d04d606b208fc2e905c9046e0048a4b0aba28e208ac22f098e0a2414940d7822a06240c581831d19029e9408a20813f0ea44be844f276101f6039879e80d3000c1d1928103be078c11691090bfe4bbc06883ef00c50176086822700d2017403e80d72572027c94091210966021204fc10d044e01a402e807d01ae) (ReplayFast.packedGroup 6 0x85c93882b1055204da006c00d02e60e9c1ce800301fd003602a8387002615940f2800d160a29fc1fe855d003100360098565070e079419b800d016501561c380130aca0d645a2887903c500d61ce803525f6015201ac39d209600d48df4055856e000c0c285c9016e2d944cb4035839e0012009c003073a01541ce8003006a004c21c4035873a000c01a407982f63dd2030c5b305b5011e0c58eaa807b04c400d403581360bca009c08d21f5001600284f0801b001402384f0800b0034002803d006a132c2408a9b145201e4009403d801a00140dd4035800a003407c81ba8027045c002800d22fe057479b400d801a05bc06e8089001b1b8c00280dd007a003406d80c3057a1b04096868e801b00d4009800d072e00f601a80dd116a036c01e803501ba22d406d8013001b0dc4191800d035a088c087403d80260dc4006803d0d0e03a40d640358116004c06e8035035a0e14371865921ba21e400281a90846036c1b88061073201ba045c2b1002501be04280690769018601f80dd00de154427c4035800a06a45a380130dc6037401a803f0ae21d0c0f2887b01b645141b885510026088c15080dd0cc64eec03093f9039a0952030d1ff08e64af201acb47002603742c581e501b60dc426a81990455004e06e801300c2022c048835f0c82120401a88790eba220c35a81a0806b00d40478061000a3a444fe409180c20014130408f88f2004a045c06100df00140d44065890205da030c0f9002500d600281af028a00d47008b10806b00140d78a4d10ce41d454d80dd042e01bc25e4033807e14340b54013802600cc0b586bd148900ce0098683007e001406e803506b206bc02d80c7034e15c400780e50702208c195805113d61a8c377823f20d200cc0998c8720ce196c1f0882e806b001406e80350d7a05140808168806b2c440808a928027022c01f800501ba01940d68061012200d404786411636004c54d4091835a018400280dd00b60d7c07140618116001406e816b146a2924030800d034d019601f809100ca040a048c2a9000a0374048835900b6069c00789eb0d46246c834409181ba00fc0028007011f15c406f816902b2436c3ec408b807e001406e86f9035206ec005891880df00141764007807e05142a8806f000e0672044c08b02d100f6377800e80330dc4004400581ba00640b482bf06fe00140d6821b02de06242bf80b910ae1094213818d028e052c238803e800b05a4394839505521d2c82d913b02d615940028217015a06240c940198996037400c81ad01120dfc08b803c811300640d684cb072a01f4841872901ba04d43a580c6807b0e5403e908301ba04d404e8f6a8033024401f8481072e00fc00c85890afe11e45644019807e049c32f8481011203741c1821b0e5200640ab815502a622ac4578afb0d6a06cc01e912d230a46dc1ac8a4101b61314047848710920cfc115403d822e1bac15f83830e4a1f6c3ef914509261e3c630831103a6099c18d8759007a064200cc21b0392064c3ed914500323182048c5a10122047623981a2813b0d641ae820f01b5024604e80dd0b42098c39484cb0112197c09a8a8906b20d741af8a3b022e036c1588649041e06fc02880910566286204ec0af089615cc2d08263099605742cc8ee1023a47744c840898dda003a030c545226621cc4408e0121f22c4201ac14502d605a432c8c2a801f03e419180dd01ca01840718663013a13c4023800f0c92022417f93f9089a2db2007c0f900c2037404e84f1008e036c0978035028a05a41c080e502d604ec24e800f0e1a275c1dc409d806a05140b4838101ca00fc2b8809d01b6464c1ee81e70bce17dc0b5814d0ca221f443c912f20be217c995814b06b211f44b789ea813b00d40a28169070202740b740e3806a05140b486e501ca00fc06e81ad001a036c07184f10ae2214444281a710fa19248978d0f029a02841be875e81c700d40a2816907021b9415f816f0ad61534442814f10f6145c8a2886b0299018601a80f9007e0c8c06e80e309e201840d682cf001a036c211855b10f212fc57290f91515018607184f101f2011c33180e5064607a430086030bee014c32485f101120a8c1e182ff00c210ec9fc81250f7907a6331898100a5079e3a6881881c700d407180f9129200fa009c00d0026036a071c4cb01f200fc06e857101c624620acc6e3070e1d0a071c03f227222d443c80db20be0cac8c98bb50836038c251853102b21d3421941598aba0022071c03f11ea20642ad8a3c81bb056407180dd03cd038e071815883cf24b454e41e5884621e41ae81e38d16449c82e41dd948205ac2aa8557001106363ef878f0fb6200c30385a9022e15cc0c641cb843203d20d9c12700a1057e0d99272824f004403ec12720a644ec4858729055200142d8807d259e057c147801f2525049e302890b16aa049c08e908123ba265a093c60503ba049c0ae41c5a14e38c485041b38726049a0c2c3f7023d049e0c28315039e02140d981cb0006242c1a381c521021bcc5f081e7024d072e0e7890b0366061418a8085068e071484086f507ed07160e7890b0de619b40e241858366073c48586f3030a19b411681c5838a2f840e541858d46073c48586f51d5a420436b800303c60d3c1d490271da206147b041e3839e242c84086f31266049a0d9c1cf1216))) (q (q (ReplayFast.packedGroup 6 0x4b243564021803e01bc008804d012600ac08a822706aa48dc010804f00c201cc0528251008501ce0498115044e193c90a825880c301cc30a404f8126089c1aa82c9246e045439589af144201dc084808d02ed008608a872b0b82046405b401f80de0044049802b022a089c3958021003e00740428355009e17044d78a2100f601dc1ec81090a0e05da027c093010a0074008815f085a021c02180692142254a021c093044e0d5408a872b0d461a6c06d804302ee068418c804f141e440c288806102b5013e02785bf02b50236351869b141e440c288806112a5021e30f8096810b021c094406f812600ac113907122822374046815f00de021400180ae81630054037402b8056089c3958429034502be0e286d6805701340d68093022a036c113872b0a96467c3bd85c10056028600a80930036014401e812b145e0b545f4402b8e56024c113919f0b82152c0af811504a22f1c10489c3005616744ea409d8d8a05da04dc6ab13aa033c08640998c92198c1c883f909b1024e1b88367006d022e2c681ad015e0e8c7709081017e0d144c8405380a6015608a80da80a706b456a8a89029600443608055012228ec1b0805280ab2a2415d81ad06f60e8c02a887b228a4004045405595122b545d1805522022b4456383d30ad102461b3805d0079022e56a86e506f60c541d183110226275201dd03f02fe3b8201bc0dd01b60af4007803b01161b041ae80370122033201bcafb006e2bfa048c0dd01b6022c1ae803b0aae0cec047c4811585022e044803b81ba001437a84cd007e23bc72181ad007605bc229814a8077001437a80dd099a00fc72181ad00760dec06d93330aa218e457b4089801e06a201bc387006d003e00286f1001d0206008805080ff0ab42ce406b802a44344df829b2529019e18c8172801b048409180710019009e11d8026809b1cac02640658b4201b202dc0151a1d01561c7836c80a719041c5403d807a0ee2026c36709910126035806280870e5c0b4402982c2045c0b4401580520054032403b82be4bec0024029820600561548029000e0054240867d00220e9c072807d16e202c40d040298052004415a82b7007600ac042403b807600440018996807b00440424029805203940088bc7010900ee008803b25f6000c1d9802905620aa406d81ad1cd6006c02981a525024c841c7803c807700a415882a90022000c06d81ad000a057c021804d0092440c01d834f0c5219f423c80c10142006c1b081dc809b0ac4021802900220014940932102be036c15482b708e615f402680150836165c0b18b71159d0136002815f0006120401d4049802200a407282b500062612021c01100520014076808480530ac407282b700220214014804d036a105400284c125f60374002805b0125004604080110562081c1ce83a1011500461588081055201fc033804900aa3d640f7804300063d140478e53019200b46b282a917de020474e89d512a600443b389031672168496d84350cfa02247bb841b081e3dcc51386fd0bb9022607084890cf619d422c861b0bb60d3424b4011855200441cc800312a601241a680911aca038433e80891eee19d421f84091ed902467b9867d08163dda044c9d51aca20c42ed407f81a602dc00f91fc80ab0aa43bd808080930aa4040877b00ce01540f7800313f6019c02a81ef055207f48048dd301a619e402440558112000c03380811d0a0154183816513f60cb47c540558cf6022402082a9011e000c0338bef073a006c03f80910b8602640b684fb00aa00b408287691dbe102c33e894e81330224154839d003600441bd8299146a0d840a1813d02da05c48da821501d5024615b832d02ca361c0244089811e000c0338bef01020e8404480910132034c0018f531d0a47f41668fab003e067c0eb8320813307bc7428faa8123000c72f802d0b860104033839d00360e84001867d1f8a07f403f8ef5020a3f043db840b2175023e04080d9175e47f2044c27b136d02061ce800301020e8404482f705ea0b0c9f8808f232226da047c39d0742022417b82c100360ac4063408980ce000c0408fa9073a006c16980da8103019c1ce801b01020b4c06d82b1073a006c00883a105ee0b04072805b01b9020615480110732023c7638081022a019c1ce801b23220222047cdbb0d2d022677f82d501cd02060b68f4c80cf0e840338e7300063ecc0448ed102ce02047c9408985024452040c3a1000602240338a071ce5019e1d080031f660204044806706d616a481440679f6640ac187817500cd02061d08003010202267b08fb30a9205941968f9281030e841ce801b00063ecc0648089032e1e4459c808104863f841038237011746444fa4089938246444d540819cd202647c9808100cf0cb4768405597963bd201ad2650c1900669a880b6802703448ab800d803a02da003c00d006a004c1b380068027004c006803515620ac458d81451536293435a8c0c8027003401a8013074e06743f0859a801b006400680dc80330e9c1ce836506ce039415480db007e06b41c79343204e21e43ae81e102e6076c0b4400d802600341ac82990aca0e7400183871f7e01548e888790eba386c00c86850112415c44181510c6e047c03383d681130aa40c74055870e0cf4862821b20de059c1384019a3a221e482f86d906b20a7499183390c1e) (ReplayFast.packedGroup 6 0x5ac00793cf10fa00540d685e1025d00560058007000a05140b7814b0db2003c213858500290046003816f0296109c00281450b0a05842cf801124f500560048007000a05145b480ad0ff9003e0038005028a0e340b4400d88e6051a005c479023900260038089000b00240af80048013001c00488ef02950026004815f01b90026003816f001a00fc825800a8003001c00080dd000a05bc004800d11de412c01f814b0017114c0d64009800e0224000c227003e1cac324800102be0ab403f81f10b3d0006003801f264e0514113872b002a024c04c919f012201741da80010116052a003c00f00121cf4005859b000e0014756806d002a089c04880930132467c4e1809a801f002c002800f003e024c2a581c1079a4cf4259803c80230544001400f801600241f1801b06b200441e6800f0c8200640d693c10221006600883cd001e006c1cf819b001600141b28359002a00241f1872b0e7a198c01c80a325123fb400c859e8023002c002801b06ca005400483e30e5600740d6866316d20e4401c85c1076e015c077800f0f363fb40088996803b002432c800b00360d641f18481080249c407c81a08037002c00483e3000a1cf4058837b072206b45ba8659237221ec8a2801b022a00f406d831501de003c26f8aef23922a5a00dc0090016001439e80b116ea0e440d681950036000c0a88cb508f2014a00dc0090e7a002c04a401980160014004801b06ca036c97581ad08c62da2007c00b000a007c0ee400b8016033400c800b0012003c39e84810aae03f200cc00b0032007c0f880cc8033002c0048585019a155c00c81dd08f200740d692eb00a9007632080092216120406d81a115660d8450e400b8012002c01f81f115f627e4004800b007e07c457d801f14822a3c1c6801d035a196426f8054803b0054331848122160e4401c80a906c5002e547800b01ba019439580090af246f443d9145071a1684324801f044e04a42a5804d0382016c2e08377035a036c05082bb062a0cc4199855d1186075420f8abc8017002419b800b001e2bea004c01d001a197c01f8021006e003c06e8005019a2bec547855d0d6a46946068ab900122b64262849900460764354402182be007657f80cd0aae023a00cc0f9019900460ae8019053216c411481151cd6004200cc01123224c5c2d880810dad004687385ad0021004e2a6814e801b057c266800480070064001817d0302004c74e800d000600748ee905b0169007623c800680274644003800d0b66455c012801189020272001c00d002246440018013074600841cf809122ae0074963870a8043004c008800d008600da009d03f000e01f4006801100320084009803a804300ac06e4011803201e481f800d073e006c0bc800d074640ac006800300a2008409c800d0ba600640fc8011005a020c11f81b900b2098c201904523b9004600885c11cfd008600680070b66411a00ccfa1003200844698f9c804300640108f9d008e3e82010c019001a004c01b82192322000c00385b3006a455c8b0801d276611c40bb4013802608b40104019801a0e7c1d18003000e066c0cc85b30022168401386a31f3e3e4c0288fa1005e464479b8041030e134475585c10032396401b802d019601241368fa2805f006c7c982f901f63bb200cc3910031009e006839f0746000c003819b033216cc7cf8f9300a2006c09c802f02221bf47d181eb00c6082c7c58f8905a6009c1838f370086036a017c01b1f3e1be40d890b51dda12b43e640118e521a9c34e872b001a001c00280690b66003c00884fd07c200bc05a8141006204b46ba40318e560374394818322fe055c7088def08de2bec37e884a805f001c00680110e5603743948e151afe00ae1c3917e80231cac00280370e5201a42d9839f026600ba006c9ff000e16d400686d3000e06dc8b6400d801a144c003400d801a00dc0258011000e035401b839108f202f2008d1d703a1003600282c1001a0744018862109290036002910b0019001e003804f0055001e00880370432001c01980f48023013c003801122da00ae59a803e8023040c2a3801106ca024c0af804f007e15b406d802b04d20e6c03681ab00ce0c3a015c1030946013c0038033232217047d08fc31cfe3c94015876a8023040c085804f008a004400380332322017c850813f01e601842f581cb244101861aa86290c42042c206867e80bf00f4027c0c5000d010e1d1839f026500ce71d87290ad900ae21a81a2804708647f7874d0f7d001e4c88007006e040c0118fef0e9a041c0a4805e8047264400381030e9a0e7c021827f17760012003c9910e9a001c011839f020647ac1aa891b093225cc03a40238206074402180d104fe25bc07b897323d6029a003c72b000e4424011801100561b4c4b2811b0b82027c086823f006500ae0af80072212008c00888d5074605e439585c104fe1c2a011c045008600ac6254007809e040c00381d100861d3413f9103098210641ea81a2800f0d94003809307220e7c1cd8022809f040c085842f072200441cf839b01260d94011c99100a20c3c091800d0242008c0de807703be070c63a80db035a0b5c1338ec6809708b4055404381ae012a015c071024202ea010c0f11c62455a00fc129003e00ac030806f0042007c0088093022a089c99e80430c9e071c12c4043814a)) (q (ReplayFast.packedGroup 2 0x46003816f007e00140a28003035a0e3c3a2881b0022153c0064003800e002400281450026166c001816900523ab41c683911ed5004e004822d000e002c0b980130296236c1c88be100d5004e01f8007001605cc0b78009000a112c2ce800f8a8e004a005c00702de002c0a58427000a051436c87210002) (q (ReplayFast.packedGroup 1 0x5cc07c8007001605cc002814502de1614000816b000606b41c780110012167446d814d0ca221f400b800c80130044003803f001605cc0b7800f0011) (ReplayFast.packedGroup 0 0x70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29354 : (runProg 6 (evenMask 217) (s29354,get4 s29354 0) p29354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h96 h104 h109 h114 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29354 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,Z7597,(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z4652 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5430 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2709 120),(R (R Z6532 u64 64) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R (R Z4797 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5710,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2914 57),Z6885,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4210,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1342,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1342,Z1342⟩,⟨Z2238,(R (R Z6028 u64 64) u128 128),Z2238,Z2238⟩,⟨(R Z3074 u64 64),Z7096,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4402,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1566,(R Z5213 u91 91),Z1566,Z1566⟩,⟨Z2415,Z6286,Z2415,Z2415⟩,⟨Z3413,Z7298,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7692,(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),Z4706,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2741 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,(R (R Z4009 u14 14) u78 78),Z270,Z270⟩,⟨(R u96 Z1210 96),(R (R Z4816 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),(R Z5753 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6921,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4266,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),(R Z5058 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,(R (R Z6098 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7145,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4496,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1637 96),(R Z5260 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,(R (R Z6346 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3527,(R (R Z7396 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R (R Z7796 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1092,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1092,Z1092⟩,⟨(R u104 Z1954 104),Z5530,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2762 53),Z6717,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,(R (R Z4032 u14 14) u78 78),Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R Z4847 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2184 u110 110),Z5800,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2953 57),Z6949,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4309,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,(R (R Z5094 u91 91) u109 109),Z1473,Z1473⟩,⟨Z2294,Z6170,Z2294,Z2294⟩,⟨(R Z3233 u64 64),Z7194,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z901,Z4562,Z901,Z901⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6410,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,(R (R Z7482 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3862,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1128,Z1128⟩,⟨(R u104 Z2010 104),(R Z5655 u109 109),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6793,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4158 u109 109),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1313,(R (R Z4865 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2216,Z5852,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R (R Z7035 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4352 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,(R Z5170 u109 109),Z1518,Z1518⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z6229 u64 64) u128 128),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3337,(R (R Z7247 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z966,Z4594,Z966,Z966⟩,⟨Z1765,(R Z5376 u114 114),Z1765,Z1765⟩,⟨Z2661,Z6484,Z2661,Z2661⟩,⟨Z3596,(R (R Z7521 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3724,(R (R Z7632 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),Z4668,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z5452 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3978 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1174,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1174,Z1174⟩,⟨(R u104 Z2078 104),(R Z5719 u114 114),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2921 57),Z6898,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4220,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1352,(R (R Z4888 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨Z3088,Z7107,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z724 15),Z4416,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1570 15),(R Z5221 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2419 15),Z6294,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3420,(R (R Z7319 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R (R Z7726 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z4727,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),(R (R Z5486 u91 91) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4016 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2145,(R Z5763 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2941 121),Z6929,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4278,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1432 96),Z5064,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2279,Z6110,Z2279,Z2279⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7175,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4508,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1644 96),Z5270,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 Z2467 46),Z6358,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3538,(R (R Z7410 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R (R Z7852 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R (R Z4765 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z1975 u110 110),(R Z5543 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z6747 u64 64) u128 128),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4044 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u110 110),(R (R Z5817 u109 109) u114 114),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2973 121),Z6968,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4314 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,Z5105,Z1484,Z1484⟩,⟨Z2313,Z6184,Z2313,Z2313⟩,⟨Z3256,Z7203,Z3256,Z3256⟩⟩,⟨⟨(R Z915 u114 114),(R Z4568 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1712,(R Z5325 u91 91),Z1712,Z1712⟩,⟨Z2585,Z6424,Z2585,Z2585⟩,⟨Z3578,Z7492,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,(R (R Z4783 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2018,Z5667,Z2018,Z2018⟩,⟨(R u117 Z2845 117),Z6809,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4172,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,(R (R Z4869 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z7053,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4365 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1530 96),Z5192,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2403,Z6238,Z2403,Z2403⟩,⟨Z3352,Z7262,Z3352,Z3352⟩⟩,⟨⟨Z970,Z4602,Z970,Z970⟩,⟨Z1788,(R Z5396 u109 109),Z1788,Z1788⟩,⟨Z2668,Z6493,Z2668,Z2668⟩,⟨Z3632,Z7536,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R Z7659 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z4683 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z5457 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6584,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3988 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R Z5727 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z6903,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4242,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1364,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1364,Z1364⟩,⟨Z2254,Z6058,Z2254,Z2254⟩,⟨(R Z3099 u128 128),Z7119,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z730 15),Z4474,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1581 96),(R Z5227 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2433,Z6310,Z2433,Z2433⟩,⟨Z3470,Z7343,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R (R Z7747 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4751 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R (R Z5498 u91 91) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,(R (R (R Z4020 u14 14) u78 78) u109 109),Z304,Z304⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z4825 u14 14) u78 78),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u46 Z2154 46),Z5772,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2945 121),Z6935,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4291 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),Z5074,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2284,Z6130,Z2284,Z2284⟩,⟨Z3202,Z7179,Z3202,Z3202⟩⟩,⟨⟨Z864,Z4526,Z864,Z864⟩,⟨(R (R u96 Z1654 96) u128 128),Z5283,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u104 Z2489 104),Z6368,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,Z7434,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3839,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1115,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1115,Z1115⟩,⟨(R Z1998 u40 40),Z5557,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2817 53),Z6761,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4124,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1296,(R (R Z4856 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2196,(R (R Z5826 u109 109) u114 114),Z2196,Z2196⟩,⟨(R u121 Z2979 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,(R Z4330 u91 91),Z599,Z599⟩,⟨Z1496,Z5112,Z1496,Z1496⟩,⟨(R u46 Z2351 46),Z6194,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3261 u128 128),Z7217,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z926,Z4579,Z926,Z926⟩,⟨Z1736,Z5331,Z1736,Z1736⟩,⟨Z2635,(R (R Z6446 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3583,(R (R Z7500 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R (R Z4788 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u104 Z2058 104),(R Z5680 u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6829,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4186,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,(R (R Z4874 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2228,Z5978,Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z7071,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4374,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1537 96),Z5199,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2407,Z6254,Z2407,Z2407⟩,⟨Z3359,(R (R Z7277 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z980 4),(R Z4622 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,(R Z5407 u114 114),Z1799,Z1799⟩,⟨Z2680,Z6501,Z2680,Z2680⟩,⟨Z3642,Z7576,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z7686 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),(R Z4692 u114 114),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1860 68),(R Z5471 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3996 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1182,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5737,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2933 121),Z6909,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,Z4250,Z517,Z517⟩,⟨Z1398,(R (R Z4901 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2268,Z6082,Z2268,Z2268⟩,⟨(R Z3103 u128 128),Z7134,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4486,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5233,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6330,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3495,(R (R Z7361 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3791,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R (R Z4756 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1931,(R Z5507 u91 91),Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4024 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1235,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1235,Z1235⟩,⟨Z2177,(R (R Z5790 u109 109) u114 114),Z2177,Z2177⟩,⟨(R u57 Z2949 57),Z6943,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4302,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R Z5082 u114 114),Z1469,Z1469⟩,⟨Z2290,Z6158,Z2290,Z2290⟩,⟨(R (R Z3208 u110 110) u128 128),Z7190,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z885,Z4554,Z885,Z885⟩,⟨(R (R u96 Z1658 96) u128 128),Z5296,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6398 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3563,(R (R Z7452 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3858,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1124,(R (R Z4774 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u104 Z2005 104),Z5570,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2821 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4142,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1305,Z1305⟩,⟨Z2210,(R Z5836 u109 109),Z2210,Z2210⟩,⟨(R u57 Z3000 57),(R (R Z7008 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4342 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1500,Z5145,Z1500,Z1500⟩,⟨(R u46 Z2359 46),Z6221,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3323,(R (R Z7226 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z940,Z4584,Z940,Z940⟩,⟨(R Z1761 u114 114),Z5338,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2649,Z6458,Z2649,Z2649⟩,⟨Z3591,(R (R Z7511 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R (R Z4792 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5691,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u120 Z2898 120),(R (R Z6855 u64 64) u128 128),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z440,(R Z4196 u91 91),Z440,Z440⟩,⟨Z1337,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1337,Z1337⟩,⟨Z2234,Z6002,Z2234,Z2234⟩,⟨Z3052,Z7083,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z716 15),(R Z4390 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1551 u78 78),Z5207,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2411 15),Z6273,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z987 4),(R Z4638 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5421 u91 91),Z1815,Z1815⟩,⟨(R u120 Z2698 120),Z6524,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3683,(R (R Z7587 u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R (R Z7604 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),Z4654,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5443 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2710 120),Z6534,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3915 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R (R Z4798 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5715,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z2917 57),Z6886,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z469,Z4212,Z469,Z469⟩,⟨Z1346,(R (R Z4884 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R Z3075 u64 64),Z7098,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4404,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1567 15),(R (R Z5214 u91 91) u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2416 15),(R (R Z6289 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3415,Z7299,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7696 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z4708,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),(R Z5480 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4010 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1211,(R (R Z4817 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨(R u121 Z2938 121),Z6923,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4270,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),Z5059,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,(R (R Z6100 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7150,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4502,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1638 96),Z5266,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 Z2455 46),(R (R Z6348 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3530,(R (R Z7397 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R (R Z7826 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R Z4761 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u104 Z1962 104),Z5532,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2763 53),Z6718,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4038 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z4848 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u110 110),Z5801,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2954 57),Z6951,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4310,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1475,(R Z5095 u91 91),Z1475,Z1475⟩,⟨(R u46 Z2299 46),Z6174,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3234 u64 64),Z7199,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z911,Z4564,Z911,Z911⟩,⟨(R u65 Z1698 65),(R Z5317 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,⟨Z3574,(R (R Z7487 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R (R Z4779 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u104 Z2012 104),(R Z5664 u109 109),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6798,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z387,Z4162,Z387,Z387⟩,⟨Z1316,(R (R Z4866 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2219,(R Z5856 u114 114),Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4358 u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5181 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 (R Z2371 u14 14) 46),(R (R Z6230 u64 64) u128 128),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨Z3339,Z7254,Z3339,Z3339⟩⟩,⟨⟨(R Z967 u91 91),(R Z4598 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1773,(R Z5390 u109 109),Z1773,Z1773⟩,⟨Z2662,Z6486,Z2662,Z2662⟩,⟨Z3601,Z7522,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7633,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z4674 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R Z5453 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3980 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1175,Z1175⟩,⟨Z2083,Z5723,Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4230 u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1353,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1353,Z1353⟩,⟨Z2243,Z6046,Z2243,Z2243⟩,⟨Z3093,Z7108,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z725 15),Z4418,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1571,Z5224,Z1571,Z1571⟩,⟨(R u15 Z2420 15),Z6298,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3422,(R (R Z7331 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3778,(R (R Z7731 u64 64) u128 128),Z35⟩,⟨(R u117 Z1062 117),Z4728,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R (R Z5488 u91 91) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4017 u14 14) u78 78) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z4821 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u46 Z2147 46),(R Z5766 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2942 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4282 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1433 96),Z5070,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2280,Z6114,Z2280,Z2280⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7176,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4510,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1646 96),(R Z5271 u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6362,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3539,(R (R Z7422 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R Z4766 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1977,Z5544,Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6748,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4046 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R (R Z4852 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,(R Z5821 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2975 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4316 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z5106,Z1485,Z1485⟩,⟨Z2321,Z6186,Z2321,Z2321⟩,⟨(R Z3258 u128 128),Z7205,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z916 u114 114),Z4570,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1726,(R Z5326 u91 91),Z1726,Z1726⟩,⟨Z2613,Z6430,Z2613,Z2613⟩,⟨Z3579,Z7493,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1146,Z1146⟩,⟨Z2021,Z5669,Z2021,Z2021⟩,⟨(R u117 Z2846 117),Z6810,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4178,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1326,Z1326⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z7065,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4366 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1531,Z5194,Z1531,Z1531⟩,⟨Z2404,Z6242,Z2404,Z2404⟩,⟨Z3353,(R (R Z7264 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z973 4),Z4610,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5398,Z1789,Z1789⟩,⟨Z2669,Z6494,Z2669,Z2669⟩,⟨Z3633,(R (R Z7538 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R (R Z7666 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1023,(R Z4686 u114 114),Z1023,Z1023⟩,⟨(R u68 Z1854 68),(R Z5462 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6590,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1179,Z1179⟩,⟨(R u57 Z2097 57),(R Z5730 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2930 121),Z6906,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,Z4244,Z493,Z493⟩,⟨Z1367,(R (R Z4895 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2264,Z6062,Z2264,Z2264⟩,⟨(R Z3100 u128 128),Z7120,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4478,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1583 96),Z5228,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2435,Z6316,Z2435,Z2435⟩,⟨Z3471,(R (R Z7352 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4752 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u109 109),(R Z5501 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2751 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z310,(R (R Z4021 u14 14) u78 78),Z310,Z310⟩,⟨(R u120 Z1224 120),(R (R Z4838 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2164,(R Z5777 u114 114),Z2164,Z2164⟩,⟨Z2946,Z6936,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),(R Z4292 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),Z5077,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,Z6134,Z2285,Z2285⟩,⟨(R (R Z3205 u110 110) u128 128),Z7180,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z869,(R Z4530 u114 114),Z869,Z869⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5285 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u104 Z2498 104),Z6374,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3547,(R (R Z7443 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,(R (R Z4770 u14 14) u78 78),Z1116,Z1116⟩,⟨(R Z2001 u40 40),(R Z5559 u109 109),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2818 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4126,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R (R Z4857 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2198,(R (R Z5827 u109 109) u114 114),Z2198,Z2198⟩,⟨(R u121 Z2982 121),Z6998,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4334 u91 91),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1497,Z5113,Z1497,Z1497⟩,⟨(R u46 Z2353 46),Z6206,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3263,Z7218,Z3263,Z3263⟩⟩,⟨⟨Z928,Z4580,Z928,Z928⟩,⟨Z1738,(R Z5332 u109 109),Z1738,Z1738⟩,⟨Z2639,(R (R Z6448 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3585,Z7501,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1154,(R (R Z4789 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z5681 u109 109) u114 114),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u120 Z2892 120),(R (R Z6838 u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4188,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,(R (R Z4875 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2230,Z5982,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z7079,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4378,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1539 96),(R Z5200 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u15 Z2408 15),Z6258,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3372,(R (R Z7286 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z982 4),(R Z4624 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,Z5410,Z1808,Z1808⟩,⟨Z2681,Z6508,Z2681,Z2681⟩,⟨Z3644,(R (R Z7577 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7687 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),Z4700,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5472 u91 91),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2738 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4002 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1203 u32 32),(R (R (R Z4812 u14 14) u78 78) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2117 121),Z5745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2934 121),Z6914,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4252,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1404,(R (R Z4902 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2269,Z6090,Z2269,Z2269⟩,⟨(R Z3104 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4490 u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1633 96),Z5234,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6338,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3498,Z7367,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3792,Z7788,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R (R Z4757 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u46 Z1933 46),(R Z5508 u91 91),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2759 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z330,(R (R (R Z4026 u14 14) u78 78) u114 114),Z330,Z330⟩,⟨(R u57 Z1239 57),(R (R Z4842 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2178,(R Z5791 u109 109),Z2178,Z2178⟩,⟨(R u57 Z2950 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4303,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,Z5087,Z1470,Z1470⟩,⟨Z2291,Z6162,Z2291,Z2291⟩,⟨(R Z3209 u110 110),Z7191,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z887,Z4556,Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5302 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6400 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3566,Z7456,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R (R Z4775 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u104 Z2007 104),(R Z5575 u114 114),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2822 53),Z6779,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4146,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1310,(R (R Z4861 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2212,(R Z5837 u109 109),Z2212,Z2212⟩,⟨(R u57 Z3001 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4343 u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1505,Z5146,Z1505,Z1505⟩,⟨(R u46 Z2360 46),Z6222,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3327,Z7235,Z3327,Z3327⟩⟩,⟨⟨Z947,Z4586,Z947,Z947⟩,⟨(R Z1762 u114 114),Z5339,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2658,Z6468,Z2658,Z2658⟩,⟨Z3593,Z7512,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1160,Z1160⟩,⟨(R u104 Z2065 104),(R Z5696 u114 114),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z6868 u64 64) u128 128),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R Z461 u14 14),Z4198,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1338,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1338,Z1338⟩,⟨Z2235,Z6018,Z2235,Z2235⟩,⟨Z3068,Z7085,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z717 15),Z4394,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1553,(R Z5208 u91 91),Z1553,Z1553⟩,⟨Z2412,Z6274,Z2412,Z2412⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z989 4),(R Z4642 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R (R Z5423 u91 91) u109 109),Z1816,Z1816⟩,⟨(R u120 Z2699 120),Z6526,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3684,Z7588,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R (R Z7626 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),Z4662,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R (R Z5446 u91 91) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u114 114),Z6542,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3935,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1169,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1169,Z1169⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5717 u109 109),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2918 57),Z6887,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z476,Z4214,Z476,Z476⟩,⟨Z1347,(R (R Z4886 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨Z3076,Z7099,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z722 15),Z4410,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1568,(R Z5215 u91 91),Z1568,Z1568⟩,⟨(R u15 Z2417 15),(R (R Z6290 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3417,Z7304,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7702,(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z4722,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),(R (R Z5481 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),Z6642,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4011 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u120 Z1212 120),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2140,(R Z5761 u109 109),Z2140,Z2140⟩,⟨(R u121 Z2939 121),Z6924,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,Z4274,Z546,Z546⟩,⟨(R Z1420 u32 32),Z5062,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,Z6102,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7171 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4504,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1640 96),Z5268,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u46 Z2458 46),Z6350,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3531,Z7398,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R (R Z7831 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1098,Z1098⟩,⟨(R u104 Z1963 104),Z5539,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6721,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4040 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z4849 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,(R Z5802 u114 114),Z2186,Z2186⟩,⟨(R u57 Z2955 57),Z6952,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4311,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R Z5100 u91 91),Z1476,Z1476⟩,⟨(R u46 Z2302 46),Z6178,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3235 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4566 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z5319 u91 91) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6418,Z2581,Z2581⟩,⟨Z3575,(R (R Z7488 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,(R (R Z4781 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u104 Z2013 104),Z5665,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2843 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4166 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R (R Z4867 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R u57 Z3012 57),Z7040,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4362 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1527 96),Z5185,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2401,(R (R Z6232 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3341,(R (R Z7256 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z968 u91 91),(R Z4599 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1782,(R Z5392 u109 109),Z1782,Z1782⟩,⟨Z2665,(R (R Z6490 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3613,Z7523,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R (R Z7642 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R Z4676 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z5454 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3982 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z5724,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z6901,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z490,(R Z4232 u114 114),Z490,Z490⟩,⟨Z1358,(R (R (R Z4891 u14 14) u78 78) u114 114),Z1358,Z1358⟩,⟨Z2245,Z6050,Z2245,Z2245⟩,⟨Z3094,(R (R Z7117 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z728 15),Z4420,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u15 Z1572 15),Z5225,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2421 15),Z6302,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3462,Z7340,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,Z7738,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z4730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z5492 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z6678,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,(R (R (R Z4018 u14 14) u78 78) u109 109),Z281,Z281⟩,⟨(R u120 Z1221 120),(R (R Z4823 u14 14) u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u46 Z2149 46),(R Z5768 u114 114),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2943 121),Z6932,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4286,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1435,Z5071,Z1435,Z1435⟩,⟨Z2281,Z6118,Z2281,Z2281⟩,⟨Z3158,Z7177,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z854 65),Z4520,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1649 96),Z5275,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u104 Z2485 104),Z6364,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3540,Z7431,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z4767 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1990,Z5549,Z1990,Z1990⟩,⟨(R u117 Z2788 117),Z6749,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4048 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1288,Z1288⟩,⟨Z2193,(R Z5822 u109 109),Z2193,Z2193⟩,⟨(R u121 Z2976 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,(R Z5107 u109 109),Z1487,Z1487⟩,⟨(R u46 Z2349 46),Z6188,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3259 u128 128),(R (R Z7214 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z917,Z4572,Z917,Z917⟩,⟨Z1729,Z5329,Z1729,Z1729⟩,⟨Z2623,Z6440,Z2623,Z2623⟩,⟨Z3581,Z7494,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1150,(R (R Z4785 u14 14) u78 78),Z1150,Z1150⟩,⟨Z2023,Z5670,Z2023,Z2023⟩,⟨(R u117 Z2847 117),Z6816,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4182,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R (R Z4871 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2225,Z5970,Z2225,Z2225⟩,⟨(R u121 Z3026 121),(R (R Z7067 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4367 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1533,Z5197,Z1533,Z1533⟩,⟨(R u15 Z2405 15),Z6246,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3355,(R (R Z7271 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z976 4),Z4614,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,(R Z5403 u114 114),Z1790,Z1790⟩,⟨Z2670,Z6498,Z2670,Z2670⟩,⟨Z3637,(R (R Z7565 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7672 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R Z4688 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5463 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2735 53),Z6592,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1180,Z1180⟩,⟨(R u57 Z2100 57),(R Z5731 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),Z6907,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z505 15),Z4246,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1394,(R (R Z4896 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2266,Z6074,Z2266,Z2266⟩,⟨(R Z3101 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z758,Z4480,Z758,Z758⟩,⟨(R u96 Z1588 96),(R Z5229 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2444,Z6318,Z2444,Z2444⟩,⟨Z3472,Z7353,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R (R Z7762 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1070,Z1070⟩,⟨Z1924,(R Z5502 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2752 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z323,(R (R Z4022 u14 14) u78 78),Z323,Z323⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z4839 u14 14) u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2166,Z5781,Z2166,Z2166⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4294,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1444 u91 91),(R Z5080 u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,Z6142,Z2287,Z2287⟩,⟨(R Z3206 u128 128),Z7185,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z879,Z4543,Z879,Z879⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5287 u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6390,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3548,Z7444,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,(R (R Z4772 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2003,(R Z5563 u109 109),Z2003,Z2003⟩,⟨(R u53 Z2819 53),Z6764,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4130 u91 91),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1300,(R (R Z4858 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2202,(R Z5830 u109 109),Z2202,Z2202⟩,⟨(R Z2998 u114 114),(R (R Z7000 u64 64) u128 128),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4338 u91 91) u109 109),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1498,Z5114,Z1498,Z1498⟩,⟨(R u46 Z2354 46),Z6208,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3317,Z7222,Z3317,Z3317⟩⟩,⟨⟨Z935,Z4582,Z935,Z935⟩,⟨Z1743,Z5333,Z1743,Z1743⟩,⟨Z2645,Z6450,Z2645,Z2645⟩,⟨Z3586,Z7502,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1155,(R (R Z4790 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u104 Z2061 104),(R Z5685 u109 109),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z6847 u64 64) u128 128),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4190,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1335,Z1335⟩,⟨Z2232,Z5986,Z2232,Z2232⟩,⟨(R u121 Z3037 121),(R (R Z7081 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4382,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1541 96),Z5203,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2409,Z6260,Z2409,Z2409⟩,⟨Z3373,(R (R Z7291 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4626 u109 109) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z5411,Z1813,Z1813⟩,⟨(R Z2691 u56 56),Z6514,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3645,Z7578,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7688,(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),Z4702,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5473 u91 91) u109 109),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2739 117),Z6602,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4004 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4814 u14 14) u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2119 121),Z5750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2935 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4254 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1409,(R (R Z4903 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2271,Z6092,Z2271,Z2271⟩,⟨Z3105,Z7142,Z3105,Z3105⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4492 u114 114),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1634 96),(R Z5250 u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6340,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3501,(R (R Z7369 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R Z7790 u64 64) u128 128),Z88⟩,⟨Z1088,(R (R Z4758 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u46 Z1942 46),(R Z5524 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2760 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4028 u14 14) u78 78) u114 114),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z4844 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2182,(R Z5794 u109 109),Z2182,Z2182⟩,⟨(R u57 Z2951 57),Z6946,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4306,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,(R Z5091 u91 91),Z1471,Z1471⟩,⟨Z2292,(R (R Z6166 u64 64) u128 128),Z2292,Z2292⟩,⟨Z3211,Z7192,Z3211,Z3211⟩⟩,⟨⟨Z888,(R Z4558 u109 109),Z888,Z888⟩,⟨(R u1 Z1668 1),Z5305,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,Z7458,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1126,Z1126⟩,⟨(R u104 Z2008 104),Z5585,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6790,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4150,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1311,Z1311⟩,⟨Z2214,(R Z5841 u114 114),Z2214,Z2214⟩,⟨(R u57 Z3002 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4346 u91 91) u114 114),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1507,Z5155,Z1507,Z1507⟩,⟨(R u46 Z2362 46),Z6224,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3331,(R (R Z7237 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z950,(R Z4590 u109 109),Z950,Z950⟩,⟨(R Z1763 u114 114),Z5371,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2659,Z6474,Z2659,Z2659⟩,⟨Z3594,Z7513,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R (R Z4794 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5708,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z6877 u64 64) u128 128),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R Z462 u14 14),Z4200,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1339,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1339,Z1339⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨Z3072,Z7086,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z718 15),(R Z4398 u114 114),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1564,(R Z5211 u91 91),Z1564,Z1564⟩,⟨Z2413,Z6282,Z2413,Z2413⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z990 4),(R Z4644 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R (R Z5425 u91 91) u114 114),Z1817,Z1817⟩,⟨Z2700,(R (R Z6529 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3686,Z7589,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R (R Z7631 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z4666,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R Z5447 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z6562,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3963,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1172,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1172,Z1172⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5718,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z2920 57),Z6888,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z482,Z4216,Z482,Z482⟩,⟨Z1349,(R (R Z4887 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨Z3087,(R (R Z7106 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z723 15),Z4414,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1569 15),(R Z5220 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2418,(R (R Z6292 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3418,(R (R Z7306 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R (R Z7704 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z4726,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),(R (R Z5483 u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6646,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,(R (R Z4012 u14 14) u78 78),Z277,Z277⟩,⟨(R u96 Z1213 96),(R (R Z4819 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u46 Z2141 46),(R (R Z5762 u109 109) u114 114),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2940 121),Z6925,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4275,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1431 96),Z5063,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2278,Z6106,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7173,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4506,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1643 96),(R Z5269 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2461,Z6354,Z2461,Z2461⟩,⟨Z3534,Z7400,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R (R Z7847 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R Z4763 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u104 Z1966 104),Z5540,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z6730 u64 64) u128 128),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4042 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R Z4850 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2187 u110 110),Z5816,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2956 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4312,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R Z5101 u91 91),Z1481,Z1481⟩,⟨(R u46 Z2304 46),Z6182,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3237,Z7202,Z3237,Z3237⟩⟩,⟨⟨(R Z914 u114 114),(R Z4567 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1706,(R Z5320 u91 91),Z1706,Z1706⟩,⟨Z2582,Z6422,Z2582,Z2582⟩,⟨Z3577,Z7491,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R (R Z4782 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2014,(R Z5666 u114 114),Z2014,Z2014⟩,⟨(R u117 Z2844 117),Z6808,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4170,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1319,Z1319⟩,⟨Z2221,Z5958,Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4364 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1528 96),Z5186,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2402,Z6236,Z2402,Z2402⟩,⟨Z3351,Z7260,Z3351,Z3351⟩⟩,⟨⟨(R Z969 u91 91),(R Z4600 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1787,(R Z5395 u109 109),Z1787,Z1787⟩,⟨Z2666,(R (R Z6492 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3620,(R (R Z7530 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R (R Z7651 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4682 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5456 u91 91) u109 109),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2729 53),Z6582,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3986 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z5725 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z6902,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4234,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1363,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1363,Z1363⟩,⟨Z2248,Z6052,Z2248,Z2248⟩,⟨Z3098,Z7118,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z729 15),Z4470,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1573 15),Z5226,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2432,Z6306,Z2432,Z2432⟩,⟨Z3465,(R (R Z7342 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3783,(R (R Z7740 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z4732,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R Z5493 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z6682,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1222 96),(R (R Z4824 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2151,Z5769,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6933,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4290 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1436,Z5072,Z1436,Z1436⟩,⟨Z2282,Z6126,Z2282,Z2282⟩,⟨(R Z3180 u64 64),Z7178,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z859,(R Z4522 u109 109),Z859,Z859⟩,⟨(R u96 Z1653 96),(R Z5277 u109 109),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2487,Z6366,Z2487,Z2487⟩,⟨Z3543,(R (R Z7433 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1114,(R (R Z4768 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1995,(R Z5553 u114 114),Z1995,Z1995⟩,⟨(R u117 Z2789 117),Z6751,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4122,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1293,(R (R Z4854 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2194,(R (R Z5823 u109 109) u114 114),Z2194,Z2194⟩,⟨(R u121 Z2978 121),Z6982,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z595,(R Z4326 u91 91),Z595,Z595⟩,⟨Z1495,(R Z5109 u114 114),Z1495,Z1495⟩,⟨(R u46 Z2350 46),Z6190,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3260 u128 128),Z7215,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z924,Z4578,Z924,Z924⟩,⟨Z1734,Z5330,Z1734,Z1734⟩,⟨Z2634,Z6442,Z2634,Z2634⟩,⟨Z3582,Z7499,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,(R (R Z4787 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2029,(R Z5672 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2848 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4184,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,(R (R Z4873 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2226,Z5974,Z2226,Z2226⟩,⟨(R u121 Z3027 121),Z7069,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4368 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1535,Z5198,Z1535,Z1535⟩,⟨Z2406,Z6250,Z2406,Z2406⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z978 4),Z4620,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1797,(R Z5406 u114 114),Z1797,Z1797⟩,⟨Z2675,Z6500,Z2675,Z2675⟩,⟨Z3641,Z7569,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7681 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R Z4690 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6594,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,(R (R Z3994 u14 14) u78 78),Z225,Z225⟩,⟨Z1181,(R (R (R Z4810 u14 14) u78 78) u91 91),Z1181,Z1181⟩,⟨(R u57 Z2102 57),Z5736,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z6908,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4248,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1396,(R (R Z4897 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2267,Z6076,Z2267,Z2267⟩,⟨Z3102,Z7128,Z3102,Z3102⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4482 u109 109),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,Z5232,Z1594,Z1594⟩,⟨(R Z2448 u109 109),Z6322,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3493,Z7359,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R (R Z7767 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R (R Z4754 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u46 Z1929 46),(R Z5506 u91 91),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2753,Z6702,Z2753,Z2753⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4023 u14 14) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4840 u14 14) u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2176,(R Z5789 u109 109),Z2176,Z2176⟩,⟨(R u57 Z2948 57),Z6938,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4296,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z5081,Z1447,Z1447⟩,⟨Z2289,Z6150,Z2289,Z2289⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7187 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z882,Z4546,Z882,Z882⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5290 u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,Z7450,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1123,(R (R Z4773 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u104 Z2004 104),(R Z5564 u109 109),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2820 53),Z6776,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4134,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R Z4859 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2207,(R Z5835 u109 109),Z2207,Z2207⟩,⟨Z2999,Z7006,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z615 15),(R Z4341 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1499,Z5139,Z1499,Z1499⟩,⟨(R u46 Z2356 46),Z6214,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨Z938,Z4583,Z938,Z938⟩,⟨Z1749,(R Z5334 u114 114),Z1749,Z1749⟩,⟨Z2646,Z6454,Z2646,Z2646⟩,⟨Z3589,Z7504,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1156,Z1156⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5687 u114 114),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6853,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z436,(R Z4194 u91 91),Z436,Z436⟩,⟨Z1336,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z1336,Z1336⟩,⟨Z2233,Z5994,Z2233,Z2233⟩,⟨(R u121 Z3039 121),Z7082,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4386,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1544,Z5206,Z1544,Z1544⟩,⟨(R u15 Z2410 15),Z6266,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3375,(R (R Z7292 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4628 u109 109) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨(R u120 Z2697 120),Z6522,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3649,Z7579,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3749,Z7689,(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),Z4704,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),(R Z5474 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,(R (R Z4008 u14 14) u78 78),Z264,Z264⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4815 u14 14) u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2123 121),Z5752,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6917,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4258,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1410,Z5057,Z1410,Z1410⟩,⟨Z2273,Z6094,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z811,Z4494,Z811,Z811⟩,⟨(R u96 Z1635 96),Z5258,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6342,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3505,(R (R Z7391 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R (R Z7795 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R (R Z4759 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u104 Z1951 104),Z5525,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2761 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4030 u14 14) u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z4846 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u110 110),(R Z5795 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2952 57),Z6948,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4308,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,(R Z5093 u91 91),Z1472,Z1472⟩,⟨Z2293,(R (R Z6168 u64 64) u128 128),Z2293,Z2293⟩,⟨(R Z3232 u64 64),Z7193,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z895,(R Z4560 u109 109),Z895,Z895⟩,⟨(R u65 Z1689 65),Z5311,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R (R Z7460 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3861,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1127,(R (R Z4777 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u104 Z2009 104),Z5586,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6792 u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4154,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1312,(R (R Z4863 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2215,(R Z5842 u114 114),Z2215,Z2215⟩,⟨(R u57 Z3003 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4350 u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1509,(R Z5165 u109 109),Z1509,Z1509⟩,⟨(R u46 Z2365 46),Z6226,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3335,Z7238,Z3335,Z3335⟩⟩,⟨⟨(R Z964 u91 91),(R Z4592 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1764 u114 114),Z5372,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2660,Z6482,Z2660,Z2660⟩,⟨Z3595,Z7514,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,⟨Z1162,(R (R Z4796 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5709 u109 109),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z6882 u64 64) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z464,Z4206,Z464,Z464⟩,⟨Z1340,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1340,Z1340⟩,⟨Z2237,(R (R Z6026 u64 64) u128 128),Z2237,Z2237⟩,⟨(R Z3073 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4400 u114 114),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1565 15),(R Z5212 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2414 15),Z6284,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3412,Z7297,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z999 68),(R Z4650 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5429 u91 91),Z1818,Z1818⟩,⟨Z2701,(R (R Z6530 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3716,(R (R Z7596 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29354 ok29354)
