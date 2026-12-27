import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s41459 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326245) (lf 999920073890824218) (lf 90117)) (node (lf 8338730055520019054755) (lf 16912523388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 12483035194) (lf 15369609413) (lf 15369609413)) (node (lf 13282128667113555558440) (lf 140754334482524) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1384581) (lf 3514795) (lf 122059750637648) (lf 1384581)) (node (lf 11068532859376786292772) (lf 136347495432220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713566560397) (lf 138552827412566) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 1153029266142167052) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956877) (lf 86870344597534) (lf 999903583229427768) (lf 9731956877)) (node (lf 11879702701) (lf 126454441230366) (lf 11879702701) (lf 11879702701)) (node (lf 14832836819) (lf 140754333843470) (lf 14832836819) (lf 14832836819)) (node (lf 8121147479) (lf 1153049057485979662) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 136348368306228) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 9371864819434403758126) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555702301) (lf 1022425978204897318) (lf 53332555702301) (lf 53332555702301)) (node (lf 1720444884832141422) (lf 122056529330198) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597573) (lf 3375413) (lf 1044926383753330726) (lf 1597573)) (node (lf 10846892702916925472774) (lf 1135032459349426276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 13825065024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 7010429357724455305228) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3424627) (lf 7010555471708161441828) (lf 13624254603)) (node (lf 103915460010125) (lf 1026938369496236060) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 138553901154406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248886961) (lf 1153002877996924942) (lf 17248886961) (lf 17248886961))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 140750240579646) (lf 10403094675)) (node (lf 31339638464533) (lf 1116987273641361452) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854691524) (lf 138001326981142) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13872496543863466164312) (lf 882793497827508244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1279072873654468628) (lf 1035930177802911802) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356244527) (lf 102261024309300) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556802136) (lf 140754334122032) (lf 193520556802136) (lf 193520556802136)) (node (lf 17249067257) (lf 891816090379272214) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 565253) (lf 3440961) (lf 140749837697080) (lf 565253)) (node (lf 3825541157) (lf 86864908501020) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1144050653250650176) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 855771899526365196) (lf 2056363) (lf 2056363))) (node (node (lf 774698310208405636) (lf 3473789) (lf 1153018272770555942) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 1135033558256893980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 1022399588180606988) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 882793497424855054) (lf 2023669) (lf 2023669))) (node (node (lf 83572884127876) (lf 1144008872278605868) (lf 999907981678657598) (lf 83572884127876)) (node (lf 12013854871) (lf 9150548925446248644652) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881943) (lf 124806919094328) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956185273) (lf 8117396136133673811988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606352326799) (lf 136348368306240) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819226783) (lf 1117005965339246644) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132933) (lf 127558584074344) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 747685509408800794) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598023) (lf 3457359) (lf 1044939577892864062) (lf 598023)) (node (lf 3154485291) (lf 4295393308) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 9372062994310682837068) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 1153018271025725452) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911371) (lf 8926003228) (lf 1153029268558086192) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 837756396404949022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 140752723214348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 1153022669206519822) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 1116988374025961518) (lf 1153042464039993412) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1116988373152989230) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348809) (lf 1022408385884373028) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756268) (lf 999920073488171028) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191210140627843072142) (lf 1135020364721520718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161600707) (lf 1144040757645852724) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1022435875957178438) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277077) (lf 8117360110635189665818) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3260711) (lf 828752502127525924) (lf 155655)) (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 139650460008506) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 17181925598) (lf 15638257893) (lf 15638257893))) (node (node (lf 1646737) (lf 3457381) (lf 122060287508568) (lf 1646737)) (node (lf 97318390292645) (lf 1026932871938015260) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1144031961552781398) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927441) (lf 999913475881435148) (lf 16040927441) (lf 16040927441))) (node (node (lf 10805715085) (lf 10604306462) (lf 1153030368606601272) (lf 10805715085)) (node (lf 11879686289) (lf 9298185920734395400222) (lf 11879686289) (lf 11879686289)) (node (lf 14832787605) (lf 1130511268542185492) (lf 14832787605) (lf 14832787605)) (node (lf 17114800375) (lf 7010438369321756573716) (lf 17114800375) (lf 17114800375))) (node (node (lf 102815008776339) (lf 139646432870407) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 9298086850338686091310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244364) (lf 1044959919260631078) (lf 16913244364) (lf 16913244364)) (node (lf 141304358953183) (lf 999889287296352278) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597575) (lf 3277113) (lf 936845490254381104) (lf 1597575)) (node (lf 11745435815) (lf 1144039658738401380) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 1117010363385823296) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 720658413146783756) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 3408249) (lf 7969822192339821985828) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 15301640220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028331806735) (lf 139654889193596) (lf 61028331806735) (lf 61028331806735)) (node (lf 1153052362330144944) (lf 7305586271203111387150) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12013723795) (lf 918828887084204039) (lf 990900782289879110) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 837764095133827116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269451923604) (lf 124809469149206) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303956300009) (lf 122056529313812) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 17044242358287) (lf 1144016568860000314) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823350956079) (lf 6442975284) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859683) (lf 138003608961080) (lf 1859683) (lf 1859683)) (node (lf 3195139) (lf 122058408378390) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3178821) (lf 114361827065936) (lf 1613957)) (node (lf 7046897705) (lf 1116979577059786780) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 8486430127586663841868) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 122056529248268) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 3383707) (lf 999903582021468198) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1144052852273938460) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532684431) (lf 1022408384273760268) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 990879888481943566) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 837765197128482862) (lf 999920076306743358) (lf 10256777027746147745798)) (node (lf 855785096216887446) (lf 136350985551916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122609976631447) (lf 138001461280830) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812360888) (lf 990895282047385620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606218076311) (lf 963882479369502796) (lf 122606218076311) (lf 122606218076311)) (node (lf 1144019321196232862) (lf 1144031961552699444) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307497435301) (lf 1022431477373730878) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 855771900465889306) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598033) (lf 3260753) (lf 972885282389688388) (lf 598033)) (node (lf 11611234467) (lf 125351036878876) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688525) (lf 9150548944137946316878) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927759) (lf 1153022669072302092) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 1089564) (lf 1153035865627951152) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 9150422816960100646942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 124805308334094) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 999903580410855438) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 1144009971924451374) (lf 8560262142076933308496) (lf 5972893717)) (node (lf 136351858360472) (lf 102266258800686) (lf 136351858360472) (lf 136351858360472)) (node (lf 12691900403601495359512) (lf 1022421580024102948) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224719069) (lf 720660612841160726) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805821592) (lf 1026938371710943318) (lf 10805821592) (lf 10805821592)) (node (lf 42336097181763) (lf 102261024358458) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805189808295) (lf 140752723689542) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 855787293628678170) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 990882088713158692) (lf 286731)) (node (lf 125905692598437) (lf 126452897726560) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 9371972912422530613306) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915945) (lf 846754804666581004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767374980) (lf 3211625) (lf 1044956070567280732) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 963883575726948380) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 15435874400) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040730801) (lf 1153040261258608652) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027071633) (lf 1035914784774340638) (lf 1153040264211398712) (lf 14027071633)) (node (lf 3959840803) (lf 7895990184446622285868) (lf 3959840803) (lf 3959840803)) (node (lf 14832836757) (lf 138003608666132) (lf 14832836757) (lf 14832836757)) (node (lf 17114783975) (lf 6789095454835348815892) (lf 17114783975) (lf 17114783975))) (node (node (lf 102265185853586) (lf 918836587491065914) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100906021037) (lf 11677728814) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699514015) (lf 1022424879364341808) (lf 140202699514015) (lf 140202699514015)) (node (lf 140204310257855) (lf 1153012774138593302) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3391803) (lf 103366442352696) (lf 1335443)) (node (lf 15503581351) (lf 1144040758115811430) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 16643981376) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 720660612170072076) (lf 1941675) (lf 1941675))) (node (node (lf 42334217805837) (lf 3506553) (lf 140750106165284) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 17046683676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945547) (lf 1144050653250650208) (lf 122609573945547) (lf 122609573945547)) (node (lf 1153051262549885104) (lf 846761401870663694) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 7748434236364146507923) (lf 11543814188) (lf 990910677894529112) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 7896125292435443646508) (lf 12819308711) (lf 12819308711)) (node (lf 12618104419557713788998) (lf 124805308432410) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775325369) (lf 7231862348601457147924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521357615255) (lf 112155286831111) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 112156629106740) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 124807724630084) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 999906879482658838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3342661) (lf 127555966599272) (lf 581639)) (node (lf 15637749927) (lf 918828887084204060) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 13690994764) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 7231862344203410636812) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 8560118009296671146032) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 783713200071098398) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 1022421578413490188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 999889286759481358) (lf 2023603) (lf 2023603))) (node (node (lf 118208171548823) (lf 927837189676056622) (lf 999907982081310788) (lf 118208171548823)) (node (lf 1107989974287171734) (lf 9371972904725949218860) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804116066455) (lf 124809066578008) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854496202495295672) (lf 8117423157731438084116) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014031999119) (lf 1026932874152804428) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028280) (lf 16643981364) (lf 175926223028280) (lf 175926223028280)) (node (lf 8707908163813707907236) (lf 1022425980218163268) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211535) (lf 972865490777735194) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 140750643003460) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 12482723868) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 138552290541646) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 990895281510514700) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574514024582) (lf 125353386082332) (lf 1153042462697816112) (lf 7600842271574514024582)) (node (lf 35737416622125) (lf 86867861569566) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432081) (lf 1022424877082640398) (lf 14027432081) (lf 14027432081)) (node (lf 16712114405) (lf 1153029266276384782) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393367) (lf 113258623778868) (lf 999920078051573848) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 963865983540789294) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564384921) (lf 1022438072698765348) (lf 14564384921) (lf 14564384921)) (node (lf 141304224522429) (lf 747685509140365334) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1335331) (lf 1144031962022789206) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1044959922079203408) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 122058408411162) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 103365234393126) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1035953267547095140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 1026932871938015296) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016041) (lf 6051198665889813790732) (lf 16712016041) (lf 16712016041))) (node (node (lf 1812062219) (lf 3359083) (lf 140753058922600) (lf 1812062219)) (node (lf 130304007577765) (lf 1117005965339246620) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 136354743648356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919761) (lf 720657313769357326) (lf 17248919761) (lf 17248919761))) (node (node (lf 1543675923) (lf 1144001175226662919) (lf 972881985733853246) (lf 1543675923)) (node (lf 1466515) (lf 963864884029063212) (lf 1466515) (lf 1466515)) (node (lf 16443482309) (lf 1022407285433204758) (lf 16443482309) (lf 16443482309)) (node (lf 2023655) (lf 792721505279934484) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 102263507648570) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198956) (lf 1135002771931267118) (lf 138551150198956) (lf 138551150198956)) (node (lf 139652943691934) (lf 124809469362224) (lf 139652943691934) (lf 139652943691934)) (node (lf 9445881521099197104318) (lf 846777895082197014) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1089541) (lf 3522875) (lf 972878685319921720) (lf 1089541)) (node (lf 3288670247) (lf 1144050653250650119) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 126450683084864) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 738678309214519308) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017453136196747268) (lf 3375485) (lf 999917875538624548) (lf 81000834017453136196747268)) (node (lf 26941189316623) (lf 1035953265466703900) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 9372063008604333998182) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 792721504877281294) (lf 974899) (lf 974899))) (node (node (lf 10182728842672787832836) (lf 1026915279751708679) (lf 140752253845596) (lf 10182728842672787832836)) (node (lf 16577405095) (lf 113261241024556) (lf 16577405095) (lf 16577405095)) (node (lf 119311441748167) (lf 140752723329050) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 8117360107336654782484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88521357582479) (lf 8926265408) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 963883575726948404) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 124809335242844) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 999920073622388758) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3293511) (lf 936853186835775550) (lf 1630343)) (node (lf 12416589993) (lf 1135001672419213340) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1135019264605683788) (lf 13893214411) (lf 13893214411)) (node (lf 1941677) (lf 846767998806310924) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044522893318) (lf 86870478536732) (lf 122058408591408) (lf 81605370723245044522893318)) (node (lf 105015105904783) (lf 9371729702649489375262) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1022435872064864268) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 95663954444295) (lf 8560226106682844512324) (lf 14429642899)) (node (lf 35737953542169) (lf 95661807009838) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076770979996205891734) (lf 16846143648) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 8117459186528457113620) (lf 2072827) (lf 2072827))) (node (node (lf 7010483411371519295630) (lf 963883579015348302) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 126450683084852) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 124809469526084) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 140748227035162) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 3375457) (lf 1044943975939375174) (lf 1384583)) (node (lf 6862972516324592599178) (lf 117653516058652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 9372062995410194464846) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958063) (lf 8117423153333391573004) (lf 1958063) (lf 1958063))) (node (node (lf 5435957263) (lf 783713205641134110) (lf 990895284463304760) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 112160789856286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 124809469083662) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 999917874062229518) (lf 2007269) (lf 2007269))) (node (node (lf 14563877013) (lf 425991) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 1144009971319963694) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711884953) (lf 1022413883576811558) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 891800697216483350) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013838499) (lf 15301927012) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 117660227125306) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755017) (lf 140752723837016) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 8117459189826991996954) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 1153042461221421082) (lf 155653)) (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 126456320278586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 127558584352872) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646725) (lf 3375461) (lf 1044949473497514064) (lf 1646725)) (node (lf 11068532859376786292748) (lf 138546787123228) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793849485) (lf 139652339056726) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718383) (lf 8117459182130410602508) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 86870478815262) (lf 1153029269094957112) (lf 10805715087)) (node (lf 11879702697) (lf 136350046027806) (lf 11879702697) (lf 11879702697)) (node (lf 14564352197) (lf 124805308383252) (lf 14564352197) (lf 14564352197)) (node (lf 8523800679) (lf 720658413683654676) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 136347495333895) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 7896134300734210031662) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057693) (lf 1022431475763118118) (lf 68725987057693) (lf 68725987057693)) (node (lf 14093884496544902529086) (lf 1044923084547358742) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1138823) (lf 3424565) (lf 140748629737510) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1144039658134208517) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 113256140750912) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 7231790286609372577804) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3539315) (lf 8560081973902582349860) (lf 10403045515)) (node (lf 130304812884133) (lf 1035945568885194780) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 139653412798566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 720658413281001486) (lf 15638077617) (lf 15638077617))) (node (node (lf 12013707411) (lf 94566925991980) (lf 972885284268736580) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 1135001672419278892) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 990910679371776148) (lf 1022424877619511318) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13872496543863466164280) (lf 936836693356052500) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1279072873654468620) (lf 1116994971095728186) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35738356244511) (lf 112155286831156) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556802128) (lf 124807187726392) (lf 193520556802128) (lf 193520556802128)) (node (lf 17249050873) (lf 936852086653059094) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155205) (lf 3473729) (lf 104466222415934) (lf 1155205)) (node (lf 7046766629) (lf 837756396002066460) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1144052852273938496) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 882793497290637324) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3506557) (lf 7969822193439333613606) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 1144040757645852700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439694991) (lf 1022401787203895308) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056437) (lf 891800696679612430) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 1144008872412823596) (lf 999913479236878398) (lf 1237015)) (node (lf 12819161239) (lf 9371909854331165917228) (lf 12819161239) (lf 12819161239)) (node (lf 135804250415303) (lf 15235252384) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 855787293226024980) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 122608365609119) (lf 138547391594560) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325167) (lf 1144027563506122804) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 17181728956) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 792721505682587674) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598021) (lf 3178833) (lf 140750240350270) (lf 598021)) (node (lf 3959791659) (lf 112155286732828) (lf 3959791659) (lf 3959791659)) (node (lf 927853687049044106) (lf 117661569302606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484269) (lf 846777894411108364) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124955787) (lf 4295196679) (lf 999907980739133488) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 102265185058846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 1022398488803180558) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389599349) (lf 990895281644732430) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 1116988373152940039) (lf 999913479773749318) (lf 3825410071)) (node (lf 11511308769138242289688) (lf 1144009971319865390) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 66526963769431) (lf 1022413883442593828) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756252) (lf 1153042460818767892) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140077751713934) (lf 1144027563976278094) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14161633475) (lf 1144050653250650164) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 124809469542470) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293461) (lf 1153018271965249562) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286727) (lf 3309863) (lf 103365100175396) (lf 286727)) (node (lf 88255274378863047984037892) (lf 125353251864672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1035930175722487866) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 140753059471464) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1384601) (lf 3424615) (lf 1044953871544025176) (lf 1384601)) (node (lf 103915728511147) (lf 1035940071326973980) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960662733) (lf 9371972927815693402198) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040927409) (lf 1153035863212032012) (lf 16040927409) (lf 16040927409))) (node (node (lf 11879456909) (lf 1026907585385365534) (lf 1153035866164822072) (lf 11879456909)) (node (lf 797232803100295312) (lf 9371972897029367824414) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14161584277) (lf 1022425976996937748) (lf 14161584277) (lf 14161584277)) (node (lf 16712130791) (lf 999881590580625428) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008776331) (lf 139647037456436) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 117659421818926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699579599) (lf 140752723427366) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358953151) (lf 1153011674626949142) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1204363) (lf 3309881) (lf 990888685782925360) (lf 1204363)) (node (lf 15503532199) (lf 1117019160351539302) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 786496) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 6789077436038792790028) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 3424633) (lf 8560118002699601379364) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 15435874332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758551622) (lf 1035953265466703968) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1071986469257216176) (lf 999881590177972238) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14161207443) (lf 927836090164428844) (lf 140750777450566) (lf 14161207443)) (node (lf 11363716797751741415444) (lf 11543248940) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1098999269854576788) (lf 138003608682518) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303956299993) (lf 1044923084413141012) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 34636696870935) (lf 1144016568389681159) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823350956063) (lf 138546787123252) (lf 69823350956063) (lf 69823350956063)) (node (lf 827491) (lf 140752723574840) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 1044938477710147606) (lf 3260675) (lf 3260675)))) (node (node (node (lf 122887) (lf 3195205) (lf 118759873577048) (lf 122887)) (node (lf 11342766245) (lf 1144001175226662940) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 9150512914241415659596) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 1044923083876270092) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 3408255) (lf 1153029267886997542) (lf 1171471)) (node (lf 105015240155303) (lf 6862963501421172195358) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491791) (lf 1022413881831981068) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056439) (lf 122056529264654) (lf 2056439) (lf 2056439))) (node (node (lf 10256777031044749778950) (lf 95666437619758) (lf 1044957172092174398) (lf 10256777031044749778950)) (node (lf 1107989974287270054) (lf 138550008840236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 118211661586583) (lf 124807724400708) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 122058408362004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014032031887) (lf 13691297868) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356228145) (lf 786484) (lf 35738356228145) (lf 35738356228145)) (node (lf 134705543946405) (lf 124809469476926) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293453) (lf 882793498230161434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335897) (lf 3424599) (lf 990899680899203140) (lf 335897)) (node (lf 12550774955) (lf 126450682724380) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 9298122896727891165262) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 855787292689154060) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600770206283894702214) (lf 1105948) (lf 999917876343930928) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 9371783745845017919518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448521) (lf 1022408384407977998) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 1153025967741452302) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 102263507337268) (lf 999920077514702928) (lf 5973155865)) (node (lf 1531963) (lf 837765194645454894) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1022424878559035428) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304224719037) (lf 6789095455934860443670) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805821584) (lf 1035945570965700694) (lf 10805821584) (lf 10805821584)) (node (lf 55530236715075) (lf 1144016568389730362) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394310) (lf 1022435876628267088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 936852086921494554) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3359023) (lf 122056797847588) (lf 548875)) (node (lf 774711505958748292) (lf 138547525812320) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023060679) (lf 963882476215304256) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016101) (lf 8117206980551277395980) (lf 16712016101) (lf 16712016101))) (node (node (lf 1138699) (lf 3260777) (lf 140752253616220) (lf 1138699)) (node (lf 103915460059277) (lf 13825064988) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 16643981408) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248919785) (lf 999920072951300108) (lf 17248919785) (lf 17248919785))) (node (node (lf 14027202705) (lf 1134993976442454046) (lf 140752388030520) (lf 14027202705)) (node (lf 3959840787) (lf 95669054717996) (lf 3959840787) (lf 3959840787)) (node (lf 16443449541) (lf 1044959918052671508) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 846761402273316884) (lf 17114783959) (lf 17114783959))) (node (node (lf 102265185853578) (lf 963872583899070522) (lf 102265185853578) (lf 102265185853578)) (node (lf 12685099180) (lf 136351119769646) (lf 12685099180) (lf 12685099180)) (node (lf 139652943757518) (lf 1022425978875985968) (lf 139652943757518) (lf 139652943757518)) (node (lf 9445881521099734106334) (lf 846773497035620374) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3440955) (lf 855785095008075832) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 16912449600) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 6789095450437302304780) (lf 1958115) (lf 1958115))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 999903581887250468) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 125351037239324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 9298194966416557129828) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 8117261024846317568014) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 11543085063) (lf 140751985410136) (lf 1220629)) (node (lf 12819308695) (lf 112161729380396) (lf 12819308695) (lf 12819308695)) (node (lf 12618104419557713788950) (lf 1022424877887946778) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956283625) (lf 8117306064141126238228) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357615247) (lf 1089600) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 1026932871938015284) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859779) (lf 124807858847814) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 1153029266813255702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3162439) (lf 17181409440) (lf 1171591)) (node (lf 11879653541) (lf 963864884028997660) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 136353133035596) (lf 5302231115) (lf 5302231115)) (node (lf 1941733) (lf 8117306059743079727116) (lf 1941733) (lf 1941733))) (node (node (lf 81605370651179753903570950) (lf 3539327) (lf 1153022671488221232) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 6862972508620426952734) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297806) (lf 1022424876948422668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056419) (lf 1153011674090078222) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 963865986829303854) (lf 1153030369411907652) (lf 14429659287)) (node (lf 1107989973884518550) (lf 9371981911925203976236) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061571270) (lf 124809335013468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 999903580813508628) (lf 1024123) (lf 1024123))) (node (node (lf 122606218043535) (lf 1026932871938015239) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926223028272) (lf 16912449588) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003056068993060733092) (lf 1022431477776384068) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244303) (lf 990879889287249946) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1106053) (lf 3277145) (lf 936857584882286662) (lf 1106053)) (node (lf 11745452171) (lf 1026922976333217820) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468941) (lf 139651802185806) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958119) (lf 122058408296460) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 126452897726492) (lf 140752387964976) (lf 1187857)) (node (lf 35737416622121) (lf 1026907583170478110) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 1022425976594284558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040053) (lf 8560181040999756775438) (lf 2040053) (lf 2040053))) (node (node (lf 14563877015) (lf 113258757996596) (lf 1153042465382170712) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 11677466670) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762043081) (lf 124809469263908) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664395965) (lf 828750302433181718) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2617548835) (lf 1089632) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 7896134307331279798330) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 124809469689944) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391773) (lf 1044938477978583066) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 855775199403425830) (lf 1138821)) (node (lf 1026915284316102788) (lf 1035953267681312868) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023109831) (lf 1035940071326974016) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 6493920523659648335884) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 3457387) (lf 1153012775078117412) (lf 9597722763)) (node (lf 103915728511117) (lf 1135020364117164060) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 138553766936676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919729) (lf 846758103335731214) (lf 17248919729) (lf 17248919729))) (node (node (lf 1812111379) (lf 1144001175831429150) (lf 990896384243367998) (lf 1812111379)) (node (lf 12550824099) (lf 11543150636) (lf 12550824099) (lf 12550824099)) (node (lf 14832672917) (lf 1022408384944848918) (lf 14832672917) (lf 14832672917)) (node (lf 2023639) (lf 828750302298963988) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069845) (lf 102261024309255) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198956) (lf 1144009971320225838) (lf 138551150198956) (lf 138551150198956)) (node (lf 1144036915261587614) (lf 138003608895536) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9408965512754617893054) (lf 1153022669743390742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 106501) (lf 3350935) (lf 990893083829436472) (lf 106501)) (node (lf 3825541159) (lf 1144050653854679160) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 139646433230912) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 792721504743063564) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017453136398098436) (lf 3391869) (lf 6789194543922755797030) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 1117018059967332380) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945487) (lf 15235022971) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 828750301896310798) (lf 811059) (lf 811059))) (node (node (lf 10182836929063844724740) (lf 1035922481221517356) (lf 17181687996) (lf 10182836929063844724740)) (node (lf 16577405079) (lf 9150512896649229615148) (lf 16577405079) (lf 16577405079)) (node (lf 119311441748119) (lf 124805576917028) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238713) (lf 999895884231999508) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014166282391) (lf 9060483136) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911243935) (lf 13825065012) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 138003474776156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 1153042460952985622) (lf 3227913) (lf 3227913)))) (node (node (node (lf 139271) (lf 3342663) (lf 972881983854805054) (lf 139271)) (node (lf 15637815465) (lf 1144008871808172060) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1144026463994642508) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 846773496364531724) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938927759) (lf 94566925828124) (lf 140750106263600) (lf 96217938927759)) (node (lf 105015105872015) (lf 837756396002246686) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 124809469067276) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 999895883829346318) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 95666572099630) (lf 1153035866970128452) (lf 14429708439)) (node (lf 66524816023605) (lf 963865983540690990) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061472918) (lf 127558583844968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 999907978860085268) (lf 2089211) (lf 2089211))) (node (node (lf 8191075032088930599054) (lf 13825515598) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13356277955) (lf 138546787385396) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 846766900234190874) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3408225) (lf 140750777221190) (lf 1646727)) (node (lf 1417261) (lf 524316) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 14362083414) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 999903580276637708) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 86870344499230) (lf 122058408656952) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 113260301500446) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 138003608616974) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 1153040261392826382) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 125353251864628) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648939) (lf 7600977388355065577518) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117012018962432152) (lf 1022418281623388198) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445872513900345000124) (lf 936836693490270230) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 963872581281824826) (lf 15369543875) (lf 15369543875)) (node (lf 66527500754985) (lf 124809469722716) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 999907979262738458) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 140752387784730) (lf 548869)) (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 136351925076026) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 138004280361064) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1253521) (lf 3391845) (lf 140751448309840) (lf 1253521)) (node (lf 11068532857727317475340) (lf 139646432968732) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 1035945568885276758) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040714415) (lf 999907978323214348) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456911) (lf 10604290078) (lf 7969885253729721565240) (lf 11879456911)) (node (lf 11879702673) (lf 138549069316126) (lf 11879702673) (lf 11879702673)) (node (lf 14564352149) (lf 124807187431444) (lf 14564352149) (lf 14564352149)) (node (lf 8523800663) (lf 6789077440436839301140) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673631771) (lf 138547391594548) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 113261375242286) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 1022435873809694758) (lf 68725718491165) (lf 68725718491165)) (node (lf 1720444884832141374) (lf 140748227002390) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204359) (lf 3473717) (lf 103365905481776) (lf 1204359)) (node (lf 10847144904496058220550) (lf 1144039658604183652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 1144027563506122816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 999880490532110348) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3252619) (lf 1153018272636338212) (lf 11476787339)) (node (lf 130303739076749) (lf 1144031961552699420) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 138555109113976) (lf 1695823) (lf 1695823)) (node (lf 17248690353) (lf 6124994650483552600078) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161191059) (lf 94562295316487) (lf 1044942878306795588) (lf 14161191059)) (node (lf 11363716797751741530148) (lf 1144008871808237612) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1098999269854691476) (lf 1022425977131155478) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13872496543863466033208) (lf 972865490375082004) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1279072873654419468) (lf 1135009369605242938) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 69823350956091) (lf 117653516058676) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556769360) (lf 1022424879901212728) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304291885304) (lf 972880883672088598) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1220741) (lf 3522881) (lf 107764757299268) (lf 1220741)) (node (lf 3825606697) (lf 86865713807388) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 113263388508236) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 936836692819181580) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 8560118003799113007142) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 1135043453861691420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606491847) (lf 124805308317708) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007267) (lf 936836692953399310) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 95666437521454) (lf 999917877283455038) (lf 10256524826167014998022)) (node (lf 16577454231) (lf 11543511084) (lf 16577454231) (lf 16577454231)) (node (lf 119311441649815) (lf 16845865120) (lf 119311441649815) (lf 119311441649815)) (node (lf 136904835801273) (lf 936852086518841364) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87421577519247) (lf 139646903238720) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 14362001460) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 17181925564) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 828750302701617178) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204817) (lf 3211601) (lf 891820489096872004) (lf 204817)) (node (lf 3959808043) (lf 117653515960348) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 8412679181188222074958) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 8117396131735627300876) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198697611) (lf 113258757996572) (lf 1153030368069730352) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 837756398552432670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632368042000) (lf 1022399588314824718) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121131109) (lf 122058408312846) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893719) (lf 1135002772535476270) (lf 999920076843614278) (lf 5972893719)) (node (lf 16711622825) (lf 837765192497971246) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348761) (lf 1022418281489170468) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065690716) (lf 140752387735572) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88521290481808) (lf 1144027564110495822) (lf 88521290481808) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 963872580610555962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 138003609075782) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326229) (lf 846777895350632474) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 855774099891798052) (lf 548871)) (node (lf 88255274414891845003001860) (lf 125353386082400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1135009369001033786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 5460875833932270125068) (lf 16712016103) (lf 16712016103))) (node (node (lf 1646745) (lf 3457383) (lf 140751985180760) (lf 1646745)) (node (lf 97318390292621) (lf 1117004865827602460) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 9372062999808240975958) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248936145) (lf 8117540246923703418892) (lf 17248936145) (lf 17248936145))) (node (node (lf 14026940557) (lf 1035914784640122910) (lf 999917876880801848) (lf 14026940557)) (node (lf 1466419) (lf 9150620975343705309214) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 1022431474555158548) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 1153003977911222292) (lf 16712130775) (lf 16712130775))) (node (node (lf 837756402512576650) (lf 102263507386426) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224218816401005428890) (lf 8486466139891008454702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976598687) (lf 1022418282294476848) (lf 122609976598687) (lf 122609976598687)) (node (lf 141304358887647) (lf 846767999477399574) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335435) (lf 3326265) (lf 122057603153968) (lf 1335435)) (node (lf 11745419427) (lf 1135033558861054054) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 15301640256) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 846759202713157644) (lf 2056429) (lf 2056429))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 855787294299766820) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 16643981340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 1144039658134208608) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153052362329948336) (lf 1153003977508569102) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12013756563) (lf 963864887183458348) (lf 1044949475376562256) (lf 12013756563)) (node (lf 12819308723) (lf 1144008871808335916) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 1044959918186889238) (lf 1761367) (lf 1761367)) (node (lf 141303956299961) (lf 140748226986004) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 34636696870927) (lf 1144016568994218042) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 139646432968756) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 124807321976894) (lf 843875) (lf 843875)) (node (lf 3326211) (lf 140750106050582) (lf 3326211) (lf 3326211)))) (node (node (node (lf 188423) (lf 3227973) (lf 120958896832604) (lf 188423)) (node (lf 11879653543) (lf 837764092583575580) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 117661435084876) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 140748226920460) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863553039) (lf 3441023) (lf 999907980068044838) (lf 43433863553039)) (node (lf 97318524477583) (lf 94568603549726) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 1022418279878557708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 1044923084010487822) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 95666571837486) (lf 140752388079678) (lf 10256777031044682629126)) (node (lf 1107989974287270038) (lf 139649520484396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804653068487) (lf 124807858618438) (lf 135804653068487) (lf 135804653068487)) (node (lf 9187586568371679461560) (lf 1044938477575929876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 122606218076303) (lf 13691314252) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441187619047669808) (lf 15301640244) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9003074085041039229124) (lf 138003609010238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326221) (lf 891800697484918810) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598041) (lf 3178841) (lf 122058945331268) (lf 598041)) (node (lf 11611234443) (lf 102258876825628) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 13825212494) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 936852085981970444) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 125353251864604) (lf 1153040263674527792) (lf 7600842263877932630150)) (node (lf 1450033) (lf 918821190502973470) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1022413881966198798) (lf 14027448465) (lf 14027448465)) (node (lf 7852564533) (lf 7305793436785970806798) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 8926003252) (lf 1153042464845299792) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 9371783754641110941742) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564384969) (lf 1022425978070679588) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653533) (lf 846761402407534614) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521290481808) (lf 1035945571099918422) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530505183301) (lf 112162668904506) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 124809469624400) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 972880883940524058) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3408175) (lf 1044925284241702948) (lf 286739)) (node (lf 8412490009117514285188) (lf 139646903238752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 13690830912) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899561) (lf 1152999579327774732) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739467) (lf 3309929) (lf 127558248300648) (lf 1006739467)) (node (lf 103915728511141) (lf 1026933971449659420) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 16912449632) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709713) (lf 1153042460281896972) (lf 15906709713) (lf 15906709713))) (node (node (lf 7674638256168252850316) (lf 1134993976576671774) (lf 882809993186279486) (lf 7674638256168252850316)) (node (lf 1532083) (lf 94562295382060) (lf 1532083) (lf 1532083)) (node (lf 14564237461) (lf 140752723279892) (lf 14564237461) (lf 14564237461)) (node (lf 2089207) (lf 999883789603913748) (lf 2089207) (lf 2089207))) (node (node (lf 102264984453258) (lf 12483338298) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198956) (lf 138550143057966) (lf 138551150198956) (lf 138551150198956)) (node (lf 122609909481630) (lf 1022431476434206768) (lf 122609909481630) (lf 122609909481630)) (node (lf 9445881521099734106302) (lf 999895884366217238) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3473723) (lf 882806692772347960) (lf 1597603)) (node (lf 1384489) (lf 1135043454465704056) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 17046683712) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 846761401736445964) (lf 2056431) (lf 2056431))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 1153025969217847332) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 126450683084828) (lf 1433647) (lf 1433647)) (node (lf 122609573945543) (lf 9371981942711529554020) (lf 122609573945543) (lf 122609573945543)) (node (lf 958515) (lf 738678309348737038) (lf 958515) (lf 958515))) (node (node (lf 29139004465171) (lf 94566926254124) (lf 122060556173404) (lf 29139004465171)) (node (lf 16577454265) (lf 9371864818334892130348) (lf 16577454265) (lf 16577454265)) (node (lf 12618104419007622332438) (lf 1022431474957811738) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956283609) (lf 846767999343181844) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 105014166282395) (lf 524295) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 1035940071326974004) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 124808529936464) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 999907978994302998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3211591) (lf 882809991307231294) (lf 1237127)) (node (lf 12416524453) (lf 11543085084) (lf 12416524453) (lf 12416524453)) (node (lf 5167996995) (lf 138552156323916) (lf 5167996995) (lf 5167996995)) (node (lf 2072813) (lf 999889286625263628) (lf 2072813) (lf 2072813))) (node (node (lf 81605370723237347941498886) (lf 8925904903) (lf 855787295105073200) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 783713200876404766) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125265038) (lf 1022425976460066828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056403) (lf 999890386271125518) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 11678031918) (lf 7969930296323065118788) (lf 10671546515)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 138003474546780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 7305793440084505690132) (lf 1040507) (lf 1040507))) (node (node (lf 122608365592727) (lf 1035940073407561804) (lf 122608365592727) (lf 122608365592727)) (node (lf 175926222979120) (lf 17046683700) (lf 175926222979120) (lf 175926222979120)) (node (lf 9003074083391570215076) (lf 1022435875822960708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260687) (lf 122056529362970) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3342681) (lf 990900780410830918) (lf 1187975)) (node (lf 12550758563) (lf 1116994970222805020) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 1144027563506270286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2089199) (lf 1044938477039058956) (lf 2089199) (lf 2089199))) (node (node (lf 1140973581) (lf 136348502523932) (lf 1153049059767681072) (lf 1140973581)) (node (lf 35737416622097) (lf 1134993975837982750) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1153030365788028942) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 425989) (lf 1044957174105440348) (lf 10805780629)) (node (lf 105016045559987) (lf 95663954591790) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043033) (lf 1044959919126413348) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104127525053) (lf 103364831658006) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 1106016) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 113262180548666) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273498697) (lf 138003609223256) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490077) (lf 140750106083354) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 990883188224786470) (lf 1204357)) (node (lf 1368103) (lf 1117018060839911524) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1144026463994478656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 6789068428839538032652) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3285391) (lf 6789194542823244169252) (lf 10403029131)) (node (lf 130304812916909) (lf 1144027563506122780) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 139653278580836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906513073) (lf 8117234003248553295886) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812127763) (lf 783720902088310828) (lf 122058542907454) (lf 1812127763)) (node (lf 12550824083) (lf 94564442865708) (lf 12550824083) (lf 12550824083)) (node (lf 16443482261) (lf 1022413882503069718) (lf 16443482261) (lf 16443482261)) (node (lf 2039929) (lf 103364831641620) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 102263641866298) (lf 51129237069837) (lf 51129237069837)) (node (lf 16912982188) (lf 9371972905825460846638) (lf 16912982188) (lf 16912982188)) (node (lf 53332555800657) (lf 1044959919931719728) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304359002361) (lf 855787293360242710) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 172037) (lf 3375425) (lf 122058140024888) (lf 172037)) (node (lf 7046766631) (lf 1144052852743716988) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1144039658134208576) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 828750301762093068) (lf 1859755) (lf 1859755))) (node (node (lf 112711552835723) (lf 3416479) (lf 999895885439959078) (lf 112711552835723)) (node (lf 34637770711055) (lf 1135032458745249820) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 1022395190134030348) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 103364831592462) (lf 679987) (lf 679987))) (node (node (lf 10182836931263069331460) (lf 1116987274514333740) (lf 140753059151976) (lf 10182836931263069331460)) (node (lf 12819259559) (lf 9371873825534146887724) (lf 12819259559) (lf 12819259559)) (node (lf 122610110881991) (lf 124805711134758) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641107641) (lf 1153018271562596372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606352326807) (lf 125353251864640) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551866543) (lf 1026933971449659444) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 15235530940) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 1044957169407819798) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204807) (lf 3457357) (lf 990896382364319806) (lf 204807)) (node (lf 15637881001) (lf 927837185984806940) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 9371972922318135263308) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 8117360102938608271372) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124972175) (lf 9060122652) (lf 999903582692556848) (lf 113810124972175)) (node (lf 131403384938639) (lf 10603626526) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 138003608600588) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 1153018271159943182) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 1026916381478387758) (lf 8560262135479863541828) (lf 7895918115861830975622)) (node (lf 66524816023577) (lf 11677368366) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798001593970114710) (lf 17181728928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 8117504222524730900500) (lf 2056379) (lf 2056379))) (node (node (lf 8191210140627843104918) (lf 13825531982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 139646433230900) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 846767999745835034) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3440993) (lf 972891879459455056) (lf 1187973)) (node (lf 26941055082509) (lf 125351036977180) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 126458199326806) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 1153025967607234572) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 86870478716958) (lf 1044938479991849016) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 10603986974) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 1153042460416114702) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 125351036878855) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 7896125293534955274286) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 124807187578918) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 972865490509299734) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013854883) (lf 15436144742) (lf 12013854883) (lf 12013854883)) (node (lf 13758963909) (lf 9150548933142830039098) (lf 13758963909) (lf 13758963909)) (node (lf 66527500738601) (lf 1044959922884509788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260709) (lf 8117504225823265783834) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 747687708834709540) (lf 90119)) (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 138550948364346) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757233557544) (lf 17181728990) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1384593) (lf 3424613) (lf 990910676015480920) (lf 1384593)) (node (lf 11068532859376786243596) (lf 13690830876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323589) (lf 1135024762163822678) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936169) (lf 8117504218126684389388) (lf 17248936169) (lf 17248936169))) (node (node (lf 14026940559) (lf 10603446279) (lf 999907981276004408) (lf 14026940559)) (node (lf 11879686313) (lf 139648580960286) (lf 11879686313) (lf 11879686313)) (node (lf 14832787653) (lf 1022424877485293588) (lf 14832787653) (lf 14832787653)) (node (lf 7986798679) (lf 846759203250028564) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 139646903238708) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029098) (lf 8486430111093989425198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 138003608813606) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832075838) (lf 846766899965755414) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335431) (lf 3227961) (lf 855780696961564720) (lf 1335431)) (node (lf 10847144907794660253702) (lf 1144039658134208519) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 14362001472) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1153002877862707212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3375481) (lf 846777896021721124) (lf 13624270987)) (node (lf 130304812884109) (lf 786460) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 139654620758136) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362330144976) (lf 846759202847375374) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10403111059) (lf 918828890909671468) (lf 140750643232836) (lf 10403111059)) (node (lf 11363716797751741530132) (lf 102266124582956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098997070428668052) (lf 1022431474689376278) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496542763149099064) (lf 990879888884596756) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 1135009369739460666) (lf 1302559) (lf 1302559)) (node (lf 35738356146207) (lf 524340) (lf 35738356146207) (lf 35738356146207)) (node (lf 1585320401323098192) (lf 1022431476971077688) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162371) (lf 990895282181603350) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3547567) (lf 108864268927046) (lf 1351813)) (node (lf 7046832169) (lf 10603446300) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 927853679867445324) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 990879888347725836) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 3359103) (lf 140750106181670) (lf 918828891447050372)) (node (lf 97318524510375) (lf 1144050653250650140) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439662223) (lf 1022407284762116108) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 972865489972428814) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 95666571739182) (lf 1153040264614051902) (lf 84023517438318590189256710)) (node (lf 16577257623) (lf 125355869110316) (lf 16577257623) (lf 16577257623)) (node (lf 122609976631495) (lf 124807321747518) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360920) (lf 972880883537870868) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 105014032031895) (lf 139647037456448) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551768223) (lf 1117010363385823284) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108474179749) (lf 1022424880303865918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 103364831690778) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3244369) (lf 936856485370658884) (lf 335889)) (node (lf 11745468587) (lf 426012) (lf 11745468587) (lf 11745468587)) (node (lf 51132458688581) (lf 8486466157483194499150) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735143) (lf 999900281741705228) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198828687) (lf 117656804573212) (lf 999913478297354288) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 8412553054010376405022) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 1022401787338113038) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 140750105985038) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410069) (lf 1144009971790233646) (lf 140752388145222) (lf 3825410069)) (node (lf 16711622809) (lf 7896044228741662457902) (lf 16711622809) (lf 16711622809)) (node (lf 12691792317210438467608) (lf 124807187562532) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347548) (lf 1153049057888632852) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521290481808) (lf 14362386518) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 12482773050) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1044959921408114758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 8117396139432208695322) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 882795697656070180) (lf 155659)) (node (lf 125905692565667) (lf 126452763508832) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1144016568389992506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 720654015100207116) (lf 15638257833) (lf 15638257833))) (node (node (lf 1646761) (lf 3178857) (lf 122060555944028) (lf 1646761)) (node (lf 103915460059301) (lf 1144026463994478620) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 15301640288) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936113) (lf 999917873928011788) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879587985) (lf 1035914782559158279) (lf 8560262128882793775160) (lf 11879587985)) (node (lf 3959857203) (lf 9372062969021915398174) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 124809469132820) (lf 16443482329) (lf 16443482329)) (node (lf 2040055) (lf 720660612706942996) (lf 2040055) (lf 2040055))) (node (node (lf 86871821664394) (lf 102263641604154) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224227823600260169882) (lf 9371909855430677545006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699579551) (lf 124807187660848) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 999890386807996438) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597579) (lf 3359035) (lf 140749300826160) (lf 1597579)) (node (lf 15503515811) (lf 1135033558995271782) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 15435874368) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 999881590043754508) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3473785) (lf 122058408493092) (lf 1155085)) (node (lf 8707709976289488486540) (lf 16912449564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 1144040757645852768) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153052362061512880) (lf 720660612304289806) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14161240211) (lf 11543085061) (lf 140751448539216) (lf 14161240211)) (node (lf 12416606359) (lf 7600977387255553949740) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 140752723296278) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 846766899831537684) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696838159) (lf 112159112134720) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705583) (lf 13690830900) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 138001461510206) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 7305793441184017317910) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3293509) (lf 14899708064) (lf 319495)) (node (lf 12416524455) (lf 94562295316508) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 8486466156383682871372) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 846766899294666764) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 3473791) (lf 999913477626265638) (lf 43433863667727)) (node (lf 131403519221927) (lf 9371720695450234617886) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 124807187365900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023635) (lf 140748226936846) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 918829990421299246) (lf 1153049060707205182) (lf 10671562903)) (node (lf 1107986675349635222) (lf 1135001672419639340) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122609976533143) (lf 124808529707088) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302006923448) (lf 140750106034196) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122608365592731) (lf 112159246516300) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441187619047669808) (lf 15435874356) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9003074085041039229092) (lf 140752723623998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162383) (lf 936836693758705690) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3211609) (lf 1044942876427747396) (lf 598057)) (node (lf 11745452195) (lf 918836583665713180) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140365) (lf 136353267253326) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 972880883000999948) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574581174406) (lf 125351036682247) (lf 999920075367219248) (lf 7600842271574581174406)) (node (lf 26941189365801) (lf 10603724830) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432137) (lf 124807187382286) (lf 14027432137) (lf 14027432137)) (node (lf 16980582645) (lf 8560172033800502018062) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780631) (lf 112159112134708) (lf 140752388227152) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 927837185984954414) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885015) (lf 1022431475628900388) (lf 16711885015) (lf 16711885015)) (node (lf 141304224653501) (lf 738678309885607958) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805772432) (lf 1135024762768031830) (lf 10805772432) (lf 10805772432)) (node (lf 11953832472922519257092) (lf 918836585008037946) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 138003609157712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293463) (lf 990895282450038810) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 140748495519780) (lf 548883)) (node (lf 1026913085091496068) (lf 139646433230855) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486173379) (lf 112156629106752) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016073) (lf 720657313635139596) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812045835) (lf 3342697) (lf 17181687968) (lf 1812045835)) (node (lf 97318390243469) (lf 1035941170838618140) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 17046683744) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906709681) (lf 140752387670028) (lf 15906709681) (lf 15906709681))) (node (node (lf 1204243) (lf 1144001175697211422) (lf 936853188714823742) (lf 1204243)) (node (lf 1466531) (lf 918828887084269612) (lf 1466531) (lf 1466531)) (node (lf 16443449493) (lf 124805308399638) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 738678309751390228) (lf 16577781975) (lf 16577781975))) (node (node (lf 837756402512576650) (lf 12482723847) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16912982202) (lf 139649654702126) (lf 16912982202) (lf 16912982202)) (node (lf 139652943757470) (lf 1022435874480783408) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445881521099733975230) (lf 1153018271696814102) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 936849888300892216) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1144050653720461432) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 125351037239360) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 999883789067042828) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 999907979933827108) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 138546787385372) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 9372063007504822370404) (lf 131405666967751) (lf 131405666967751)) (node (lf 974947) (lf 747685508603494414) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 1026915281966759980) (lf 1044956072446328924) (lf 83417800140907063963435012)) (node (lf 12416508055) (lf 7896134299634698403884) (lf 12416508055) (lf 12416508055)) (node (lf 122610110882003) (lf 138003608715290) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303956283577) (lf 846773496901402644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 122606352326811) (lf 1105984) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 1144026463994478644) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 124809066807384) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 999913476552523798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3260743) (lf 891817190561988670) (lf 1368199)) (node (lf 15637749925) (lf 1035922479140667420) (lf 15637749925) (lf 15637749925)) (node (lf 5167996939) (lf 139651667968076) (lf 5167996939) (lf 5167996939)) (node (lf 1941709) (lf 1153011673955860492) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590043142) (lf 138547391594503) (lf 990895283926433840) (lf 81605370723245044590043142)) (node (lf 96218744414351) (lf 95668115193886) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 1022431474018287628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056371) (lf 1153012773601722382) (lf 2056371) (lf 2056371))) (node (node (lf 118208171532435) (lf 11678048302) (lf 999913479639531588) (lf 118208171532435)) (node (lf 35737953542185) (lf 837765192095268910) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 15235530912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 1153029266679037972) (lf 1007675) (lf 1007675))) (node (node (lf 122608365592719) (lf 1144026464464650316) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 125351037239348) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1022438074846249028) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 1044923084815794202) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253511) (lf 3318163) (lf 122059079548998) (lf 1253511)) (node (lf 12550758539) (lf 1144016568389681180) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 9371972923417646891086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958095) (lf 140750105968652) (lf 1958095) (lf 1958095))) (node (node (lf 3288473615) (lf 138547525812252) (lf 855787295641944120) (lf 3288473615)) (node (lf 91880723694654925561987088) (lf 1144001175226941470) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761491) (lf 1022438071222370318) (lf 1761491) (lf 1761491)) (node (lf 2072821) (lf 999913476015652878) (lf 2072821) (lf 2072821))) (node (node (lf 12416393365) (lf 1089588) (lf 140752388325468) (lf 12416393365)) (node (lf 105016045559979) (lf 1035923578652459054) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885001) (lf 140752723410980) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131228) (lf 855771900197453846) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 9371873833230728282170) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 1044959922616074328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178789) (lf 8117423161029972967450) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 122056932065318) (lf 1335429)) (node (lf 56628003282983) (lf 1117018059967332359) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486430125394151096454) (lf 963883575726948416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 846758103201513484) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3482023) (lf 846773497975144484) (lf 11476770955)) (node (lf 130304007577741) (lf 14362001436) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 136354877866086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248886993) (lf 999880490666328078) (lf 17248886993) (lf 17248886993))) (node (node (lf 10134659219) (lf 94566925893676) (lf 1044939579771912254) (lf 10134659219)) (node (lf 31339638579221) (lf 1026915279751774252) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443285653) (lf 124807187447830) (lf 16443285653) (lf 16443285653)) (node (lf 66527500640313) (lf 855771900063236116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237020685) (lf 1026922978548154426) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 12482723892) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 140752723509296) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249067261) (lf 882808891124514838) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 303109) (lf 3408193) (lf 1044936279357980728) (lf 303109)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1144040757645852736) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 103364831576076) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 3441021) (lf 8560081975002093977638) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 1144039658134208540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439695047) (lf 1022398488668962828) (lf 122609439695047) (lf 122609439695047)) (node (lf 111830139851395718072385586) (lf 855771899660582926) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268876947) (lf 1135001673023848492) (lf 1153029269497610302) (lf 10268876947)) (node (lf 12819259543) (lf 117659287601196) (lf 12819259543) (lf 12819259543)) (node (lf 135804653084887) (lf 124806382223408) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956185305) (lf 846777894947979284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 105014166282383) (lf 126452763508800) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 1035941170838618164) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 16846143676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 738678310154043418) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335879) (lf 3359055) (lf 122058542678078) (lf 335879)) (node (lf 1400875) (lf 11677319196) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 9371981929517390020684) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 999895883695128588) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198713999) (lf 102263507337244) (lf 1153025970023153712) (lf 113811198713999)) (node (lf 131404458745999) (lf 1144001175226843166) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553310987325458780586000) (lf 1044959917515800588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 999900281875922958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 1035923580733145134) (lf 999920076709396548) (lf 1253401)) (node (lf 11511056563710483300376) (lf 95663954493486) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777753) (lf 17181925536) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 999917874464882708) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 1026933973664432206) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624729795) (lf 1144039658134208564) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1022431477910601798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 846773497304055834) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253509) (lf 3490145) (lf 990906277968969808) (lf 1253509)) (node (lf 11068262641749675245580) (lf 126450682822684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849541) (lf 136353804124246) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 999906878811570188) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 837756401169678366) (lf 140750106329144) (lf 5436219409)) (node (lf 97318524526761) (lf 125354929586206) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 140752723230734) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 140752387686414) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 126452763508788) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 112161863598126) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 1022424878693253158) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089087) (lf 990879889018814486) (lf 2089087) (lf 2089087))) (node (node (lf 12013887651) (lf 16644087928) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 9371909862027747311674) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757368004648) (lf 140752723869788) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 999917874867535898) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p41459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6e8dd883ca633098415f45cd8b5e173298bc3150695173637886130b994c562cc9096a62715bc2a95311913e22223e7c04b116a1f3c069530f8eb61d7416883c8a61b012c06983b301a94c2e33385da8f7722943dd8070a5974b2c0384ae195aa0ebc57052d780e24b5c1045309a3fa0d3a983c887115a22fa982c17101214c0e1658232a6034b9c972874aa5ff21b43f3c8b50fcd4be63ad92f8a5cb05ec97252fd894e14bc4ec52fb90de1f7645b87dca5f3164c6f252f78f8a1ee26c3c0571b0d4bd608c8146904f209c40e52f38842135a978c05500ae0d4a977c6ed114322b445086be90e3229443852ed916a1f3a432c8650f8b22dc3e252eb83aa0d3a974c15b069d4b9e0be92e5821e0242971c39f06954b8602a8057069d4b7e2258746a5bb044404852dba5a2371296cc5790e9527e64fc89f7012128365058a0d01214b5e3fc87b8a5ab05ec969c11103dd4b463ae8396a5974b2c3dd52cf821e4b360bd81eea597229443352c986120242963c05305d54b163e987fb914a1fea961ca2514520242960c10701214afe8c183cea57b05fc04841938ade155a0c8c1930056064295dc301257319e4173452b86a60d2c093817102b9148e29186c70a554ade1f083db0a414ad63278764a5670c7418d9230a4731d6c3419238a5631d6c388867b0f294abe08781ec90d722b443552ad889605fc12c92ab82260242907c8471071223644f888c8c4f189c9078834a553231c41787838eaa1e0c35c836ca54f46ec45c52a5836e07a2951c1e91ab94a8645e887aa42316b4908529f8e06199c3c0529d820a03aa94dc2ed07a54a6620485daa52f1b2418d852107f200da94ac5810ca202c423b529384b20da2948c54f06a54a3e27384d0a51b112404847bd8f7a01c2413c8a5104d20ae43b882aa51707ec32247b58f6a2032944c6570d4d4a1e33c86ac9137226c31352858cea1e4a941c7130f254a063a987050f091ebe3d788baa4ff0c5490c527d84e2191293dd2310c8949e607384d2a4ef100424c527587fa1482924c5310f024924435527384d64832938c4f70aad49be36486dd0a4949b63b890968f0f1d543c3526b811202340f35269883607aa933c66d0f0d49960f490968f3319d43cc52638ea6193c178876523730f4c43fc8bb117a20fa42fd1b910bd1ec63d8887ea3271d748c9526183d2413a92fc127031d497613b818b24b70edc91452598caa191292bc6f70a4948363ae8315241949563ae8315076e0e228c6c75d231948f6327923d0f01494e27c84fb006d49463ae83bf0f35493e3ae83b922f5493638d815b06a5156e0ad85558ab61b3c2aa524b8cee1912924c8ad1199491e230845f006d491690b92438eaa1c0c33387828bbf16b42ef52418b6219f420d87170bdd48fe22c9222a47b485c3b2523b8f3e1e5291cc3bd0f2948de1e18794a46b094412585cea46716c42da823291331ed444c8626a463117422d8036a45f00cc0c743e381560f8c0978036a45b222c466522b8b6616d401b52298eba0c541c752278e0a1e0242ec89f10b9489627b8558a447199481052218eaa1e0a90fc5af0dea196c2e7521d81ce09c41dd82e6a43709c417352198e36056c1a65217a412231a90ac7b511721d82909c6dd0ab9222e456888aa42310242ef520f913e226a906c3b7070d1e063aa8780a41705fc1b45209919222e2903c89f102d481607880ef005602140ae520386c601c441487bd913a1ef2900c3190dbe04ac1a651ff87b6107a8fec047049607d410b51fb821e07ba060c043053603028fcc12502461b7a8fbc71b02b947d633c80c90182195c05082730c8947ce0228319028107ae38c81eaa3e314dc29f86dea11747c4845843920f947c621d8437210547be0228177012147b62d885e70c8947ae0fa8212a3d307d410a51e780b20f7c22c841ca3cb12c427951e38b5e16cc2015073a0ae10bc8305065a0ca10ac2149066a0cb41cc2189064a3c335342158d4ea3bf12fc1ef841ca3bb47648ed8423084212d41ed8498a3b710f421f8498a3b312fc8be50218eba09ac322501582fe113c8eb5007a00e408411b9014a00f08f41219006a3af015c1278090a3ab04840bb81408a8f15342a386dea3a701642218090a3a33cb43c78f28a39f04bc0c751cd854247128e5c121028147268e280c30cca0aaa8e3c10903c9471602180c08ff322dc3fc51c382f607b2429c8b510a5470613582b105560e3404e810b018546fe3ac865b0dea1de28dec44d012146ee464882ea373232443c51b782b6078a23bc4db08a611da88bc415006d445688a8e6b08da445a8dac4db0b4546ce17883d2a32f19448cb43718eaa0ebc33782650f0e466c1b851918b561bb43259190a36313dc0ad8556a35f16bc2e651ad8fd622943e951ab8e361b7a422c8d307a61ece3d98844a3530c5436f51a7a30221e28d2c7650c3e0db28d1c5af080217528d0c6eb0c9e1d828cfc75d062a0e1a8cec7550f0a1e1c359861d0ec1466e4659199917a20c28cbc0b105094656187836ca3270c541388386a323081c2df518f86b60f428c6c3150711462e371864d0ec146262b18701230f1b9c1ad8724a30b0bc433783a9079e1e0c8c1c83d23032324463517f8dee1df20f5c5b10cfe08c42f741e983d202140f5517d87be10928bdc7150f3545e622984090955) (q (ReplayFast.packedGroup 6 0x9e41ca8dc28c4f2804039933d25b609e41ca933d0cf201242e6870f246e205c3138a25133e0e948904627808e189c8589121040e0e944904825904a204644f8810902f1bac99e80490b9a0e7c16588170dd6011c3238627248a42c4103893a8c4f011c3138940902f28949a78936859719e430685ed05964852233d0b11e9e0c8487f427980e609c499e92db267d01ce50080490b9a4b6c13c807308ce25b436685b100fe01f44bd894512d6205c32386e90742261c99483c503da4d72233c07304f2280402485cd25b6119c37586cd0ea626f44a5898d0c8e20c43b388b9119220bc8ca839f075e4ca44e248318db21b1402280490afa14a2233ca010dd601cc13c86cd0b6201242e6807f00fa4b6c233895d12be191c8dc896726520f140f68d5c88cf280403982790d9a16c402485cd008e4b6c418932911f628c44d483a11ad2371c51285b908cd23ee1d48dce906309e431e8047008601cc50088fb072a0ab417686eb0ea601242e68045073e34546bb8321079e20fc45e88bb10621d848ca8647133d23ee31986d90c7a1b1403e80450086011c0248081056223ec18586a90e8a149a039c9b304f21b342d88a0125b601cc6824da39a063314697c1991a61341602485cd1ece25ec4a2897f130e191c37492a8921b01fc03e81ec91f7011402382c39a0a359c1908da280e7280437582790d9a16c402485cd25b63d9c1618073075225744af86471ead01ce0238d77008a34541908dab1b861bac2d8807d003601cc6e783b706f20ccc0748d391a5e33fc0d4890b26b22432161c073010248cc36686330c7618f436d85b100fa00840418a3112ce289416188fb268a0d4c1c78d47074e245c92681c9038a27c421084d713c610246f148fba6863572161c96700fa011c040830b1282081c1788d6284f3280402485cd25b609e499182c312da205e8a9875312f625144b586470dd24822161c96d26461d4c02485cd00fa01cc010808101061c3c18a897b128a191c37483a90cde4d7c4bf860d0ce617b490a85eb0d4e0874176830b204212bc20e89710ec2230445d889f117a205c41f82c3079e033c1aa88fb076e48629afd323128a0ea402485cd12f64d463749358a64701242e6870f12f6261c4b686470dd24ca41cf83c526464d449ae53238cea1c3c94280730042020c30685ed0bd61a9c99184b508394d7600d807d00e603a44a28753003e020411987611d9e22ec45e883f20460ae41e9535ba3060f429acc64724891d8e3a98762a32b09948ca535788f6118a9aacf2d033239329a9c60d0e164c829a8c07f00fa4a1499481c303c94d36145864484f309e48e8c07f134301f40f742798e1e280437587530092173403e808125b609e44de895d134228941d4934d133e47441858937242a4d3e327924514314d3633780490b9a0994187836d106a20e444f8847102e234c9218a190c1a4c8490a934b843a0bb415f51d18086011c13582b111da418c022804306f244fe7968e4d03323f624d0c753008a011c9948f67073e267c132830f06da20bc464883d23a20f44190901684f31c3c500807d008e020496d864713420c2c90a913f072a09e49a58207201509e632385ab008e09e4313c207216109e600f801b04f21d4c4a089211246247449d867504ca0c3c1d0866b0c8a0db42288626a27f191c7b3913f2696081c99d534b8dd6248c48e893b25530ea492252158c1a19cc354513f80fa02041858047138a259c4a082f1040e42927b3c3b92651268699d8a0125b626844d98f67227d48263378265229f1d8490492a8a27f1c3c994913f0c1a28c44af83a920c544fe0249215227e0ea44aa513fa29e16e489f5215a6522812430c89f10c13d9e38793290dd63d9a8dcd24522a70ea41d289489ecf191c5028f578ea61c0c33387611172232446387809343280432386eb0ea60e7c7ab860d1ece257c4df9153242a26828a9c39f0dd61d4c021804704d60ab417691b90ec13d9e7ab85f1073e280432386eb248a3d9c23383c5072e011478e801d0036063402188e9213338fc0cc8fc688cf191c2d586eb0ea6010c02489a922a6259c132830f06da114441788c9110622e42dd87670afa119c25089d69ecf0ee45024f578e1e280484c934d1eae16e499382ed073e191c02286eb0ea64d2c7b34f578e1e3d5c9a6c9bf26420cc43798748a42b0994187836d242a20ba7abd32705da0e7c323804500921bac3a98f5726971d8419090cb918a1ecc1e75099a1964262922c753248a1d82865c08100e6007c2eb82332195454e4d4896704ca0c3c1b6866b0c4d432e2dc85d70e1e01cc010804901061bcc3a3856f0842432c2ec9152910f081c4435349861e0c929a3c8d324854d1618a826b06a60e3c1a581b123854d0e03f807d076e0792444c889113e20929a0c39521614cfe18a83b5073a0e1a99ec043008e0c0413382aca677011c80b48878dda16ac32582f104c216f4407c281110e22b4407531985e24c6299cc6390d594cde36e8526a66b0e5c15848139192204a999c2371b114bde97b8070a6630b24168838ea65f01c497b80ba879b0c841e6532d8cf209c41da82eaa65701f4040830aa65319d43ca53278086011c35493258c720ab2991d285256214f4198874ea64319cc2f6531f808e0124804903fa07e16e481a531d8eae099418783cd06da) (ReplayFast.packedGroup 6 0x1d2a9d1c7af11514e86019841ea73f05fc2bd539d8dca17cc391539b80664e660bb8140a72f09c41c35395814603c29b7c65d26dd4e4e8fc8140a7231ee440582faa71f1ea43e8538d82921f9c3d6538b8df246ba9c4c6f5235d49de32e9276a70f028c07553858afe19343b3537f8cba1be49b7c401235d45e626d9178a69f041c07753318cc21de2997c6610b0e1dda985c11103cd4c0e3d8859ea5eb094c10d52f38dde1d22972c7b910160bf295ac10301214aa62b18720a20b041407744cf8c6e133a861d0c30bb2441294cc3db0841231e37688c6a52f0c7494b523d80764cba3a9c753247947063ae91c0a34b1d4c8d2523b80a64dfa91bc5af269d481601192f28a574bc429551f5808647d28f5c04723d5472602191c8a30b1d548c251e58e0e4a628eec5832099473e02c91dca2f319a48bc519588f64792464c5ad26dd22f636788c8916f1d6c91b48b58eba4cc2456c757232922ae02692f4914b16b498548a380ae4c0a44fc25925c9227638692a891371d4c95a489780aa481244ac75b2475224e04e91ce8b7716ac2dd4137807a04da2edc5ad0bb5082e01f820a841b00fc1064209807e08221fac04107e90fc602083f087df01041f743f380820fca05bc03b016d02e601d80b8816700ec05940b5807602d205dc03b017505260268148828f01340a3414d809a05320a5c04d029505160268144827700f409d40d18096034206ac04b01a9034e02580d281b3012c06c40d78096035a111c04f0445089602782248443013c110413d807a04f21fbc04107ed089e0278226827300f409c440d80a21032207c051081d102e028840a8f0b1d543c245dd8b5a17723f9c8bd0fe5221645e88848f5722743d54809913a20223fec89d0ff91f2644e87c89103227444947d5913a1f52434c89d10d1215e44e8856909b22944264807914a201a3f5c8a50fd51f7e45287de8feb22043fa4877913e226a428c8ad1155208e4568822907720ec42848759076225a42dc83b10e9212e41d885a903f21dc44a480b90ee207a401c87710151ffe43b87fe8f5322dc3d447c1916e212a3d3c8b50f4d1efe45a88028d7f228c35f40718f8201c23dcc7bf00e11ede3dc80708f5b1edc03840198f5a00623d5c7ab00311ea63d48018a4cf1d54933436d8eae0db21b7c75706dd0dce3ab83728ecf1d4c3b347658ea61d928c5c753231516f62d585bc8b7f16ac2df536980b24da29b5c05926d54d960299364a68f19649a342798eb609e2994c75b26514a76029929ca64316c4990524589ce4912682c6571a094b6e3ac92daa577099c95d47998eb61e62942c75b25094a0e3ad9282a3ef01548fb40c1821603028bfc75922fd48d62d79234a3ff01648ff521d8d0a48729c1c66d244d476602c91d8a3bf01648ef51e9849647a28eac04523a9472e02291caa39b02748e6423380ae08ca210c0590841109602c8424883f016420f441d80b21072211c059084545f602c917c8f2f1d6c3cb47958eb61e523c9c75b0f251e6e3ad879aa2f71d6c8bd4215808e08521c7c75d071d1dee3ac877a818f010c06340c38086030a100c5b504010f962d983e4828301140a040ed80a603b2078c05301e117be2d885ee82bb01540ae40ef80a603ba074c05301d103ae02980ea818b010c06240c9808603222e7c5af0b9d174e2d785d28bdb16c42f645eb8b6217aa109c0470425086e023821a842f011c10b4219808e0862201c04908050e1e3ae838687131d741c4438b8eba0e2a1c6c75d071946863a991a08ba316bc2e845d58b5e17523bec7590ef91de63ac87788eef1d643bb536d80a64db2013c047004d173632985cca67b196499e523380ae48ca8f1c04923c51e9e3d38018a70303fc81b537f81d202949bec0a70c890f8621085b307c21b7a9bdce291e0606647b453798dbe04c49b953778c7a09dc13a86df26eb13f427f8036a6e718f431d80ad24554bae975834aa6e300cc0158462a6df199c2ee536d820e12cc9b2536b895e4da61ef841ea6cf1b143668746a6cb029c075536384e20ed4173536180a6015c17253538b6208c49a9535f8de2184c3a3535d8c96081c1405359862a0edc9265341a68201642aa534f8b6a18f410b82aca5b31bcc96c53478612252a904c36724114d1638686f3268715bc3a552f3805e118497953418e1a15542ab83e1083d1d4627b85268e9f1d3c3608750a67f05f40f7532382e605c43a552a98aea1562950c6f30a0e1b7a922c67708b2134a904c3650121480e387861906ca1d228dcd0131e520c8481e402780f2009c10b51539c823c7c0cf905ca29f3abc70781991d313d9e7e98f7f03523b226b4c023004a063a682c67709ce1ab2500c6f30aee1d1a4a5c67709da1ab24a2c70f06ce053c1a648478cee185c27586a6907320e4423934691774a8445d48fb8ea6453a417c16724051ed63da882e91931b1c29d874a918f16ac44188210b7a0c942f883550e9120c637486470ec31d4c3b046278b624d4a165c26b055901ce313807312d909e6384932880e7189c02485cd12f628043a986470dd21d8445c88c9118e20c4039933d04f2189c4b58395074a448438782ca906301cc31392db0cf2261c384923685970e7c921897f0b620b2a313c073267a01242e680470c4e26f4491820704f24d0240bc7092471189e039933d0c4e))) (q (ReplayFast.packedGroup 6 0x3ddc201854509d24ee23e5c27d040602bca61905b00d2109ca739055085210c482b9059020e3afc04a87cb29e253d43fd94ef0f8e0ae4059901b22a6179428794f329d953d682a843120b210a482b82032986416c0378427041607cc80d85e529da1be4a79c6950ba953c6a739055086241640838ebf0852415c13e94c320b6109c2db83ed29da175c2f2901b03e65372a77c06900de1fe440d82f88f97539c82a843120b2041c75f809504fa01a43e587fb0f8e53ac05947cb810e539c82a843120b2041c75f87cb002a10a482b827d2986416c0378427041616dc1f694ed0bae1794a6e901aa9db021c30d84ed0ade108a3e5c0950852415c13e806900de53ac05987c70f961f0c3fd880b29de53b410554ef8852415c034806300c201bc1f587a729db07c40f9901b0bca08cc15a82f8a9d7530c82d94bd0a2241740ce91cb1f91539e13e94e7001e025475f810720b253a605794c320b601b403485150a1a3c7c8a9905d027211bc3f087c90175539e13e80af2986416c03680691a8e352428a85030a1a144ca718f1f22a604640598f770f8e1f7c09e832120660cee19d832f0dbd539605794c320b601a403785150a1a538c8a980150166082c3ff87caa9c702bca61905b00da01a428a850d1e3e454ca20c0b3288204e2a70c4f70e36155aa6fc11b033204e2a6ec06900de0ae404a8223016e536e3e28804a9b30c84a6854bda97a416ca61c43720b210eca6154d7a2a61224a6ac09d0185534e054818ea9a301b4037820d027a532e3ff87e2a97b05cc7bb85712996416421890550856415c94c843920c2179480d94bd0cfa175c21384170a26178c0bc8f1f023201dc03f808b00da01bc6a38d490c12100c281850d08b2195c36f905d093e19140ff809f006e04b47e482170336403409c81f30fb61efc11254cf812a034c05a94cd8f8a1f42a65d4bd297241cca64c4b520bd031606294c78cbe191414885cea98b3c7c036806908ca12247209153012a04e4a2080b4a98330ec60e857f188552f62b894bd20b2530482a8435298752e483054c18ae252f482c8427277252e483954bf810a13caa5ec427085610c482b93b920a952ee18c8036a9731a7c83154b7812a0352a5ad48b0fa552ce2bd873f20c552c621384a5085610dc82b905b07b61074a57c53d20bd52b604d810101d51e0e8c091bb0f0552ae41f883d233246043c147578db61b341a746bb8eae1adc43b8835119e1e0a35bc6b70d7652a691094a7a3360db288bd37528ee154c0ab9116a94b094c10b54a384aa0852a50c70f0695527e08791c2a93b1f4c3f58146a51b0124946549b8f7a01c43f6884b0292005c2054d09807a010468454998cde2e42a4bc6b906d9525619a83312641524e07b9028a92305dc1b4548f8132034aa46c0f91d71522e3f58144a91302148e254878f1e165aa42c4fb0dbd520e11c8226a9031c642f7547f8b0e127aa3ec08506d14c3e08282d1261e48eaa3dc7b9103e181a658ccb10be632b2457c6ff0dc61c8c45788a9111a1ebc2ed861d0ec151e69d18762a8ef4dd42ab48a58e06490c91688a4a8eb1b742ab5473826200daa38c5870f494a6621e9298a8df0a5c10a546d85a20414185546b873a350aa34c04900861272888d14722220f2c87654678eba0c548d5546584d60e2aa1ec3152879518e90b8762a56b4ad4173546182120322a2fc10301dd517633e822f0bdd516e3ee87e8a8b319f43225457813a063aa2ac0a3031d514e08080c8a8a319bc910544f83523afaa26c823064d512e18a834ca893090c3de5447a8521dc4a2154458dc61d8aa14c315077250a4a155443862a0ee41c454418f921f821b7c30f06dd50fe25f8558a87b0ed4138838ea8731ef4a1c543b8dfa1e12a1cc8730ad150de9bb8386a86b198c1c88778a86708c41a9486590ca02daa18c64d0ec950be093815ca4c70e9c93142c1874e0984160542d91a2230c3c387850c3a1acc3b3542b8e2a0ee43ca54298c720e3aa13c6630ef1509633e8717083617aaa11c2070dda16f2a10c3b3283f19bc3c348b78e2a1a0c45b541d862e08caa0dc267055d506613382e6a82f099c322541589ee1b7aa09c207064950461be86dea81f418c1bc8fd8a81b491c322540b8ece502690b8784a79b19f49e654078dd65002a02c7090f2d500e04d8036a803193c3b353ff8dd61d9a9fec7170bd94fee37587628583033c33882c0a7f31eec3e953f78dc64e129fac10909394fce043808b03cd4fc60ff8036a7df02240f653ed8a4a148c37c8402a7d713dc29248b18f6222c2413c82705f94fa620b8036a7cf06141b753e586f20642151c2a30c894f8e3428644a7c3214441953df8f0a469e8d385a0a7bb09ac1c353db91761682965d2cb09c14f661d58784a7af191c3748766a7ab029407853d384ea4f4613b9252a79f027c8e253cd883613329b7c60b26dd4f2e3278760a793466c3c253c785ae19129e2c5630b414f0e43d88790f5e46043b3861d0f014f060f49062a21344242978f9aa77f485c3b053bd83f2084a9ddc10705cd4ee61ed841ca6074c0c46153b78cf61c44220844f0bd54ed627b8520a7670fbc41d8070a763196c37a8776a75f11042218746a75b48ec268507ba11a41ec2978f84a75709c417553898cb64e229d4c0a301d14e9e37792f3089e1d2a9d2c6f30aee) (q (ReplayFast.packedGroup 6 0x6e411680e8a9ff53ac3d654fd82e615140ae54fb823204ea251c6290c6e127224dc4a30c5e126aa7cc49709061912a7bc31b04ea0e32a7ac13706be20ac3f154f388520f6409c902707dd53c63ff884ea9df176411154ed8cbe173aa75c7e70f7e051411081a729d30ad407454e7807603f43d654e58b82121c20154e38bc2132420f54db8bc6150c21054d98c62190c24f46898d2a1a2432254d78e820da2a68c745089e186c2ea87450ca6186aa64c84b0fe113561ec83ee899f133c26a4fb580a201347da54c78cf61e6aa62c7b910160be2a61c3ef0f9b20ec3e654bd811615eaa5cc5010dbd52ce042857aa963051400a8220a95f110c211535782fa406c909c08903dd41ce3148637093d415e3329416a0ab1214292502790761f9280dc17d0af53afe04681ee9a9346ec3e7c83d07a11f2e04c87ce8a73042499f45138e36056c909924c8a071c6433f82310bd9123e23e848f0c890d46120803f009a058c3de434986a21b441a443f582d20464297814887d715ec379870b0dbd018e28185130dbd009e034806d297a530c82d8027204e018c08981050216416475f8e41085610c404a905720aa52c428a850d1e3e454c82e83f508de02d43e387c30fbe4bb409c80d3022e04640d3815d1eed018e013902700c6415421a843120c21a8c82c4063804e409ca5e804900c64164215843920ae418412d91d280c7009c81386a320e61f2c2328027204e109c02494bd00b20244129900d049a406c0f982592066018c72090610a72530c82d806d00d201bc28a8f1f07d60c84a68813d0bea1f6c3f087bf0f92088c05a82b50126025475f884d897203b23e5c027204e109c02494bd00b20244129900d049a406c0f9825920660f6c29c94c320b6100c28a85b71e3e0faca6c4539a986143482d43eb9e3e4174a6b819b1f91009e013905708560fac82c43ed825a02741be8194804f530c82d80271c82018ca5e842720be14f4a5943eb804e3904a5c8063884e351c6a4906120e610e421a905920aa043424483db08061be427984b7095e531c064402787da0fac806804705da52f421380270062009408b806304ae024429c8ebf020e416421890550b8e53a413d82148a7300942138047297a095c0488117006602bca61905b0196045429c90570852415428685c7298a100a29cd4c320b652f421383f50a711eae09686de8a73095c0188033084215ec305821680c7109c8309073087210d482c905507ea53249dc402787da0fac80694c320b6009c830843520aa1434031824b20c210d482a9073084e0fd494c93b90cfa1c642f644e9823204e2031d07320c210d482a83db0872416402c8047297a109c6a38d490122018c20185c907ea4a649dc867d095e19140fb803704da084a1fad4c3295e416a031c1071d7e3c7ca61905b084e13a4a6293b9023215147bb402787d6403402394c320b652f4213825700c61ce437c85130a1e186c82a905d004e086c10b91fd0bae10c4238809104f607c480d9059020e53c2031c3eb201a095ca61905b297a109c6a38d4900c6415c21490550a06171c1fa872f0c361c5c2bd4063a986416ca5e842700c61cbc2a1857a80c70fac80682572986416c6a38d4900c6415428185c707eb1b7c1f4c1f9042d018e1f5900d04ae52f402391d300b20fb478f80af1a8e35242189059020e3afc04a80631f920fa410b82130b8609ec1fa915320860a3c34486450156491c1ef935687eb0254a61905b297a01b4034842701661f1c3e187df25da04e408c8f770a8a05740d380d30af61294305842287d302541f683eb201a02bca61905b00d201bc2138d471a9200d40f881f503f2406c36f82b90a0214e482e9153084211c42eb80b529b6088a031c06d00d2018c030811b033204e43f087c9016602d413d83e9042607c43d543ed87d6403402394c320b652f403484271a8e35241f68fc9012e1454288905520ba10d42148431033a11c4830905720b202d412b80590f8e024442683f50bc6050412b803123f217162e2821687eb53b42db83f507ae13b420f43eda97a472a1f5c3ed1e3e53aca73905529ca09f43e583ed1e3e538c128901b03e6530c82d806900de144482e847101761f1c3e187fb04160faca5e806300c205048e581170f4e025c7e454e787da3c7ca61851520b5538e02294c320b652f48e990570852145482a43ed815e530c82d813307da454ca71850d20a9538ea728431297241621f6d4e50f9609f4a5e94e728820fb482b842920aa4a3402a80531eee3afc08c809529c55106036806900220054a2043ed8f965394a5e805904fa539c9469055084e024400e80212986416c036806900de53bc3f08139027a003c08c811b064202cc7bb8fc920661f1c2a287fb02ba108419b820b038a175c80d83ed29e3537475f54ef80d201bc3e487fd01760fb410554e780da01bc128825d203640cc0f98321027a532c10454e58f9609f405794c320b601b4034806f084e4184839843520aa0f6c28a850d1e3e454ca7287c7016602ec007801108ca04e420187e10b6e1ff410554e5815e530c82d843520aa143428a91531e3e0124a5e806d00de109c3ef8807027204f400780150642539481985f523ae089480d47cb84fa1f2c8309073087210d482c9055020e3afc04a83db2986416c213851529c6539478f81190b6e) (ReplayFast.packedGroup 6 0x26e64dc83a51a8d0bfe31e85af0b6a198c7788a0105fe085c18082ac94033bc45728a011c0e1dfc1c886330c7616c42d98663079248140eb858d06ca27cc210923709a2044c4fa92089de32b945008e070d8a198c3bb877f072218cc31d85b10b66010c77883c9240a075c2c6842109a2043424680c300464822778c29b1402198c319863d26c23bc41e08e070efe165a778cef126893bd60ac834e95cb381c3bf859907823bd217fc63d0cc62b9417f92df84aa0ab277ac5b1140216cc20f8e070efe0e4436686d90792075477a85590b254ab608684f2a40b381c1c8877f0792075436686db0b6216d45728233069d3bd6703877f0ade164a500c6cd14021b349d383331df63bd4703877f0c6618ec36c87450ab2481426881d70b2d48163bf85929e03185c3534efb8d9a1b1422692de9deb1b3436293ae9de316bc2da833106ca085c18086330c7a0ab417280430202482276bc255042d3b4e086920897f71bb42dc832495cb1b143668ef50e9526766a08d3b0642340a4bec6c50cc61ddc1c886cd0eb226644ce897d15ca3b4c76b8bfb274e1d2c7788ef5810e4cfc6ae4ef18d8a1b343a586330b623bc491b86ad091a04342798091018615d407192049de31b342d885b50d8a228c184809126461d5a5fdc99d13321b3431986c517f61d1c35392ad0d512fee4ce86cd0db21b6c2d886c50c2e1d14199855717f60f846f9cde31be614bc6944ed78722198c4be8ae5133a26645f486db1b9e0ea45b589451dae18cc31e92bb0602036c17186ad0d5211348eb4ed78d9a1b6c1a681552456038495d4ed3872225f45728be91da63b5c6e74eeb943e4b3276bcef1119e22342d88c0b0d9a18cc31e86db0cc60ea45b58ed706ca3bac1a981d305d53bc62d8929f18153bae2d88c0b0e0618cc2da821d046623242f88ee186021aa276bc7030d9a1b6c97985f12a8a5282769c39112fa2b940e18d5c92fb069c9514875872230045538c9310ea06144be879d192d25f63668633192e1e541e28afc90eb324c366863310ea25f43ce87950f26073c69c497d99261b14331897d0f461dda756c6d90d8a1492750c121013a48aa680c1ef02ea149250fc087021e042491b4983810e07ba4bec7711a721dc461d88751926258c0da81b31b9e18cc36d83a1173625148fd941892c71dc46ae4875872207a40c88d30905b1e7c94246038d0216448bd4551809a154475645e98c5218c4173455180a2013c77a8ed712fa17942f385e9143e15443a395090e91154667f8d01009e3b5c0288ef512fa17a450f85e512c6154477d83410456018c8d785d30cbe47aa2a8c9630b6e013c76b83371dc2014477a897d0bca3c042eb805d00c2017c38f860310ea20b41a183631dd64ac42a84963809e3b5c19b8ee119fe34040288ef512fa17a450f81290bca3c048fe8ed312c63bec38f89832afe0c840a08ea092c7013c76b91fd1da633fc68080511dea25f42f48a1f0bca3c041a086df00c614144b14a1f80a23bd40278ed712fa179478085e91a0233fc36486f9066e47f47708ed32b063bec031851712c73bc44b18ea092fb013c76b80511dea01546808cff068e0d0419b8ee112fa15142a593451df61be48fe93a51da6560c780497d9dc2013c76b80511dea4a647788a1f0de61be48fe8ed3274a3c04ac185b91df625f428b9580a74b0944ac24a1f80a23bd494c8ee1009e3b5c68083e1011e110422193a51df6287cac4d1fd23d6561e32f91ae943f3c047788ed30ba6287aac2c4430c35560e37c86f3143e1c7c77889830a3e56061908ea09473047c0a04a1f8e3e16e450f4963864216e44be4551809e3b5c0288ef50bca08c4780871f14720ea44b1454b8a96154436f557f82da05c475083211dc14cbe37b932eaafb042c8e2557b862a1c641a65579842e47f412b85ecaaef0c6c13a8386aaeb05d40a04fdb8baa095c8d74f2f9fb6393c0cc8f2eaae705e48e555718216044c24e556f8e5a1cdc36f53f582224fd2ab6c6572ad713c4ab4c109093d559e02a805303c55596087933eaac719d492754d784ba05eca6b52838f3e4a0aab0c56f0e8d54d631392152aba0934a9a555f8dde50d2aaec6730c1a1a9aaadc52709261492aacc70f0699555e32a95558dee1de2358d3bf0f011abe35886290d5d47962d691e4aaa71e7ca1555518cea50aaaa7c16f02b95536340859124a1552e9d18720aa93176c39084050abe154aaa3c70f235112ae22984aaaa8b087446455438cc2161c8bf5541813a0e2aa9fc6f32a7b13dca33553b87ce16ea8d4c75d2351468e37c91a2aa731e7c3bc551f8c960d6c103951e8ab716342ad481b81f60bdc05987c5103554de4428720aa6b044c1855533a442188c1b6553186b64d22941c675250554be12b821aaa5b4e643a5552b8892100aa94c60b0e99549e3cf8776a6374c6c1e7552584c60db2a91c4010b99548638c86dea7a31b74a7b93d10719547e2de88850e45547627b857a910b2214454551b82fa4c2aa8cd1812441545e2c18764aa2b1b3c3a655138dd61d82a88c4010a51543e30c807301211ce639c872f0dbd54360ce81a9299d542e15e8220a8b30c8410451e7884210748f39458aa131d1439883370bd904a609581290dbd541e04d8101238a030ca5680e92a0b116434290568fb3212c3ec55038cfe0b8aa80c02d0206)))) (q (q (ReplayFast.packedGroup 6 0x1d4061558b8db21b14293547d809e012c6754f01813603b26cec2e505c60f04a564d899e02367411c8d889e03091c11e8d789da71104ac54cab810e51f264fc08d011e0da261cc16f186f06ec0f24a1f80fa287a605c1b503620d32534c14725fe159a51cc0f50f7926e68e580771d4126860b68a3892fb4bb40684875849a0d3a17fc6d90b5e16c4362866305fe1c744be89b91816356c43a861b089e11246ae87710a4121d64dc866312fa302c6ad86cd0db6022c12888750cc60bfc534897d1372302c6ad95951a76094469e81f3009e096c69f8d41048200fc2d889a104f6340c4ce816728b22ea43fb87f907963c043df869f0f3e08846a78bdd05ea229421587b698173b4c0f449b992fa29a417f86d90d8a198c2f889b91a82474450f933f03de37e40ba9596937316bc2d889a10be62f5c1ad8c3693432f641ad8c3892fb29a417f871d072218cc2d785b10cc60d544d08ef51a7656646ad8c9f12fa302c6558bd918721b942dc8d4b13721a9c222959093730c3c2d887710f3e354c65783a507a2210441f8823233226e24bec66313420bfc38e95991ab629a42f9897cab3316bc2d8825d0c3602341b44ef58b5e16d476b4c9f8b5e16c455a85f315652ed63b886a8904346ec4104bb38db21b142904a6985fe1c742d785b1176a327c2258a690d3e3c0430d4a69976a327c225959905fe1c7431e86c50cc609ecacf87771ab629a40bf8369049e096412a82351a7a34fc69d82ad03e62ecc40287f9041616e4ad18d4a976716c42d982250442176415c8d4d19d212e420f4a699aa6112c38e85af1a8256942bd8ef5054234ec5348581176626741ad85151a9616e46164bb38b5e2ecc2448d4b0b722f32534c5af0b6256a453585f314d156a669d8d410b5e26741ad851514fa569e2dc8d4a9deb33144dd95a51a82112c36c863d0b5e16cc362827b0d4a34fc15680fb23fa34f402795a7080614a477a8140ab4f3314124844b0c7616c42d984650942139c28a841f1a0635340b3842f2479569622586d90d8a022c03f81790a52478c24486a5246d56868fe8756ab3f56644b1520580a201346924c9f976a0bfc64f808f089a1114ad24c9fab32198c5da82ff0e3a18cc36c86c52b3e56846ad871f2b4e48142908771193e37e2902c63d0cc6478c24492051a81569e6ad871f0e3a1b6436295a523c6161c29294911a81569638e86d90d8a14842938771292237e2ad1c48923c55686acc8d50ab3f198cac786d90c7a16bc2d886c50d3e565430d825b2b224cbc04582ad0a4e030cacec02b0281566e0b893a4ab33198c5da958f05fe1c7436c85af0b621b144d0933f03de023404581750c3637e4acbc7710a494e9636686d90b6216cc2ac8557096a107a5dac2ff0e3a16bc2d88663176a26848e88a1f267e07bc046808b02ea186c75687711bf3382c60dcdf90e3e36aa5dac2ff0e3a198c9d28bb50c6616bc2d886a70d5a0c1c227861a976b4e9417f86630ee22ed260cc0dd09a52ed638e85af0b6209ec6a78d572b2e562c8f08d4d00a22ed435095950c3634fc69d808b046a097412880ff007e15ec6a08d3d0a8207cc68b816325ca1ee41ad87ff04112ed6acb871d0c6618ec6ad8bb51a8230648f1849f05361aaa60ccd4f1aa618ec2d785b10932352c2358bb306b630642f98c1a976b18cc0bf836904b21aaa5d9c5af0b622ed42f98bb2ab2f353c6a9871d0c7616bc2da808d011e113c2238369042e356c24c8d4b1a8234ec2dc846b18320d6c5d953a59aba1dc46a993a51aa13bd636686db1de956562d785b504ae085aac9c3090d59564699791e2ab1f01f4043810d022648daac2d5851a79563640f87b8ab1716c42d9853d084156162ec8d4cab070434356558185725312abfc355079d55163e280b2a63b0e8498e4f01810e022c0f78d5c9de31214775c44508050bfe17f87712546198c17f87711dd6357264fc30704ba1aa217fc2ff07221b1433187770f461e7c7788aad1e0230c455683071aa61604aa2808b1a8234fc1e58c9f2396340c0cf8cc5054226745e84c9f9a8e16c46988bd1194e327c602818524862c0c46583c1233222b45c95545860e18cc31e85af04ba09546ad86ab055a34ec64c8c530b7212246a553af824214a2780c6d90d8a3c041b4949102fe1492780cef117a254242d785b5042e354c4ce8581008a3c049d755098d9a1b6c97053af9aa626ec91b8d510d4a4e962ce8d4e9e0301147508d3118a630140c280bd160648ac08f8dce9d4301147504ef183d23bae4d08ed3a3a2287c0f7808b02de373e36686db0b6216d41a6834f078208ca572c07110760fda43ac141023e0d3a17fcc9310ea1e8c17f49bb9aa633140ce819f1a6255cc68149a19dd605ec4d049b986de066c193497d8b5e323a17fc97d05fe373c572829b05fe25f433186cd1da64bcc9d389bb13721b3431986db0d8a1864356810d01224c8c1a64ed393760a6c4dc86330d521ab430b8ed295cb198c3198ae51df63c02572c2ff12fa1b3436d86631de24bc45724ef19372021c184923695cb2b944be82ff137218f436d85b10b6a198c77892df274a08cca5053a58d9a4bcc17f86db04a2528296fc17f0122481612c92de9de326e436686c524121d2a6e7c3a51b9d26e603e807f03de26e2572c2ff0cc60c04319863d0b5e0ab4500d1fd05c5) (q (ReplayFast.packedGroup 6 0x1246908d1f2c82120424a806306320164a719689013e4fc2b44c64523ce178429e9245083d59067d184371f4a1434b2054e380b2538c32281ff014a00dab20d4d91f4610dc7d283db084e348468f865723ce121e29e8fa8818b0f6c02c8049084e348468f80c5090e3e8c21b84391f4a3eacb1785c704ae536c031850d03f25a2483994d9042a48c43328644890f59042738486ac830f6c213962f2c825bba243d6f3084e4ee48ff871707b6121c6908d1f08f21004b7a91fd26415bd612b85e10c8a17260fb8216890f121c2e48402ac830f6cb208fa8818b0f6c2138d211a3e5bd47d1810d0912100cb1786f90b9213cc25b84af2c660312b7ac3db00b201242138d211a3e10dc21c8fa51f5658bc2e3825729b65a2403181f9042a02f401b56f3884e13ccb78c1111ee95bbe7d2843b1f555bb608984f2add712ec08384f2add319dc22c96e78cae1912b72c30f2c1e208419352dd82de4b72b71c71326515b863d09284adbf0d6c41893a327395b7632b8459248a5b6e16496d9820a48ea23ac45308e95b5e21f841eadab05d40f254b5ac4e0474a5a54b3a5da1f9c069800f02890ba604494b285c30ba431c82e0ada7234c3c356c3ad861262b68c71b0ab15b3e91586f307b61b7c18d8036ad9b230498885bead97040c9c356c9813a4712b63c0bd2d8b09b405656c38cca471424d56c18ce617aab5fc6730d555af68c09382ab9b0464ae644e982c213a28fbd1f702561b7ab5dc6530b9d5ae638f8321178d5ade18c8130ad6b1074b1b84208f5704bc3d556b3812a5aca8d1c65d23455a4e15e96929307022c4c156b381ea02d2b58c2910c895abe3f68148ad5b07cc11056ab891e030ab54c04108621ef2b53c025003a05e4b52c44b01215a8e2208090ad430264b15473d8e621cf48fc569f835a58aab4ec1bd03cd5a6e26381c129594bee09c92fb0ad15a6624480c2ad2f069c0f456958e3e15a2ad5c10d2b555a4e2ec8226ace31cd4395812887d711040be853d07d54bde0cc809701fa4bdcb3854c388da530cb38569189ce100ab47c4f108050ace3f6814485530aa431882b287d70fac210568d8a5a0522b45c1492992103ab44c0312d0f171c10b5685a96a5772b41c17d2c295486018823306325482b40c17f2ca959be0cc966eacff110c210567d889e15eab3dc2132b0e085ab3cc493018559de08480c2aceb04248e25673891213cab38c0fd08da02d2b37c097016959b6389858b2c2159ae12e8090acd305f4b33c10303d957a60b18249028a0d8c41587eeab9b0584af495ccaccb06c4a175663812a03d406956618c26194c354565f82520572b2ec33f068a1b7a13cc7a104f1596e220841cacb3026c08080c2866b0cd419686deacaf246c48b8090acab09741b45653889615eab28c09d2391593e00e80250121593600d8023012158c60e49630ac970214044951cac9304a4b0056478e8632ac99f564588960444279564387ba100ab20c44b096a14f420e563f82821bcc8fc563d8e1a1c2c210563b80a20f649d9544180de09f4a20820b0ff61ff43e387e10166003c09c563984ba186ab1bc67d0bd958d60978194ac67027c0508644ac631504b0d562f8b8e100ab16c2bd01a147ae12591eaac57129c069562983520ae406856278352523aae4c03d2b91589601e8169086e5722b11c3d90bb21032b10c1cb2751587e04a846d016d564e32c9592ac3b1bdc3bd561b82e650bab0cc1012389585e27b855cac2b010c084809090cb10c407c846d012a21942705613896612f432256118d021e6ab07c3a1115958363718760ac171304264864485930b2416a8644ac130724a1756078a5e051ab02c11b064204da143c035082e08ca13fc27f0c3e0a1ab01c4430bca4da2b00c1730a820572affc1f3100620ac3ff820904420bc41af55fd809e10bc2ec87b92bf7200c1125449807e0594026843b289104ae2a4812b02b957e62619364abef1dc43d255f5898e1072af9c233005a03a2af8c23703e60832af7c25d04aa173aaf6c4c7270d57ae27b856f0de6149aaf4d45b0271001642b87bd000a102aaf3c0a5059203b2af2c43d098e4ee2af1c73706d146f608991bcabc30b34119802d01d9577e02084330f79577604c80d0abb70aac158810b0185570631e85af0b6a5754061808702165702aecc52f1a59575e051922aabab18f415894a5055d574e36c86c507ce149aae8c46d01fa02eaae7c1612b9b04640a255cb8d9a1b6c1a992f102aa4dcaad4c6cd0db606fc0dc8352ab4b56946ed84311be14ccead493331ae957263de87e10271571e08095c5813603a2adec04700860ac28f1c09701650bfe33182ff23c656f431e94a50562042cae1d33f1a8552962d785b5294956f62d7866305fe18f42da82ab042e021c04595bcab83085c15555bf811a484aadbc0ff01ee33d28f1c5b30b5e198c36282ff0efa56dcadd808f0c7a16d410b91e3056156ee2c38402a3c70bfc33186c50efa56dcadd810b0926478c04695bd83de350aaddc63d0b5e16d415782ab0926478c0478216ab731b6c366834aab6f198c36282ff0db218f42938d432b5e05d48fd82aeab6b043cad9c17503dd56c60b78756ab5f05d4ad6c10903dd56ae24680c2ab53090c11e8d60ab4b10e421a8dd2a5af07cc96b55a3951617cc544559f807a010468355978046) (ReplayFast.packedGroup 6 0x3ce47f081991cb9125624084950c895d46b1980c2ae1b09acb8655dbabb60274158574f872249caba6c10b01915d2e314863709315d263d988b29fcf3f9c8155193876a464a917c02f245d3f9e78c819b1f853d061ad8ade9ccb3d047f381991cc95d1e02c8419006d5d1618a921926b25d0e1278232ae831a0c927573f821a5b229a0c08926814eb631c863d0c864eb2b9ec17302b9540e1189502a8671c64a19573b8156027424f5739855e5964a0c573780aa014c0f0529d85c64a741755735805e03aab99c31b2e160e3a91ad23504655cc624d849f009248c27edc5d51fb6084ab97c301243949e63429278ae5b09c41dd838eae57116432b92452c32127ab94c09d018d5c9e32c86aca69719cc355934b26415c96118971106a60d2c019817102b95c8e11887190a060d2c2f883550e455c8608f815cae3f09bc1168200ae3b191c37485bcae3709ac1555719ae1653daa98c655112a1b043bc4821904254c2b8bc2f104c24d72b8ac67904ce0c0432c82e323fa0aaab7cc8b90c465be28cfc26b233d5c4e13386590c895c460f585032e1f110c20e570d862a0e32b85c02d0062063aaa0c0c7013e5502b84d3bf24415c1ea8992a711595c1618793e6aa4b0c3ca92550f8c2e543a002c04d0009445e2c69116a86f1d74a1b52978dba4a5aaffc2412bfd0fae76983eaa5f705a497d563b885258eaafec23d2bf953d60b394f4aa3f1bb4a8f53778eba4dda1f0c05907c14a2e21d928aa96b06a4a5a5693847a5a4ab4fc0f92d3d54869199520ac530264b1455c1838607a2a86c62b2b81534607a950c8d6f0974a6846218c421adaa3fc66128fd48de31592369f4710ec7d14f9382ce3e4a243c445090d4b7602a92dcac0b059cb0256a181f25a82b15c0f92c55588e21a9622ac0f0594b03561f81f2587ab81c1b703cd578e0bb95e2abc30414af054cf81ea533a26ac42d09a953be11e94eea8b30904a2c539d8dfe4e72b78c7112de15a6625d9698a9b7110ca6d568784ae5a1a2e2c2570b895b1e0be9652ac5f1174b6355ed889258ba50fc62b143d563e315958eabab18acaea5493839a57b28f2c66923c9517638c945ca8df094ca37548d81f2524a9b7c0ff291925f6378936e91931c0c46448ab82c222aa451c24d1145225633a8894903303dc17d897d1031526e080949aac33026cb0c55e7820a579a2a8c04b0aa13c060808f008c070f1430154c78e22531a9dcc43d27714dae21f936aa3ff10f48ff51e9808e47a2b80c68501ce0baab7fc3b9233d54c63739530adfb0c04a0d56fba41e23143b156e18e125b82b7cd1bb06d95bde1dc8278aaa719d4aa956f58f46557ab79c61d0c3e52a2b78c58f298d4a460f5823125214af612c92bcaddf094c10956af821a03222e9c6f90ba553c621a85b901864714232827b07ee53c4a72451f887e12d4211450b8a16147c36f549b813652b434280e8800b526c00280032d5d5a660e9934ead1301340b287baac83023c04486790615539611e85b9041707cc10545cf8de2173aa71c10501da579c9be47cd8f9a0fc2a6ec27305ba4df2a6dc5e5083d52de08384bb039a4e1aa20c6770d564fc631784d2a58b1a14268528b849246f60b587ba9f4b19643554fa382d61c7c2b54fa182165b227cfc10527513e4e190813c9f0f043424694d49c5b1f8409d406d80da3e7c21a8fab086238b2036c06d1f4210bc7d5842b1c5b536c7d14d1f8c5218e415544878092043424480910052100a062c111267d01b624380c500da01a42138d1f1eda538c7d5843b1f4a3e4c71680971f0e11942428fa7033a02d43e387df29be14547834f87890e3e1cb794f9389125a627c3c4b51f51348612d91bc9a3f121c1ed80590092109c6908d1f27e238b47c98f07024214547d2843b1f565904a7294410a163e1c01b8f8d815602a43224f8787b6109c20185b70df2121c7d2843b1f565394b2080c51f0e348468f802d1f1a1b7c0ff8645095e118a7c6c1f1084e59046908d1f0bc64b149b5928b1f19510621383db090e347c69085151f4a10ec7d594e52c82048402c804908f21914054803703fe147c28586df0bc6139c20f4f93a9c63eac21d8fa51f2614347d34f93a7e238b4a718fab08763e94a5b8487018a3e1c02c804900da01a40378427033e3dd40be9689100a5a6423296ef0f8e1f7c09c813d002a0c847cc889f23ae3e4c7c6827d288217d4a6e82231d4e0ad405181b301d15bbeb5980b51d4e024c25c81b301d55a661ed84030df25aeab44c06d00d2109c3e287dd027204f4007832101663e6413e889f1f2552deb788486a58b01a403784270bc6107c35184a509723e4c753827d0572082c96294b6acdf02ac23156418bc212dc20f54e3890e536e34f8faca7e3121c04e85c1821a5a62243c0c507b6016402484271a42347c7d1843708723e947d594db27e2100c03185c1090e04b4a718e2d013a00dc0ff95db018d538e7d184371f4a0f6c21384391f564fc42868fa70a2a3c1c20185b7018a3e1c02c804900da01a40cf94411f26096c9738f74890f3e8c21b8fa50a1a3e9c28a8f0700da01a47b6819b023604e43f087c9090e38b4237966e890f3e8c21b8fa508723eac9f88d2107b6109ca6d8d1f00c6100c18b85c100b2012418c80372c6617842439298a7e30f6c2138fa3086e3e9421c8fab29b6))) (q (ReplayFast.packedGroup 6 0x1e7cbe658ad8e1e1d32c55c3c52fd562a63d097ccb14f1c3c3a558158dfa1e022adc58f25050cae099832a8a27168c1e984d905da1ab2208c15b0e36163434280e707820c4c0f098150a2608b411498a728ee156c2ab80a908221b74173889f0699629e0be80910882112c267451387821634289924d2e02105413994bab02b039c3428111021e6052c52d181236d128e839850d0945064e27b8192b14700b40188194b143133426880e70b2d627e35586af0caa1e92c4ec3ab14ed4b5e11b92d6a9631fac40394b0b1370254068589985363e82c4bc29523d562563778776b127111c0248053020a4af2c48c39130f1623e0ba91cab11b195cc45c7a50d515f3ebe78830b11338f40cf8f1ab10f11642738498b10b00ac0428140b1071a3cb19588185fe3e32c3fc6572e5a1b6c95997dea513139c33b9288a7c709c49f1587d8be24c1eb8e930727ad60ee33c8267060260ec157587b823257229d1d3a310615f7e3ae97de87e310d41f8573384ea5ccab4fc0992d3d58a607b9628a8ff18eca3f57c98ca65f222efc7030bbd5f4638997d0af8b195cbe254178eb2505abccc63d2f31508e3259422aa631e7ca984ed783f23b5aa7fc04f29fd5b3e02c96ceb0f3198c8bf58778c124dfa442c64b0be6508c442939cb0eb423c794819f1c9161ce360882cb0e3112c27957b38e225ecac37d61925325f12c36c4e709995ea632d97a8b0d718242e8586989b611d2c33c26506d9610638b9840b0cb4c1c3b3586386023e92c30c3db0805617e37c9586b0bb1f7c274585b8be23b8632c86791dc1616633b84d08957136c25557c98ce65f22c2bc64d0c8e2a22a9dc6ab093217c4a9d540d8cee5032534c16514d161560fa9686b0a721241f75829b05220cac28c8510c4960d63ac9834b09f111c294573984ce5ce2c21c685308561363429418b097099c33c830105c561262ab871723fd611e8ff8526b08b099c1c9584381ce0b92c20c41b0ab92e263378b88b07f099c172583d8c5e18dc354583bacb20b925c4c66d171160e6135830ab06f5bccb84582d84ca60b2c1ac685282d60ce33b97d2b0631d741c686db2dd160be32c86a8b05b0db49538766b01b19ccc06582b8c6e0b92c14c82306492ca659491a11741609eba385eea8ab0734a2a5825882a0f92c11c05500a60762a26d44d117d60863608894b01b194cc06581f889a13cac0ecf8d03295e3638c978cacef0274b3b581b861e0ca2c0cd3750ab13a46bfa8e90b02f0c3c37e94a9875e19bc13294a8b02b49e432182e6b027140c648581181960baac07d1bb1105603630486a8b0171c54c04c7950f2e1a042ca58078e2a4ca2c02c0e703c1600e32991aeb003196415657ff845a0d2aa99d181237654cabfec659055d177e33385deaff7464cabb8232abc30934af057f9820603aaa5dc31729755fde899913d0e3e43fabfad6af2e9a1ab2bf9c7130dbd549e32a9526afe30d6c37e9184afdf19d43cd57eda30220326dbcdb72f2639ba98dc35b26355fae33a917aae4305b4b9051b7875251423fbc0c72e5209dc92d42c185e20b023d3c6550ef90c4e1e091b686230c4c18887a70fee0822b8ac3c12e295fa608492ccafcf099c32c83012e715f9633b84e70d5518863aa862099630f04b914caf996232babcac71926412ade27397952ec12ace18a83b52fbe4bc491548a1956e4f5c55946bf861a0db2312c8330c49188631086bf1142483c312c8cd2a651886312862096d70ea45b557e383c2077405180ecafc3015c3ae86570cf250f4138822d03125e6493d56fbadf622b2a31c66f0752518c91057df8cf249f2beec09501ea02dab89c6792e255f6e2ab855509fa107abeccf0103b55f5e1d283a117355f56126830aafa75b7468257d18b1e1e5abe7c87f07a15f3638a83c526515e3ebc7838eaf970dfc322572b89ce5caabe4c6090d555f1e389858f24a15d8632b84e72ec15f1627397c388b21272be0c3c522f55efe1e2858f22f5467e1c8919eaf7b06147e357bb83b21e3c0ed576b9f1a5daabdcc1bd03d15d26ba483d4af6f05f40f657b5877a4e5abd9c67b0bd5505e33182ff282d5ec61e2834aaf5f0e841ad97ad9a92583abd2c7130d065e92bd5c6f50cb61752bd2c58f2f495ea602480470ba95e9e34197a5878e1e6abd1c075006d5e8671f904908da411256cc3a115b15e7e0fa82ac8507193c9e582f104c20a0c460579d82b213fc0984c5f8be6317abcdc6d50db25ba2bccc6cd062a0edc92d818b25e2062491557978e364ddabcad61909a15d6e13082f12eb55e4eb1980c6af23496c92a978f84d60e72bc6c67d0bd55e2e0c28ab08287050c10e8352af130e741c543f18b720fc2a8ac6c72a295e1e0cc8e46af0b07241a6578384e20eec1c557818e1617aabbfc6c90da21d32bbec05700b217babbdc6430559202611088090fd95de60478232aeef4a64266577583ea08cabb9c3cb20b93ce618a8f38adff09acb7f571f862e5c7abb8c3c12865347e68f86aaaedf02740ca576d836a0792bb5c7ab03290a0e4088282a6374c6ca925769843a5c02bb3c67b0e2217b2bb2c04700860aa2bb1c683078645eabb0c459093d5d7e3d58196aebb1c5c990575b81621944141575981160214185575784b20c2abaac19f20995d4e1ee84629fc3093c1b44f3987720e3c31c924e9cbb) (q (ReplayFast.packedGroup 6 0xc3c5fd8474945317c4315863304161aa43558ca90b5e28945148a330e8630f46088d8b8b5e16cc222968f241130462d78bdf0dd60d5436c863d0db61b142938521026615f48ea8763117e231441187b3064e0c3c608838f18830e7c1e84a338be218ac319988b0417082c6208d8b0b6228cc2f8862b0c661a9c6e1811304b21b642d785b30d8a64fca488d770b723774024844508064af482a4d8b8be218ac3198c410d4e082c12c82ed195216bc2d885b5196a30f465b86e32b3637a42ec8d8b04663b845a893cb118a1ecc1aa83d4ab3716bc5148a250226096436686db0da616c4362843f25864af4acd83e09883082c3d24c3f8b5e2894176830506122e745a893cb118a1ecc1e783a1074e3044bcc8b0a947730fc2f98c40946728cc2f98a3a84170bb41aa8ca90db218ac362946b04160124022807332a71d0c293546b8d9a1b6c2d789c71452432e978839f0c0f432c418420b86ce3bd42f8871d04b20bb41aa8ca90b5e51ac044842732aa09ec18092332666654c61e8bdf173a181c98e889118221fe4bcc91c31a76082c69e595399520d5432386e9186a0bb4ca98760b2ab0bb41aa995532ae2eb45968207064a2fac69d9799255d655eca98830b2ab16bccaa546ba412227c184946ab2ab30f45ef8b510dd64f2cca9c8c50f660f52ca8c6330c561a9c77d81132411653e36686db0b6216d41a688a30ead653628a95a7ab4e34eaca5c63d0c560ab418083072465652619094f4b0cb61942dd59479bbe37442368cd4b28b0ed41c94d75975a081c6ba4d9f9aee367c13e8ce0b287094491958df8d9a1b6436d86d30d8a06ec0da93789b5716c42d998de9a2b0e4c8e5943c97c716bc2d88e0b1aee36ac68a832117c5650636686db05a20b341a5593f8b5e16d414a8253042964f691981e90c6618f41e08dcf03720b9ac9dc6cd0db60d2c1a7816f037618cc31e83c92cce0b92c9cc34305cd375e50f91c2904b07941a581bb069d0c9618786ed04c6081c9ae8825064935c66b885b91bad64de36c86c5326b111c292593185fe0e5ac94cd6d1bce16e46e855d7824e575a95ac6330c7a4ad491954678b5e519ac93c44d31fd2f8e5f18bdf0be62f82c88cac7157e17cc56158198c6218e435453638cf24d8abfdcfd9033a3932ba2d9311e59519e27b86f928cd4d660879756a583112c960527fb23e5e649ac83b724fe093c38d831525e2056c3ae9929011a05fc0bb992703160624c0c97fb09ee63c4c8885230ab2155c2c4858d324a107cc7997448bbf4a7c91685deb24f0edc93f817702fe647c9ac824f0e360c54978815b071e649cbce8277303164ce808902b04fa391ac98c19f1c99606638d822f2e8e6062c97c64f2c1964a69ac83b724fe093cc948368b25b1fb40a5592b873a4832c94d91f2f3254fac93d72d04ea08cabc7d78f0711649601a822f083d4fc631493f0b24747ec6ae59218e861e92c8fc3b726b249fc127807f06d2011402495eab14b6294453591d89ee495aa26d44d0ecd46aea5d91aaa2df185c30c80909dff45bc8b384a71dfd646e3d1932ea51f19dc02c805308b24a3ac8cc66d302917b633f82310bda505ac8bc60d2f0154661d49518b22b1bbcaa3487780aa01642ae44738e360c5c36f446988e611a443b59138186032432c9632b22313dc2ab86df0ab21bdc37c91ff07b60e741cb8403098a48fab51c0592d45643e13b9228b023198c3be5609843a6042a19ccab25994a4618a8231287a50cc948834b02e258222dfc8cb2332233441188cf10224c443258263061e5494376820728460a0419298d306520e942df8435048e20ba3dad60f0f6a5c5a359c66f0d6564361bc834cb21710fc21059098f3e22dac83c6b50ec119a63838668b20b1bdc3d3590388c2038c26b59018dee549ac7fc5b10b5e186aa53d311284523ee1d286b391f61acc35a94a68d67488435988fab1fb4ac4119570f87465c122f7c3a50a6917b62f785ed07be5c3ac7dc6531fb563e618788ad0dd660a2c7bc257042909d618d8275071d63d6b1980c0aa3319bc8d9887f107a1acca8c58f388b66302c78c6f72a7948461fd85288cd319a490858ef8e0a1ac2c76c7a531d707a482953ff8b0a19349ff5837813a00dab69d20f2da55be61d296f3ade660dcb7c8760b1d3077405181e09d8f3b1c0d78f7cb0db1164c3658e7877e5fbac72c23f05ee20743fd87bb00160822c71c04f25ad63862f991e490ff4f2c43f91b2a5531c0495458df8886107ab7ec6592df9637604380e8aa931bfcaa456ed8d4e5bb435458db8c861262c6bd8d70b45636608282cd2fa95b2e0d996ca9df34224a2f8ef8b1af22ec9eb58d5874a5c22c69c28501f60a02c68c2412e3932c637086c91961633e118984aa8131bf41d29408b19b10542665409a81220c2c65c66f0f0163261d48786a83f0ea4a0f52678752499aa4bd2170f0d51760c894d504d60aba311c41b30824f34a2e8159248d14d63c387850c46525a0a1c1430a69631e3fe8828a7d319f411784d3099a038c9f458c582b66102c61c6970c89630632b97de86bf1ef4414835eab1b55f43564605ab1a18129efc3ab27bd62fe26698bd888210829edc56327b562ee1ad98b6b17315bc2ca575f9f1a5d7ac5bc3ab26b650eac5ac1270146065ab35c44d2cd562ce1ad86e70e4562c62b19186b15f) (ReplayFast.packedGroup 6 0x1ffc10586cd0db6246c1da943d25e247545f192cd0ffe082c36c85af0c5616c43628d5b04ba32e4656861a99730d9c3a0950e97c718cc2d7862b0b62022418293630206041c6ad86ad0e8258e248dc7ff041616bc2d8891b04f62f8c0448cb92c721d041ce8d430c6618ac9ac81110d5932e6319862b1ab64d6408886aa97c709ec1ce8be298f3331469f827d1a752f8e31e920d2386350a4b4c5b50b6601f4bd1491b8ffe246c5f18ef512d12f8e0bd86cd0c7a1b6c12c92af24660edc92d8a3183620d4a4b4c63d0c560ab44a0979903d1246e3ff820b0c7a16bc31585b51ab6350c12e839d2b32246c10b82ac92371ffc1b3820b1ab60974319863b0c560c2435186a100e645bc8e9979900a625a4268891b19d2033c4f247ff8c7a18ac3ff8a3117c6350c63c8cb7855a0e7263ccbd50ffe28c46a18c790416356c36686db072e50f4ca1834f13422672656c44917ed31e602195090d9a1b6c2da85b3013a00dc1cb8127321931d637f96de98c309441194c5f9a5e340a61fc44f31fd30de1269232983b10acae44be39462082c6ad86a11ab928c62d885b517c6653c087816f146209341198301183a0e64a1e8c258362079260ecbe3041637043508dc294632f8cca7816f0d9a1b6c518834a97c7307436686db184a0d340b781e923a207bcbcc8089010e2f8a612c34303d2260c6e74c1d8d9a1b6c1a5834f037607a260dc089010e63fa608c241048a358a3ffc7ff294a565423a4bf7889e149a3ffc6cd0d8a1ffcaca874c97c75424c9d834325691ffe3ff95090c6618ac5f186ab329e05cc2bb8a1497c7011ca8486cd0c6616bc31585b50d8a185c30c98f70e7e564c356809116c74c8cca747ff93c62f8c3ff49e38d9a1b143a6869f0e951ffe1058d5b0bf31a7c6ae420b8b62082c2fc89e30ffe2d8c6514be3808e112ca8486cd0db604440be8091049620925b1c6c50be21b343a6844b17c61b3436d85af0b6a08548f4808716c52f8e22586cd0db616bc2da821723fa563c5b1c08b06960d3c51d8c372b091ffe36685f104161b142fc874d13c61ffc5b180c532992d8e5b186cd0be2082c36285f90e9a03144f14b638d9a1b142f8820b0bf21ffc3a68b630a1a569a5efcd630b7236425b1cd430d9a17c410586c50bf21d344f1844b0e921a9431e85af0c5616cc1ce82ad14522c96244840294531b64362852893c732a43ff85f90d9a1b142f8820b0e9a5424319863b0db616bc31585b30d56653c0b98a29147628544f180490a2a100c286849f015e042c0488307060609341a58a311a762d8c4ce8b2496c71ba41038bad05062d8a50ac5af0b6a011c12992c90429278e319862b0be21aaca84863b0b6216d45ef824d04660c04182994101224b144c39469142a25044f1820713ae136c6b74bdfb29e1b3436d834b1462569a51dc5b10b6615142104a31821e30da514c6cd0be2082c36285f90aee1d32511cd610b7235fa3ffc5f90d9a1b142f8820b0e9a15dc654820b0b5e17e436686c50be232b43ff8c3d0e9a18cc36d862b14461aac176994f02e628a45a8889b118a1ecc5f185af0b6216d412692c3060a08ca514c30706124b0a3ffc5af0ffd288e2d785f9041632a451186eb17bd289e326857f0ec9288e36685f10d8a1d342d78cad09b216bc2af85a510f61ebc3ff87628bf317c42fc84748fff160c55f45f9841616bc5148cb70be217e43d28df88bf316bc5148cb70b6217c41058c3d329e32d42fd85f919521b3436d81731462288c9618305061248cc97187fe944718cc315844b0f4a1a9a3ffc5b10b5e32d45ce866b187a0bb43718a2714462d44185864f279609840798c3f11820d741ad8811240e1ee414093190ffe57c2518c5af0dc61b3436d8307060609345a88b9d06960e7c43f4a29841632a436686db0b62191c51482ed17ee32e451d960d118a1ecc518824d17c70d2c1cf83d2946316c45fb8cb90be2082c5188a292a12653c60886330c561e943538be31836044c0b696a4982364fc3d28dc297f705bc0f24bf78be6082c514994f0f4a2fec5878bf702de35725fdc5f10c5618cc35385f30b6216bc2d9815b191a370cc9f8d770b72377422284032532139c6f4840918f12fde0d392af1ab928c651885f3146d2fc662f8c6096ab09f46694a298be211d631586333115082e2f886330c56082c35484750f4911de5aa85f316a511d651485f10c5618cc10586a90d5632a43a1847510620cae4e389c51b1630ec5d68ef50c8e0d5431e862b118221741958b2d2b1e0ab490480af09d613bc61294c108ee3072195c8bf10461ba436c86c5040e0caa23ac5f10c5618cc10586a90e8632a451486ab06aa1b643628bf117ee11d4022852697ef01246c5447594520d54654847517e31b3436d92f1073e5f3a23ac4750be218ac319820b1dea28a435592090222569a23ac5f10c5618cc10586a90e8628a43558ca9088a28cc23a93d694671b64362857d0a4111d6319862b0be2082c355844501123bd451484752386569a195c32b0a4d11d6460885d0c6618ac2f8820b0d5613bc27584450d521d0c77a86c5195228a4374864709b20d5436c979908ea2fdc5198bb717f62fc25fbc6d90d8a2f0c5fb8bfb8a4e0c3c099944c9467191c31e862b30d211dc2dc80af055a0e546b34475917e208c460885d0c8e2f746078c7518b6))))) (q (q (q (ReplayFast.packedGroup 6 0xc944e389c508d21aa4ca892f288d3082c17f8325165a27144e385af0b6a0d9436287a324060854319862b0c2e11a435685a9241204346cf45a98c6618ac10583650f4611a4356861705fe0c9459689c50b5e30f42da86c5240608542d492dd13162eb22d4c32504161b342f882ff165a16bc61e86db069a1d5c1cf9943076a2fac5d69423301e5492234c3650c2e17c42d78325187a082c17f8b2d0c9627144e386c50f461b345d6880f22de48245b143258b6a16bc10582ff06ca1b143d19203042a18ac36686330c7616a41929509329e4e9c3a4874b02e628ecac886a3128645bcab8810b020a0c14268820b0f461b349d395910d8a1d2c51d85b50b5e0bfc90182150b6211a465a8c7718ba651c2049345191511a636686c50e9217c42d884690cd62f845db8bc3328e10249a28bc888d34d14234466b910e081c3358b80928718ec2d7862b008628944a0898728d2081c33589d6864b16a42da85af04160bfc1b286c50f46480c10a862b0d9a18cc31d86d306ce250c51986a71df6044c961964d2c9e0c2c8fd83251566261c4c5c2071a750c961b3820b0f4618ac31986a71df616bc362920302264b0c4a1835505da262cca889a9064a261a4c5c98b064a26b2519c3650b520d9c362820b0c561e8c3bc82ff146634549ac8d5c9467082c1b287a30c2e56445fb49e5ac9a47124a1c6c504161e8c90182ff0d9a25044a199510c2e4c046ae45a984160d943d1862b0c661ab42d481111ab916a61b2820b0f4616a248dc44f08ed11a62d88b53166a2d0c59e8409328d0d9623483650ffe356c61a83650ffe56646ae820b1a861dc46a9869f1a9e350448d8c9306b62f7248dc6cd0db616746a88d57089e63fc04582510af615041a7484384ba649a23bc25b31fd11a623484770d4a0d942d4c7ff1ab911de10582ff08d217c41b286330c561a9c3ff85a908ee1dc46a144779a9e16c42d799110c7618ac6a9859d1aa2210c2c0849f08ed210e6a9863b0c565d347d084991a62066c28a8d028b5316bc2d88cae88ef16bc2d88bf118b911a62d8820b08d216a417f847706ca16bc2da87ff043231e22d4c62b04160d9431985f10d5611a417f80c9091216a43ffd2cd03de05bc0f4808b1b9d16a62d785b50432569a234c5af19390d9661a820b05fe18cc2d7862b0b6216d40448087042a186c1b284690d56043427881110b5231e45a845a98b5e16cc04484030b6a0bfc04382150b6211dc5f88bdf0b52331c05899108b5316e45aa4469811216c42d780870c3616d410582ff042a18cc31d862b0216044c3538469090e55c45f885a91ae21dc433585b91b6119ae6b78cc708da35aa2d4c5a90b7211ac6b745a999a611bc6e944878c7616bc31585b32b76127c2014469811216c42d780870c3618ac31981130d4e0c1491981050216043c176820b05fe16a465a8b51173a09843358cbb198a33a469e82bd1a860f4c3b8947f1086354c2348c5c88eb0d6c98e4365811216c42d780870c360d9404485b10b5e021c30d86330c561aac0888d5a86cb043c6ad432b8b5e16c412d861b0d420234c91420b8db216bc2d886c50ffe121c12e847506ca310c2d78c3d0c8e27144e384870ffe082c319862b06ce45bc3a28741175a203c3568d8b2b1e0cac48d8b2c901f0bb41848305165a2de4103942304c2203a48dca33280d121e24383650ffe082c2d78c3d165a3bd46ba448786ca271448d97990ffe082c243491b84160e5c6e044879bae356a1b2c3650f4a121c1058e0a890f0d94acc87fe88eb186c697844f2922149a1b2c475147e246c3ff86330c560d943a08cb90216560a1b2c7ff06ce0d9448d820b0c661b642d7862b0d8a27946e08d630d561aa4243995293cb1ffc1b383651236082c319862b1b824e646b1802b0d562794086964e93cb022427780c288eb246c3ff820b08ea32b44f28cef1b662f8c6b18dc09b6711142258a331bfa56ac015939899df0d940bb86330db216bc31586c5219633bc35586a9090e1d0c2904cef80860d54176810b28d648224f2c7ff123611d4656836502ee010c36c85af0b661b1430b874521961484243840317c6042c6b1916f23a6014c94789e51b6a36cc2538ceea19705dc9cc802b2c9e56ac0858be2995b32b482ac25d292132b6319862b29220964c45447592361ffc31985af0b6611d482a8d2f195a4b1420190cb04b26232962c6330c561114355829b07fa5d32865c7ff08ea4154697891b00860d5436686330db21b6c2d785b30d8a100caad988d02fe0bb408592bd21964b0a697c5af0b620974697505588ea246c3ff86d90b5e16cc362836506ce121c5f18d63195a11243a28de9aab6100a5f1c6330c561aac3a086ac88eb246c3ff86330db218ac3628be3195a11d46b199530d5111d65f18cad12361ffc23a8d6382160a6cc4c9757287a0e62656c20b1b812f8e3ff8be317ef1d14ac54be38ffe09745fb491b92362f8c6564bf78db216bc2d886c517ee186a6b0cccf1b6211b46da4d2f8892186a656c7ff041618f43158ef52b324cd41ca8dc097c7246c3ff820b0b5e18ac77a836506ce2f8c656827b072a37046b3861719724b0c103898a995b246c3ff862b0c7a3bd41058be3266a1ffc105862b12860e5465c8dc097c718f43158cad055a2f8a656c10f06120e546a14be3872a37043a08dc29237) (q (ReplayFast.packedGroup 6 0x5b44148d5682db16bc2da8cad1aa233146a680f5085a47546a0816b2396022c0b682171a2e34ec4f1852f06a263fc43996951ab532b60ba81b72615322e2d785b3088a5a4263bd4cd0165317636686d918ab015402c85589887014ca014c3d85762062605c1792ca52fde08f922a97c316bc2d895a280d7352c6ec806b1a0e01140ba92a503d207bc0e081c30112021c03a8109021e4ad4ae54bdf838207a25eec1d30ab12f2624696ae97872abc2bf8a86976f16042c18c54965b31ec54f8583190129ae086848d142b03244c3c2ff0b1120a60ba92d2880f014c59643eb8b6216ccc85420d8372599a035cd4b00d6334c08487fe80d70fac10681991a66352c03581b503d101ae03583eb041a101c0cc8d331a9656e436686db327a302c9f944079a960fd608787fe87d701ac6d2824504823644a528d6a841b0fac6e9806b1b4a059c1068d230232101c6698829026e0fd407f994f1b2120a60358da50b5e16d41908d6b1b6220961508218880f0834691811907d6374c0358da502ce16bc07e83f5026e0c84ad08d6a87eb04640268dd300d636940b3803d0b6216cc3ed87e10fce1ef4213842b1ba25a34210420d87d6374c0358da502ce00f42d88055130e0fd441487e1104a101c678804b0f6e1fe450a8d6b0642581409b8d33022e0054104820d173a334c13e8d9114d60d845db8bc8973b16d42d98043306d28561f58dd3104a261c2038cf100d652946c8804b1b4a059c01e85af0b6a47f410c8d7f04f65602203c3eb1ba620941fa87e1130e01540358da502ce00f42d785b5142a36445ce8d6b008e575c69991fd2b2a08646d88d7f1bb609ec1508bf719a61f142034b9d87ea1f8450a8d9107d6374c412898700aa01ac6d28167007a0c84b0281371a66002400a95d70f6e010c3fc8cd304fa082250ac06b1b4a52946b596051a660714ca08f9e904b01ac6d280f301fe03e407e8d9119e2334c6a58825013606e46bf82cd01d10fd61f583f5142928c612682cd246528561f58dd3130e01ac6d28167007a18cc31587bd00a2013c0258dd11afe33c450a808f088648cc16686aa942b00f41f58dd3130e01ac6d281670f7a012c67880511ba216c42d9841f098e37624c3c427086e10ac5e18dd4880f025c07d80b287d7352c08887fe80d7352c96a806a844b0b44b10406b9a964b342038d9107d6089403583f50f8a1b3436d81090206334c6788987012a02cc0cc8d33146207a2112c133044a01f403a81090206637c0f4422582f60fac6bf84071b2208e41fa804f044a00f4bb681e51a6606ec0df8d2319e205849fc9628930f16bc2da827b04fa528c6b54407a59e352a1facdd301fe03e407e8d9119e2334c5ce8db087d708946e9824f24660fac07f80f91b220b346784225884e08921f5c3f5066e348c0b0824f24660cc46e38be1007a18cc31e87bd0fda30f41f543f5849e48cc15a83311b8e0cdc69185af0b6a0fd43f687d5080e36441668cf1035e626c06b8cd3094a129ca378dd11ad636ac1218dda880f16bc11f91fd1ad50fd61988dc7066e348c12792330c6618f461e95cf1b220b9c0d5823f048e37646a58d331ad6376c0819493008e374480a83f51ba901ae319863d0fd201ac1278337066230f49198d231b8e0faeae78c7705ce06ac6ec8d4b1a66040cb81422784ba1d14c9342258b5e16c46e984372b4a37543a2963880d735fc2038dd90666371c40286d90db61b4c2d785b10b66089403581691a9637541f581bd2c02374401582271bb61d142279638844f5a4c2ec8cf1044e040ca7442258666371c402803d130e28545ee8ddb044a07cc77a8d6a844b542c112822119e2176415a81d301de131c6e84bdd930e0ccc6e38171009e201412e8ef51ad607cca85822119e20ad415b81d301d2364400d809b2c9a334c2138bdf0f6d285611c823d1b222edc6ed498782e201540448987046e08e46b58a151b21261e07980890666371c02788050b5e16c43db89871bb658e477a87451ad637540f984372a16374c0838cf0880f35fc02788050fd200f436686db0da616c43628d2302c20464ae781490a5a310c6c8823918ee317404480f317ba0f843db8cf11ba20ae4203948298ef058408c81490a5a1b3436d86d30b621b14046817f07c237541fa8dd097bb1b3436d86d30b621b1404480f3020e0f845ee87b698bb069c0f68d4a9887069ca4f8d4a987b09641989233066e0b346e38d2319e206bcae74bf7809e08f43db4be1809e01346bf83371a45209610e8be1021e0d5436686db10492fc61b098c704112f861aa95b097bf03f407a8dd319e2014c6904bdd9ba610ac6e84bc98be6376a4c3c427130e10bc5e1ca3b1ba12ede3508ddc975b0e5c0f281bf071d2e7604d80c0970330b41038b2a96c764c41c94b55908a490a5a9c6330c7a64e4ca14b5184a2649a407c80f00ae18cc31e83bb258e203e36d880e9687040cb6a4b3d9a2e06a46744b2d808a16d42d980a3024200da559d78b160d28fe68d8d2d0bb23492519c9c71bbd26b64d68d4c93af16bc2d98ef0938f37c42ec8d82935b34f42ec8d5a9317191c37496cd27ad261e21a843b1ba9250e6e885b91ad9203e234972c8cd7382c6ee85b91aed16a6ad38d5a88d306240c5922a86cb06fc8e143258e82097436686c526022f8a105c20b0d9a18cc31583650f46) (ReplayFast.packedGroup 6 0x32fa06cc16d0222012406c82b5186e33242ec82bd19a230e46618c5f01961b3436c86db0da616c43628cdb03862444957817526f1352e0b68d6b036e336a06cc16d019601246618c5f013203643e987df0fd6322c660805526e6045c08f8139197d317e08881ad0352334461c8cc08fa310143e880f501ee317c0b686a319951f462d785b30892100c23284050fa21f1c3e996b318be275c088816d0d46332c6a580d71ac7069c3e54d4b856a0ae4ca18cc898bf16bc2d984490806032c319863b18bd1f462d785b30892100c2328405019618cc31d87d1034e533c6a58c5f89a2335c2498cf111ca585412d825118be365415c8d829a9705b434f8ce0991713a408e8cbf2c0e358a3e8c4050196352c64587d1012a317c6b5c9d702221f2a3e8c0cb080a322c6a585af0b66112420184650d9a16c406a87d10f8a02d462f81110d3e470c0f6808b25b2186a6b1c51519b1317e2d785b30892100c319863b0c7a134466b849311ca33c452e8c5f2c29322e22480491915352e2248049056a650c6a58d830572322c6ca4d4b856a650c0b686a31a9600ec66482b91995352e6a58111056a650c0258d791ac635ec1228d332f6e36126b1c1112385352e088804b05721a8c6a591c31b19352e11d8d332f6e365a699c42d23791f0e2d785b31a9e11140b68403198a119401d809501ea02d43e387c325da035415a8d33328634f415c8d478d4634fa699c7df0096356c2178d251aa2145468184e91a2e34cc6a0816704921eea699c3371a7a0af41998d469a4b10bc403804b2516350477a8d3b04865a2468b8333066e351cb498d3c9537307c54d4d158926343eadf840292d300144b44d078db216bc2d986c5326a100a635c78f0b31317e12882e492d318ec2028633019613642688a928f9733c40f24005819601ac319863b000a25a46988c5f02da353c6838d530336340c28a8d510b3a10dc635846509be13446a684a718d9137e07c80cb0c6618ec2d891ff2532129426984df0a9e218c59e87ca98d705b46a780cb0c6618ec2d785b30806022421e80c909a2353417f8c6a9a0f05b431985af0b66143428d8493195e100c0448d4301920a6c7d24c5f9a62331462f819d0a36354a4b4c00500d6341c687851b00d6032c31d863d015a012436686d90db61b4c3628d1502624de44b48d2380ee07ba68ac0cb009201549b9815503d1343e67892131a1d31ae2538c6a9a1f18ec2d7862b0b66100c24f8111267e1b6436285250c5618ec2d785b3080620a424f4cf18b5e16cc046808b010a05f467884029a0f01ac669c1090b5e16cc66984931d7e100a669c109267e334a638cc7118d9334e0848cd303de022c6784c718b0631c2678c6d90d8a0ff429281752c9e0502669c6d9021216bc2d986c50806030c292808d2b3931ae622858518e12c9699f8eac942b04242498a1493b34b343a6416d8b5e16cc2228b24800b032c03586330c7616c40b6800519a6276404e85c109a647fc63286cd13b232ec36c85b100d618cc31d80cb013a170426991ff0aba31ac6f9817d021236f4c4c976d1b32032c319863d1b960b9c15d8b8498d718cc31d80cb09a6318a4ecc06b0c761b642d7862b0b661b144ec993708061494062849e98d3343c6fd819f19b52766065806b0c6618ec2d889d709a647fc4ec8c659bda129c6f149d980d614342d891ff0db21b342a98cef1be616bc6328c671c0e31ac2f98c690f4227641054c6b80d6143436c86cd0b6247fc2a985af18ca15f42d98e03089256ec6358c1f8dd2307a4ecc5b118ce16bc632806b0afa01242d989d918d21b942f98c1f18d656fcadd4c1f8c8e61924ecc5b118ce199c38185af18ca27643d181e9183e31ac23486470dd263545f94cef82de5992669c0051aad32ee02a8127173932e62d785b3088a275c2018d53091232e2002c16d00d61b642d785b30d8a001422289d7080614942448cb51a06354c65cc19f198932d60db951a800b4a940024c8b8d9a1b1412d84770d424c0403b92ae800b05b4025806b0c7616bc31585b31a06353c07c8005088e14347699631080647846a68d1708ca127cb9d84a702c2350c0608d3f1916219c2704c8b807a16bc2da87bb046a08fc10b8d3a800b353c07c816d1a06032c03586330c761b642d785b10b661b146a88169000a1294268843d2532100c296854f0b161634aad8d17041606446628119012a350c1bc8d47261a06bca4e40059a9e354421b816d1a0605a465a80f900d61b3436c85af0b6247fc6a684a719162e7409385591a2e14bc6328c67195e356c2fb8004995f1b642d785b30d8a11246f44c8b8b6201ac8ff8d4d1aa205b468185af0b6633140cf8d431aa6322c20184651aba353c25384371a0605a407c803d009616bc2d88caf0d424b2c69f8235048a186c3a08d40995f353c253843701f2012c6ad8d4f0c6618ac35592cb327e090c69d4c8b87fa3574625c7710b1105b6065806b00921b34319863b0b5e18ac2d986c50a2a048428d816d191632bc6a88d531a9e32d49158ea12e763314201846f089210f46ad84d11a9a47542538d410e9a1c7c6254cb59a9e354406586330c76015402c8c5d1a2e134497e8d4c995f146c31d85af0c5616cc0ba81b7195e100c8e3849e995f05d40db93ee9917623c6ab416d8a2a16bc2d885b3088a100c2448c8b23fe))) (q (ReplayFast.packedGroup 6 0x16cc222840308ca05b466289d71aa61b642d886c51aa2149421d816b0e3e101c698819d012e02e43e388710ad214b46ab9299097635342ca852f03a6345a113c005064a357205dc5151a0616bc2d9840308ca331402482270fc21f243fe80bb017203ec0088d3f28b2624c6a042279a06014c31e862b0b6213a47c98d171a8228ec0b992df23ae26b452b413d82da111435185f7198a34fc07d85af0b66100c2328515044e340c6a08cb902ce02ec3e387df027a56544ce45f78b5e16d413d98f718f10c9603580490d9a1b14192889d13fa036422485f69467285420149fd80d61b64192889d0d8a275c292816d19fe101c6ff8ce1033a34e244ec5150a1a341c50a889d02da27f43e581c118d1285631d862b2ad525a62da85b300a6026c4b449fd99c633dc0cf8cbc864b01ac192817d25a622724e3c4b923fd227628685151a0e012431d862b113a127a4b4c5fb006d2276084817d0b6a16cc67f8053013600dc0f385fb8db21b6c0dc81b302610c9603585fb12d21b64362889d0b5e16cc224840300921b3436282210e960c9494788e492d325a406c497382061b3436c85b12532155c0dc8bfa92d325a4035489d93ae20a429245fb8bf622744b4c1110db2275c3628d00913b17ec08889d70f9617ec02485b1094a47fc2228515022225a40be81a7113a45bc02a805319ca5734671489d8bf616c425291ff0d9a1b64b63889d19fd25a60be81110d9a18cc31586c50d5225cc95e87492d8e25a467f49738b62014c02b8cf319fa33ac2ec89fc92d31b3436c81ed113b07040dc855c8bf71294024863b0db21b6c31585b50b6617ec28a850d1a0e127c67f8053295a026c0dc81b328e517ee02486cd0d8a56fc06c85f784421d2c0bd832508ef01d40f742218c6618ac23b86ac81b318cc31586a6800b01ac00280d9044201ac31d85af0c5616cc2fb85fb02ea146cadf84032b5a127a2fdc5fb03d1206636686d90db61b4c362807502124de22fdc6db0b6212948ff8c65036e070c36c86cd037a032c02486d30d8a17ec97893788bf71b6436285fb142a14923e1cdf1094e379a2fdc50d0c7618ac2d785b3088e100c29c849e8bef01ac41489d702222c9226fc0951031121e1038d72844316c425291ff0d9a1b642d785b31a9a129c6a78d57088a275c0b68403198a119401d80f52d661f1c3ef8871090e14546a8842d0442345c2ac852f2d12059455182350ad217ec38e98ff1ab508864038cc501ea00ec02580cb1a4a356c3518b531a7e34f415c8239044234cc0f98d411dea34ea243c6cd0c661b643628d030a4a13a468b81730a8258c42bd8d3129be164c2ca816703aa35043a1879481b3001403580d9090e35342fb85af0b6610f420184650b624a648ff8059019618cc31d86d90d8a353c2698ed30a9e354468b84370f86124caad8d531d42167426f8d308f87119431d862b198a127cb59851b0f8e617468145f78b5e16cc2fb8d4c890f01ac2d785b3090e11144eb811102da100c23287c319aa358ca6747c38b5e16cc2fbc445080616c427391fe890f032c03580490d9a18cc31d86d90db61b4c2d886c50bee121c02c91ff25321f0c2698ed30a9e32bc4b44487819618cc31d85af09a22a5431d8633019613442d7806b0bee112402486cd0db216c447289730c360c94243816f02fa4b6444e87a11522164c6f9448780d611242d788e50b66100c2f8863b251a5854ab684870afa2a6a4b9c0cb0c6618f412d82511b26360417282b914b917de319862b0bee05d43e8d1fb0d5517de66980cb12e6342c6f385af0b66343c66a803d0fa210e431d86330196134407c804b0b5e18ac2d88465093e5acc2868a97152a1f1c6f085f702d21eea4b9c0490d9a18cc31d86d90db61b4c2d785b10b661b1402c91ff087a4a6426984031da6153caad8969a54a4de23e8c0cb0c6618ec36c85af0b6216cc3628ddf23fe10f494c84d308063b4c2a784651a4e1f0c686955b09d2335c3f087c92d651f0e319863b0b6247fc26992990b1a16bc2d9843d080618ac28d95690f95036600280cb00d6012436686330c7616bc31585b10d8a10144b487c30fa203642688df112e6145454b8a9511ca17cc54c874d0d5656fc44f49738fa2036431d84050c66032c268863d0b6234346128dc912e6271c5198d8305d60af45c349c7866e349c0d795cc92e73724686803d1be210bc31d84050c66032c268804b1b4e09240b389731b2a56dc15d83cb272125ce6d38d0d1be2012436685af0b621b14a528d6f06422efc5de8973138e17cc1268bc10e9a111c9734c258c7618cc06584d10b6216d43eb88a314662a5a3ebc6330c561aaa06cc6d90b5e16cc362844513ae0444201846501b2533c0d387d72f6e14923ebc17501b216bc2d9844508061194a6781a7261503660b681110096032c66f842f01b2332c07b82470fae30dc0b78c24986f05b46608c37197e317e0b0987a986f05b46608445080a18cc31d851519b24e942978a91195a135a3ebc0f7088a05b40248cc30fae33040d496270fa61f7c3f58c8a8faf330c04c824701ee10bc088804b0196015496e816f26e6045c08f8cbf2b92059c66691d704aa332466382b903e60354a7788030fad03660b68cdf088a032c0248d4b1986026462f80d900ca034c3e987df0fd6322c660805526e6227c08f8ccd02ce) (q (ReplayFast.packedGroup 6 0x25cc07e8d4f01f655946ca497381e64cfc2fd80fb1a7e1a946ae48b5800a0f9c5d945fb916a335466289730bf63b4c0e08cbd01f2335c1f5889d887e4e922fdc973116a335466286cd0db216c42d989c70aae2274220841f0bf632f407b9565199517ee02c8cc50b6a16cc2fd80e301ce00dc040899c938f1b34319863b0db61b4c2d885b30d8a0fac21283e109a649e4047899da46656a24b9c8b519aa16c42d98cdb133a0fac4b98424933b22d466a8cdb1da633142d885b324d6107c9d28973898e335c07c8cbc9287574c00248b599b6331445a8bdf197922d644e8cc1198a03cc07c80f719ae332c45a81ef0d46337c65f86cd0d8a02340bd817d274a5294666874d19b25ae466348b581ee332c662852f2aca336244eccc5103305d407981ee81770d4c12d809b00861b3436c85b10b660b4407480bb03ae59fc8e981790aad202695e994e900f12e43f147fd800a0f9c4a185d914451f8e2d885b32dad1f461ec840a8f9701940a247c9901205123dfc42f0f7917de08d95c8864b278cc7f42278c6618f42d885b5049e08cc8eb833102264eea0b6c05517ed055e028804f1b0104f611a9233266502ee319863b1e0203a40eb84cc81731b3436d85b10b6a08cc16d834c80d737dcaec8de6800b01ac05c8005017633c408181ee817702e400280bb044e01ac366850d0d8a040c966874d0c6616bc2d995bf2b761e940f481bf03821e6a002c06b000a02e405d816d027a16bc2d981e91a2a001403580b902ae338c65e819919ce06dc67c416d827a275c0ab8ce303d2069c0b6816f2b9a33920b6c6330c561f4209ec157027a2c920abc51b2b6604f62d785b3011228ca05dc0b900d616bc2d98449080602ec28d8a152b6504de08e8a68817701ac0028227017202ec09b86a102ae012436686330c7a1b6c657813d05ce650c1a5413d83d206ec0da98df1032348a09bc44902ae16cc2d784030b62143439f8a150c3609443e595b9038633e205dc22700d611242d785b3080602e4024863b0c56040c05d8137027a14340be849f12d207b209ec06b044e02e405d81370d4216bc36686d90b6a32bc09e98f7064a4fcc0dc816c864b16bc2da806b044e02e405d813d31ee112436c8137195e040c02986a100921b34048816f03d205b60e0855712e637cc66d8b3f1b3209f46b9413d826e32bc350863d0c56565415641378206014c22486a10b5e16cc201863b0c7a1b6c3158175080e146c946849f2c32095c17f8bad055502ee34f82268173089c002806b0db21b1467480b901761a840ab813713ae04f429241578e8234ba09bc06b044e001467480bb1a06350405c84490be21b64362813731fe1cfc3d18caf0a4a17dc2be81572b2a34ea0abc63d0b5e18ac1018321055a2c8c60f8b1e826f350469f8d4f1a06059c2d985af0892100c02980490c7618ac2da825104ae34f469d899d026e3544286849f013600dc08b813b2bfe1f8a09bc04f1a7e03fc681803d0abe10dc65785f725ad02ee2d785b3017211242018053009218ec31585b50a2a146c6a880bb1a9e127c21b8101013600dc08b811f027e345c946959502ca08d4128825b1a7634f469f803f03e603fca7f40bb8d3e02e609b86a5088a041c0b689d7064a34ec36c86c518f202e46818525197202ea05cc16d198a34fc07d832518f2356c2d889c71a9a10bc02885af0b661114201846513ae354c0838d3b0486012428a84071aa202e46988d41033a025c0bb923d016a475c0b287c71a7a26b468b880703e6088c15a96991aad04de3eb81371a9e014c02485b50b66055c07e8cc5013600dc08f994f026e014c2d985b50092353c0ab80fd198a026c01b811f1a2e14546a8851b1aa6167451881050d9a1b642d8825923de10f46a689ad0ab214bc6424157864a34ec5188d3d03e6041409b85151aa2101c6ad8d4f0872090c01f8053009216d42d98157198a026c01b8117023e345c0b294fe82af34f402785151aa2356c6a784391a76090c01f81570f7a21cc3df8d410a363e8c2ce8d528f7f356c69d8d3d007e055c0f9825923de10f4afe8d4c82af14546a8816b1a8209648f7843d135a0ff469885b10a36354c237819d151504de6ad8d4f0872340c09b8cc501fa1f5c0ab816702d23504c498d5082af0c9469d8a311a7a07cc0278d5b048600fc02487b70fba055ca6f8d3082af28c469e810500a616d42d980a32bae00dc68b811729fd04de68186330c5604dc0b381691a823544c4986aa826f014c2d985b50092026c01b81170202340c6a78d5b064a34ec12186d90db61b143e480ff1a7e28c469e81f302ae0ad416888712bae34c445a889d13fa04dc3ed87e10f7e1ff4a7782091a9a09ec21e8a3b2ab6514a4fec99d1a8609640b8829b06d21e8c1ca489d833659e46a9487194621b3436d835282af28c402985b30b6a012404d803702021b3436c86db1e0203a40ab81312c420d4a0abc6330c7616c40e981572eed1f26b2c8d5b064a34ec121803f1a9e10e43e487b70fba014c2d985b50092026c01b81171a06124c756813b133a624c3eb47c98db216bc2d986c500a201346a68d17087a28ec6f443259ab60c94a5287d6864b3bd42d785b5064a09ec10c43259a8209242d889c71a9a10bc02885af0b661114201846502da331405c85151a06529465c81671a7e03ec91e40b98b5e) (ReplayFast.packedGroup 6 0x11c8d189f7267a276c42c89fd13bd276e323819713b627f633686b093ef010c02497c48ecf065c99e89ff008e468c4ce804300925f144fe86e30dfa2854390855f0ece27da50ac04300925f144539181125764644ed4767808e468c42c86e3008a0124291857d0ece4c1c45c9181323224ac103897093fb288449f89e13232233c98894231309267603f80450092020c37b899c92e701fc0228049010625ca4cec58712e7148ca8e8528921b011c02486f913a5065e0cb8a048b5716ac9774197921a27fc4f9899d009224340cb804712e6274e32985d4933b24340cb86f913e627fc4b9c9052f4a27dc03f80830af6020499e8369136624c4023897713ce081c1ad85632151243648683c704f1243648281979366069c03f807d03ca065a1dec1a91f01065e0cb81a712e60ef41e188b713a61dc4486808100fe0da44ce49d3810201fc1b4933d072a24344cec9a312d60d6c818490d8746410a0cbc1972ec514de36e8528832f0114024852312e601fc04181970a5214dc2bd4197803a069c02280490a4658044868973077a01fc04186f70af6069c03e80450086007400d858b032e03ac1cb88e926f6453c0d48fc6930f1b043678528877b0ef418a8271003a006c0c7838e92e71e8445b49699f92513c7bb49399e4e5e1c7e949298cca0ab2438c99f0ff6269242cc6470c9e24da425c09501ea31dcc4d48078b562264406935c90031e8cc4a47fb8dea5ea234ec05700a6190c31b82ea87e303ec13e94e510021fec41d87c707e2004c05b4697900e195c4038fb50ca6212c34e8fb7009e3e3c43888070ca647a47c488591c5e11b449489d304fa16e47ca86971f791a760278f8f10e2201c32991e91f1221647178fb5087e1a7434a98611f2a3ef47d8827d0b7224e2438c659100d2166403865900965864755484b9f62206621e9860900f012c755804f1f1e3ed46958d291032022442582d705ba037c4038644909721640258eab1032041c08280870112013c7c78fb51a5634a4b0599250466179c425485980963aac40c8105020e021c0278f8f1f6a18e40fd8233109717943554819809e3e3c7da8d2b00963aac69488191092582c42585e5099212e4355804f1f1e012c75598d905163ea2425cfb5009e3e3c40c8d2b00963aac4248d292c1607ec26484b90466093412886aa909303b4017802d014a029c8f69779083d20660258eab009e3e3c7da8d2b1a520b5c16682dd2c161914b0186ab0a064daa404c189063a5cb2403d6030a064da2402c2cd2c1657842f394e28f5300ec0258a388bf75164a659604844b088c5bc83a316d9088e1d883ab16c903363ac92d08177141428b86de80cb0a349e740198176006468b85fb008603cc36686c5259a07bc0f4933f011a022c0ba98ff064a25a43a586a100c902ee00c85fb01e600142d785b51a5a02ec69380f901fe339468e809b146251bc68d94f11a3102ee00c8d170bf602ec246898728c102ee00c8d1701e64cfc45a406990e2001200cc069003203cc00283e70db21b1499f852680d3206400c4067870e0652032d5b719da03e46ca40198bf603cc00286cd0db21b6c2d785b5044a02ec2fd8849044a34c408e80190db21b6c09880f30056033469f80f719d21ea469d80250446201469e81f3000a201c6a683d901861194032806900ce53acc294223800a0f9c2d48222900b113412891ef01711ea636686db1dea355c25d94ad03ae0d32111c5fb005656ac6a985af0446160c64742238b5e2aa2066c02b0182350a00ccd310bf6010c07985af0b6a216467480f7013234fca3786a31a76033400c805907d610fc404889c819b16d42d7946f000a0f9c35185a91a62216459e85b11146076457f4019800a35341ec8d5b00b6019c0208d3d135a07cc00c87a910962014b1180cd044508962fd800507ce16bc2d885b5044a353c4b98b9d10b2015c02c8ce901ee34fca3786a30b5226b450d4973800a17ec1128d4f1f0e0484438c3e7145108960798224909303cc42489731a9e089607c80ff19d234fc112887092e717ec07988492d920bfc00283e70db21b147c393af0b622e7442c805700b228bc67489ad01ee351a424c5fb000a0f9c2d7862b0b6a1b144ce884910b233a407b8d3f28de1a8c2d4897305fe5abc24686a50eed25ce3518d31167a16bc584897303b6271e25a87e290931b642fd899d00561b6c09895ab01e6471417f8d31000a0f9c36685af0d8a1484b5389fd10923bd4984484981e617ec0618465238a0474032806900ce00141f38d3b138e0a6c69f80f719d2201c6a683d907de21242d482511a7a07cca7549fd8b5e326a4e3c0f3238a18f418391c8933b17ec07980050d9a1b6436d85af0b6a02ee6a780f901fe33a469f809b14622164a378d3d026234eca7880bb1ab525ce6988b3d0b5e16c42da8b091966076445189ac90b3010c2da85b3188517ee2fd897310b203ec07a8ced1a7e03cc4a1817503ce07046cc4859b29e17ec07a80f310b228c49668ce890b3653c4e386a312e622741f585fb01ea0194034806701e600144ce89fd1aa234f44d68d4d07b214bc207968b10b20054afd49fda3861a94ad48cfe933b653c2fd80f501e61b3436d8d17133a339244ec6cd0db222742ac49c78bf603ec07a80fd01e6353c67a8d95329e28c436686db133b0d941a949738bf6)))) (q (q (ReplayFast.packedGroup 6 0x87c10391d12675177618794a888af28cc1d4821f08ae1bf48db85a785e2211222bca330752087c17884570b4e24044c287030b4e087c13d81970caa17743d1953512fd17764c085a7843e09ec0cb932b14660bc41d482610cde24043aa80472fe2169c38185dd0eb21fec32a8649143a28ac32587b5040e16c433988071346427c850845106ee1912324c6550ff609ec0cb932b008e1e8ca9a90a5040e28622eeca35145a288c3139717043a203440993188b4f28cc10f847585e20ea422bc845236d087e5198901043e169c23a86550bba1924bb295bd05da09ac22b4649843e240451985a708ea0114024891f127a1bf449191b7119a21448c3855f126a158c3a8892c8bbb28cc2d385dd12da605c4e045dd92ee28cc2dec3af0cde5b4cb074475927e28d4bb2865905da56f44e1826b130a11d44d245a7843e2404229893f2eca196403995bd13861a8435285a704d626922d3c453120226145198265075e19bc480830f2c1e52a441a86fb0e06481c9a58a2c88a7195437789c8843f28cc3378901043e24fc32c89c30752114c4c296d31159114e51983a91202010c02389a504d60ab417683d3107a4604a2894210e0a235a10fc921043e114c22ac7710ed625ca229c3911466114c176845508af268c4c6896b0dfa0d6c1d492bf28a111561768a330cde0ebc13294ab08aa0c3ca5486fd07a6270222aca3304ca19bc1d794ab07a625b2229c655264e17c4229897714660c3ca5486fd13fd114e519890113462634438896b0dfa1b941ad98a50e45087e49083910caa1d645198043008e020c37788010f4612bc10f8c03131a1c0c1d491b711a2234c3d887b30e1e114c17682ad0c720f4417686ad09b215f41aa874b0abe169c4cc445394660c461d48b54843f020c3ac8655124220043d184af0ff6010c0238453055a60642f88587008a0124324821f0e0a1c0caf589ea843f28cc1d7866f04ca1aec3c1888300725144a5488cf0d6a0c3c446896f11aa25ec4bf845708aa16f42ee821f0621114e5198265075e020c3ac865510021e8c25782ff0ff619bc02180490516114c33b97c50c8a192422886ba88a70bb45198265075e1e8c32a88010ff61d6433785870c921aec22886450d1624eca54830f12de114c4b8493b94660ebc337826529561bec38192f32afe26fa324c01f0102065c1198a3312760c3ca548703139619244ea493b92de19244bd44af8ce6183490a8627322e557414591ed095e11ecb764921923e1954519819712460ea451c893d0f4654d449d924311964664456892111b601fc03e8045008607bc9aa940e947328cc49183a9123e1bf41ad89f9a6b646da4e4c7a30ef11ace1d786b292a309ac92d46b18cde1ac2480c951146619bc51c89010c9a525c3b049518dd21bac4fc4901832e25444a7896f12020ea44d74901921a274432386eb032e253c3379707132220c4b8488b90e0a460448089c892a3254451cca33075226ca519c19712a925464a8861d0c8e27e4375807f00fa0204041890d141a1e1c46587af14661d8a4a8c9770dd628e49df89509473010c02497c5008a1bf4382870313fe57ac0108083083a27ac4fdc673322d1ace13286b293f324344bd49e18ca627824a8c19700860124a289221129e19b4be289509203647c3379421319224024f7c3af11592786023804930d5249e32b8659124d272e02485cd0c4e286249bd1bb23020ec429a49318cae01ca489c15b0691235e4f789a524fe244a464c65510011d9e02280430b7f426478e4197926224dc0cb85bf267a24fa2dfc27b0739065e49b819700921d9c02295eb13de272c4659199119e22344c288d70de61c7401c804723262694187933d127e098c2df8a2106da174c2ea860b073e0ec42f88631145a244c8f288c92ed227824e5c767032e4a7c9a98a2c926f272c4fc8936939727e441881971172460494f89cb267a24ea4fcc76700920114af58197139627e494f89eb0e0a27ec3c049f980921d9c46587af234220c42e6897a93974d4c3b3493193f21d9cc8d89cb12ee1d9c0218047267a1e8c498820711d202c472b49fb8ece065c333935313f527e63fd807f00fa020404189f89467160c4764a2985da4872511c0490b9a288249bc7670092173449b4a15809a317a4fec70b0c1a1d1a4f9c6e9270924de99e893693bf11b48854859874a54923b3c9ff0ece21642f885f30a0627ea495c04d271921664f9819713fe1bf43b3933d10b2277c49549f7840e4c1a4efc9f3032e27fc37e8767267a216494f8785073e065c4fd852b132a0e944d948598dca23344ef8851255224c44f384f710b1277e37280450092233446588510f5e1c849eb855f0afa148a4edd919133b23443d891b48ea31bdc3a84859919e233498888510dca011402494230e42157c29386f7130914ae138943d062a49a411887192e0214aa3b3c767121a28723b3c767121a282a3b3c90d13b61d9c0cb80810106274499e8859126e186c4ce89df1441267603f807d008626724efc6e327ee22fc45c885123024aa4c8c89e924d2277a4edc5f110b3012402385d3141628743b389d100fe01f4021933d126e2164510899d8dee25cc47681ef016239343b88e3e90b34fdc45c9181032e4a7c2818a188ecf267402391a30ece17c44ff8859144217cc2818a2c90b3065c4ff86e30dfa) (q (ReplayFast.packedGroup 6 0x23b22fbc4f70ade17da0f3c07700ea014c02a81e71ad23d9a48bc6290c5e1342486c1af1ef5242e36086c70ab12416236906a9203016402a856f0e1a1562476c59900ee01d40f689dd00b2014c8408ecb094e41da474c59d210123869448d0509ce195c22c86770b6616c4002967f07ce1344be295712b8a237e180961891b7006c9448d0504b6139c33b8459248a1334be981050886474c36286d90d9a63fc2ba93230aad17ee9448d0504b6139c32b867708b25d8424c810b07ce001491f97df061507ce0f985fa91af132c261864491ab32ac0f6412b82e204ac19d48c7a20a132cb6c4883aec61c540e9835290e3006c900927a909b4db407780eb09e6029433c96e6908b006cb35440b820a4ea407584590591004e3ea885701a6004c20547fb87b210a41f945c18b8256ac2914767b016165a3a8d6af01860a7cb19472789ee1c3498946ed8e36154c2ac815b0b311ae61a4941d06991a56073868507764eaa2e3d4d920e6126c15685c71f49181e39687370f5517de37985248bd70f0cc6743738e1a1bccab0428584c60c3c10386ed0c96230445f88b92622204441191bb23220a04c69828526920ca41b98435048a06640b385f68bab006c36b92b324f9174ea92835b1a91172611897010bd916ee017803303290f3683183cb20810e56083884c859710cc1f7421f8cca09b405e82ac840b1c3ca48419782ca051a041c27301ca02b2040c3b50cf209c4171407f8cc60aa42e482ae80fb006c04892bd04b61d22039c01b0226348495e87488093194c30985ce808f0f7cb3f4045803601549824043808211b421893b280431bacc16401f8c86127200ec32107a9006e4bb83cd043e065c03f807d0102020c03983690036259c51e8a37138a0d6c01085f1003a4b0c1ca8831128222e4462865923761eccb0789a9003e0bb41ea4021843e28dc0108a2513c21d9c00e4021879a087c51e89c506b61bac0cb8967072a20c44a088bf1172196442891bb0e46583c38089a913e2007c93f82ed122e0e9c303401b803626ca00fc043008e0b2a00ec0470092174a00dc047009200742e98073010201fc1b4875100360074010801f032e08cc4b08a1d0c8e00e44d183a12e0d00e638a83b9262d00860cb89610cea020c2d889e10e2217ac50e8831118222e440891bb2e2e583c49e89a30cb240841dc924f062a477c2a7834c803b01cc0cb808100fe0da43a8801b12c2010c02385f1121a28744438831127a22e432c91bb2c1e268c13595510d420ab200dc6eb0102020c1ad801d0b6e191c41888c1117e2314988882310a21ecc01085f10c361c8ca11971d0b761c9c35c8701040a10cc1938169008a1a7c1e883d5073e531c00d858f13cd006e0cb807f00fa00e400d80e903da3aec9c0804b05765312022c831118a1ecc62092b080430d6c00e8831117e21449ce88b9237601fc03e802103da4c7a010c35b0cea065c03f80830ff6283c4af960f18065f1c2bd89eb23a2158c81c401d808e012400e85d3003a0d6c33a819700fe007c01080810106282c02287fb04662864bdf84210af627a42b190c3221d01160cb895d00fe01f40f6890b074e40cc1e8883f2332583c1dc899e803b01fc03e8081010600744868a0c803b0d6c0228197003a24344ae40458086012432b86530d261a544e8910313be39a200ec6eb0be2065c03f801d003e011c0248081010621142bd804513c2175411988710d821b240ae834e808b011402489e90a464aa42be947890e3065c00f80470092020404182330c36175436086c92f612116375835b0cea5efc0cb807f00fa010c00d804901d207b43b389e112160e9c81a90411c7a21fc75d869f019e219481b47678102020c486861a8ea30f343a8890d14411d4603983cd146a270c1ad86e7010201fc1b4819712ca0e5449f87510ece2694409c3a12f591fee38886750042020c2f597bf0c0610723b3c3cd032e25944e18395127e19640218047009209ac15695510d42474481f47518cb20f340cb896500fe010c0238455134a09ac15691fb2011115618798292c1d0e560cb804704f60bc4103932b213901ce1e6821f032e01242e68395147a259451089c30f4209e40398659127e1ed41dc89a4872b01242e683cd032e0e5422a87510f4209e40398657124e27444a787b50772264222ac3cd043e27144d787a112610e5632686f3009217341e6821f032e1c3c1ca896712ba1e8413c80732aa20e7c32c8949123a0c3ca9282072376231a1cac0490b9a0f3403f807d003a006c3a887a12f9a01ccaa88659072a07b40c6876711c2237c47687b511b50f3632a83cd2aaa1e7c3a843cd88aa0f343a887150cea1e541e287fa900f1ddc331839288ab0f3422a47fb80fe01f40f6808100fe0da44ff897713660d6c82043cd879a1d441dc87fa90030c541a944af877e09e21e6c7510f3a5f343a8879d079a1bbc3ac80830726198c2578776879b1fec482801b003a063400f8081032e08cc4bb899513660e7c03f807d03da006c0cb80e9008a010c02388e912aa5c140c2914f23763efc7e08f0f107a0ae41e647fb84f21d423c1c6ed28251d4610f8a048df7195433a86a88d7706647f146498cca127222bc3211cc5087e480845713861fec22b89bd043e19243d1896d040e1154023807f00fa07bc805464988ae25b43fd8457137a) (ReplayFast.packedGroup 6 0x1cfc7028249034e35ec36b86cb10ea33bc0dc81bb1a6e33ec6e68099069609346cd83cb187921d670487430dae1b2c43a8d769aff1b5c365834c9af707a40ad8e090d961b542ab95651aed35e6b54992c9aef1d6c31a862d0eb21e9439f86aa9aeb55943554d738c7e18b43ac85890a1a4fd26b8c6d50d9605bc0be85569adf10c497b4d6b8f1e1e926b1c62b0c7612723ecc4a72d421f643e8423d809e012c75b42399ac608f41238239218908f66b190bb047a43426b1c23b0492091485f4d4ba07a08ec80f47fba04e1fea6a3c1c90aa527fe18a89fe9a7b1c5c2ac4d3b9d7a3f1c0d48f749a7325a40d681ab1d45003e15c800e9a673f541dec3bd1d9534be0df945e9a5b3dac78281991c5534a60b294b49a4f349c6948e9508d63a02694c46d08de4582693d15b1d1611c48b647938f26070c3ca489583d21c241e288949a4b3b7425390e48d771aec7304d21821a644a68ec3f9006d346690b94009a2b424c0cd8f2c86db098c327990706d9343e407896096131c2c5844d0d933e488a685c17b02222112683c2670b5e197c32245d58db61752681c12128ad28ae0298a2a85230a44680c1f7042533fe21b813699ef1b2436e852099eb05a40b58f1a99db18ec31984d099d70a2c14e960a99d300ac0aa80e8881b129cb4f87d90819339e721827d201d339602694b301a600043d64ce382060704afa84c72e69338608684452ce5337e4cf9642923f0c3c375891e99b71bf49ec4cd98d0a628266ac62b0eed334e0cc8f1e99a333048024ccbb1d20652660cafd180206145534cbd9c4a399c1908e54997332e47498e25033638da65cccb92002067c78a4cb9833206747b041938ade13dc38689a12c7e064c2ac858d1b5532ce02a80570691078eab381e303ba040c0484caf80ae09440484c8b8a2254b263ec1f9043122263c18889232131de2dc8b4698d31c340c94c5f808200fc01d8e5098875934b27819491c30b649b6864487672d5c1d98ada91b7236c4709832988342b487b83211e8530de37e89f9875227e2612c5f1316530660f48fc88f330ee43cc4c138b4622ec3b24bfb8dbe14845fbc3e700092f7e8c393e106dd0e2618e818907112f067a58321215d2efe33f8271076a08c4a1e852b253a028c17548fb84c623ea5dec9a3045a5c025d9c60930052c961188b248a4b613c2924bad896a164a5cec71b0e324a62154c25904aa0aa25c6c6550cea1e7c3534b8782366522201c4030df214925bcd6332d552db6081949296cb0e34a7b86db063a28325aac9d524b52d4ea1e8b8c8f931c1438187c924fe31f23e4c7031601173e099852481a30924c6840118cbe173a007c23929621f4c068800f00221f22598c1c3255d2c9633e9481082e039c1e082eb04e609bc502803702aa5dc2591c53d0b252c7e43c851296131bbc30692152aba5df49798747089605fc0394a3d87221d7433b845909ce4a24682825b061602240829571147a491426895912dd20dec2a3462389ee188a55bc24b2ee92a6e3ac867324b12a66c748a04952f13b460c4a95a35a598a548c22b0c1e5e5252ec6f70a4d1a2638c867d2efa490420d9425045e188c36a89c508c24f3426b80a50d11188ea12924104a208bc20d87190cfa5df43118553308205640b989a31456135a51ec4592ae2041494c84d09477116c1f24a3993320f9251bc03b007e010401e8f331c32124c7984a2d8dd628b251ac3a52442232c8cc87af0ec61ad48d24a33a3ca48b49c14a2d807e00f4c0d47cb8352047497687e70f965772113cbb71929006e00d822682db006c0b64a2b80364b02407c01b101d11a600d8468944b006cc6f4a23803645ba510c01b2d45287600d91aa8c47006c3114a1980364fa2507c01b30fd283600d940c9417006cc134a05803652ea4ffc01b2f2d27c600d97e093d7006cbcc49e980365d1a4f3c01b25b9278600d92bc93bf006cb6749dd80364b7a4eac01b27a5274600d93d0939b006c88b49cb803651da4e4c01b286d271600d93749387006c9bb49c1803648da4dfc01b26f126f600d937287c7006c1f149b3803648224d7c01b25cd227e00d889e9353006c95949a580364a5a4d1c01b248d267e00d92309333006c9294995803648aa4c8c01b23ad263600d9014930b006c8e949818036470201bc01b006d024600d809092ff1d740c8497b98262df41788b3092ef1d6cbf9497380361b5c18e831b04d65032208c01b08211a0e341867b046525c645b98fc92df006c22592aa92db3b3c0d78f8492d7058c0a248d582f62352402ca311009008618780208bdb1c642f64967807e638a4b2c659307524fe33b893e927b190449e49618eba4f8a111c3b304450c96226832492bf1bac9a4436582060d924aec16f2d3911ce2da847291071a0c44147d188521f42041c461010514ae1da852a846f08dcb5646fb8f3e1bea4aac5b331e513f627e9824929f03d4c4d494986325e72480c4f712011a5e02686969283195ca9d493f88b22ada49ec631275924ee38c9724926b19dcb6e49318dd65bea496d7732055249e020963a9247006c227825b25cd187e3d79199061e544c30f836c9243006c20084fb24a648c405e84a0923f1c14b7c4883862e0f14137822d11060baa48ed1f3017523b62c188f283cf24244fa88ed139a23ac2c081e68efb1bbc3be48eda51e))) (q (ReplayFast.packedGroup 6 0x5b241c88194a17f42fc8e251bd8dae1b6c75f516ba9b23d728afc6f92a2139fe73f916b1d2611b48af4d919b224ef28d7ce8b207946b6a5695c72cb2586422c9834a2af16cc2d8863b0c6662fa744cd5722de3564a834e7fa2ae39fc2358e88a2af11bc2389156a35740b407f9080a34b160c5ca516fa11e3f540ce8e48a2db077c1a281daa187423c840846f1c913c8e0ef833f03b538c678e90c32099385e8478fd503363ca2482c9051c8d24e649c8e171c62067c7874e17833a066c70b4b5596aa46a2722ce451e453ace23096c48423015c0fe8d1c80230844008482f807a20ba74ed1f30699384e74e8e1303323aca71ac19b1c69458601681fb2391456ebfd90929e63027479847798dde1de2848c0f901fe3b72795d4d503b53aa68488ea91e55453eba29092a22f238491d509b900e1bdc1cb4807900e0e5a6cdc2410476426a6c1cd831b35443e6808644a217111c72ac8192c861342728ce51041e3952881d5cd1e79408e8178ecf1f0a003c81150cb863600da862c2ff0f55430e0cd8fc6a17f19941498644a17705840b38f9aa15f302c854c5150935428e36286db0db226fa59ecb3d1a61345668a8fd89d5b199475690a18a1a127271ac19f1c69427e0cc819b1ce142660cc8e769d771b34a7c8ebaa0f3199413482ac9f6b03dc7da4fd79d9a3f5c0d48f82a0e706a47fa50618dde1dea81fcaf90b0a2c12168c2d1220937666ec907e80fb042c03e50378282048c7bb50359fb23e140d59062a053145c75f502780f601dc2bd50158da204c2804c2a3277937666ec8f22a0030a6cba64d6f848235ba6f7cafd1bde2be27fec10500f93d76bc483989d0f3d7474381991ff92f0e1138bc29db33b6428785010a1a358c36f4ed980d23b627e7d24f03213efe7bf81af1d913dee82c8f7b03563f3a7dec4590cc2127a7dac163001d071e0e3961a803f18c400f4fb188ba02b27d7cff31e9a066473a4fa98c5618ec24c4fa3879640927cac62b0c76128268ec99f1a3a28e26f1c34105d52f0e5e18aa6844f2edc113858518a1376e36d86d91bc537660cd8fce9b0b33047f74cfd809a361214ec29d26991fe66ec8ddb213a090c86847c38f8633f200ac7dd0029082604794bc802b1fe409d8015023208247b74e459c8a067c83f4f939efe41740d58fd29f1f022c35c4f8982fe327c2bd4f199da633b2755d02b1d563c627bbd1cb2f1e0e5a7b5c62b0c7a0ac2799d24f072d0a7e146829f0c893cc609081949e2b5b0c0614e5593323952782ce3f2eaa3c7277dc3bf03c13bc6220842285470a3c1514ed980c6126a762c1410e2a47e275fc1792725259e19089669d7712544c34eb984ce4f52757c09d2c692b963ad97672f662b948f64ead8cca127a755c19f1c753aa60cf8e4a9d4b0c5c4384e8ba05a0f2c82f4e8185c20b9c02b864304de09cc51c4e558df2484401b4e518df253b2721c9a309a138de1dc944a854b0a94b584e2f8c5e5dea715d763078a37a2712c6f70a5128e651c80369c471cfcb3e4e199b8e3c72705d4a504a60a549de86de9c1300f4020803b1c453756b3d83e91ba936160288d849c0b10ac2188fae9b6336c478181631e3537666ed8dd89c07013c0268f709b3f367c07f80fb1c8937f601e803f007638622d4c5a918f22d1a6facecd1bea3e0a6fbc45909a137d60d790609be3571c2c88f008a6f1b2429b4def8afe2c126f6c63131b537a638a86b89bc704c44ca4d7baec61c546bd86032b8d37860d58fc69bbf2b741ad8b029af7040404d8d7b295937260268dc89a73133c22f842092d325a469c8eaf035e3da26c8c0791409182e6c8860a9bbb0dd436f4d9181fe36426edc247047e09146e890aa9bb337446e54dd7885641e26eac5b50dbd374e08e95e89ba308d4ac482389b97090412490a295cb0f7c20e45b9807e16e421a8ae49b93013c0258ea49b6b01346da4dc7a0620c84805496d92da418a6a3cd470ab1369e6d38f0e9b6b012c7514db38862530a6d8c16702c23dca6d4c0570121369e78181a91d3136963ca85969b3f38ec07e90289b373ae407a8e3a9b33366c6cc490d921a3b126cdc0fd01f2383a6ccce4501ea3b126cbcfd91d9e06a47c2490d921a4162305d48d26de3b62224c44907b62064305841e9b2b18b431f849e9b2719fcbbe42e584e64df41724d9181ee3b126c5c4892bd9361e02c843d012136160258ea898ef09f463b4d8381ee03ec7074d81823205226bdd7a701d934de0b481611ef91efe02887be9a5759c40ae4d118126551267dc5831561337632b9886935f197c37891ae80e301c46ac489f9156516c27448758882151423bc1730af501c6adf807081ab01049d940719c121d643ad87a50c6a35ec43a889f0c5a1aac30c860d0e821c746f786d50c7e1b0c6fa8d9b1b5210dc07f824502d603540b781750d2e34ac6888527007a4a6403884cd25f2216c297856881ab366c6d4824501fe1d6c31f86350eba11dc0489615020633742698cfb00760254211804b0f5a4be497684a72c5603540d382b505760f246e6489f8eb61b2c31f86350d861d6408787a50d421d340bd8991113e189c02a805300b2134c97c8d871bea381469585d90a5e27b243ace0902fa26bc43a92af1aed26be3ad87590aee1e9243ace091af61b5c365901b0e8621d497089af1aed21d670487431b52) (q (ReplayFast.packedGroup 6 0x494a987c0f52969495e32a930ea22b34dc79250d58de6551c18a90d493af1b1436c89d70a4d08e612382389ac700141f38d62a1ef266492b50d593aa0e3a58bcb1721a942b636286db0db22fea58bce6b21ee44547a18b1721594d6e122824721f928ee659834d24a61b7451d535984aa084a7e8cbd11c9f158c5e24e1f9c3e115c7274f7d9fa2416c0d58f7c9a0f00141f38f949403341c1338a00a6ab1b14366874c9c2b025c04c8e14a63b02640d68c3ca46b48d48fe4d399a724c74a20534d8c5e18dc3554d398cee134ca20860d1a714d2604d95c7045a00da99ec523088a4fb299dc60d18c13c260b281691e11132e26596daa66b013c0258ed4a657123403894f8a64f18c431c86aa9f47410c7d19030a63f1cb439b81712cbd1ac637586b0a63b110c2674fbf9f7e417298cce3f033a3f1a644c70119113dce04382168ea3044c3a84ce582ca3dca001d4b319ca1eb43e9800329154c5e08693172d5d3dce0b58f72a01f010401f900e8ea31d4414f9317a79e123a7c0cfd503563e024d7c6c30d961d32399c9af042d1ca639987290dbd4c4e08694d4a61b1c3c35c530984620d2282cd05b20ba167482c5307a326297a982d8832af90f96222843f07c932fe3278cbea6031b943914eebaa563bac35549a5916a269297ed50d013a5752474c8e9211d4be653d858118294bde7bf90750a5e421a8d3d1a720992696c8289a4a5ab4b5484952ef841e012247dc64f11f54b9e19898aca5c70c04b9c52e18d8e1b3c3a344f189e213bc04852df811a52fa96ec269006d4b5e19d98aca5ab42342ce908491d323a4844524b8f4a44e24d2c9a52099439e2c9904e934b433c873904f0b2619dc3ae8bc30de63374b74923f07f20ff413b89d5127e2694b1e8bfaa1cf4134873904f0b262f0c27391a7a09616748244bcd9196548c3d788311799439e8268c95192e30048678c2b18f62f0c1d2928111961ebc4189523191d433e3d290529ea73d4c880832121653ede76581af1f0132be3468cae90431964925436f90420dba7a8c62f0c6e1ab26b6c0050b72249c6b64ef7b0ea5b2470b4e87a34e6462741c5890a1a5f1272ecef721ce433c0078fb69c574b1c288916e8cf7163cbdf815b0cf638aa709c293255a11f4322445586b61b9c22a4b6f9cba39947438e831ea2384c1e582bb094e2dba802c58d13462a5a7b2d0051d2e06647b252d196ea2ea461d981717d14b2e05e8d1c9fef123c3564f519ea23fdc0cc8e78a593622449652c79e5239240cc8fd4962f0c8413e8b16925b24b481d522d8d1a5d2a8cdc831191d37b632e8fda8943195c32182771bda128427891c49eb3127c346864499af0014238846b19ad0886319862b04421a9a5bbc3b11eb1174e1d185d296df2ddc9168b6ea2271bf41d2830f30a2461a7acd525233650ea400c31510020d32426c10710993bce33a9726885f05fc9494429885e10d42148ef2900305fc6558c9f13222002657c6990c89303640c97c923fd171e04385c72ada3d6476c4bdb9c5e0ab41368a38965345341e59112963b099c7708679195d0db63c288cb23321ebc5948bdb0c3e0db458e4bdb97b654945a74b2996523032962c44f08961aaa26bc61528a619dc26b52c3a05603ec72352c188965baa95fc44f08961aba95ec005086a10a46f348d9804a008c0298055031e368c59e88d8a56b08bc01b52b3a53a0e72955c3ab20bd0c6e18d831d06f62832181c303060a024294ec3070612024254cca9906994a5e1df97d0a523160c9fd4c138c9a15fc26d8c1295a70e941d48ad2a51b06147ea528b83c20de40ed40db8cf2036ca0c527d8ce649ee30686aa999b341439f8cc98cae5f92663c3a130cd137e15d84de99870c3c38194a8997f191c5a3428591820a14a5341f3999a330c65f8cc703e6332284ed8d906913ff612993bc85934d941644fcd80a63ff27d9c4591d593e6e31f976a9f2311740764ddd819a37741cb4f8b8ada15c4b2647978e261e5a7bcc7eb11551036215840c8d771aec79e4f0d8c5a18fc24e440f87b210a420749679e1a3e6c7d98f8b1f2210c44b34f0f9156051c08e8f0e9d873b0c7bc81a91f99004e45580130fd908e61218249047247f484e5279824e515a934c4e924b31f6c6c0c7e71b01494e502834ca48f25a425d84b92c2d25ce36d8972944b06fc51251bd8d9246f254bc677152d2c2632a8b08a4830ed49485237838a62d2862c16129f53c6678c90c49b0305846c04e378e2a38da6e5c2451b9548c63a29680953716c454d46158cee61b2008c615002113f622f84fc90e332cc43845c98e321722039c44b00e548b62c698c48cbf00fcc7245c78cbe171a021c0fd00852fc61208bf093bf1d744ef4a0b8e2e282a6ebc4391bad2fae8e38190875b16c420f4225844a088c1d683a717d542feb1990bea4570e8cc4e521583c25cdc0938036a4274cbcb2c4cd58d8a3352908d1fd308548265c88ff98b022dfa7acc3e91c5d3a0e7ac8ff903323a0a8f2c1d90a82077a657ccaf05c54786c1a8392952b3b247938f7f1c8e2a5445551d7879a40ba8e9d1fd055937463ac83911ba1431631d863309a5374686281948ff337443fc51d18d9248628e3c75d28213bbe714819f1e053a663ae837d08d21b7a707ce0f033e3a62776d02f1d9e03dc811442f9dde10bc77651c1813a) (ReplayFast.packedGroup 6 0x5f8a5b5cb6b173517ee18181bb122e1e941bc8c2b1f7a62644a88e830bf632e27ded2bf273e475a7ddc47b195d3e6e2c98e169e9b164c7154f3f8b263bda611cc0b0a2a05e4611849896eb0e648294917922e06ec50949518b26425a48bc3030f491cbec0189d30d0e0a8a143c28706910fb637b85110ee23cfc2df4303b1520c0c553436d8e56456a181cc9706da232418187a30a225bd432a83ed0e5e06ec2c385010b2619dcbfa8da332290db61b683030eba1cbc4a889170cae164c33b8ccd2ec224fcabe8ed32c65245e4a8836d06060fb439781bb16ea456cb0c96af01925d34063859312961abc0178fbb122d2dd6379872b0fee24e44f5875d1d7d25462bb857906da0c0c1f6872f12a22dd42c98e831f3633325bac5110a021bcc0dd87f71b46551a4a8c51106da0c0c3ae83ed0e5e06ec4a896190fee195c24685931e324c146664951873a16fa1b6c30307da2542181c30308a61cbc2c983930f46195442385791e9a4d1c33b86a913ea288a181c1bb07da1cbc2c9830306da2dd27ddc60d31792dd61cc8e310a2a33745e1904c86db06ec50981bb07da1cbc2c983030af21cac1cb8e310a2a050466e802b02462f0ca868dbb01750c0e2c485790aee14346668657251e116494e957106065f545b58627190a0db25b5cb752fae2daa642c7050e063212772c9390ee216fa73cc39128c9316646587af2335284e1cb90528b0b16145d843ed954e325c37985770af21cbc50987a308a6232499785010a1a164c2e683ed18560e4c62c8b4f969e31ea62cd21d0d2a015c1814b4f8e0a31445a28b91236e5fb4bad43ed8f465bd49a383ed060e310a509c72f0b2615dc2bc81cf03763eec7de8c2b1dca3e84bb08bc31fca284c5a78c59060602c45cc83a91cf13f964fa8303172254645a24ee5999a2f0c772892c9f7b16247418fa119993eee39785930aee15e40e781bb1e9a33342c48bc31a723b963a190928e73161c7de472f954e3b9439c81bb0f46114c464932f200214449638ee51192140422985770af21ce40dd872f0e1e355c22986ef238e0e4a79fc7590b0e1404064965905fe3cfa7d9d8990216550ca6a4f9b82163d8c511929d25125d327b1d28f2b2d1cbe18383090e5e4a72772c5770af21ce40dd8ee51e9b27d494e4bc1978243ea669cfc919a639020efc1df0666076a145c28b053e16fa010c3a10041398e04e8dd12d91388ec3a8dfb8ee2413a39cc1bb1dfe1ce26bbcf4d1c2d1ce639c8aa70e5615e471181bb1cc61bcc6fd8d771c2e35647a6cd57205135de32b8cc90a021444963848d1aee1aac31986790dbe3c047914dfb8b122f0c70b8dfb1ab240a279fc1df2cba076a731c1bb1cc63bfe3d190968e5f310c1bc973687db195446484530f461d64a1a82ff07da628c77f872f0c325dac10b93249dff1abcc1e981910420ab47b998709cc7398c39cc1bb212d0fb696d8f8707da1abcb9386330e713b961ce904e9cc706ec731904e9ceb2f0c89a4e638e860e5c0dd8379235e30aa69cc92d185532e65e19092953358642df4537ae6e2a620ddd35703761d143a19565018a1aba0ddc537076e55949ab8537037606d40e181bf02fa069c99f80c50a7201d43798d391846398c73a86350c7218cc33980ad1de21c3c48e8cb91192140428686df2d6e0c5c51c4cb9978616247b08cb92b9a3ee273ace751c465c9c3568655178616241cc91349ceb1abc7d287a3073239d2731d56d0cae4282611cf511c464d3229bc0c50a6d2fa690180908bd30aec15e90bc8a6f4cfcab2808700ea040c174853717d21abc2f4872f0c1a308c67786b89847435431e8c2297d3559499f82e900ea14dc0be8e23264e2fa4611d0d50db60e3a29bd565267e040c17485371a72398c357860d1de2308a731d565267e040c17485371a72021c0be8e23264e4ae47728cef0b76596c7314ee58f460e5c86c911d21f63b947f88c3b8796091498e4be999de0c54aac4b7597d230ec1d78b749dfb2664aa34c23a1e63bfc5948c229cbf397c0cf90ee8c5f18bc31b86a69ceb1aac73a8657178539d635586570b1244d2731c9fb2619374e267844122ae16ecb5a98bd0bce134c3178f9a8c7f18fc2694537818a14da6b9cfe91e8606647354537838206f40be933f2aca021c17485371c46374a29bd33f05d209e499f82e90e3a14e4ab28537036e06f40d3859308a633347418bc31ae6446c86b83cb21f1374e306930d0bd317a49434b9b973630ec1d08c0e9b97268c51c4d73a26e3fbc87c8dd31f4d35be7318f3f03323f9233ed0fd225a3eac7f991251cea3d340b18d6e8a6f031429b42399b9608e4855823f21a114de29b936b2aca06dc0be867d267e388c4c187712bee1cac6b981090e6a143428093270b9a3754c008f5c8cfb14dc9b59565036e164c99f85390cfa1dd44a5467d8a1a162422c8ead003e3d7229bd36b2aca14dc2c981c1243a1a14a0c83928a6f4dac2c9853702fa40dc99f82e903823c643ac870f205114de29c936b036e07040de817d0a6e4cfc711808700ea0ba42c9872b00d24c3433e9781082e43549b18eb3072514de9b585930a7206dc0e081bd267e021c174936f1f663bf49d8910b0a6e261c1a64efd894a2f0c7b18efd1d2a3eec80190bb261d3ece7d98fbd22d54dbe33e930ca6d74cfc13c82e89f033e0482f53639966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324c0e385ea8b0b1bcc313860d25cd08e611c8c93038e16142f5472390621d843278b4689c7140c2f88cb10e46149c1aa89a1261108e611c9353190a074c2718585874a30aa0e9c6eb03a62f645d495230cce161451a4303ade65c24187866717b108e611c8c8516d60c0c385d4a92de61bac5af423981ae069c11c8c93038e17ac1d78b908bd7324c37184e3ade60c0e1878bca8473189c306839716d6446488f843b1b5e1c7438c85b10de61d341b383372c7e3c247ce8f430ad64bfcae741d38dd61ba45eb41bb8e161bc4a9440d781ae2a9a076c9eb16a9035e07698af01ad03b606b830305d208240dd823903a60efc27186750c065e24318827104ee0a1c07692c508ee0762271c0d703a60efc11c82750eb60c0c1749027037609ac1c786d10db60c748de86751a1a1624c89893883a7035c1e281d28423644c32c829b217e384c7a841d38472035c18182e9204e08240dd860303a60e64108857b2cfa4edc1cc82110cea1d6cc55871509c617ac2df8d43123917ae6a191f489c7112c185831b258a4c9c2f5862b07d908460b98179153207620e9c30301ae196433a8239204e06ecc55871509c63bc448b92bb01c2220c180984b03a62664962857b02fe05e41a696b7072e0844b9c491783760c0c06b823909c61c54c5586590cea1d6c174902704120c6c0b985eb0af64b1414d828d1a86644c48e94f91c6117ae0e9817302aa26f448e849889c762ac9db85eb0af605cc0bc81d91be212661cb85be87db03248e2931729f2125432b80a1093108e611c830301ae0efcc5587152c62200211cc0d7078a035c18186750b761d6c174820903765f34be086030e2a0734b18965b07da0e6411c8c7b18da3244204904684735b04349823887db196495d82390637482c35c42398b625204b608f8d131a4d8a06bcaa706060ba40dd80d704720c6c3ac86552aaa45fcaa1851107da16fc2c980c9018619dc17f9632863708e418181bb219d08e606b830305d2409c10481bb09c608e43ac865510c63d3448b83910616203c18d972c922f0c0c27183931926071c2af830116d6325c5c8866f25a248844668851230e2f2a431c6550eb24004060829b0b0e4cbc05086a5260a2fdc24c423984720ba4813820920020a6c1cc8a0f0615138e06b830305d206ec271875d122e19541c885fb1e9a19dc962857b02e605e449c8da31dca1ab443183770c8a584c8ca81da8bf7195417490270bf5245e2718303037630ac3d283b71f79138e06b830303760e5c32a84e31e9a19dc962857b02f2219e772913e90c7076425d81dc89c70e5c32a875905d2409c27185fb819247149e78587005a00ac6118069141a3e6a271c3970caa1bdc3ac82e905fe0a4c27185872dd2308c7cd44e3acb2644c33b859322da3c8ca5c8d76899f12342c442398f4a44fc288915a838f1bf464440d786060ba410481c701ae08e4906828784e260e211cc0d7031606241819027038e08240dd90cf0caa45fc28690e70cee4874962857b02e605fc2fd9577006e0a1c6e540d7838e06ec48b86f70caa555487382390d4a1a8406b81cf0396133a06bc917060619540e3955504721a84174954329aa06ec82886a521ce12940d3904316d60ad40738d99209210e4271886325da035c75e42398376071c11c85fb839e413a11cc303122e19540dd81c721ce19dc962857b02fe3e8c61541c786060ba48138209037617ec3ac8655038e11a40c4839106fe55cc11c830b10ce149479f48678caa409c234820905d20e44185837f03121d643b889510a4b28341168694847317ec0e3957306063e24174818923820de41bf902708d206ec11c8c2b1d563f948a942398caa1d6417485870ee24afc2bd8173173619dc35686450966465494541c78bf6195437b81bb038e3ecc11c81cf039614943bb86a50d1e1a842678bef2152388a267c5bb099e374c38c98bc8a4b08e40e78e830bf508e62dd98a30bf60c0c0e38fb30caa1bdc17490270376219c3bb86a504725d84b9881211fd108e632a86f70eee1a8434786a531463ecc3ac81bb17de08e40e68f191f1a6074b1a81210a5214948a98e5516d65aec18096ee847316ecc5186550eb20c0c0dd823922ae2dacc0e812122a52fbe2dd87590b26596c7118515024239fc0ca981d188e028c6328cf890cf17ec0e381bb0ee232e4272c301072508e60739215300a21d4c8141c78bf6195418186f705d206ec60b81cf03963fcc3bb81c70cee491496294d50af605e471141c78bf6195418186f71fe61ddc1748c17039e16ec0e581c70eb208240dd81a72cb61a5c5f7846518463cfc7118eaf239a0a4c73191c11f12457c2948ebb022e36c467086790d0e46aca9082391cba41dc21584e510ce1fac3dd8145007a3c2a5f7c30305d217ec60b81cf0caa1bdc7f98777030606eca6a98711c46145473f8c5b17de0f041b88b909fe717ec60b81cf1d0706ec9364c178bf619543ac830305d206ecc5185bb1d06305c61180691fd219dcbb08459217d3fa632a86f70eee1d642c98f3f1c4602741498e63242a3aec33c8f00982f17ec32a83030dee3a0c3bb82e90376535460b8677258a15ec0bc915316d6039c95d83929fcb0f2c9644c1785d25354104859330e2388c28a94911cfe46bc60b4e838bf60c0c0dd87711f7a30aa65ccb6b20c52e6e2c99871250e) (q (ReplayFast.packedGroup 6 0x2e9c38286eb1656193c60a940b01620e7caa08e7098f72e542ee8c0696e330d45b88bc3174e2f96619870527f622e48c08be70f0a27f41cf80e725752dc65d3972f18661bac5b98c150cde1934c774b3597ca17745b845d18ba2301a13fcc51166a23044088b4d18ae2f5c63d919704fe0984176921d172d31ee1018207009232725ebcbd7169931d61c9954298cb16ec659819502aa494a62dc66526560aba62cc0e32c5d31462c18ca8988f397c79d4c25818e62140644c239f8640ac0ce8e3a980340ec6008fc4982f3f1481d819b1e3530060ce8e3c97ef0d4c1a68c9f13212ca659490f297df24e41bc915297b327543224bd78162315a5e5c35503612ef601a842097632e2c63f8bc5184e5fc459f4ba98de61d3220bc7192f1a58dc20b92b497374adc2124b35a80e4ffc59a4b9985e2098414046698c621964c9544ad8812218444684ad2c1219a25c8d44527f62f4259cc3bb13e2612a592c6f31df92b9662280b116712a668a7957322b527f65d385dd16e527bec2583928bd71bbc2f545ed8bda30ba4e7cc452706232c8cc8b7f13de2eba31fc6773226596431f41b1836a06c4aac497da8c62da2490c6fd0e0a2ff2457c7191b262c923a7c2670602612ca81821d0cd23282388cc2f123e2f3a358c5dd174d185660a897d185917465e985dd1729071e332892081af035cc5781c681af32540e3871501ad138ebe292990c29035e63d84e301ae071caa68c6d192210241df831525e249749948279192630ac33a925117965e3c1ad8c750312072435885d1115e323c1a98e37073a312c2f88e51049e5242271cc7b038e035c271860318560e5c5e5835b0d6332446368bcb0ba210244578c750b122f0c89485f1191e4a6437c98028ba332446368409115e17cc2f8874e89c762a464940d7992a071c38880d7077e19d4928954d3152324c18a8a9124825e3c0e48e3706aa327c27186530c125ecc57293b904d634042e844e3a33622fc42888c1102231ec5e58c2b1722323c380971726022d142f8826b0cb22b9206bc1c73152324c3718c0101ae1d8c5e198772335035e3718bcb117222fc42881c7078a180c06b86b12e2207ac27c93b909c61c0463d45cf8cba2a620a1c1430cd10c9e27a85cf064d1d3e9bf8c8e8d6346ec1878b91198e30aa0e3c1c7154d18be18a978e838f071c64b41d38caa5f7c37799150e1e480c1f1935f04365c7a0e3c1c70eba035c35889cf2e9e1d3c407827131825ba46158c7b17962d1463687052706233442881d319260d6cc5985f126fe323c442981283a71bbc46487a313fa11ec31781d319211d3e0e386b12e9e035c3a78c2a8bc74a3c27386550eba1bdc99795430b0e08e439c972b127e5ba498291cf13aa0dec66485e317f528f632a86ef0f46114ca9a8a3c96ab0d6c4fc49f5876e453248bc3a923651d3e63d8bcb17222d1438297f1122e461464983550f46184c3a749cf8d62071c4e789f50cf219543ae880f2f2630ac5aa857d1192324c1dd97df0d3a20241388bcb168a31441ad80b10a4a164c733939919564b3479f4b5f81622d3a5aac6550776203cbef869d101209c43ae8b4518a202c45a785250b252d3e74b8e930ee239ca4facb4f1855273e0e3974f0d63071c4fa839d168a273c58e8c2b18f61c14358847517312c76407880907766304abb869d133d273e4fa81c7168a0e7406b8bc30b122c741dd97832a8239d473892a50162273c4d24b1d93ea2f0c5a28b55190e2e643378b1c96ab2f0c5af49f5838e2e6c5aa8c2b192a31ec382875d13ea2f2c5d48b91101e20241dd97132a0a612c4cf8c7103ea4e0c8d18c5897531bac33783a9236e5c24466864710a2323ca91937f184a324a5aacb9b038e2ea45aa8c9497531964135875d101e20241dd867906025c4c95d984b26c217544cf978f03ea06cc1568ff7091e53e43d2934d0e8234e25aacc7b16aa22e49fd8bca9737071c5e18ba9192a2d7e5af8b9b11712ea62c48bc30cb209ac3ae880f07760c04b89972f2576612c05385932cb25d4c8bb82ad0f4a17348fe4b9b96aa31ea5afd43127f62ec254cc40115311ac63278bcb0d622e425aac705230252643c04b1d8e0a1e044658c950f5e226a54cc6f91fb5283eba18352937b1164687498d876e0c544f590d50e1e4bc248bcb451722323c8db97ed2e2d220e1c892548ec30764b2c913e8e17254446441d38be228ca0e3cc01192e074c3858c93038e1bdc3ac80d7122e550c2c3839305fe1d845c883c12e26220ca82984b0d3a11742c9917d045a08a44cc90f71a3a14844d08121027e0ff40f149178e16324c4c683931796074c32a8759122e19e41e08c2b18a22d141d280b11b5a5e4c735498d83a61c2c64981c70dee1d6406b82ff131a1d845c883c12e26612c95d869d045a038407389992ea614824c6c1d312a2245c5e549518caa19e41e0830125765ce406d80e70ee25c9cc0f8ee0922f071c2ee8b9091071c640f585031b262c9422192b708391c2e0e986f703a6035c3d189fd08a61c3c3a5874707260d9c30b870b192e32145c887618bba2f2a385c3c10602036c58e45eb900e41822c2c3c104ce2ef4c1a43038cae4914c37861484731b3485641d39802325464b8585047232141cf85eb078232141cf870b03a60c3c181864d0c8e2ec4a918bd68b0b08e406b839f0b0a) (ReplayFast.packedGroup 6 0x20241dd867904e25f7c34e8899189a245cbc98525078e164c5a780b1166e276c5a049178cf219541c892e2913319540e9d7df0d3a5bd43d188c90dde50f4aa3850103a5031e12d86b106721c14063870b122e16141db919f1131245e2be85811ff2624462997f116651c2e38286550dde232442e87a32dea15f438586772fea21c45bf88b3908e2c4c4ab83b7062a251490180b101223934087894a90e30ea48db88d111a61ec43d985128e17164c84b9461169e21c43858ae490e321c49c188d30f662dfc48b8b3290e32dec59788711891031e382825b0d620ce432a875907762484459858512a2164c629870b24ba467c0638b5f167522ce382858118a60d6cc5888a7116646043d9938307aa28a462249218caa0ce43ac892112a30eec40797df0d3a09c4404852492430ce4b7a86b10cf219543d197f50776203cbef869d1012164c84b95751eca062cb378035164912861ad8c3686731ac412d84a106722554388899316ce25445fe892116a9254632a86ef08a621743d1839312a2211c9a38c868e231c443378b8a92ab19b45fc8711861e26dc5c543398e0a255419c871092ab1c1432a88c910ba1e8c2be89550cee263c601929f11a2234c3d887b30a260ea45b4498f861e0e94a99883d163d25564aa8bed0e162fd24aac705139e17743858b848943096c3588651094231fc5fc87cf8dfa0d6c18783a52a661f3a250c25b0e0a0ce42c28c530e1631bc07383c12576301438283a516924f24a9243398b02128419c8c5292a32fcc6338cc317051c2e4ce93828d631c2c358991b17621ac4c8d825b0e16178c382889906b662c44fc88a711635af45c24899972611d45a4488ba306245a438c2f1062120361d489f48d631c2c3588081a65e202440798c107761a744aa845d006e27c4b8f808125ea1a849bf470bae9e1ac663a870b0d62646c40646b18d62096a385cc7504b61c1438586b1265e1e8c388c5850e211c2e382825b0afa2324358871106b6158c88989f916d11c1e03c807706d232ca358c2ff08b71d64a8285930dee036a19cc5632225036eb89845d08b60c04133867926c254141e08a052576612c06d822d133e05544cc86df067246bc0f796cb02ea5ada2f6d09b2c391616c5888b1278912b6c1a846108be0bfc37787590e1e16145029484894316045f641438dba13d4204870710d6222c0a144518b022eba12dc25b184d0f1e2c08c4c84b7096cc5783c684b7096c4388ba684b72e9c61a84a101ae288c1e3875904b619b438286b12a860e4c17f8781119e27f42f683c104ce5c4c33c845109591ac638586b10bda4be438586b10b261bdc2eb840912a226548b2487189420f1c438839308a521c651183c7094230d43d1885d185e2264c2d8a3290bb1e8c3398b0889430f1c37b8a2301ae1d6442e8c350e0a5d3c38586610b0e4e0c46788cd262222344288c3116561b9c2b187250e420d542f889eb076e4dfc61698e1232230bc1f387190ce64c84250822f10e11c2e38599191861217651180d7078e30d4c8d96f527061c2e467885d16564a5460a465188a61c2c1c943c7974e309c61980d70b06263c94888c30f6228f41e393c518610f1e13c839f078e194251ec0d7252222fc42886eb131e0efc13c8c310e02158c392871531560c5431783552f09288e12d8c20931f263c5d349b7875e5b4cc3349959de22e6a4c7c0d70d2a096c61a8c2718664fec45c96bd1841096e301825a8ca32f9c619893116e518562c18bd28bf7160c65245ad8e0a2d246528651172509862c08c5684b7185413080d704b616b42f1d54309ce1ce43ac83930bc6218c29c82e92d9217ea2d6cc27174e035c130861504b6265433b92f9131e26dc7c482e9267e03245a78a231d2a39dc7348511072644fc71383b703920c842d6834894474cfc72387710a223b9470f81cf039247ac1a449b78caa1d646db89b70ee23a424dbc2392f263a324cac5631861263e59580b11829096e1ce87a50d2a370c6e291390b12341494496e904b6340485891a317022e9a30ac615186a5d3c613889901ce0f0495d4899974e1ac65b987050bba2f9a30acc3504c2035c3d288991a0a0c044a686b1185218545d2494d89ce4a3c33b826b247e11a46b1829b3061226613080d70f4a4d1c32c86770d2a16246138dff1c0230c4ba8856322e64cfc54c480d97f22e2cc0b8c7e8e2330142ee8b928c2b1bf459a426181ae30d4130880d1132309c232839308a62e9c34a8c3327f622e48c08b2b136a2f9c94f82850c2a1c4244ccc270e0a195c22c8d0f147a1a5444c8b15175619445ac48998d2a30cc38293fb11724604c658b72901b098461a80d7101a02fc3588c26901b19dc22c87590f46114c17f829d1a091ac65d38be50d2b160c61940bf8cae139c94786770eba09ac91f84691ac631645b280bf053626546668cc9128604fc51146518cde1d4a130cc27186a2dc422986b1072619543d186772fea2c245d38c15165630bc058894d04c22dcc34a85ada3d6395a130c6670b5a19444db87590eaa09848cb880d113211444f58bd932292536101804917011ac63d18655108e1bbc38296f5268e1c2c4c786b1129a321a4c7c98f190f1c3c642c9b324064b6404849fd93fa2f9a5b8cc3516e232145e18c330e0a2cac3a98be70cce27f44578710990b0e745e185891866))) (q (ReplayFast.packedGroup 6 0x168c2b28ca7036212940e98589226a41340e081b7037a3b8c7f78fa701f252d20e9c25b0102035c0588ca918a24fec45c91bb03a60bd460441d384b6020406b80b1072e32a462893fb11861ec49e28ca70362195ca9183e11812281c64e8285169906c662893fb117246ec105859306e21624a918a07193a3024142960f169a074c5cb40c78cf25f9a058c25b0102035c058861503621c140638bd3175e304ca188bbb1172460494f91b7179e22bc5ae41b181622f12063c25b0102035c05880c70c2a06c432b8311017e26f458d951916b90c465dd8311179a4e0a0d8c08101622f4a063cbc517a62e7c2c18705074a28d4940861d11961ebca8b40b18102035c063839d016216245db83712496413425294611ce241346dc8dbb226a070495281bd1dc63fbc7d3909f261e3d240af816302ca050487c873d226102c6040825b018e0e7406b81b10162160c9fd88c30f621fd42d184d9063f0edc4f5925d24aa4834abb8389030618c432181a3015e127c24e85070a320fe4aa38707006d02c60408c8104b6020406b8705018e0e740d883b713d649748c99577063e1614058928f164a16b2058c0b10f4a280c592431fa34a2d2c50197f1164a17ea0d8c1b10b064fec45c918123764a7c2f78c0317f2160c9fd88bf10a21bac38298b128c630149a98b688363320418f845909ce0d7466c83c1115e4a64be281b10cae36bc8218dad27ea47d218fc59306ba0f0488e81b1874a301a063c25b0102035c18f8bb7018e09ac0d8845b2e5e16241db925b078e144a22dc26b176e16242c9908f076e496c0d9914925760f1e1d48b8a8363096c04080d7018e09ac18f83c72e5e2edc38285850b121d741db89eb24b6208428983a908b61bac5c993c3036216840db81c9097e157c97b4513a0ba4a948a4445b81022e521e3c08101ae2edc2c4859322ee1e940d8c25b211e45dc135827b076e0c5492d81b122920624b3b8cef0e821d0c966939907523a4c34b917522e203cc1848c470076091c2b0856529890c7e063825b0102035c05f831f165a2ce464093fb117246045c5926718c50c7e05f8705078e161418f40bf817e25343d28d04863f1c1413589eb24b6483459c831f27f61bac45c946311610c7e0c187050eaa2e243c088cd119632945ca87f30de61c3ca9189f90342471c64d831f09ea16aa1e3c70504d61d742c183b713d60c5492d96e90b2631c49c188cf119a2234428874f316246942fd83a913f22f2c82f40c78102035c1cb80c7078e16245db924a878f02041cb80c70f4a02c46e18dc520a64d1cb748d0503de4b34144817508cd031e12d8081072e035c0638589176e413489a81c10386446c95d83bb87520e945b443718b2644d2063c25b0102035c1dd80c70cca0e5ca9183e1078d031e33283970e0a031ca91837107c3099c180921105550eee12d8081072e035c2c98dbd07762cb489a81d3078f1c445fc43bb872e36f438280c7226a074c1b8c35d0dd6247c4be435d8e0a31ea0e9c67904ce0c0462d40c78b061744a9197148163164c89d408181ae02c45ea80b11906096c06380b103a60204ba78ca7172e2d341ad870131620bc4ba4418780ea348a040c0c70162082c32a875910120eec33c82712fbe1a74040891706ba1bdc8c987710a4a1fdc0c3435d8162195406380810776245c3fb820b2fbe1a7413888090eb21494130859317ae3a4a040c081018d074e06396f532361e8c32a80b1119221740e986772fea211c2be86ef04161d645eb8b4f062a1c3c4c6954707c207240db850120f5074e2c9857d212e51845eb8b4e830f164c1dd8809212e55d47b2818b2cde06ccba984f92436559429340c781622f540588c830162061c063826106ba096a0c3c25b0162031c32a885d0f4619446048261030e19dc5cb83a12c1e20dc8dd87b1107a144a0c3c26118ae31cc26d85a31946217c8bc40c781622f54058825b018e2ffcc8d8c8d06b6550c1c9818710262e3a063c25b0162646c06381d306bb329c19cc7010b090bd6b078b9683a730246538b9706b6158c38086e707425b940cd8bde830f082c22d40c78162082c3ac825b0dee550c063839281b71fb44b540b181622f140e980b1030e036c228825b05ea5d3c5ae83a90e0a1e1446888d30f621ecc9e283d316c20bc459042f583a6061c06d870b04b5074e06d8655030e02c4228875903a6254418841d381b60eec32a880f03a5061e06d80b104b6061cc8d82f516b62f1c33783a9302a234c3d98587312246cc58c42f5b2361c1417a85873122178c188cfd117a23a1c5dd42f58afa2d74c4891b711162c6a0c3c0db01032c741c8808081b702c412d80db05ea0c445e284510e0a061c3c286f70f46234446987b10f6616841e8855f06aa629a17ac0db0162096c3288451178a061e5e893c510f24604a1d83a5173d036e058825b034e036c5e2932f0f460c44382878511a61ecc1e883d3048a2334428886b173e25d45ae8fd117a20dc4a5482f506ba061c35e86b50a6614c4954896b0f7e1fb2188c3a9074a2d5a06dc25b0eb21bdcaa1839305fe031ea82859301b502c612d86b10672031c44c80b1076e467c5d840b191320f1c32a86ef10ba1e8cb7a83110162164c33b97f50cee069c45987c910e102c684b9461169e02c44068b1086232df4627897b0621226632a8759101e) (q (ReplayFast.packedGroup 6 0x2c400b97e281630f14b78860302b61c4c2c78089010e5f6c33d87432415005e1e296f10c06056c2c789830cf650cc3a193412599000e09a8003002d00767f88f4b033239ca001c01d0f3e035c00e80b10b12000c30a81d30f1a16443ad81a3254a07340e4904d1aa63b247bf8397073a0dfc32c86452cde06841ef887b20ea16842d1852f094e2ee20d1c589000618542488003209a4d5c7e89130816300743c7878d01620e5c12d81a3039238da0d1c311030e068a12dc25b01620e5c1ce826b01ae074c32b801d000618543c7878d0f121d6c1aa8f8907f21c1c92d831513d607240c48353204234340fa81a1107e0f5417682f520f106863d78b9117a502c605880d704b6074c32b801d000618543c7878d0f121d6c38381a1209a3e8c6a186a500ca07f42df81c91f1a38dc63241fd9342147428d834d003e3a920d0c25b03a600743c787070162195c3c687890b221d6c0db81bd26ae260c1c4834d0d923a941f0834d0dba1b241a4955b0a4e036c9dc86a1058e5b046f440b181ae0074001861504b6074c3c7878d0f1216440d38cab193e3e24a1983f9209a350c05881cd03920682058c1d3003a1e3c3c483f928661e343ad85bf01621234a7c8065029e595499341d38f4200720d1d82306210196085806529f1036e6b78371079635ca058c78d04fe074a001c003002f62ac00e400383fa007405883bf051607240d18003265e005c8294003803a1e7c12d801d016207f41df828b034e16440e681c90346000c00bce37072d000e6da846520623e8c75e8f7506b20d5c35290490d4203e482884390006129c82393b9208a01049d996a9002e036a0d1c01d2f9a00743cf81a704b6007405881a30b22035c0fe83bf051607340e48cab193e3e248ea878d0342250c383871506aa1d6c1cb839d0cae0624686831504d6488c1a982f503ea0ab417683d5108220fc42887af252212a459691890bf512a66528339190106864a184650eb63af47ba904b1e3a573c32b87e90fda1f1443487d509525b240d096ff209216ec07c843709c2129c20e9046895338fcbee894f04f60ad4178975720490efe3c783bf08b50a2e0fe80b105164cbc8298491af220e5a145c28b03fa608c00e80d70b22068c058875b04b6069c3c6849113425eec2548d4320623e8c7e395431eea0d641ab835b0d4a579c026811d0bf64124350896b209a41443f394f90872539c71f44918eb61244254c79f062112466a18fa31c3216fc7188253052e3404a7c428b83fa00740d180b10e2a0fe4145942908b74cbc50943f9995626840bb91f317ed0a2e00e878d03463e2465581fd304602c43ad894305160c443308ee50b0e42fc2408522851700740d18f8912861e3465581fd01621d6c2df8e31092e0684b1994f90906471414582670d56074c0a7965483fb00742c881a3016206dc0de81c303f90f1e6788fa8836306c47fa41fd9306061ca1993570eb61c541c4834d0d920f8438a834d06320d240fe899f0d0625c436e86c91c6e1d6c93785270b0e124420083f9072e191410b8a05078e09cc6f443e182ea4e4a1e3d8770dba1b24937955b0a4e15f470f8f2f07ce0fe49dc8a052d8209b42f886a106e209f45a38c1f16950e26315863b000a1ffc1f393f486e33cdc72d81991fbd0d76a9782570cba443a18fc1752c7d0c461cb839d2f1e09d436d831d1a19068e00e87a103450bd64a18483092a148a13fc75b1c6216fcbdd848320ae58620e9c5bf1be25eea0d1c01d0e1219d413c8793077e068c50941b1a1323d3a0d1d32f01610686b1985c0828737ec47440b1816204d6be6801c816302c43cf801c817f4b7c96940b18162096c06b801d0b122edc05f8397227241343d0943321f20d6c65240bf8162320400e80d7176e16241df82790cea1c5492789eb2f2219a40db81c9209a38dc400839d193e0bd48ef90208163035c2c193fb11861ec400e858901620e5c89c87a1017e16242c1904d315607040de92a50b42168c7718fa71fde059407c94b51826313205fc0d70b064fec46187b1117e214412d801d231216242c1904d315607040de92a50b42168c7718fa71fde159407c94b51826314a058c01d0cea0efc13c80b101ae16242c193fb118a1ecc46187f50f62096c0d3924f2f2207340e48183254a16842d18e371efe06840d1904d086e05a407e835523aa00f409a80af073a24ac1ea8a9525760bcc6098b7e8163035c2c193fb11861ec445f885111822184058825b003a46242c4924f2f2207340e492a50b42168c7bf8ec90a5e314c63784a9095502c6301801d81622f54058801d190502061db894517d100760d8808104b6035c0588c5106224fec46187b1278a02fc2c48ca7003a44d4826837103864a94a32827e803b31449fd88c30f6216842d193c5194e16242af88c50f661fd43ae820b073a09ac32c8143104219dc22f84611412315c4b9898d076e251459281831eee4bbc0d081a30a4632742368eeb003a262a0a1cc731826315a05fc08101ae02c4628831127f6230c3d885a309b21fd40d8831f0102035c0588c5106224fec46187b1278a22fc0d8820b073a02fc5048c73194e1bcc1db925d0e1e551c592814303a6328a188c0b1010232a200ec2ed00390bd695281c925ed074e11786268363096c040839701ae02c46288ca927f6230c3d885a1278a) (ReplayFast.packedGroup 6 0x434c3889d72ea111a6001815b03b6163438d8031002e14b40d3828ba09202c42868b2305150dd67838f351d363ed479b425b89ee19543ac8c250a360bfcc2f939301164b7c6ea8d1e816313dc52e8c0d0ab100c6001815b04b61a7c0588d6300621a1c32b801700060dd43ac876910250dd634f86570f4a1c34306873f0c2e31a42c684f706ea351a058c03104b6005c0018687090611a432b871b24fe02c43ac87a30ed25dac1c282ff2d9111a63b880cd073a0e5c3d287930e7e317423443858926195c044808700ea63fca7c82910e2e0e14bb540b18f4a124c24195eb23963cc404288412d9100c60188003002e096c27885870f4a183425189a1037a06e492280b0894713dc3d2873f0c1a1c3434f8657094631a42ac86190b1a47fc2e044f184b600c4adf8983030e000c3438657002e14e4ad784932c2a17040a887590f461da4c7f963329f259d41348291138a34f44a489e88063096c34f86870cae005c00180311ac618544d0851109e2161c30cc7a50e1a13dc634851b0ab21634b01849c8c2b195c00b80031dca16fc2e0839d072e11fc81044f184b600c400b80030b0e128e34f86570f4a1c34313873f0c2e13dc63485590b1a0dd68ff9369093900c612d801700060dd40ad84930b0e49fc38d87a50b820e5c2e6860d0e7e13dc63485590b1a536c018802f006631840a0971529110dd62c3837485230a444e9861a86eb124c12d869f0d0e005c00181a70f4a170438686270b9a186439f861709ee24044d081a10ab216346d58031083e085c0178033028202140af91c51a1a0e5c8e482671e02182c007425b89e256fc4c18375002e000c12d84a3090a20a42c385c1abd61e92251c6570d56203433c86730d6a08cc01a81f502b6128c90f95ba84b7260c32b8109091a124c35586790ce621c4119877104b513c6001801706ea13c430a85c110f2121431a4879901a1ad443d4385870a270a30ac657091a124c99386ab0cf219cc43884930ee24e248fe9651010e08cc93f98a289e318541ba865709e2268477285bf073a0e5c9bf826b23a513c630a837500ae005c00185870f4a1c3427b856f0de615643a6824f0d6a2034af5817709e11ad66648657090a5afc8ff4615891a21e21bac00302b60dd224ccee509310dd632b83750cf2185435546358e1a15bcaf586f323aa1d321bac3750c2b13bc24280032eba33242e0870d09ee15bcaf586f30ab21d349cd841e8b83005ca38437580065d7466483750b82185432b86ab199220348ff86b48c2b56fc29c871b2fb517061ba86570d56000cbae8cc9002e070c2e0880d23fe128c3d194330691128e3d284a30e1a48922e0c37503860424966834886eb000cbae83750b82332400b888b00065d741ba85c10cae1aac24988990ed249fc31986350c292266001801710e1170632b86ab1992000c0ed8f010b821ad6251855486eb000cbae8cc9002e0dd435a888b901a47fc43dc4f70b0e14343d2870d1a8d1ad61ba81cf0006195c3559327002e124c43887710ed2019c93f809d000618cc31a976f0b76009450e43758006195c355975d1992005c1ba81d91e021704406851b1dca1e94251870d09ee1ad21bac0030cae1aac3198635002e21e4406851b1dca16fc3d283970e1a0dd495048798006005c32b86ab0926161c438c6330c6a1e9438695eb0de615bcb1f81770e9921ae8ff86ec90831d74420971a90d303e4495480985c2612cb0c47f78e361ae2361c9430a4e1b0cb1947ad82ce1fda1afc7ad06be1f9c620814b10123a9a42fc43b08664492420d595054920f6acf8a371a120a921f8d7a107e120de3ae97ca90271c6c93f976a87e3406480583f11c7d203e17e92e5103a10ac2188e050fd622ac7aa480d8cae4d3424e480985764e42000c03d007600047108e0d187a386a3fbc1631e0d1efe21d843520d11e4e14982a70c891d3e2aa80591395178e20a80e32c1609a42f1473d8d821b1c2ab471186b6314a385ce650e1606740cd8e1c8e1738cc0cf8f108d6b2f742a940678dba13fc03346b1a632413234ec6630cc25ca2341c06923e119ee3b58dd1072519a6764901d1efe40ec7da902a8cbb00f401f8f168ca3271450e4615aede1c6c3d545759a6e44540b28f028ae715d42b99169086a45522fdc5fb20fa10cc83345fb886e10c48344575886e15d22c2ccf50b0917068ff85c1093a02249b445e3938a273480a8036806300d4018841f011a05022e8c71b0a251706be18f91093916b60ad80028b23056c6344585a072059c7924575886210e48ae4573886610ec8ac45658aea15cc0484533809a012c75345318ee2149693f83968923056c24881dc8a27056ca3a921889c33fb473781991e8d12ae78e8169209512a621b8431224512460ad83c12fb1062e0c4818a87ab07240e7858d0e3649fc1a4994f0dda5dac2dd85e7083d0efeaf38349100a1bb21d6cf6d1d623ed47ee43599ac63c348fc435782b607621a9cfeb1e8a066473641f998fa07e46f642f59c3e09f4797428b9f8e3af482287d9208d09fe97486df00ae271412dc1f522c1003e75e8f752032003c81241d38ade13dc3868d470317062c4ef41a3ab7e0c7c2d983ac80cf027403341a1934214442ab4135aaee628a058d5eb23fe1c9a00bc0170005010e82290491c7e380c02140178c060f140ad97a50b1e)))) (q (q (ReplayFast.packedGroup 6 0x68c71182f5a05249c20d1d27f072e0e4c17f80cd0e360a4c1ba81a3013a19ea0d1c15b0922076cb7480dd0c7d0456c8282f481b71794630403180026414007800302b6005c00e400f800649fc38d815b0002005c2c68115036e07040e1800f019a0e4c1cb81871306196417f92bb0f461dac1f09433129248641a486b9061a1b7418b85d70ce600c438580db1c5e5b144f48d3d018a3ab45b7920903460c4c6498c6d192e0d6c33889b717410c4e2c0871108a1068e97c92d11925036e33986dd05fe196414791fd20123a94be48bb307ba591499e403182120a4c7529750801f04540e181c1036e000c38d80010062003ca1992cd0e6e1e8c08881a317c636ec1f085f6801f069c00080030e364864364815b1afe1b6c1f0870b01b635cc22b800f06e100c608a81c30006000408492cd24321b243d381150006070c08492cd2432056c18b8349038200c400b8109259a1e9429c933b2efd0456001927f0e36056c00083130eb219543d18353039a073c2dd98a30e0e13748bf876b072619ec02182ff257602ac0548caf093e0ab408a84df246a49341a486dd1dae327c39789dd0805137e8ea8f8f23951376001927f0caa1c6c000809d0cf645fa240cf750f7e24aa1a9c3130f4619543ac80030b1a1c6c0ad8001002e0d4c0ec848112720fe474e9219069202140bc86dd19ee1bb41ed884901c24d8a240c7a30e0e1d6438d96592c32026c78082ff04ce19e4404822d282e0dd4c4f84952c06267c51d83f912910d4e18986550eb2000c2c6927f0e36000400b81d709ba1dac1c982ff06a624e4814939309ee2fec9da80770dda0cf41ed8a1d23fe58bc33993fd0c123baa1a9c313000649fc26e839305fe1dac3ac835309ee0cd21a9c003002e00040ad858d06261d640eb84dd0ed649fc1c982ff06a60a4c1ba8dd90c163f9c15086550a5a069c6d88c17048a137c32e8db509e23c3c3f696a90f7a14a434396330f261204790819b1f9514a68458b231bad13c6781819b1ed10dd632a875906e9137e001800102b60c4c3ac81d709ba1dac93f839305fe069c38d84f70dbe0cf4334435385261c6c814939306a613dc9da80770dda0f6c50e962f181913761898655000245fa189c0030b1a000400b87a506260fc42fb4313800649fc1cb800106264132130c261192d128e27b852889031204ba944698a7e3afa17ac2f51e09115e88d90d721f20f2c87c90d71dc639c412284de88531cf49f543f18e1a55cc8ea84f70de6351c290874d0c1a47fa1d6cdb51d6a16e476043758d1a0d7e0868b7886a71a3444e848f1a410c6e3d2801d134217da0d1c017000616340de87a5030e260cadf82270e1a13dc2fb856f0ab205d441481a32c2a3652189c001002e000c3588e3113420bd42c687a5044e1c3427b86f30ade148432b8559091249f48ff42f593420072148d4d9093e26a41c7425b8d1a4c5a007c245001e38d47894031a5764f3c95c400f833a4c7470840018062003c00085890ee21da432a8759000649fc38d815b0b7613dcb0b85570882010c20f8677102618ec54b95c2808716c433988128003003c0188017000616340e481cf036e312c2c484f70dee1d6432a87a30e3649fc38385bb2cde010c03f9025000232ac64f84f3016214342b8923124162644828825507e24112000c0030062003c62584f70b121bdc3ac87a3039e1c1c93f85bb008606dc00b858d03921954b37807f204a410c0e68d830e3614b40d3936306920d346d88fa32062024c05486db048a30f46578645055e0004058868723d62c8c28684290a660d7a03fc5bb0a22472c09091d50dda02340ca8349083e02a48f64043813a5ca497e8a1c803b31a43d2400f84b600c4001871b0b121dc427b800f03420072007c003006216243ac876909ee11cc3b887a324fe1c6c0ad80430d3e1a1c12d80170a5a069c2c6800f1306535c0e081c31b9e48041f080b10a1a2c8c99f8e0919fa3a04079831b0c1255e403f835306e235bc3d680db162e09145b5880f06be0bd426e8ba2801f000c2c680310b121d643b484f70ee21c6c0ad80430d261a7c343825b002e367c77285110dda36ac2a391f927264e64042815f001e075c1a488492c064f1a007c00302b6076419e81a7001d010e12d80310006069c021815b0e3616243ac87a30ee21da427b84730aae068428685711dca38249c481ef130650cc0628dd501e6040c3fc934d264e0c4c54d83530a660dc46b78f2f0f5a08cc1d6867d06ea10e40cc84570f7257fc72c40ad93421444aba93a10aa9010e01880030b1a16243d1815b0e36010c4c194330382070c05f934d264e2a6c95c86b88087000c38d815b0062162432a87590dee13dc625858d04b6005c2df85110a361bb402c828b269a4c9c3558a9b0c6619e48fc93932732022c35c81d70e3619543ac934d264e1aac0568633204a412c50e83350dbe4d6c67283d7067a010a145d2df113a4e4a12dc0030a62096c349869f0d0e00c4b2c8017000614b40d385890eb21e8c3b4846902b61c6c0ed858d05220a2a234c9832b7e0424c7f991285231d64612851b05fe5d440448087010a4e4c0a0871726e20a44322425b800600c42c4875909ee056c38d825b021214e4ad787ff322629742ac86770d1a303212dc0030e36056c01885890ed219543ac965903b6163412d84690d1a) (q (ReplayFast.packedGroup 6 0x27c001800f002e00720c5c743085d028638d873d0aae1b5436c8812803b09640ad869b0d42077c0ee946d003a4a4c64f81770e36525490580530aaa155cbed86d50db2178a00ec7a30039027e00780010006027c050956502a306d42e84115a6d21912050c09f001e000434d868f002e000c050815b0e3649fcca78151022a03341cb8f8d0cf50546001927f0e36056c04f800f0002042c7d0809d060e0654c5184ff0e9e15742b88a208143000c0ad800f000631a404f80010d361a3c00b80030f4a1d643b481e2813f027c001815b0142003c000810f2b66559421440a1813e003c000800302b61c6cca780a10d6224e406682f48143003c001815b03b61c6c000849103465864b2c8e31051a3374bcd85150aad027e00780010006027cadf810f2aca260c0c3809102a2538204fc0010d361a8434780170006028493f849902b6653c0188759013d00c608580308143003c001871b00cf13dc0d0400f80021a6c347800300ce028400792a503163c14066871b24fe0e5c1c998810cf5062e0008003001e1634050869b002e47541f891cb2ae61e9427b86f7011a1d641ea400f8006000403380a104fe24e4ab280170d42003c9678291323a062a148c0a100ce09fc000800312724b3c007833100ce028413f893900024b3c189427f8142019c00780030b1a000434d86a10d4a1a3c00b89a12b6a1ac4c1181d904fe0a4481b817703150a46af380cd13421a6c350868f0ed60a441c98275071e5bbc36886dd237a487c2ac88190a410a4618082ff29c509fe0668d0705221394a71418b8f4a0e5c2b7977f2f1d0286001858d00021a6c34780a104b20a5c0c587590f461da464f920b0e3649fc02188130b76107c36c8d4683170a5c000800301424b3c033827f0d361a3c00b99210f4a250c27b86f30e1a57ac6a3818b072e3514bb542978002000c05092cf00ce09fc007868f304616fc7728311189509fe352939902ee147428d92930e361e8c1ac85888143000c000869b0d421a3c00b809f0eb21da405081c903c7653c40940a18006005c00086a1013e019c007858d01423b940879565037a260c0f1830b09ee2974984886a83c7000c00b80010d42027c3b880672dfa0284772810f03de057c4c181bd2aca003c2c6852d034e13dcaa18a5d1ade1c6c35c86ed0bae20642db84e11f5e092421d8601111e22043f38873029615a438f8d2c81430004ada89a10006005c00086a1013e1dc43ac8067001e163434d868f03b24274b7e95d529c5019e00780030b1a000400b810b04fe02840ad92cd03b23e84c4c91d5051a019c7d9868f1f42042ca6a81e30bee1e920f1c1e30eb20bfc03241e3b2421e94379955a81430004085869b0d4a1a3c050829703de0c6c3ac81e306ae0f1cc7a43578006028418d800f066347443d3431b852e0004189c1bd2aca003c350801706261e9214bc0a10002000c007829706363e84c4c91d130210c6e00080030b1a09fc0078356852f028400080030b1a09fc085800f0d42005c3d2829703923e84183831319661592189d77f2ab10a5e000869b0d421a3c00191e503b226bc9aa89a131ea38c213fc8df1e01028600180010d1e005c050858703c71d64085974d05fe644a050c6a1013f02843d2400f8002000c0e181cf24fe003c04f827f072e078c358427f8f463b940fdc1772525078e04f800f065a000c93f871b0002070c35285891ad60e5c6b187371a8a505204fc001001e09641e081cf0386000c08597570536027c718939902ee578c012802b09fe593c949856524ea030a04fc3c10002003c08597570d361a3c04f875905fe00c204fc0010782003c085975705360a5c19683310006070c35085891ad602f427b8d452ade00146be8dc129e2359a007c00324fe1c6c0ea81cf0002070c350868f329e027c00786b11272078c066839320521dac14a829d23f24e4cb5d808d00ee13dc290847319bd003e00086a50386075c04f8d9903aa653c1e080030e36073c350852d034e003c3ac87710ed23b9475f93930116057cbac84f70a361b7cac38dd50ae6317c19e8dc903f6052c7ba41fb8fda401c3de409f80020754ca780030d361a84347809f03c61d64c7a917e83c7000c00086a1001d02862b786f33159027e08580a1001f027c6b5870d001d02863ac8030813f15bc6b5403180ca5d42007cba91ad50006001871b02b6003c18980012c8e49c2000c0030002003c1898031013e49fc38d815b034e144c659921902fa1b7418b8319130656fc99f855d200a078c08185bb18ca02ac054841f2ada2a6c113839708ad027e38d81090a724b3428940318626003c001927f0002005c018943301421e8c1cb40318006005c0078313013e0f040df81b524fe1c6c0ad8001006203341c983970ed60bfc0c383e1129207ec062933f09ee585c25185c708e6401460641fb8cb21c6c0ad85550aae1b7497481fb0e9e036cb628eb304da3ec405f934c83f707ecbcf40a1b20a0c6a04fc109259a04241e081bf24fe1c6c0ad809f07260e5c149933f0aae061c4c195bf0dba4ba413f802d01422a6c119427f8aaa1c6c4e580c3248a649204fc10907821c6c0ad853913061ffc0f785550e7a155c6b886dd25d209fc01680a1013e036c1198caf0e9a19ccc4f435382fe3f82189c00f000649fc38d815b006203341c9839705fe) (ReplayFast.packedGroup 6 0x5f1428d976083270b6446b4115898e5b4205fc4b52da102c672a83fb143902b60018191262e469c6c240a980564e64361407f95fa160c58240158cee1b2c366854d2a0e37dcc894003800601fc2c88001802a50cc058800101522a64001807f002a02a400080ad066102c605485110006000493f871b02b6005403f80a9066202b43ac86f709ee44fc829839305fe374419a98e8815b056c2b78cab265e596479540a980061c6c8d8807f800649fc05481b700fd02a6001927f016202a400080ad072606c2056c003015a02a400a800102ee0dcc0c9875907363712056c1a30162000489f800324fe02a40018001002a13dc9cc8033004a00ac05683930dee1d64aaa862b143902c600a97e9000649fc03fc001015201fa056c0a900022dd2054c003000202c4054858f0b1a02b400a91d5022902c600180a9015a06dc00a91d50002414c1cb818903a657aa054c1d90002000c00a80ad23aa06dc93f80bf1426198cc5185bb0e3632ac64f81cf0e0e07342c6914f0ee6374405580a913ba02c412c81de816302b40e481b7002a475464f81cf0e0e02fc6558001000649fc50986630e3607648a787731ba202a44ee858d055a0954058836883bf1c6c95d8a9b083e08cc6a386dd249902c699792df0161076600080ad036e414a05fc003015a005493f8cab036e000422d94d4815b000c2c6858f002a000438d927f015a07649668a1f017e287c08481de817f15bc38d8759063e02fa0efc3971b8a0c7c0d841d9815a068ea198014822b15bc05fc71b0dde1d1c27b932f2bd6112437640ad8006056c93f80ad06360bfc3ac8015000213dc99786f7066a1d82056c0030e3600540bb83310eb20bfc37b9392808714749c9401dac0660fa00ac0030e36056c00a80431306061c6e7801d036a02b420886890d7102b600180150e36056c021801d036a486436e855d0ba20314ab28913000249fc2dd94db0d5d0076001815b0086260c6e781870002005405684110d121fdc0df871b09ee155cab280c5003902b6001815b008656fc000927f0e360054148875909ee1bdc2f68557015a14e47b240438086000c00a815b0e3604540d1927f05221d64000852d09ee1bdcb0b85ed0aae16ec2868537039602fc33182ff284e3744bb586df013a12dc8428d9920e209ec82090531b62069c0e5833d0aa2076414a8eec83b3366c6bc89668087000c00a815b0e36045493f82910eb213dc37b96170aae16ec2208537083e02fc3318042834713dcab98556822b000c000871b02b6005414881db24260004001915b00ce44fa05fc00120a60de41c940ad83be02b204fc70d0dde4d0a00ac00300020a4400a8983038606f495287590e3649fc90c8dcf0d920f8404f839303624cc4a30409f8006000414880150386486436487590e36260c0de8dcf07c20c5c36e8913038216342c79427265e027cab28e0b0dda2974180881901b653b204fc983265e02fc95d809f1ea22a6c3fb4015802a0004001927f034601fc00181cf1226093490c86c902b6653c14887590cc6045440941a3800649fc000807f002a000c0ad994f0e3616342c782910eb20004296866303b2456c89f904109ee068c82986ed052a1dcc2a391f927264cbc13f851b02be4b7c0eb833d0423366c7ec8f85210a17ec08e828c83b30a4433180010536555208ac2cf00861fda03fc39320a50056001927f002a0a5c00182910eb200040d3839305fe056c38d807f23ae075c0e78d8322b644fc3b984f727261b7c0af833d204501fe001871b02b60a4414b83930cc609ec00a858d0b1e1d64000852d034e04540e781cd18ca48644898d83015602a436486dd055a1ddc8fe824b00fe40bc8208db1048a076415a82f7103a1fac0a58f8483b360343fb411580061c6c0ad8291052e0e4c17f8663002a16342c787590002456c89f877309ee068c36f93930dda0234042815f04220764489884905ba0b5c98481148423069c0eb833d1dd90056001927f00020844820902f048a0a5c1c982a104f6000c29681a702b636c47968f85202e22ac19080150fd10846148829707260bfc33180030b1a163c3ac800109ee068c376831106b2043421f835704210d6635786ad08860d5e339841e862300bc0198141010a4cbc061429785220004aab42918b5a005a143c71b24a50546c9280da802f000c292829106625594001801702a20a5a00bc3570662070c9528187052255944c1810f000616344a18359050e5e3c00b838b24de0c442c4435986ae0cc40e192a50522260c0018001072e0bd40d88dc50b12125c01886790ce61fda1abc2912b6a0cc6001927f06370004509419f833e44e2189c26b279d067e73b819f1e9d0bd67fa8f4f033644e214bc0011b86371400184f702b61c6c2ab853902fa24740d842918006149400082912276000495281c1038643fc86d8ff51dce30ec89042918002414a146cf851d9e403c434427f82b635fcca7871b0b1a0504814808d077e0f540ec41e388021be429340a1814243a20efc5b10e2e0f820d1c7590a2e144466a846883430a9cb19879307be00da0cad87109e6111452e40a1a1ca3b7487087d91fc5027e3189338803b19dc9f886ac802f1d7427b86390c6619cc1c786c90da215641f09846801f4cbc61240018002027c9678003001e000404f815b03161a6c34780a10002))) (q (ReplayFast.packedGroup 6 0x5c2c6b481e90eba0a44b7488371a1a052c7c68599059e16541f1847f022e049c09087890a5a25dc7048ed90aea04fc20586a1052a36642b98211044e0a2c0a387e90f8a0a341218e391d6a025405b428da0de3b34841961f1c950a2e7c182431edd089e6da87bb12561f1c75197dd1c5108466fa82110486403475a81af1edd08466da87bb0f8e37d41d697dd1c8206bc714413fa69a1714156407f80fe641400181e900fe3c148ea89a1015a38dc86740b18156063a03fc0ad06f201fc05898212a4d02c603f8655015a0df4001875d1ad25c2c14885990b2e20dc4d18121066101fe056837906fa0dfc00181e90eba0e7413d8659042219d441b8f8d1ad25c2c0c783e3022e049c0908bef044e0b3c2ca93710a5a25dc232828b0d4a102c14a86a11c8a3664058813f1bfa3aa403f84391efe38dc0c58575028e24ac3f482430f8a5f74729428bae16196413d81e91d560ab42e28fa51d5252dc12380b1027e360c15d807f05f23dfc7938f791039089e1ce8659015a1d7410886751f1a000c41b818f0242049c13d837906fa0dfc0f484a52ec2235c25884bf044e02c409f8e45229e1e247238a9510ca4bdc031906a84230e7432c80ad06fe000c0f4875d0f4a453c09091cb00ee5c2c506859883fb0014048923302be51f40fcc9271ada379a0d8c9bb0471068e1238575090106861a4957b0465052e245847b106d04fe0589153035e3bbc7df40b19c1e3b22056c00303d202c41c98d43015a1d64058813f0726000c32a82912a865e4a056c13f01620e4c1c5800303d20a440a58d6b0f4a1e243ad81a11342309481480bf0cae01fcb1980ad238a147418f41a1a62e586400181e91c623af4821858929f2120c03293cf264e4094655835d06363e8c98e8fc68297000c148813f01620e4c1c581e902963094c7686570eb658cc98b958c829738c48678bc90b121d6c32b80650d5904fe001814b03421e7c2cb838b01620e4c0f486b10ed216fc6a2828d01620e4c1c5814b000607a435881a10b7e146c3cf8599094a0a4432a8d4500ee021409f81a32bf2235c91d84c7014a09bc51c41a3800607a41c985bf02be26847e38e3f1eea4c3c75e41a181620e4c08a414b81620e4c00181e9071616fc3588511209626846a282910b120a5c32b851d0a3614242cc8595042214b438989770ab24e4c0fc8059011a317cc758d6b017e07f467286a50d3e21346c187f910be14cc3de94390fda052c7cc871f1f5502fe8218de11ee902c600181e9017e350c0d080030362068c3cf85991ec602c42cb84f70eb2198c1489633017e61e437b851b09fa28720d8c1a30cc602fcaaa41a1871602fc00181e90d6202c4284851b034606843b486630eb21e7cb7e85970b3213f40d88269805a008c015826d141906c600183c9077d068e05889a1017e0e2c00181e9034663b43ad9507034235ac3c6878912d20fe403f81d30cb200c4b1995072576268481481b10a361234a7c8fa504d20d2406d8a3a83a707a482641b18b125d447f7810d234e33020d1c0b1134202fc1c5800303d2351435885110b12147428481a11ad61e940d196fd04221e242ca83590ab258bc38381d30832494a058c0bf000607a46a181b103421e7c0d880bf0716000c0f48e3103421da42cb8599052216fc33187591c6258ccad58f63000646b4aa184f72ea2022414580b10a4d0a2e718850d23e213f450241b1817e0e2c00181e91c6215f42df827b219e16243ad848d0926120ca8390491d7a012c07c98eb1ad61e343c4971320860a7c152883d204a3e9415d81b1095612a4a62823f201506c62df80032a0e38c4918850f2c923e8c4b48ad4834302fc08ac00331d5033632c86752ea20434ac940bf872e06c43b5877105fe03341c580030f3e0a442cb859909ee0a2c4d084690a42045405f81a0822b000c2cc81150b2d06860f3871b08e647e42ac86df13460f6c0d096c5140902fe001839703621e7c05f428b80060e5c0d8879f0b2e13dc2cc82910ee2198c17f80cd071607a449c8e2506621e4cb198f6307ba2812108c1771d8906c61e383970cc60bfc066800303620bdc14941b1872e426c2c3828b21360f1c28889a1072e1dcc33182ff019a0e2c00181e9036219d47798295053a0c1c18088c72922146c28483d5059e16549b8852d12ee050419e815f042241021eac0030b16602c3c8939323f21b7c18b8077134506c6145909b078e14444d080030a120a442cb85992e4e06c4183830129220f243fb428b872e426c2c383d50cea426c1e38511072e1dcc17f80cd00060a2c258829d072e198c84d83c70a360f5433a80cd05fe000c3b98511051612c4151882104d212d438a83e08517268416785950f220a2a1f0d39323f201dc5ed43d5a1360f1c28889a10006142405fc597017e16621e3c3970cc60bfc0668003078e0a6c149c29305220d7cb9343c78716000c0f4913e877f1c1c50e438b800606421bac68f05390dc689c91330b3a44ba1acc0f1310a03ba1abc48d25590cc637b868332390c7e04293928637091411f90a6843f00b410b821e86234b2c2c442f78536003c1cd42cf8b2a5b8c2cc429783461622148c6750cee1662146c71b2725078e4cc81e284ff476c20f4259928653e20efcd9700fe424a0ecd3471a0a030a0e9cde901163a720e6ca0123d506c620d8d3c8347) (q (ReplayFast.packedGroup 6 0xd540bb8ef51aba22d40548d4313421dc41cb839d00064e647bb82ad00560e7c3c782ed04161a941808309093a03a459e87c90f0a232c46987af0f660f3c5788aed15ea27cc57940a99aba250c05481a185fe1dc40d040a99aba1d046a1800507ce18cc36c862b073a02a414d95ab1f490eb636686c50e8e09749cc802502ee18ac1c1839d0d460eb4a8743bf944a1e6a14fc6cd0db21b6c36986c503d206f414f43ad8c66564a1c5c16b1a810e166088d8c85ef05ec319862b05ed0e0e4e0839c86f73544198c1651a2d0c7e027804d1a350c6ea1e839685f333146a9819d1a610bde95786ac8217000c0f2406582160194c8942cf8caa54e2153c50906690a9613e865e853f07a40c381c1137d0a5e0e48589016e5f14167416d82da02f42c440398c6618ac01c4293800a0f9c31d862b051b12742c4428b85362f220efc6330c56077c354424380f601e4c7f422796a21d5a108cd4102c6345a0efc8430d590766088895d0b1a12d4bdb8558834739f485a827d21bd051e0b988752ca6134209fc18517cd0456261867709765b6c35640b7839e4f92056c68b318500e62a080b68063014c9ea84c71a39005634a8c2a801f02b401c800f0b6218ac2d786db0c7a18cc00a838d00623e84b64973f0112021c30d86aa8063003c31e86db015a00541c382ff1ad604fa00ac00f0c7a1b6c01c80ad002a0bfc0188771022a0e3c3c7801500621dc4007803905fe000c00283e70c66166466e900101925abc60d989e822b00141f397292e7e3ea2018c0ad001e18cca158039001e005417f862b0d8a1ddc5e48003235a18cc2da86ad0d4e0884060807b088600ac7218598802b0e7400780050c6618f436d85af0c5616c401c80ad0eba000c14d81e9002a00c43c7978f137232ec00c81151f0e1624355825908ca566476992c51b62186c11a89271a9904560078039015a1b6cbc78cbb000a0f9c366863b0b6216d404e8e37028e32ac95d94b71e2900c600780ad002a18cca154015800607a43d28d5c801f02b400a800f2886003c0d18015007202b40018031022a06840f48e310ed20c541c683130b2e01d44ff41a1aa863092018c0ad002a5c34007c00f0006068c056839100721d74018876b0ede1e343c4878f2c6647140428cab0eba0c5471b920123ed00c600781a10159003e05681a3072200e400181d9001e00c20ecc3910eba1dac3b7877103b2166449f96e906f6151c2cb41d98eba0762018c003034602b41c880390eba077c018877503b1077e00181e9002a34520ecc2912f25068e00a80ad0346510c00198ed034700e41ce81df0346005405681d90906488c3c6942883bf02b401c875d000607643d28031806216620ecc5890347068c00a80ad00721d7400195072886000c0f48e3113421e940ef41a3802a02b410880ad002a50a400a839d007202b43ae80032a0e068cb17829b03b216620d1c039015a00540d182119ad618ba0d1c0030eba541c00181e91a2a26846cb903f2125068600a9428812b1b448de40318cae19dcc7a8d04802b000c0568039012a0684a2b812f063a340cb858f870d3a1d7414880310d5a1aac3cf87690ee216642cb87ab23e200541c2972913025a1c52e41a1812a641404a8655007202b43ae837f31320e44b9481a10cea1e7c7fb41a1807202b404a83910eba0dfcb9496e90006166204ac00300720254a2b81272e16162424180ad0eba0a44c6094f924464f3c1c180871956068204ac095000600e404e80ad034635ac3d2867504225b24655925f1c6d084632c902127ba04b405841a3822a025601c8095015a0dfc3ae8003034608443d28675092a340c2914211815a1d7404a837f2dd20de400182ce834702b404a837f007262640018379073a0a9cb1881a30f4a1e2440041a38eba3fdc33a85970a7e200204ac03929aa32ac043808926260e741539899015a0de41be837f0006027404a87a524be1e241a640958eba01fc35680cd0d5e166c33994670c3500e6056875d000600e404a86db0c7a0e3c1c681e9077204fc3d28771036104fe00192a2812b00e40568095027e1e7c3c7862e827f0254aa880ac812b00e409f800303d21ac405680950f4a1da4a9e814b8006165a09fc0ad000602543d2876b2a7a165a05bd2c508ed02560018599000607a401c913f22b602b405b829680ff19dc32284b10d5900e600181e900fe350c056875d000607a403f81b112c6000c056875d03d201fc0d88d69000a0f9c36686db0d8a1624be28595007227246b58dc28073000c056875d03d201fc0d8800507ce1624be285991ac652dc31e862b0b6216d43628379073a0b3c95d86a5055a3bd491a803880ff068c0a5807f027e1db43b4809500065c2c9178d69015a1d7414895311f1a19442cb41a3829601fc09f876d0ed2000cb85922f1ad202b43ae83830f1e16642cb8291141a3e340978a1c8297025403f800303d202b43ae8589027e35ac3d287890f1a195c7c6818f022e0c7409381210f560e1c2878519003e3824be286a5296e1a7c2ca90251b06414429681a2827f045404ac00300fe5c2c056837d06f202543b88773027e16642ca92b10e2625dc91c8549028f283c1a6413f815a0254001813f0d0202da09fc07f012a02b43b8942b000602b405bd8f10b2d025603f839d0b121994232827b015a0de41be837f0006) (ReplayFast.packedGroup 6 0xe66a180170a2218ac319801700721aac4e38d5d0036003c0028d6b00e60e2c049820b047e02d45e48407189611940fc40b59aba006c6b580170c7a18ac1fc8ea10559024e00283e70d9a1b6436985af0d8a3754045903680e7006c6b591d507f100e66ae80170d3e01cc00d863d1ad600e47ae4073800a0f9c31d862b18963a8424e403980364154aca86cd0c7a1b6c31582ad02da0d3200bc943002e14e40d040179a86005c3b8801b128618cc31592c500721aa411081df044d005e049894300e605f400d86cd0c661b6431592c50072406c00b86ab03b24c2c65a835705ed005e00d85af0b6263fcb1c825727e60b0c00b8a66812701cc4a18ed3003618cc36c863d0db618acae092c500724a94098838f012603143554093803663fc12b8239073501f62d785b5043101ce6a18943053e1b3436d814b00e658c405b834c80e7250c14f814b1da64af400d800f000a010436686330db21b6c369862b0d8a0954355803900e6006410892051bb626fc04992c100fa11943db87c5016a331212ac6330c7a18ac1ce82ad099e1aaa0a5c01b015200141f386330c7a16bc315817f04aa35ac3d292c50d5615ecb36835702950a7e00d8943089e63fc12885b10b5e00e4b1c8756847318f431585b506220ab20d0d2a5053d02e6adf898331fd01f611a80b91b11006e03e8187003501f600d8239018a08e400d9565034208e400d807d0c7a16bc31585b50a72260c1578215070908e645a81a108a6006c1c485888343006c11c80c5034108e60d0823906610bde36686d305ed0cc600d83258c6618ac6ba42398342006c319862b0e7e248c35641a180361b3436281a10222276400d81a11a16260c19241a180361b3436281a104724b3c3a642f7838206f4851423983421b3436282390d421d2a11cc01b259e068600d86cd0da61b140d0874d26ce08e43b897e90525068636286cd03421d2c00d86d30472260c3b883cf070506863a0801b03420bda00dc01b1a85036631986aa815318ac31986a88037006c054856f000a0f9c6ae87a101b233742c98d5681b303646ae87a317850be62d785b51049082e00283e70b5e0144c9488ee81b3354c00dc0a90a223574054801b0afa13642b787710abe01f406c87a104150a3645d883081b316bc06c85b1253e2ae455a8aa31582167c38286e92785036646588d10f5e1ec42cf88a080e70a845e4401b80361b3436280730e921dc406c800507ce18ec315839d05360a3206cc62b0c661aac039c0a90e7e357200dc0a90e8a16c42d980d90ade62f495e844b04aa05fc00d93330e8601f436685af0d8a0be4039805511e623c400c8a3f0ffa285468942f981521d0c3a280d905f2095400283e70c7a16bc315814a85f318cc2468bc9200260ba06cc0a90e8a1d0c06c415787aa28c40ab40a98152278c36286cd01521d2c9aa86a105f20f8c4a180a926aa565411f871d0b6216cc4d08d511a2e0134198852d0a5e59fc6a640a9928605dc8e586d3015208e218fc42f1b1d02a64a180a91a8629ac18f87710d4a100a18fc9a1113a0fac0bb8141004a29ac77a86cd0c7a18ac36287470d46211415684ed07c20eb41c99447083d02a64a191d50da608e4054894300fa35743a08cc51a860be477a8177000a010436d85b10b6a26843b88f77073a100c00c837b114609ec999831f07e102a636980a90471095600283e70d9a1b6436985af0d8a09546ea442f800a16bc6678d6718ee3702214c07b00ea13ca20fc6d90fc61bb42c944079a7e03ec66244038c7a18ac77a8cb687f318f436d838f072d0fc63db87c5000a478cae88d3487c7353c07f8d3e87c301f42d78df314ca2a842438a52870b3dac00283e70c7618ac24e85af1ac2359c5448a63040e294211fc385182208fc6b2438b871635421eac051009633ca17cc005086210cc6f541a193d62d8a03ec3c700f9052e15685a880fb06840a595730296068428886cd0da635dc6ae87a3034235740a5807d0ade14443d0859309ce0be20a5cd4300d2355c1ea8da3016e0684b1886cd0db6052c3a1834c829702dc0d0856f0d9a18cc3ca814a87ab16c42d981a10ade62f403e85b52b562f24011802b05fe0c4217ccbc31aa501f60018d57034215bc03e87a10b2d01f606c81a10e7e381c0d0873f0d9a18cc1ea83e107c601f428882f9080e073c78c87950b250f8e0d0873f0e8a4d1203ec1a107aa05e439f844f000a0f9c36686330c561b142888fa900f90f860d083d507c214444dd43e1834200141f3851131723ea4b2c8f1887ab000c0d0873f0d9a18cc1ea8d431b4615bc05b8da487ab068439f8745268a56540d0873f089e1b3431e86c50af20f5499785950b2e3c647e695c70202026c8e48817072d0f560d0873f089e1b34319862b0d8a01f6acb807d0d5906861e381a0879f56bc4a143c7800607a20d0cd5712861b3436281a113720f1c3a588b50f4616244f18d62878f250c8ea81a0866300140208331287106861e389e3078e068417c86c50d9a1d2c6a18771052506863698239078e1b14366874b128606846a180af0afa1b1436683c70e964d544a181330db218f436d85b10b6626841cb838f073e1e3c1058617079e232c3c283d50ab2107c2638b3d0f910f563c3866f0f0a1c1494f8b52879f1fcc0d243c7928600141f3863b0c7a1b6c2d7862b0b62))))) (q (q (q (ReplayFast.packedGroup 6 0x633401b44818be2140c555447f814e0682066c675019a5fd2129c08704a651721b1c245104e0d8a23dd7211a650b7e9a782df0735064e555852b14bd00060008192822b000408a42a780020a9a134c00104d101960008064815b0004056435f80020d7a021c0010085033600080cc88e300047dd437580020dd203fc00100fd0d76000835c88d700043c94469800211a212dc00104b5116e000939288af000459243ed80020fb2228c00124ad113e00084ca8873000498f443580021d42218c0010e5110be0008cae883f0004410440b800255ba203c0013229100e0008ddc87f300047ac43f7800240a21fac00117d50fc600091c687d70004b2f43e380025d421f0c001222d0a76000829c8547000415143d580025daa1e7c0011d7d0efe0008d0c875b000469542e580020b921cdc00111c10e2e0008cea87130004c0e412b800204aa1c2c00108150e0e000860686f7000446b4359800225821a5c00110990cee000833a866b00044bb40bb800202ea198c00132250cae0008a1c864b0004c78431f80025d7a188c00114190bfe00097de85f300047c642f780025412164c0012e250b0e00094dc853f0004285429780025ba2149c00112690a2e0009632850f0004b09427f800258fa12cc0010f55095e000833484ab00042a54129800204a2121c001235108fe0009506847300048f342278002415a110c00129f1018e0008062842b00042474211800248ea105c001254107f600091f883f300048fa41f38002488a0efc0010a8d076600091f08363000481041a1800219120b6c0010dbd055e000953e8297336c90b9444828f19e4c31413f827e2bba09ec6530d5504c65808bbf15ad044e4d083591b2d0436090945481b300040bb9392819344140008105059102e600092d6816f417c7ea81ad1d9502d605a922b076229b205aca45074a290a054c0012cb901f6000954680e70ea41d78a6c80d7000439d812a80d332cc14340418cde26da01cc0532691005e1e0801680370a547fe401980ae286200bc2670b9100161208b868003005c00280c5000100160028017064a0002002c017000202dc99f40018002006c00283e70b5e16c42da801900f2015c02c82431aa626b46ad8a111436569c10a82ff11da28ba00ccd43002e000400283e700723ea42258f95021a01a40bc8091046a006c60580731ab610d423280410c7616bc31585b10b660be4ad383f7109e207c300806b11de337413f8d571a9a26b42a083d91322006410893b280e7000400283e7007217e47d4406b803602d2034c00100d100e6000807300d6001436980a900fa331423881b1007102a60358073003602a466b8039016b003c6ab40a98be218cc3158bc305fe5d34355406b80d6356a03ec07d2d5d01ae000806b00e61a7c66a8bc280d7356c00b806b04ae006c00280731a9e11ac48d80010c7a1b4c31580a918f20ab40d88a50815302dc064807d85fe2f0a039c0011aa501ae00d8c3e80732f8400d8a8c802f22d4000c017000201d49669508802f000403b8075004601ec00d807d00d60bfc01c85110af6161c8e288d900e61634c3880168073000403e8073007101ae000806b00fb006c121805900ae015436686d90b6221dc8138df3135a27b2035c073000215f400d85af0b6223dc47a88f111e600e437193d70dfe17cc2af954a8073317400d824300b201542d785b111ce23d447888f30be601aa00bc05300b233b400d82430b5e16c447a88f111e623942f987c28003005c00095b50071005e0008039105218ac05a80d8800300e41fa8039002e000417f80a9016a01f2054c62b05fe18cc5e481128003005c31e862b00020abc054807d80fa0c7a054c00101521a7c14940a98c56006c01c8633027a1ab2000c6330c56133c35580390212005c00d9595128602e400097b6802f02a400b87711c0d02a601c801700361b343198131016a02a4afb83bf03d102d605a8038827b260cc9341318c6618ac2678113816a1aaa01cc039002e36f205cc63d016e18ac15580c9000a0f9c31986d30b621b1412c86b70586299a05bc01b183500e600d80171aba1dc43d286331e65005e00b8039021e2574967994e8127044c09840398072350a039c01b001d00e600b801b001e00e404981fb00e61444c9f86a5003600141f385af1bf219ac55d4093802e006c03980930ee202e405b86cd0c661e5417f81130db21b6c36283931d32165c4a185712c622fda098c44b13c102e6049801700e60a2c089801b0d9a18cc31d86d90db61b4c36289430b0e4b04c3889bf0a82051a049c39d00e6005c01c86a50516044c4e3993f000a0f9c1808307027a024c2c48297296e1194277801903f9024e01c8017327e006c0078301027a01cc145994b060e09ec4e392bd02ae0014020894312de057c0b9817f0032376c0f98d110f6d01ce01c86330c5601cc3b886a680e700e400b80730526006c319863d0c5662643538d6b1eb901ce00b829b052500e600b801b0655005e00b803901260bfc2d785b501722f2410c8072817300e43eb40938c6618ac5da4039803616bc2d88093002e350c00d86cd0c661b6c31587710d5a077c5a88d5d2b820d2a00bc0170d9a00e40ba80b902224c2c4ae92cd026102e605c87d68263070c74e40b9807202d600d80b88127260cadf861a80e718f431582af063d) (q (ReplayFast.packedGroup 6 0x79c3554083806207a42a086550eb21dc408a8d9680030c64239858b016a0f24000833d010625946d3832b1b22371c46e40b58e0e25a47d189a3089d02962c586d100d201ae0078a4680d313dc3ac856f0f4606f42ac806b013d00c619284f70dee1d64c808599320a195414880b503b214f4052832532021664464800f0eb21bdc05a81d90a7a00c4522830d052201a40cdca4b148601060208a5e80d319543ac80830dee232427b875908e60c64383844100d1020e145808280d30c3437b8655119213dc3ac847306321c1c0f583110336372c12f83e703fa01a45878acf15be3d044448b0a83fb2b6c5748c0315962b9c1ad888480d30e9435f920f11a650ec9218b0c806364143ac86f7016a076429e854132020c9427b803100d207a4464800f0caa16643ac89691f260dec0fe95c72ec24be455341fd92d20b5c4f741e7aa36491a034c655052223242cc875907920004239831900d212c4c1a81fc806364143ac86f7016a076429e8655052264042cc832509ee00c4052c3c9000211cc18c806909624782034c1e71c8500c646486f7016a14fc2a086550eee0a44c808599006223540c59231248e1aaa018c0b50ae214f42a099010b3200c4b33951b30b2117c23080688063232400787590dee02d40ec853f0a82157c32a99010b320c9427b924712d23e4c7bd837b0986113c05281ff264e0d2416b82512a42571c11280311c8211bc24c40b58dee4fac4d080b483fb30d45d38c3117ce2ddc59540b58dee23240079901064a07f45258a451486292405a86fd064e29020fed9050dee4fac0f488c9001e64042cc832509ee1d64553842107921c6c239839318aa07f4220c9a3059110ae1928392814b02941bd442192d23df47c984bb0b3a3dea209c4f7081b1c6c0b643ad8af20eb21b4c79d28090c8e12b833b1f010b86744847a857b34cc4d08f2885671e7c159800f0f310ace0f48cc103223f1cc808715001e1dc4942427f865a0cbc7c04237ae66173a0f8c1290a765cf20dec7a306e6165a0cdc6f9006e0fecc7d418386d21ccc9ac41518ff604e20a6c43729cd034e21b816b0f71004e817801303d102660ec85948113178426294ae807f1bcc2854013a05e43cc0e081c31dba437c00990c105c20af401ac00314bd004e01a82b500ae004c29681bd1f2e43cc0db8fe3023a070476e8591034e022406990ed02fa15ecb418e61129e1f4c3f5896b21a61cc401f4089806a0ad400981bd1f2e43cc0db8fe3023a070476e81a7011243b40b2852f21ca10fc87490912d090226044933e806b43cc0e190df03823b740db8fe30b22034c87680350466175c38c803f0896111c220814c807f05f4009852d037a3e5c0d38da102a215ea01ac0d321da05f4009852d037a3e5c87981b71fc604740e08edd009a069c6d0803503e207d4852803f045e62f487280990af61c3c0a8c27f0006440a04cc0990896111c87490e12d420f649c7414da1ca43a487083d90819034e87981b71fc606f47cb811d034e059415980130a5a06f47cb852f21ca43cc0db8fe3038216440d387d5029a56fc0e180d312e2164a0a6cedd094a12d4a47909121d1034e01a822f0841028622180db0bca2ef2009d0f3036e3f8c0e08edd013206f47cb811d0386437c0d3801321da065c3f687d5014243a484896a12c5a577406990e521820ad4252814d0306054405086ae8307110c20990f5156e5124852414da1e606dc7f181a7037a3e5c08e801321da065c3f480a121d233fc0e08edd0fda1f5404c909101a6136c25296a121ca1f042b295bf21c243b420e83d70595028687981a7036e3f8c009818321d9004e0de8f9721e606dc7f1811d0386437c0e08edd0b22069c2af817d0336004c26c8111012236a486082e1057a256c4a987cb029a16943ed8cb3249a1fbc43e8355061a000c4a38803104613a411b83228027069c87981b70382066c7f181c3037a3e5c2c890e90026016429e968323be398405090e108da3134756801f265e3d7486d40a18a7a159428a87d31ef23cf2009d0f3038243a484881bd1f2e06dc76e81a721ca02842cd842b0026152a0cdc44b088e11040504183837a3e5c08e81970fd21f740c195bf1052066c2ae459b9a4a07048794591930640ba2bac4bb0695066e7f18f3d1b42066c35d835721e115ce0018138837b07a40de90f2841b05bc106408f811e08d420e83d701a91596af293b91dba42442529626844f596411396188abb13a479e4551896a4ee22a5c5151e7915263ee84e886af56ac5e4835704d31964134435182320d441908e2c8a8f054c38d85710aad14de379870f108e3212299d873059d14c69f2904e80e701cc53b852b875e0e845424529896a5b5a293c1fd1915149699183ea8a27075cafc450b87ea1c24284c70d0b2d13fe36e86c90eb61e743cb8257013d0cd627b86f7066913c638e800e89df182499091eb2d7513960c88fd4882f5e3402c8416864f0c3c31288230dce0d6c193862089c30ec449b861f1172232c8ce44df874e21fa26ec3ab0b4e5082268c597211d11fe9ea847f01e1133e38686f309ee05b2265c55f0dd912de1d18c1889571c243ce980889531a3c0d0449f8b06226a24cca6f151a298c8898a8e88f7069c23d8e1684db09b496e44958152378a249cab31811124612c818e891f19640d844879346) (ReplayFast.packedGroup 6 0x11641ac413d8c2604f2191c65508a20c8c356440da42e336a1f2c58f07c90f9e389800f10590f960c88000877f13dc1df43e1a68e0c1a1e7c6f30b2a13dc12b9344877f1bcc0548c68875b299c1ad8aac86df300c1d28a7e82673a2470b813305790cd61b5822515b20cd219fca67115a29c219ec22515a60cd219dc09107c90cd61128ae115ed0cb62cb85990a9e6162195c003064f003c9324323820e0f82189c15b2ee102f61d180bc86230d6c1d18d492e1d0c3633a848e86174e8c8c441df83be297a07dd02d01f63922184c6390c62041c108412d8ade0eb2011c02302590c1e011853684db008c13642d78046121a049c02301250b3e0118d0a83c7008c0f140818046020214ec02308ad0a2e01184ac84bf008c4d241ff80464a720fec023256503b601180ec83df008c1df41c78046071a0f6c0230ba9077e011841083b7008c18841bd804628120ddc02313a9061e01189d08123008c4e2407b804626ca03cc023134501de011899e80eb008c8f74037804600da02cc0230121015e2b18aac80ab0c4ca6c4015802a29ea029cc0b130d009617c818e8047061c011828b1ad1008e475800311d6014c02a82cf004a0154029802300ae34cc480859680af015c18a80550e1e0d3c1aa8053265a06ec011807700ea01e403d965711f2240c3e489f8804b01643af83970376008c475807700ea0094029805500f201ec0a085bf13ca07f40de8d332cae244447f88fd198623e20dec8eb00ee00940a085bf1ec61664011c02300b21d7c47581ed030e003c3d08a12804701dc03a81ef00a6015401181db0539008e03b8075004a008c029805500f201ec0c78efb1885063606b8afc80b3014c02a825f030e016414581df12290166475800311d6003c6b4818d04be245402c89fb145e061c02b805300aa06f40ff85d91fae0c54387834f0e82365a0ffc05700a601540ff418d84be24544758187004a008c4d3818d072e5ef212fc02504be008c145818d00ea01dc0f2805300aa0c1c16b87a31b2d0c1e145890885af23ac012825f00460a2c0c6807500ee07940298055059f003c14ecd3312110a2e00188ea84ff19d40d0425f91d6000c03b802502820c546b4807511d601dc0f2886700ee01d403c807b13ca0c4c1c8838c84a300042cb42098e065bca0ffcf711d6e06a47e041fd84ce0c0433c936083db1c541dc831525e1079e2ce8ec683bf35a469941bd80b2014c02a8ec28377016402b86732901066e33688fa832b193c3598a5e83174c0c3b2412d825a432c0c6418184120ba4185411599960772089c4f70a1a155a066c35b017b187c41f83d0817304cc2fb40b58cca08e2041c00300d3003c930403b906a233c29a40318aaa1cf427b9849276900a601484f70eb2000463486f70676133c192833f0682151c393856f0172110c2f8840512021c74296803100762b8c56e83a5114a2c040dd861107d247cc7a9403ba5560eac9f9820d2c2a07b498591452192440499a8e7b01e6450c0b5823b007610dca1c403180521d640008c69099e0c9427f833f18122c1c24984b680531c6c000882d064a00040148069180900a63ac832509ee1bdc0b6830d00522f5456e8b9f0dfa0eac3c288cb233200c2014c4f70eb21bdc0b68319064a000443b80b501062c1c60480290ba65ebc1fd8b4d172e0cac13682c90cf2029c0f484951a65020e3ac832509ee1bdc0b680830f9e2b8a041c35b0002020a05ac71b016a02f400084f70dee1d640b688770aa6585c08983150ada15c419d81e907264a748d740bd800213dc37b8759017a1c6c0b68553062a157c0668ae2822713dc0549616816b02d4aa18405000202f457e8b0315fe291c57c85330b022c1c4ed8afb08362c042f988a5074a0c9457140bd83d2000408a8aad022602f4533411583d20004bde8113207a0c94602835b173d044e00084f70dee1d6419140b5816a07a43b88001212d03365818add105a444c58340b5816a1bdc3ac84a3276a150c1fb40bd86b640f205ac3db087a2064add932f0cc20f6c02c84f70dee1d64192832b07b601641c9845d005609b405e83f8814b26841e78556810707a413f903c80d32c0c55681e9251900c69f38a6680532f54bd58203160e30241d18ab306dd009e27b86f70eb21032000c0310b0e0c9427b86f70eb2195414880010b320cd4167879f2dc60334ae0839308e622dc18c8257067a11fc9a2800f004e0a8c14e96c50df61ab4505844d085213cc01b80870c360fecbd540278f3e161c19a86f7059e5b8c45b8a5f0eb213dc12b93450caa11fc19f8393019a1c4c034802907be15642b68571253a009a034c79f0b0e0cd437b82cf2dc622dc52f875909ee095c9a2865508fe0cfc1c980cd0e26118c0348b8d0d5a564c1838f8b0ab241044c28a7b0302044c524835b148101a62c3875925be010c0ca8309004f38bc1018d971486292452084551489000619282910b16000437b875903be10542a78655097e068402c84c7140a09cc1e481e912d20c3418c8a0504da09cc1c98453001e066a000c4f70dee1d64206858b0da201a40078325014a13dc37b852d0eb207a453d922b0002156409589a1015240cc78f80271f92416c08d92fb06b6299a000c3250062161c0078a7b03d21b44148865509ee1bdc3ac85410a22143427e80832aae0004196818b2462))) (q (ReplayFast.packedGroup 6 0x23c297912b0a5a44ec82992cf0026091c89e81172b9d023e2148fad00623d3c92c84291f5a00c47a781610232025c899806f225e10dc89d8139001e1c74056856880df44ec829806f028a043c895843f012e44cc2148fad00623d3c08c8161009a371408884f30cae1194050852d0ac24ee420e851f23be449c1eb8673011e03541f781a100b220ec0bd87e521fe04ec122824908ce436c89e828906b902862148fad00623d3c0509697113d0286087912b022210fc04b913308523eb40188f4f0232058402680a1021204dc0db91c321fe091412490db0d4644f2087c145012e44cc2148fad00623d3c08c8161009a10b4297913b026e414c088810f224e05240a8846509aa1f04437816482a30444279800324d5052604b913308523eb4297842d00623d3c08c816125f653cc0a884650bfa607c89e41458852025c8998fad028a44ac29784a500623d3c0a49053022244ec08c8161009a04dc08791270fa2215442987dd10da04e40b2c4f10ad104de01e94390e3a04da0a4c097226610b48958145896a44ea087c445046a106c0bd805880df025c89984291f5a01bc0a2913b0a5e44ac087905300623d3cb4d8b6d0881043e214913b20a63b9c7d6810f0832051603780a1012e44cc2148fad00623d3c0b08567015b360443640a1812e44cc2148fad00623d3c08c8161086e10cc21d83db225e449c89e9053059e05243f487dd0142119c86240a1abda362c242819e80df01bc2148fad006249a47a7406f812e44cc2148fad00623d3c08c8161009a14b489d852f225604e43f0806f2c4a577c223912e80df10a47d680311e9e04640b081390fca216c04b91330a5e44ac89d852d1b8a01bc2b590532b9a051487f97f7048a08ec22190db218e477c05082c7015905160d38117227a091ca4f90da822f10a47d6844319c63b9c087c1af2b82448204bd13b028a414c7fa8117021e44bc0188f4f02fa059404b8539213105962148fad00623d3c08c8161009a069c0d481ab1dce4484ae38d2f16620d9473b9099098e004c87f80fd2256091460e4145a54a414a08bc2b520a6045c2148fad00623d3c08c8161028a3b9c0f481a7036e3fd4aee87d30fbe15ca0a2c1c12cd1045e08b9052826f003cae44117821e44bc07980f92f6e0704773410f818a414a084cff500623d3c6e2835705e9025e0188f4f085257347d64031a0a610f4018905308523eb42278ff5012e03cc08781030212004c7738e77035204dc8998165086e051425284a722564ee489381170fd21fb43e287d50f52587c17795dc822f113c7fa809720a6040c7738137226610a47d68165022d05162148d291f5904de2278ff520a6025c08181091c2a39dc77384d9006210a47d685150a22449c693913929a2067425284a71b6644ac1eb965a822f04740d48144812f56cc8294031a0a6623c89d8ff5022e44ac09b84291f5a04740189127012e44cc219852d20a6109c534882906e104de2a6905302ea371402141179fea00c489383d908523eb408e8097226610cc0b2852d20a6109c0cb8a69081e1fa43f687f10f82215c42d82cb07e61f442b484650be6129426d913d225e0444c0f4097a276145c6e284688063145428d8429012e1cf482991390ef656bc01897611785025e08b8e77226614b4829813708a2112c04b8cad1fe9025e82984291f5a05d408e8097032e1fb43ea930b20a605d40e081c31dce448407a894f2c5a0aec86390db021e09346d48d87088a44acb15912e88a3414c57e851b036e44e47fa819d154d04de2148fad034e113c7fa81a9026e3b9a227d88f20a5112e28d8370884f414c2148fad034e06a4b6a81031dcd04de5a19052822f44cc213844f089614b482984291f5a04dc5348ff5022e06dca2b444fa0a6146c0ba837126161634670444b88523eb46e281a7047e3b9c6819072884f414c0848175084e10dc21d842d07b60164897913d2256183c29444478aa2449a220d0991fe90d5e1ab9098887b20a48974429a2765ee4829441ba1fe090485890ff04760924863985522790a6614c85c331ed0f6e216843322560f6c89341f783ee0a3cc7b440fac0e5324297840e883314b40c6440d86820d1c05d412b8de604ac9a2440787fa5b842c596e104f21e843ad83ce87fb000c55343f1881a64ba0f6d7b50cae07b2175c713252e000427b83f0837b000427b803e81c319fc11881eb06260bac20c80e103790dbe94f836e87f3165c93243ed8b0e19dc27384590e72218c4a043778b2e425a181c30104ce6002140d8d3105e0ca2045c3cb05010156c4886f72a4e23240f4808b00aa50f41818a4722de309470b430383d204cc52f84211561015602a830281171bdca93825080ab1bdc32a877703d22324a9398910eb20c5419287190b2e05b4b9580550376291c0458aa686071bdc32a877703d22324a9398910eb20c94a1e8597060601545238aa701160ddc9ea80b6811750f418a838f07da11fc0d08d332e420d1409483eb068601dcb9e808b0402148c200821a87db18dc916868d07f20ff4474961908ee34ca02ac13322de385c57e825b11d20ba428a8055245a0fb2076d25501da1b3c001943d14be106c1c88407084103b637b80ec863b13ec18e816c8843299c53d8a552fe22ab220dd553082b000c558441185e2296a129c26b2bb65c64129821686b3) (q (ReplayFast.packedGroup 6 0x1f3c52f9909156104be2678596823b1d7418a838d0c6218e4321821109a503f61d18fc881f705ec08e40c1ae1607ba037c0fb00de03e404d91ab0182413a037c06f1d9603dc0ce902c80df03ec6ac806f01fa3c04259817f1e0212cc04d839509ad03f603780fb013603cc6ac812f00de03ec6ac8643044d01be07d8d590c5218e433c806e81f703ec72480fd21020676352909682ff11ac827412f842a030a07cd08101f23b2a084c17f0e8a59f200fc01f024a14c200fc10903d2007a084c0a32e160a740c8401f803e028c0c7812f024e48bc011819100e223a484b819d0ed21dc49cb81090691067682788e90b12064484b837f033a5d8cafb419d80e20a5c9ca401f8146063c9178023032201c411f88e9212e0e0c0ce8589003e0dfc3d28657052e19d4bb1847e803f0e1c9cb86390c864f5400f84cd0a322e7412c419d80e20e0c3b8939719564ea2089c71b0a1a044c912819b8b1a47fa0a6c6790299065e76f8e9f06423b4209dc583027506563438693034105f60768588820f1d749b6810705fe048a0bdc5e91daa0adc76d41798eba076c0bbc277006d05d63d2803082cb293c1d28a4c82c7221c55f40d9872e00c204bc70d06e61bcc267856f0892036404b40e181c20c4c0f5826f04e60c644f44161801e37ea0a8c3150321053613982e505860b9a0a4c3172ffd0516112833515d5050e32b849c82831d6c13f413f8006299a09cca5501da195c09f845909ce5d8493b80af155204e45588141155a232455786e914f64f2c14188b914be46048dd83590bde29c209cc0ed027e5cacc80858b155e04e454f41418e3a295409f84e701da116493b8aa90c96195c53d814114e210841ac8a5e82831b94a0483a5155e00ecaa1931107d904fe0768a93027e2ac40a08aaf11922a9c5568a7b323223344288143153e462453341438856550a0a0ca93027e2ac452a8a7b033629c43af8a67073a468445c918123264e0c52f8a9f02ae108209fca9314aa03b433a8a7b32022abc1ce813900622a7c3d08aad325e230490397bf14ce0eb452382c1027d04e65538a7b14aa1d7c1ce80310f422ab4371992f0e02158c45f8851075a1c92076ca7b14aa161c5578aa702722ab42be86e3280222fc42880ed156219d453383ad073a462454f97bf148e498c09fc0bd14be04fc538413981da2ac42c3839d027104fe33a81ec82774f6ca2241398f4200c2076c1390de604ec076857d14e229540ab807d153e06ec38287530cda5e6c5494139827603b42be8a55027e297c5388aad062a0ed437e86e3280222fc45c885123025c8c09c413f8cde2ab43718d19302904ee2c38aae81db161c55780ed0afa29545498195113622e48c08937148e22bc09cd29f155503b652a819b14f501560768054826f0ff41594125836607a2091c0ef0cee084208ed0c921ba0ae477441198a3a0a9a08bc13f14f503861e080e082231dfc19e410f8c820c22085c75d0639020618a808081eb050c84b40d581460e12056c5770af20162050c22307660ebc56840978d924cda047cb03030a3012044c6750eb61bdc4168655063e0002026c04d000608fc0f48d54809b01340508fd280a70b34882404d8112013404786b11aaa014c001939900560494091809708161bcc03e8806812f32ac12b80e90dee0c6a029c08f1aaa0134029809703ae003c06a80ad0aea111437993b4815b03540478097001e013405680530112268491281d7098e166463592d5080d035604b800f009a075c05680530de6521c3a540ad811e01348b781d7001e1e442844097811e45ba029c08f1aaa02241fb809700a614fc8474053811e022428a8d5507ee0db40294097811e02240268d5507ee025c296916f03ae1e442cb4097a0fe145424d8d5507ee2414626853f22dd025625e839b06120a1a047c04d0112040c0ba81bf03c9013604489a1015a025c04480a11aaa023c8438095009a391a04ac177049e0814af1845a811f025c056808f01423554044809501761cac1a98c0101aa02b405080891aaa3dfc07a92c31846025405d86c10a0a05e408e8f93180224b44b587ef1016000c0a08109056a0bea084c02b31ba548207ac09501761b042828179049a0b34a908140809b02b404780970142300406a8f7f023a3e4c4b587e702c601340a6907f0d4a025c056808f014235547bf804d1802058c08e8f9312d603543f3814d20fe03d43f7880b18464b0c496993305f903d68f58003051e4db421740d58482091480898971845023e044808f0d6102b604489a1015a05dc1a440ad811226840508d55012e05040928123015a0d242058caa815b02240918125005602846aa86b11342000c04b80eb01d21a141a4840b03f650f4c2282e28143023c04440978112456c047c1750206042a044c3c7127101be1438f008063414c01880f31b8a01bc77380f901ea03dc8978e7721b61a44198847d086901be6e2806f047e070489d406f8062371473b80fd225e44ec0e084bb24d60d2a018d05308523eb40188f4f0232058403783c7027101be04b913308523eb4047852f225614b4037912f227610dc0188f4f02c200f40268dc50fc21ef405090ff06a208ec12282492162431c86d913d03ea179406d80890532476416381a0814310a47d6804d00623d3c01e8161012e44cc037912f086e1f843de87db0fce) (ReplayFast.packedGroup 6 0xacb9e83bd15b9027e00181ec812f0e448274083800607b400181e9001e00040c880971fa9009e0a880272a860e44007800303d2064404140978006023c00d8e4e8107000c0418b9f251a2b72013d54302a2000c1c88191001e07a4013808f1fa9009e37a81510002006c09f81e92a860e440c8858723461004150820f1272071c85785208003000409f801b00062ab42b788c90b0e053401386dd014a1bb43d1814d0eb2025c04f414d800216340a68c6902b600020a6c001064a029409f80550036000c5638a750b7a077a052c55b0003009c18a80a514ce006c556814d004e1d64000819f0b320efa000c0a5148e05345338055245606440f4800120bd05360f480a5064a05441f2814c82a3299c00d8aac814b009c0a8800124c2009c36486d10dba02940bd818507224ca40bf83e6830b0e440f4818505364c540c291ad03d2067cc2680e120c506160f48185033e334c0cd80e0814b1d6400080a4833f0f240cdd835062e0c6403c41858b324b1a0bdc1e9004e1b7436886c90eb21dc4464800f014a385a0bbd70b031e049c3a7414d8f3a425a0a2c3c114bd045e54e8ac308122a92088c173036d03860888144811309d40bb838e80ab006c02a8c3080eb243482c81e71f7d01563d18a7b00ea000c0f48055212e46fc001806880eb29ec00180752abe07a402a8b812abe1bbc19292030b2e086c809407580aa29ec00181e90322094408b4069837a165a02aca7b03861c243ac879d0dde554c2f585270006064402a8069000212aa034d553000605fc0e1405595de1e7444a86ef0eb20da40cf8d331af644fa00dc01b315e015200dc055000601d4044927f003601a40708a5f022716f4538406980aa000c03a86fd0036022403488cd10a2461c2af98b30be2056c38d927f022617cc3e78a7309ee48949c4819b0aad044e3e78c0280d349fc37e91b714be03841b7943a80370154044927f000601d437e86e714da13dc00d85f100d2044c53f40698e361bf4333929f119e2334446885100d1006e044807500aa000c27b871b0dfa1b9c0bd8a7f0cce4a7c46788cd111a214400d80698bb6552439084050b1a132a00dc055000605ec53f875900ea022493f86f708260c6427b847314da1bf42f98a7d0cb6487c9c4806907f61e9c01b801b0bba297c1e0814c82f701d402a808924fe000c53686fd022703842ee8a5e811301540018a7b00aa000c54f805500062a9c03a9189114e4604c8c929f152601540018aa700ea1bf48c488a7230246dc52f88af155501d620a805480d3056c089405580d21c7403a817b0ee202241c88aa703d201540078c2b06b640f465591d51ded022603a8c2b00ea2bf4c5d808900ea2bf46078311154d05ee03a8aa70e3a0c9a0b0c00f212d01a638e807500d22a9a044c71d03d601d60b08075320215f40448a7b06722a7a044c79f2aae1bdc389808905d64a0a0b0c07501eb1c740fd40758e3a05842be8075030a003c07a86f70f4e05ecc4881e902660de4041823704c105860c281e90e3a003c847871d02c20caa0c2c075156105ee03a8ab102f601d407a81e90e3a29dc0078493034105ee07a81850e3a003c0f484e481eb2c1c03ac075035e0d6c38e81a914f501d638e8075072207a40eb817a80eb06bc03a871d03d205ec007909703b6422438f90950d3e03d20edc00f03d20d546fd81332ae646e47118ef72e52021cb25915f043506be03a98bb0e3a07a453d800f207a19540d780830dea57bc90590890ac60c9461341af8e3a06a600781da82f705ec1ad8a7a82f701d4c5b8a7a80eb2bbc0bd97f106b61c74523827b0eb2003c0f48ad70106196c37a81a9193e32acaf7807503f2388c19541a983d240f20bdc7cf15c61284566839123262b5a041c17b0352020c60281af181207940fdc00f000607be0f4879f212d07960bd808314e106be538800331762b8a041c1af072249cc0d481e5035e0e44041866303da2a9c5238cdb119a2144aa1918904a600a454f41ed872201a2041c083155906be0f281a9035e2d24556800f000607a458184dd25560ed45c941af835207940f6835b0dfa07bc0018a55084206ba0f7c4a106b662dc5668885026107b664c8aa906b6000cc5b8afe83d704dc55341e58352554c64e8ca706b607945a68207110a328c548821b1562003c00181e920250796aa9839124e601a455841d7801e413a0d4c17b17ce06a45958a7b00060e441358663062a0e34aa18252835330b4618817b17ce30ac0e18c350dfa0c94613856303ca17c42f981a903ae30bc5b986bd0e325b0433784052491079637395372845075e37e87550be606a46178b730e3219bc3c088cd0b5613d437b8242838705ecaa98be6835317c42f981a882f7070c1b58c3102f62ab40018b0283870dac0e181d714f6003c00181db83d2045e0c881171fa9075e1b5817b0f9e2ac40018b0683871e7c1b597cd0e2a4a140078a7b02f6291a0dfc393006106de38783ea835f297c44284812a3d06ae1d2883910b106a62818c2e8343069c272419f8e1e0ccc29288bd015106760d381e906d606441d187590f464f040ce83c90cf20c8c38786ef0eb2069c1288d33077e14920bfd6e108a61e8c0bf419dadc2114c0d3836b07461e8c9e0817f8caa1d641c983e1079d05ee0d3817b032207a45568185001e3f520bdc3112f5e)))) (q (q (ReplayFast.packedGroup 6 0x2c1c1e380311abe0ddc27b9097001e04ac01f86f3268a095c81a4125878e020c64b8583024a015409483770ade0582094cc970abe020c0609523193a0a342d041258b06424c060856f09a103f65838c090322124c07e411780aa424a08ac083093e09ec50380c1022a0154a918c9d17aa000c01d8285040e07a4604900b2e32086208ac08304f6000c0f4803b23b900ce019802b02b24d8a089c62d0c820aaa086c27127a9042e4d08f668213556c02a4001800205f2080c00102e9036600080d8802b000400a40f58002100a076c00103f9035e0008bc281ab00046f740c380025e3a060c0010f49029600083988137000456240998002296204bc001150502560008ac081270004582408f80022b22041c001195102060008abc80ff00041cb406986ea600201cd5c70452040402c822d295a526c04d815d007201e419d82d6804700044bf81910b1203b4b99922f04d619940f4807f014601a41bd80230a1e026203fc00103221624076826b12fe01fc22c841e80ff0004523858901da06445338665245e15f44bf85950b321c4c4b6878d05f20304011810b099e1b8495d8a5f00fe1d8c039407f918a1ecc53d8aad074e463a039c001155d01a600085890cca0644135897f047e028c086837b01aa078c9c38f73055901560008588808f507c94f8130807700041ce40298d1e1a6c17c401b80022cb200bc1292e79004e7ff8f5f03323a3a000c013000203d401d40018026000c00b807300d201540008afd0756004c84b905f008e413a000c03b00e601a402a801b00020644827837925562b72000c0290076006c0008b1a805300ec38e807300d2015484b86fd002600043ac904f08ea1dc48b7813304b62b5c01488e905d207e2039c03b00362f52034c3c70025015601d871d001e004a023c77127ca04ca01dc013000600ec0238b02807700ec02380550f3e329a02ac013008e0caa022c00324c900ee00b8013000607a401d8001008e003c26e92ab03ae65145c9403b8026000c0f4803b0f46011484b4047808a004c00187a324c9011600980030002114c1c9955300d100ee0008b4880270004533801b002606fc3d18aac80270c940098a9e802f01545d34013812e195402380730076005c1cf852d0002004c03f8a5f0cf21ab43548081089a475c84b810904ba164c4a584b50089020600983cb073e14b4adf898313ce0314167911116522eb4884407f87521042023c01700e614b4be68046808b011483d4047873e07a43b39096807701cc00b852d000200ec33c86730cee19d4b208a5f0b26108c1d4811722cd00ee32a803b0d4e0544377870f0e8e024c979403b82a217c432a8017073e14b4000885d04f2185c309807f14ce020c52f830505fe0204023859322ce045c1d5803b148d020e1d4816314b5020632a8305060d01fe00081be80771bbc0404017954e14b40008759002e295453d803b15621c143c288d30caa1ecc039914d0b2619dc0418563155a114c99797f5253619dc354807f2cc207dc0d1408394f600ec296801700e645342c986770caa451c04186ad00261aa406281090799020e0398017228e559483140738f46054201dc0170f3e601a013c13914a1009604a82de802f29ec0008a550a5a005c55387050f0a23443d88025155a158c01385a714bd009e1e0800114f62a9c3bf875903d2165c52393df211216942be82e909b204e40fc90c3150d00963bf87a3004a0f041fc4025800229ec52a847514bd005e5588017078a07ba00bcab1154e14b43c78025004e2ab42b183c300025d6400b91fb2119009e1e28a7b148e0674aa98a70804b1e3c53d800114aa004c178808e802f0604000c0270f46000403980a5004e557c0c8813f000600ec02a4001802e0f0400b800100e6009c37786630eb206449f294350706063c012809d05a6506a00bc15b00e6020c0ad80d70722005c06140d782b600041338073004e198c3ac877d0ef204d439683830e8249ccbb7941b05620aa4967811502e20cbc10581828003009c22982b500e6198c13d8759072206440d3813f0006044c14d82950002035c0e582d30712048409b40d78722044c0008295053601cc0c88003027e069c06b82b504f6049416a81e1134204de65e884b032d049603980270dde198c3ac8124800301cc05280270dde000433187590b261a14092c70f07a9044e03983910322099c05280010cc61d64089859306f6073cc264113872201cc0c8813f00aa035c1e091ae802f07a4001813f0226005a06bc07303d206d409292ba80e701cc0f4800300e607a409f80d70227646c01340d780aa029403981e91106005c01dca5f02262ac200bc001153e015405281e901ae009c5588a71150e0e9401d8861002e0a2c5559179152501ce0528001026e01cc1cf80c30b2e05344418a9f0e0a1e144659199067e05120a6c137014a2ac2039c0c31cf204dc052814d02b6297c039906282b7029400085930b2e0a2c013414d8f46009a09bc003014a00042cb80c39dfe009a052c0270f3a198c1f080272dc200043ce97cd0b29027e25482ae812f01545304027804e0542047d90914bd020e0f48082804f000401380d7026e165c0f480830002035c0f4818d05c2413c1c8877119a1020e04b8190804f020c04f8003032207a40078027000242247ea82e91c56023cb2c80c30036) (q (ReplayFast.packedGroup 6 0x52482f804b8d2e1514025807111d2095428e91b9014102ee34b80510176540483b40bb80a21a5c19b83470066054c01c8e852282023c7fd80412c22032403c80bb0122039407040bb80a2450434b8337220e438c1e58de50c460d1c1a0855301763d6c0cc8005216e2adc34281cc81a3013c0288c030bbe26aa064c08f287a1a5c0648343019a040c61c40cd809e407a064c08f0d2e013c06680c9203d033608181b9321e03a2064c697011e09d419b80c9019a034406d91af0972420481684c10992123c3558cc90ca62494a2989b1103247a4724846d19cd03463ae810507165f52066c08f0d2e01440669077020606e449e9228819b01440478697062a0e3c08781b920ed032604780c909724634028804f219a0d0c34b40c9811e49548278103287a0472047c697038a023a063d2370d2d02860508988818b016c02e80611c9240b48dc82a5202502f638a98e6815f190cc1540ad80d65fba052c4b107ba59ba04ad7eb012a026e0609096812b015484b86570de6069cb85819112fe02540c794d300ee0274238849d0a0e01f204ac1a72e160644015829c811f028c92f40818e1e0302036ca5500da02045668b45003a0eac499892f011e2314469919c811f0eaca1687b10b42168c21b814b0f660f441e9816b01fe09140699439298a20ac38294630dd60d82040c583168901b603683c5168a19d413c97bf16922cfc09d8a5480db01b45a48acd16360d6c05e8b272ac6003c52a406d8f425bdc0df4067807600c202bc6f92716141c0b6404b942e25641d7899a8083014c08282cd049a188caf94027805a029c1518212803f29ec008c073154e004455680670eb6007c5388a6700fe0d6c32c8675017a291c1e2802731564aecc25826706020b24b7e80c7038208a47d1835f0906482c8d34027878a297c13c8a7107422ab40668a66803f012c00f80270081012e052804a803f029400f804b820200463878010803f06fc3c58027003d01065388a5f0742029455380010192446a013c1bf0f42029455380010192074cbd28a9f209a0004553935700ae44c200fc01114be29c41d0801f01360264178931b14cd007e52f8a710742007c3278026803f297c53883a1003e009eb838a66803f1934013401194e203643d08aa70022007c52f8a670a5622b490788c5007e025c04780990f6a06ac04080950de213ba01fc6eb015d007e06c8011154e1e8438e8a7126a60104533830f0dd6007c0248203009600fc52d8a5702ca082201fd1a1118222fc45c8811104646ec01f95248097299c3758a4f150a29fc3278f56803f1bac538830f197e1c8c46088bf11724c4440888232376012c00f88e3149e29f453f826313ee1e0c10380d10bea0a0200fca71003e296c5a38a5702ca4d42025c8b9237622fc41188c1102215fc013804b003f216400f8abe8097238c1428a7c80834d4c04b808f013202540d58a668023004403940218cf20c0413396fd12ca0bdc6ce401180fe004406c87a114e2008434f86870e7e1a8432c8aa714ce010452f82672dfa5c5415581e923fa469c4b28d4504410106295804a804329c406c87a114ce0c3c0088aa700da1bcc3a68355004213845239715008100865338a8519f62afc05e8647148e0084b8a8a5e80db15bc06c87a100221d0c03683f70e6a157c5338aa70aee15e40ff80ad018a164c33b8cc91f4a615c06b84d9031503165e083e91306413a056c5770af207fc32c816d09f213ec13682ab2ffa47f429c94a1069e04440ea904e80db1b5c2b785770af207fc6df81130b2e47f4975404bae0e191c55440118cb209ec06c87a10e3a29c42db86f10092184c1018a6700fe0c3c37580110bae189c9a9821d14be0994295986731f25c1c30f883306aa187440a8823315a0afc162934b065228b4176935b01ee012c062816706c641447d185ff0c0a0d0c448854900d9004606c807f14ce004430985cd0cb21e8453880f50cee03f413381472dfa13ac276835f00f602b44d740fd94ce03643d08a7114be14acb8389310c3e193446580fd2486548c54540fd99f62a9a07acaa701fa2a1407a810914be33ec4984109828e3384b7e40f5873e0e8407a40fd819e0e7c1d780f594be051cb7e8489018d033e30f88cb0a6a4a9c8ce40c98b0602e609c80d6815f4e148d08026811704349ca838e8107003c553406780fe0402026c431018100fe131864f0116257a00fc20704c654944af83cb26b900765588003024a0f1c0418c970b0600fc060804d0b2e35648478055022a548c32b8b4d193a635c26c8067003a138c33b829324f500760418583211e019c26c86571ab22c1c00e801f1d72032496389290a36080cc3e880c803b31cc26c8d591d96033c2538b9720ee19e40a382c906020072033cd59160e08fc24192451d960b2463980cf172d013601f80c10106325c2c18125078e1c340338c5700aa50c48ee88c30f621fd48da8c7301ea013405780b90349013633b80551aaa2c1c7238bd70cb209a402681912e160df40c781b1012205b409384bf121503d633b80830b0601546aa8b0711d21a6427683e31c8e2f5c1348177009b0134085893880cf03043868083192e160c1e380f5211e1bcc27b904f07ea019c08492c681eb030464b8599052211643868c35160e0f1c08a86f309ee2d340f98c09032203f407a97bc807f) (ReplayFast.packedGroup 6 0x392200ac1e91ab10036010801d03d2003479c809b2a46195c3798d33005e1d7418a807d287a009c0c3812305a203c401d8087043d003602a80d7211d002e00e800904d61d7432c87a1002a0df41bc81e900164aec917970b0046003409389a124f2063c0bc80ab00520be42cc80690ce62adc07d8a5f012a61d2006c01d003200342cb4023803a04b439a803300333edc82f40158032497c00c80090eba005439587350921006632c826b0eba02ac04e809e802b00240f487a1002a165c12f800903d20074135875d2e320154238809507021c3c379825902da082c03b88930285005600487a104d61d7400a82970b3231a200ac00903d21e84b8c80d700aa423c006c0090e1a09ac3ae859904d2107c048943e80170de41be8659001209ac3ae8107047e005431b800b02463e7c043813d001a6002005c3010606612c09e91fc80130024005801903d2030498a40198016030400481e904d61d7414b80d7022d0056135875d083e0b24045400b801200741358675061a004c38a83b922f6196400c81e9010602c40908127004638dc4008cab006a01d4005852280130c541358003076e04fc93f925b006e0ff405e871503920d348ea8015153e01cc5569189061622a43d7918b288a2aa4543857d0011005604b8a8114f2005401293db0ec500de00183b704d6496c0c4803714be4aeca2a81b3013500de001813f156229ec2508aac806b05043ae812326ca0decba04031a32600d2017cf8103ba0072010c02f032201fc010402d891a0152010c031006e007c017801d004202fc4d085bf20863f1c6a281ad047e3af2010c021006e007c017801d134234ec01686b11a8a08fa016c02f003a00dc4d08d3b209e1e3c1e482d905b61444060802d1a8a010c08c8085069e144c0ca977e804300dc00f802f003a38c42df8d45209e08fc3c78d3b079219e41a1802104b60194057832c806f07a4017c003003d0076523802f003a0304195402f805e007438a80ac805f0ee4017401d803a5bdc00e87a101b1007600e802f805e2b8a00ec6f30e3a1d7400e85b70ca6184c2e6952307fe0c54387815700fa015c031829f0b2e0354970951522ea45c489a8f6106ce10e403d843b02d200f434b8fb901e651ecae68247078e03b4815401d803a2bbc57f8093106222e48c08046806707642cb402f80662bbc017801c806700cc3d08aef15ba377c01b8ad700d65d8a01bc093074224c4b8398f901aa191c10191a315fd00ce018836b00fd00be04983a5019e2b72016c715010100ae01d8100804f1d7414b829311b606ec0268cc8804b1b8c3758bd08033003cbf7401387720c54061400dae16085a005c4790149001600293348013468c10781c722bd001e2458024800b0014027800728be356482780190d2e013c0028007068603c401680ef010e08cca63934f28be00e41a093d5071e225c006805120be41dc2f380270095001e0068009000e157c00c8005009e014ca568697056a0b7416d8347045a004c0a98033005e5fe404880370aa60f7c005802b0eba472c0e680c48057031c005c019009e002cbb18231287a00aa017c00d00320b6c34b8347002600cc005976304620d04027802f01460224015c07101a20ec45034013803208c434b8005009e0144009802f00561094aa7907680271a5c0279721000a52b407597f9010a50bca1e804080170064002805105b645046e682dd001a001c2af804f00a652b4009802f014e536c0e6800a8027001402797f920bd003602c80188013006434b83370032001402780530d2e0024a2f8343235d002600c8005009e014c34b82db041a46ba003c019000a013c02986970196001c00490eb066e44341e5914505b63be2004c697000a0064027800900a259a483b40098a8a3bc41a183410011001e0278019000a1a5c028834306820cdc1a3801300ba001c2a28ef1001324ec44b4007809e1a5c0288de51eb6441c004800703e205b2004c051000a013ca568e8503323fecb659076800f0144002804f295a3a1434b817300320034004800700b6018402f94f5064242dc12591eb23fa28ac13d85b70b96458c059915108da1f3202ec11f081a53f46f240138d2e268400c8697066e4434002804f295a3a3c02990eb0012001c02f80cb1ebe004ca7a8321217247ac13d881b056a3be2009c005009e52b484496cb0025013e4da8697037235640289077000a074400c804f066e46ba027d5e731b219644024039838a4e5200cc0cd041a1a5a002c04f000a1a5c106901e800b1a5c1a186970072039c06e80e30032180c0024019956e053c0aa801880b30cdc34b40058d2e0cdc34b89a10072000c0738697037203240478fd5207a417c7949013000a0c841dd8988803308ac117841700b201e422680188073032434b8337068e584401c805d0d2e5c844838a07132e0ec47a9897880e3013c02889190bbe243a02ec07101be092c34b808f01920cdc01c805d014205bc9358058814346bc4da40718d2e023c06480392e42571c020810319d2553a02ed721020a0b3467495c72a9e0106963801e80731a5c05d85450972132419b83470066054c01c80410c465844064807105ae039455b8c6101c2002e005805b00ba437488091451cf642cc8a5827d0e3e0d8c5f88e8b16863d4a038c697017612e419b83472c220d04064950103ea))) (q (ReplayFast.packedGroup 4 0x4004800d07e22ab2000ca7b002e00ec000800d003a299c375801109be4c1a00bc0110012006455840018052004401d802b0e2a02e40008013002e4132015c03b14ce296c3278011154e040401f88c1102200ac55f804904062e64018402b918220440089717006100a60088009095e2ac2013c157002100360068a4e800f001c01040258172000401d81d28047003c00dc19100090066b7b8020802f07a495281b52fdd00560ab8020801b01b404c40078012019a002c021002a003400283150032030a002c6dd0d9e030c00686c7002a001411f81e9134213dc0dd83eb002e50f404280e9258e029c553801b00aa141c00386490001006e474842f212d00160f48015001a007405b82bd068a0d0c1998005211e08f400c86c709ee0fac00b81331faa01bc8448d4b02be2a9c08d95c90ac2006a00cc3b90031001600681e9003a02dc1dc8015000a006605486f3001200aa002c05508ca07a400e80b7001a0ccc1a18345002a268436384f7037613e4280850707d616140468005258e00b424b80f9047241b46a5892720ed001600681e9003a02dc1a286c7002a13dc1f5808d0686001419989a10a02161428384f90376061c02a8465287a0c540008a5f04f60024b1780b5053a62b499182010d420a846c1847114f640b41799065247a) (q (ReplayFast.packedGroup 3 0x84b7b875d0016000c09740058006001c0024009801200ea002c00f0009001e0038003018219d40078fce80170c5401040098016002400180228017008400a8003001a002c3b383b90b2d0036022800b8006005400680050016006a006c0210016004c2cb400180e600043bf800d003e00442cb8005002e002c1fc4017804a004600080110efe030400340118022003454f4011954e005c00880b915260004382801f14aa1d4c33786670325005e00f826b00022a9c3ae801115260a5cb978a5f0cde489c4658a870f5e289a008c0012706232c3d78a2710622a1ca918aa8801b29ec008927f14f6009c00e8a7b0022) (ReplayFast.packedGroup 0 0x10012000c0f4904f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41459 : (runProg 6 (evenMask 217) (s41459,get4 s41459 0) p41459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h45 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41459 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z7392 u47 47),(R u1 Z4 1)⟩,⟨Z859,(R (R Z4642 u45 45) u109 109),Z859,Z859⟩,⟨(R u106 Z1755 106),(R (R (R Z5559 u45 45) u109 109) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2689 u56 56),(R Z6700 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z166 68),Z3763,(R (R Z7476 u16 16) u47 47),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),(R (R Z4835 u78 78) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1957,(R (R Z5794 u45 45) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2846 117),(R Z6862 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4070 u96 96),(R Z7702 u47 47),(R u68 Z361 68)⟩,⟨(R u120 Z1212 120),(R (R Z5031 u45 45) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2163 106),(R Z6100 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3002 57),(R Z7036 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,(R Z4302 u90 90),Z595,Z595⟩,⟨Z1485,Z5257,Z1485,Z1485⟩,⟨Z2363,Z6422,Z2363,Z2363⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7199 u16 16) u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3563,(R Z7421 u16 16),(R u65 Z23 65)⟩,⟨(R Z938 u27 27),Z4686,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,(R (R (R Z5600 u45 45) u96 96) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6739,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,Z7503,(R u65 Z208 65)⟩,⟨Z1119,(R Z4870 u78 78),Z1119,Z1119⟩,⟨Z1975,(R (R Z5830 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u120 Z2903 120),(R Z6900 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R (R Z7740 u30 30) u64 64),(R u65 Z418 65)⟩,⟨Z1302,(R Z5085 u90 90),Z1302,Z1302⟩,⟨(R u106 Z2183 106),(R Z6196 u30 30),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3073 u64 64),(R Z7074 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4402,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1555,(R (R Z5333 u90 90) u112 112),Z1555,Z1555⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z6492 u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨(R u120 Z3295 120),(R Z7250 u30 30),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3616,(R (R Z7443 u16 16) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4735 u78 78) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5651 u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6784 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3877,(R Z7577 u64 64),(R Z275 u78 78)⟩,⟨Z1153,(R Z4896 u78 78),Z1153,Z1153⟩,⟨Z2016,Z5962,Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R Z6938 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4186,(R Z7779 u47 47),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1381 91),Z5162,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,(R Z6306 u16 16),Z2222,Z2222⟩,⟨Z3096,Z7124,Z3096,Z3096⟩⟩,⟨⟨Z740,(R Z4458 u96 96),Z740,Z740⟩,⟨(R u91 Z1596 91),(R Z5370 u90 90),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2598,(R Z6562 u30 30),Z2598,Z2598⟩,⟨Z3359,(R Z7294 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3684,(R Z7459 u16 16),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z5706,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z6828 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z321,(R (R Z3998 u78 78) u96 96),(R Z7666 u64 64),Z321⟩,⟨Z1176,(R Z4966 u96 96),Z1176,Z1176⟩,⟨(R Z2053 u56 56),(R Z6026 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2946,(R Z6991 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),Z4242,(R Z7814 u64 64),(R u4 Z548 4)⟩,⟨(R Z1418 u27 27),(R Z5205 u90 90),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7167 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z756,Z4546,Z756,Z756⟩,⟨(R u65 Z1700 65),(R Z5411 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6634,Z2645,Z2645⟩,⟨Z3417,Z7339,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R Z7400 u16 16),(R u1 Z9 1)⟩,⟨Z885,(R (R Z4648 u45 45) u109 109),Z885,Z885⟩,⟨Z1782,(R (R Z5565 u45 45) u109 109),Z1782,Z1782⟩,⟨(R u120 Z2693 120),(R (R Z6708 u47 47) u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z170 68),Z3780,(R (R Z7480 u16 16) u47 47),(R u68 Z170 68)⟩,⟨Z1103,(R Z4843 u78 78),Z1103,Z1103⟩,⟨Z1963,(R Z5801 u112 112),Z1963,Z1963⟩,⟨(R u120 Z2891 120),(R Z6871 u47 47),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4092 u45 45) u109 109),(R Z7717 u64 64),(R u68 Z371 68)⟩,⟨(R u120 Z1224 120),Z5045,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2169 106),Z6140,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3026 121),Z7044,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z637,(R Z4311 u90 90),Z637,Z637⟩,⟨Z1496,Z5266,Z1496,Z1496⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6442,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3243,(R Z7212 u47 47),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,(R Z7428 u16 16),(R u65 Z27 65)⟩,⟨(R u91 Z948 91),Z4692,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),(R Z5622 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z6749 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3859,Z7517,(R u65 Z218 65)⟩,⟨Z1123,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1123,Z1123⟩,⟨Z1987,(R (R Z5837 u45 45) u109 109),Z1987,Z1987⟩,⟨(R u120 Z2907 120),Z6910,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4143,(R Z7750 u30 30),(R u65 Z427 65)⟩,⟨(R Z1313 u30 30),(R Z5108 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2187 106),(R Z6222 u47 47),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3083,(R (R Z7079 u16 16) u47 47),Z3083,Z3083⟩⟩,⟨⟨Z716,Z4418,Z716,Z716⟩,⟨Z1562,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1562,Z1562⟩,⟨Z2507,(R Z6524 u47 47),Z2507,Z2507⟩,⟨Z3319,(R (R Z7254 u30 30) u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,(R (R Z7447 u16 16) u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4748 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z5658,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R Z6790 u16 16) u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3881,(R Z7602 u47 47),(R Z280 u78 78)⟩,⟨Z1158,(R Z4903 u78 78),Z1158,Z1158⟩,⟨Z2022,Z5978,Z2022,Z2022⟩,⟨(R u121 Z2934 121),(R Z6942 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4198,(R Z7791 u47 47),(R Z517 u27 27)⟩,⟨(R u91 Z1388 91),(R (R Z5169 u45 45) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2228,(R Z6316 u16 16),Z2228,Z2228⟩,⟨Z3100,(R Z7133 u30 30),Z3100,Z3100⟩⟩,⟨⟨Z744,Z4478,Z744,Z744⟩,⟨(R Z1603 u96 96),(R Z5389 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2605,Z6578,Z2605,Z2605⟩,⟨Z3376,(R Z7298 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,(R Z7463 u16 16),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R (R Z4793 u78 78) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1933,Z5722,Z1933,Z1933⟩,⟨(R u53 Z2818 53),(R Z6838 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7677 u64 64),Z328⟩,⟨Z1180,Z4976,Z1180,Z1180⟩,⟨Z2060,(R Z6042 u16 16),Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z7006 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4252,Z7835,(R u4 Z561 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5227 u45 45) u109 109),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2266 u42 42),Z6366,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3196,(R Z7173 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4598,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1713,(R (R Z5514 u96 96) u112 112),Z1713,Z1713⟩,⟨Z2659,(R Z6650 u64 64),Z2659,Z2659⟩,⟨Z3424,(R Z7353 u30 30),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R Z7407 u16 16),(R u1 Z13 1)⟩,⟨Z903,(R Z4656 u112 112),Z903,Z903⟩,⟨Z1796,Z5576,Z1796,Z1796⟩,⟨Z2701,(R Z6721 u30 30),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z174 68),Z3794,(R Z7484 u16 16),(R u68 Z174 68)⟩,⟨Z1108,(R Z4850 u78 78),Z1108,Z1108⟩,⟨Z1967,(R (R (R Z5818 u45 45) u109 109) u112 112),Z1967,Z1967⟩,⟨(R u120 Z2895 120),(R Z6877 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4104,(R Z7726 u64 64),(R u68 Z378 68)⟩,⟨(R u57 Z1253 57),Z5064,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2175 106),(R Z6160 u47 47),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3036 121),Z7057,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4374,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1535,(R (R (R Z5285 u45 45) u109 109) u112 112),Z1535,Z1535⟩,⟨Z2447,Z6462,Z2447,Z2447⟩,⟨Z3256,(R Z7226 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R Z7434 u16 16) u30 30),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),Z4706,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),(R (R (R Z5629 u45 45) u96 96) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z6764 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z248,Z3863,(R (R Z7530 u30 30) u64 64),Z248⟩,⟨Z1127,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1127,Z1127⟩,⟨Z2005,(R Z5851 u112 112),Z2005,Z2005⟩,⟨(R u120 Z2911 120),(R Z6922 u30 30),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z436,(R (R Z4158 u45 45) u109 109),(R Z7759 u30 30),Z436⟩,⟨(R u91 Z1372 91),Z5129,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2210 u47 47),(R Z6234 u16 16),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3088,Z7087,Z3088,Z3088⟩⟩,⟨⟨Z732,(R Z4423 u96 96),Z732,Z732⟩,⟨Z1569,(R (R Z5356 u90 90) u112 112),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6538 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R Z7269 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3641,(R (R Z7451 u16 16) u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4756 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R (R Z5680 u45 45) u109 109) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z6798,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,Z3885,Z7641,Z302⟩,⟨Z1163,(R Z4921 u90 90),Z1163,Z1163⟩,⟨Z2026,Z5994,Z2026,Z2026⟩,⟨(R u121 Z2938 121),(R Z6956 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z526,Z4210,(R Z7800 u47 47),Z526⟩,⟨(R u91 Z1392 91),Z5182,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2235,(R Z6330 u16 16),Z2235,Z2235⟩,⟨Z3104,Z7141,Z3104,Z3104⟩⟩,⟨⟨Z748,Z4490,Z748,Z748⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z5394 u45 45) u90 90) u109 109),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨Z2609,Z6602,Z2609,Z2609⟩,⟨Z3384,(R Z7302 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,(R (R Z7467 u16 16) u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,(R (R Z5730 u45 45) u109 109),Z1942,Z1942⟩,⟨(R u53 Z2822 53),(R Z6844 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z333,(R Z4028 u78 78),(R Z7684 u64 64),Z333⟩,⟨Z1184,(R (R Z4984 u96 96) u112 112),Z1184,Z1184⟩,⟨(R u120 Z2072 120),Z6070,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2974 121),(R Z7015 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4270 u90 90),(R Z7843 u47 47),(R u68 Z580 68)⟩,⟨(R Z1471 u30 30),(R Z5238 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2272 106),Z6386,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3200,(R Z7189 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z811,Z4618,Z811,Z811⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨Z2666,Z6666,Z2666,Z2666⟩,⟨Z3430,(R (R Z7359 u30 30) u47 47),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R (R Z7413 u16 16) u30 30),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z4674,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1805,(R Z5592 u96 96),Z1805,Z1805⟩,⟨(R u120 Z2710 120),Z6734,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3801,(R (R Z7488 u16 16) u64 64),(R u1 Z186 1)⟩,⟨Z1115,(R Z4856 u78 78),Z1115,Z1115⟩,⟨Z1971,(R (R Z5825 u45 45) u109 109),Z1971,Z1971⟩,⟨(R u120 Z2899 120),(R Z6886 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4119,(R Z7736 u30 30),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5079 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2179 106),Z6178,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7070 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z657,(R Z4394 u112 112),Z657,Z657⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5296 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6482 u47 47),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3261,(R Z7238 u30 30),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7439 u16 16),Z35⟩,⟨(R u4 Z976 4),Z4727,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R (R Z5633 u96 96) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z6779 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z253,Z3873,(R Z7558 u47 47),Z253⟩,⟨Z1135,(R Z4889 u78 78),Z1135,Z1135⟩,⟨Z2010,Z5867,Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R Z6934 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4167,(R (R Z7765 u30 30) u64 64),(R Z462 u42 42)⟩,⟨(R u91 Z1376 91),(R (R Z5140 u45 45) u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2217,(R Z6290 u64 64),Z2217,Z2217⟩,⟨Z3092,Z7114,Z3092,Z3092⟩⟩,⟨⟨Z736,(R (R Z4442 u96 96) u112 112),Z736,Z736⟩,⟨(R u91 Z1592 91),(R Z5364 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2576,(R Z6554 u30 30),Z2576,Z2576⟩,⟨Z3352,(R Z7287 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,(R Z7455 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4766 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R Z5691 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6808 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z307,(R Z3976 u78 78),(R (R Z7649 u30 30) u47 47),Z307⟩,⟨Z1169,Z4936,Z1169,Z1169⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4227 u112 112),Z7806,(R u91 Z535 91)⟩,⟨Z1406,(R (R Z5195 u90 90) u96 96),Z1406,Z1406⟩,⟨Z2239,(R (R Z6340 u16 16) u47 47),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7154,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z752,Z4520,Z752,Z752⟩,⟨(R u1 Z1663 1),(R (R Z5398 u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6618 u47 47),Z2623,Z2623⟩,⟨Z3390,(R (R Z7306 u16 16) u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R Z7472 u16 16),(R u68 Z162 68)⟩,⟨Z1070,(R (R Z4829 u78 78) u96 96),Z1070,Z1070⟩,⟨Z1951,Z5751,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6852,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4056,(R Z7693 u30 30),(R u4 Z341 4)⟩,⟨(R Z1205 u56 56),(R (R Z4994 u45 45) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6090 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7028 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4283 u45 45) u90 90) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,(R Z5246 u96 96),Z1476,Z1476⟩,⟨(R u106 Z2284 106),Z6402,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3206,(R Z7195 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4628 u45 45) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R (R Z5551 u45 45) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2674,(R Z6686 u64 64),Z2674,Z2674⟩,⟨Z3489,Z7379,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z7394 u64 64),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4644 u45 45) u109 109),Z864,Z864⟩,⟨Z1761,(R (R Z5561 u45 45) u109 109),Z1761,Z1761⟩,⟨Z2690,(R Z6702 u47 47),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z167 68),Z3775,(R Z7477 u16 16),(R u68 Z167 68)⟩,⟨(R Z1100 u30 30),(R (R Z4836 u78 78) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1959,(R (R Z5795 u45 45) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2847 117),Z6865,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4072 u96 96),(R Z7711 u64 64),(R u68 Z365 68)⟩,⟨(R u120 Z1215 120),(R (R Z5033 u45 45) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2164 106),(R Z6110 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3010 57),(R Z7038 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R Z4303 u90 90),Z599,Z599⟩,⟨Z1487,Z5259,Z1487,Z1487⟩,⟨Z2364,Z6426,Z2364,Z2364⟩,⟨(R Z3233 u64 64),(R Z7200 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7422 u16 16) u64 64),(R u65 Z24 65)⟩,⟨Z940,Z4689,Z940,Z940⟩,⟨Z1816,(R (R Z5601 u96 96) u112 112),Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6740,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3841,Z7510,(R u65 Z212 65)⟩,⟨Z1120,(R Z4871 u78 78),Z1120,Z1120⟩,⟨Z1976,(R (R Z5831 u45 45) u109 109),Z1976,Z1976⟩,⟨(R u120 Z2904 120),(R Z6902 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4138 u96 96),(R Z7743 u30 30),(R u65 Z421 65)⟩,⟨(R Z1309 u30 30),(R Z5086 u90 90),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u106 Z2184 106),Z6202,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3074 u64 64),(R Z7076 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4410,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1556,(R (R Z5340 u90 90) u96 96),Z1556,Z1556⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z6494 u30 30),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨(R u120 Z3301 120),(R Z7251 u30 30),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3617,(R (R Z7444 u16 16) u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4737 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z5652 u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R Z6785 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3878,Z7583,(R Z276 u78 78)⟩,⟨Z1154,(R Z4897 u78 78),Z1154,Z1154⟩,⟨Z2018,Z5966,Z2018,Z2018⟩,⟨(R u121 Z2931 121),(R Z6939 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,Z4188,(R Z7784 u47 47),Z493⟩,⟨(R u91 Z1384 91),Z5164,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2223,(R (R Z6310 u16 16) u30 30),Z2223,Z2223⟩,⟨Z3097,(R Z7128 u30 30),Z3097,Z3097⟩⟩,⟨⟨Z741,(R Z4462 u96 96),Z741,Z741⟩,⟨(R u91 Z1597 91),(R Z5372 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2599,(R (R Z6566 u30 30) u64 64),Z2599,Z2599⟩,⟨Z3372,(R Z7295 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3689,(R (R Z7460 u16 16) u64 64),(R u4 Z151 4)⟩,⟨(R u53 Z1032 53),(R (R Z4787 u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1919 u109 109),(R (R Z5717 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2788 117),(R Z6829 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z322,(R (R Z3999 u78 78) u96 96),(R Z7670 u47 47),Z322⟩,⟨Z1177,(R (R Z4971 u45 45) u109 109),Z1177,Z1177⟩,⟨(R Z2055 u56 56),Z6030,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2947 57),(R Z6997 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4243,(R Z7820 u47 47),(R u4 Z554 4)⟩,⟨(R Z1419 u27 27),(R Z5207 u90 90),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7169 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z757,Z4550,Z757,Z757⟩,⟨(R u65 Z1703 65),(R Z5416 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z6642 u47 47),Z2647,Z2647⟩,⟨Z3418,(R Z7342 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R (R Z7401 u16 16) u30 30),(R u1 Z10 1)⟩,⟨Z887,(R Z4650 u112 112),Z887,Z887⟩,⟨Z1787,(R Z5567 u112 112),Z1787,Z1787⟩,⟨Z2694,(R Z6710 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z171 68),Z3787,(R Z7481 u16 16),(R u68 Z171 68)⟩,⟨Z1104,(R Z4844 u78 78),Z1104,Z1104⟩,⟨Z1964,Z5806,Z1964,Z1964⟩,⟨(R u120 Z2892 120),(R Z6873 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4098,(R Z7722 u64 64),(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),Z5046,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2171 106),Z6142,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3027 121),(R Z7050 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z639,(R Z4312 u90 90),Z639,Z639⟩,⟨Z1497,(R (R Z5277 u45 45) u109 109),Z1497,Z1497⟩,⟨Z2444,(R Z6446 u64 64),Z2444,Z2444⟩,⟨Z3244,(R Z7214 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,(R Z7430 u16 16),(R u65 Z28 65)⟩,⟨(R u91 Z952 91),Z4698,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5625 u45 45) u96 96) u109 109) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6753,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,Z7520,(R u65 Z219 65)⟩,⟨Z1124,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1124,Z1124⟩,⟨(R Z1998 u47 47),(R Z5838 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2908 120),(R Z6914 u47 47),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4146,(R (R Z7753 u30 30) u64 64),(R u65 Z428 65)⟩,⟨(R Z1314 u30 30),(R (R (R Z5119 u45 45) u96 96) u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u106 Z2188 106),(R Z6224 u47 47),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3084,(R Z7080 u16 16),Z3084,Z3084⟩⟩,⟨⟨Z717,Z4419,Z717,Z717⟩,⟨Z1563,(R (R Z5350 u90 90) u96 96),Z1563,Z1563⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R Z7255 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,(R (R Z7448 u16 16) u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4750 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z5660,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),(R Z6791 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,Z3882,(R Z7611 u64 64),Z281⟩,⟨Z1160,Z4907,Z1160,Z1160⟩,⟨Z2023,Z5982,Z2023,Z2023⟩,⟨(R u121 Z2935 121),(R (R Z6943 u16 16) u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4202 u96 96),(R Z7794 u47 47),(R Z518 u27 27)⟩,⟨(R u91 Z1389 91),(R (R Z5170 u45 45) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2230,(R Z6318 u16 16),Z2230,Z2230⟩,⟨Z3101,(R (R Z7134 u30 30) u47 47),Z3101,Z3101⟩⟩,⟨⟨Z745,(R (R Z4482 u45 45) u109 109),Z745,Z745⟩,⟨Z1611,(R (R (R (R Z5390 u45 45) u90 90) u109 109) u112 112),Z1611,Z1611⟩,⟨Z2606,(R Z6590 u47 47),Z2606,Z2606⟩,⟨Z3378,(R Z7299 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R Z7464 u16 16),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R (R Z4794 u78 78) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,Z5723,Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R Z6839 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z329,(R (R (R Z4020 u45 45) u78 78) u109 109),(R Z7679 u47 47),Z329⟩,⟨Z1181,Z4978,Z1181,Z1181⟩,⟨(R u120 Z2062 120),Z6050,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2953 57),(R Z7008 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4258 u90 90),(R Z7837 u47 47),(R u4 Z566 4)⟩,⟨Z1447,(R Z5228 u112 112),Z1447,Z1447⟩,⟨(R Z2268 u42 42),Z6370,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3197,Z7177,Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4602,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1715,(R Z5520 u96 96),Z1715,Z1715⟩,⟨Z2660,Z6654,Z2660,Z2660⟩,⟨Z3425,(R Z7356 u30 30),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3536,(R (R Z7408 u16 16) u47 47),(R u1 Z14 1)⟩,⟨(R Z911 u90 90),(R Z4668 u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1799,(R Z5589 u96 96),Z1799,Z1799⟩,⟨(R u120 Z2703 120),Z6727,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z175,Z3797,(R (R Z7485 u16 16) u64 64),Z175⟩,⟨Z1110,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1110,Z1110⟩,⟨Z1968,(R (R (R Z5820 u45 45) u109 109) u112 112),Z1968,Z1968⟩,⟨(R u120 Z2896 120),(R Z6878 u47 47),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4114,(R (R Z7731 u47 47) u64 64),(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),(R (R Z5065 u45 45) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2176 106),Z6162,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),(R Z7058 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4388,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5289 u45 45) u109 109),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6466,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3258,(R Z7228 u30 30),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7435 u16 16),(R u65 Z32 65)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨(R u4 Z1833 4),(R (R (R Z5630 u45 45) u96 96) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6768,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z249,Z3864,(R Z7536 u47 47),Z249⟩,⟨Z1128,(R (R Z4883 u78 78) u112 112),Z1128,Z1128⟩,⟨Z2007,Z5855,Z2007,Z2007⟩,⟨(R u57 Z2914 57),Z6928,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R (R Z4159 u45 45) u109 109),(R (R Z7762 u30 30) u64 64),Z440⟩,⟨(R u91 Z1373 91),(R (R Z5130 u45 45) u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2212 u47 47),Z6262,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3089,Z7091,Z3089,Z3089⟩⟩,⟨⟨Z733,(R (R (R Z4438 u45 45) u96 96) u109 109),Z733,Z733⟩,⟨Z1573,(R Z5357 u90 90),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6542 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,(R Z7271 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,(R (R (R Z7452 u16 16) u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4759 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5684 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6802,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z303,Z3886,(R Z7642 u64 64),Z303⟩,⟨Z1164,Z4923,Z1164,Z1164⟩,⟨Z2027,Z5998,Z2027,Z2027⟩,⟨(R u121 Z2939 121),(R Z6958 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4220,(R Z7802 u64 64),(R u91 Z529 91)⟩,⟨(R u91 Z1393 91),Z5186,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2236,(R Z6334 u16 16),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7142 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z749,Z4491,Z749,Z749⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5395 u45 45) u90 90) u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2610,Z6606,Z2610,Z2610⟩,⟨Z3385,(R Z7303 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3729,(R Z7468 u16 16),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),(R Z4820 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1944,(R (R Z5731 u45 45) u109 109),Z1944,Z1944⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6845 u30 30) u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z334,(R Z4032 u78 78),(R (R Z7686 u47 47) u64 64),Z334⟩,⟨Z1187,(R Z4985 u96 96),Z1187,Z1187⟩,⟨(R Z2078 u112 112),Z6074,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7020,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4272 u90 90),(R Z7845 u64 64),(R u68 Z581 68)⟩,⟨(R Z1472 u30 30),(R (R (R Z5239 u45 45) u96 96) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2276,(R Z6390 u47 47),Z2276,Z2276⟩,⟨Z3203,(R Z7191 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4622 u45 45) u109 109) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5533,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,(R Z6678 u47 47),Z2668,Z2668⟩,⟨Z3452,(R Z7360 u30 30),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R Z7414 u16 16),(R u65 Z20 65)⟩,⟨(R Z916 u90 90),Z4676,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1808,(R Z5593 u96 96),Z1808,Z1808⟩,⟨Z2716,Z6736,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R Z7500 u64 64),(R u65 Z202 65)⟩,⟨Z1116,(R Z4857 u78 78),Z1116,Z1116⟩,⟨Z1972,(R (R Z5826 u45 45) u109 109),Z1972,Z1972⟩,⟨(R u120 Z2900 120),(R Z6891 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4120,(R Z7737 u30 30),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5080 u45 45) u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2180 106),Z6182,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7071 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z659,(R Z4395 u112 112),Z659,Z659⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5297 u112 112),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R Z2452 u112 112),(R Z6484 u47 47),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3263,(R Z7247 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R Z7440 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z4728,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R (R Z5637 u96 96) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6781 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z254,Z3874,Z7567,Z254⟩,⟨Z1137,(R Z4891 u78 78),Z1137,Z1137⟩,⟨Z2012,(R Z5895 u16 16),Z2012,Z2012⟩,⟨(R u57 Z2927 57),(R Z6935 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4170,(R (R (R Z7767 u30 30) u47 47) u64 64),(R Z464 u42 42)⟩,⟨(R u91 Z1377 91),Z5145,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2219,(R Z6294 u16 16),Z2219,Z2219⟩,⟨Z3093,(R Z7115 u47 47),Z3093,Z3093⟩⟩,⟨⟨Z737,(R (R Z4444 u96 96) u112 112),Z737,Z737⟩,⟨Z1593,(R (R (R Z5365 u45 45) u90 90) u109 109),Z1593,Z1593⟩,⟨Z2581,(R Z6556 u30 30),Z2581,Z2581⟩,⟨Z3353,(R Z7289 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3651,(R Z7456 u16 16),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R Z4767 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z5692 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R Z6819 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z315,(R Z3978 u78 78),(R (R Z7651 u30 30) u64 64),Z315⟩,⟨Z1172,(R Z4938 u90 90),Z1172,Z1172⟩,⟨Z2032,(R Z6018 u47 47),Z2032,Z2032⟩,⟨(R u121 Z2943 121),(R Z6979 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4228 u112 112),(R Z7807 u64 64),(R u91 Z538 91)⟩,⟨Z1407,(R Z5199 u90 90),Z1407,Z1407⟩,⟨Z2240,(R Z6342 u16 16),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7155 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z753,(R (R Z4522 u45 45) u109 109),Z753,Z753⟩,⟨(R u65 Z1689 65),(R (R Z5401 u90 90) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,⟨Z3412,(R Z7310 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R (R Z7473 u16 16) u64 64),(R u68 Z163 68)⟩,⟨Z1076,(R (R (R (R Z4830 u45 45) u78 78) u96 96) u109 109),Z1076,Z1076⟩,⟨Z1952,(R (R (R Z5789 u45 45) u109 109) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2843 117),(R Z6853 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4058 u90 90),(R (R Z7694 u30 30) u47 47),(R u4 Z346 4)⟩,⟨(R Z1207 u56 56),(R (R Z5004 u45 45) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6092 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2999,(R Z7030 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R Z4290 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1478,Z5247,Z1478,Z1478⟩,⟨(R Z2293 u112 112),Z6406,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3207,(R Z7196 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4630 u45 45) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),(R Z5552 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2675,(R Z6690 u47 47),Z2675,Z2675⟩,⟨Z3491,(R Z7380 u47 47),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R (R Z7396 u47 47) u64 64),(R u1 Z7 1)⟩,⟨Z879,(R (R Z4646 u45 45) u109 109),Z879,Z879⟩,⟨Z1765,(R (R Z5563 u45 45) u109 109),Z1765,Z1765⟩,⟨(R Z2691 u56 56),(R Z6704 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z168 68),Z3776,(R (R Z7478 u16 16) u64 64),(R u68 Z168 68)⟩,⟨(R Z1101 u30 30),(R (R Z4837 u78 78) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1961,(R Z5797 u112 112),Z1961,Z1961⟩,⟨(R u117 Z2848 117),(R Z6866 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4090 u45 45) u109 109),Z7713,(R u68 Z366 68)⟩,⟨(R u120 Z1218 120),(R (R Z5034 u45 45) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2166 106),(R Z6130 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3011 57),Z7042,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z602,(R Z4306 u90 90),Z602,Z602⟩,⟨Z1490,(R (R Z5260 u45 45) u109 109),Z1490,Z1490⟩,⟨Z2368,Z6430,Z2368,Z2368⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7201 u16 16) u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,(R (R Z7424 u16 16) u30 30),(R u65 Z25 65)⟩,⟨(R Z941 u27 27),Z4690,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,(R Z5607 u96 96),Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R Z6745 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R Z7511 u64 64),(R u65 Z213 65)⟩,⟨Z1121,(R Z4875 u78 78),Z1121,Z1121⟩,⟨Z1977,(R (R Z5835 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u120 Z2905 120),Z6904,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4139 u96 96),(R Z7746 u30 30),(R u65 Z422 65)⟩,⟨(R Z1310 u30 30),(R Z5087 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2185 106),Z6206,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3075 u64 64),(R Z7077 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4414,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1557,(R (R Z5343 u90 90) u96 96),Z1557,Z1557⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z6502,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7252 u30 30),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,(R (R Z7445 u16 16) u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4738 u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z5655 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R Z6787 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z277,Z3879,Z7586,Z277⟩,⟨Z1155,(R Z4901 u78 78),Z1155,Z1155⟩,⟨Z2020,(R Z5970 u16 16),Z2020,Z2020⟩,⟨(R u121 Z2932 121),(R Z6940 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4190 u90 90),(R Z7788 u47 47),(R Z514 u27 27)⟩,⟨(R u91 Z1386 91),(R (R (R Z5165 u45 45) u109 109) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2224,(R (R Z6312 u16 16) u30 30),Z2224,Z2224⟩,⟨Z3098,(R Z7131 u30 30),Z3098,Z3098⟩⟩,⟨⟨Z742,(R Z4466 u96 96),Z742,Z742⟩,⟨(R u91 Z1598 91),(R (R (R Z5382 u45 45) u90 90) u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2601,(R (R Z6568 u30 30) u64 64),Z2601,Z2601⟩,⟨Z3373,(R Z7296 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3690,(R Z7461 u16 16),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R Z4790 u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u117 Z2789 117),Z6835,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z323,(R Z4008 u78 78),(R Z7672 u64 64),Z323⟩,⟨Z1178,(R Z4972 u112 112),Z1178,Z1178⟩,⟨(R Z2056 u56 56),Z6034,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z6998 u30 30) u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4246,(R Z7827 u47 47),(R u4 Z555 4)⟩,⟨(R u91 Z1429 91),(R Z5222 u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2249,Z6358,Z2249,Z2249⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7171 u47 47) u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4552,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1706,(R Z5512 u96 96),Z1706,Z1706⟩,⟨Z2649,(R Z6644 u47 47),Z2649,Z2649⟩,⟨Z3420,(R Z7343 u30 30),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7402 u16 16),(R u1 Z11 1)⟩,⟨Z888,(R Z4652 u112 112),Z888,Z888⟩,⟨Z1788,(R Z5570 u112 112),Z1788,Z1788⟩,⟨(R u120 Z2697 120),Z6713,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3789,(R (R Z7482 u16 16) u64 64),(R u68 Z172 68)⟩,⟨Z1105,(R Z4846 u78 78),Z1105,Z1105⟩,⟨Z1965,Z5815,Z1965,Z1965⟩,⟨(R u120 Z2893 120),Z6874,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4102,(R Z7724 u47 47),(R u68 Z373 68)⟩,⟨Z1235,Z5048,Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z6146,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),(R Z7052 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4370 u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1498,Z5280,Z1498,Z1498⟩,⟨Z2445,Z6450,Z2445,Z2445⟩,⟨Z3245,(R Z7217 u30 30),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,(R (R Z7431 u16 16) u47 47),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),Z4702,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),(R (R (R Z5626 u45 45) u96 96) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R Z6754 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z225,Z3861,(R Z7522 u30 30),Z225⟩,⟨Z1125,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1125,Z1125⟩,⟨(R Z2003 u47 47),(R Z5842 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2909 120),(R Z6916 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4154,(R Z7757 u30 30),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),(R Z5126 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨Z3085,(R (R Z7081 u16 16) u64 64),Z3085,Z3085⟩⟩,⟨⟨Z719,Z4420,Z719,Z719⟩,⟨Z1567,(R (R Z5351 u90 90) u96 96),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6534 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3327,(R (R Z7256 u30 30) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3635,(R (R Z7449 u16 16) u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4754 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R (R Z5672 u45 45) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z291,Z3883,(R Z7615 u47 47),Z291⟩,⟨Z1161,(R (R Z4913 u45 45) u109 109),Z1161,Z1161⟩,⟨Z2024,Z5986,Z2024,Z2024⟩,⟨(R u121 Z2936 121),(R Z6944 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4204 u96 96),(R (R Z7795 u47 47) u64 64),(R Z519 u27 27)⟩,⟨(R u91 Z1390 91),(R (R Z5171 u45 45) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2232,(R Z6322 u16 16),Z2232,Z2232⟩,⟨Z3102,(R Z7135 u30 30),Z3102,Z3102⟩⟩,⟨⟨Z746,(R (R Z4484 u45 45) u109 109),Z746,Z746⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R (R Z5391 u45 45) u90 90) u109 109),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2607,(R Z6592 u47 47),Z2607,Z2607⟩,⟨Z3380,(R Z7300 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,(R (R Z7465 u16 16) u47 47),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R Z4813 u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R (R (R Z5725 u45 45) u109 109) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R Z6842 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R Z4026 u78 78),(R Z7681 u64 64),Z330⟩,⟨Z1182,(R Z4979 u96 96),Z1182,Z1182⟩,⟨(R u120 Z2066 120),Z6054,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2955 57),Z7009,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4262 u90 90) u96 96),(R Z7839 u64 64),(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),Z5234,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2270 106),Z6374,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3198,(R Z7178 u30 30),Z3198,Z3198⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4604,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1724,(R (R Z5524 u45 45) u109 109),Z1724,Z1724⟩,⟨Z2661,(R Z6662 u47 47),Z2661,Z2661⟩,⟨Z3427,(R Z7357 u30 30),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3538,(R Z7409 u16 16),(R u1 Z15 1)⟩,⟨Z913,(R Z4670 u112 112),Z913,Z913⟩,⟨Z1802,(R (R (R Z5590 u45 45) u96 96) u109 109),Z1802,Z1802⟩,⟨Z2707,(R Z6730 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z176 1),Z3799,(R (R Z7486 u16 16) u47 47),(R u1 Z176 1)⟩,⟨Z1113,(R Z4853 u78 78),Z1113,Z1113⟩,⟨Z1969,(R (R (R Z5821 u45 45) u109 109) u112 112),Z1969,Z1969⟩,⟨(R u120 Z2897 120),(R Z6880 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z384,Z4116,(R Z7733 u30 30),Z384⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5075 u90 90) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2177 106),(R Z6166 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7065 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4390 u45 45) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5290 u45 45) u109 109),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6470,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3259,(R Z7235 u47 47),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,(R Z7436 u16 16),(R u65 Z33 65)⟩,⟨Z970,Z4722,Z970,Z970⟩,⟨(R u4 Z1834 4),(R (R (R Z5631 u45 45) u96 96) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z6769 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z250,Z3866,(R Z7538 u64 64),Z250⟩,⟨Z1129,(R (R Z4884 u78 78) u112 112),Z1129,Z1129⟩,⟨Z2008,Z5856,Z2008,Z2008⟩,⟨(R u57 Z2918 57),(R Z6932 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z446,(R Z4162 u112 112),(R (R Z7763 u30 30) u47 47),Z446⟩,⟨(R u91 Z1374 91),Z5137,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2215 u47 47),Z6270,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3090,(R Z7097 u30 30),Z3090,Z3090⟩⟩,⟨⟨Z734,(R (R (R Z4439 u45 45) u96 96) u109 109),Z734,Z734⟩,⟨(R u91 Z1590 91),(R Z5358 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z7275 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,(R Z7453 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4760 u45 45) u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1877 53),(R (R Z5685 u45 45) u109 109),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6803 u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z304,(R Z3911 u90 90),(R Z7643 u30 30),Z304⟩,⟨Z1165,(R Z4924 u96 96),Z1165,Z1165⟩,⟨Z2028,Z6002,Z2028,Z2028⟩,⟨(R u121 Z2940 121),(R Z6968 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4222 u45 45) u109 109),Z7803,(R u91 Z531 91)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨Z2237,(R Z6336 u16 16),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7145,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z750,Z4494,Z750,Z750⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z5396 u45 45) u90 90) u109 109),(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2611,Z6610,Z2611,Z2611⟩,⟨Z3386,(R (R Z7304 u16 16) u47 47),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R Z7470 u16 16),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z4823 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,(R Z5737 u112 112),Z1945,Z1945⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6846 u30 30),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4040 u78 78),(R Z7687 u64 64),(R u4 Z335 4)⟩,⟨Z1190,(R Z4989 u96 96),Z1190,Z1190⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u121 Z2977 121),(R Z7021 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4281 u45 45) u90 90) u109 109),(R Z7849 u47 47),(R u68 Z583 68)⟩,⟨Z1474,(R (R Z5240 u96 96) u112 112),Z1474,Z1474⟩,⟨Z2278,Z6394,Z2278,Z2278⟩,⟨Z3204,(R (R Z7192 u16 16) u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4624 u45 45) u109 109) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1737 u42 42),(R (R Z5534 u45 45) u109 109),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2669,(R Z6680 u47 47),Z2669,Z2669⟩,⟨Z3456,(R (R Z7361 u30 30) u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z7419 u16 16),(R u65 Z21 65)⟩,⟨Z917,Z4682,Z917,Z917⟩,⟨Z1813,(R Z5597 u96 96),Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z6737,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,Z7501,(R u65 Z206 65)⟩,⟨Z1117,(R Z4858 u78 78),Z1117,Z1117⟩,⟨Z1973,(R (R Z5827 u45 45) u109 109),Z1973,Z1973⟩,⟨(R u120 Z2901 120),Z6897,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4122,(R (R Z7738 u30 30) u47 47),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5081 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2181 106),Z6186,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3052,(R (R Z7072 u16 16) u30 30),Z3052,Z3052⟩⟩,⟨⟨Z661,(R Z4396 u112 112),Z661,Z661⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5302,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2465,Z6486,Z2465,Z2465⟩,⟨Z3291,(R Z7248 u30 30),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,(R (R Z7441 u16 16) u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),Z4730,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5642 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z6782 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z264,Z3875,(R Z7575 u47 47),Z264⟩,⟨Z1146,(R Z4892 u78 78),Z1146,Z1146⟩,⟨Z2013,Z5954,Z2013,Z2013⟩,⟨(R u57 Z2928 57),(R (R Z6936 u16 16) u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4178,(R (R Z7768 u30 30) u64 64),(R Z466 u42 42)⟩,⟨(R u91 Z1378 91),Z5147,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2220,(R Z6298 u16 16),Z2220,Z2220⟩,⟨Z3094,(R Z7117 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z738,(R Z4446 u96 96),Z738,Z738⟩,⟨Z1594,(R Z5367 u90 90),Z1594,Z1594⟩,⟨Z2582,(R (R Z6558 u30 30) u47 47),Z2582,Z2582⟩,⟨Z3355,(R Z7290 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3675,(R Z7457 u16 16),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4773 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z5697,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),Z6825,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z316,(R (R Z3988 u78 78) u90 90),(R Z7657 u47 47),Z316⟩,⟨Z1174,(R (R (R Z4944 u45 45) u90 90) u109 109),Z1174,Z1174⟩,⟨Z2041,(R Z6020 u47 47),Z2041,Z2041⟩,⟨(R u121 Z2944 121),(R Z6981 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z541,Z4230,Z7810,Z541⟩,⟨Z1413,(R (R (R Z5200 u45 45) u90 90) u109 109),Z1413,Z1413⟩,⟨Z2241,(R (R Z6346 u16 16) u64 64),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7159,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z754,(R (R Z4524 u45 45) u109 109),Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5402 u90 90) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,⟨Z3413,(R Z7322 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3760,(R Z7474 u16 16),(R u68 Z164 68)⟩,⟨Z1088,(R (R Z4832 u78 78) u96 96),Z1088,Z1088⟩,⟨Z1954,(R (R Z5791 u45 45) u109 109),Z1954,Z1954⟩,⟨(R u117 Z2844 117),(R Z6855 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4060 u90 90),(R Z7695 u30 30),(R u4 Z347 4)⟩,⟨(R Z1208 u56 56),(R (R (R Z5029 u45 45) u109 109) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),(R Z7033 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4291 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,Z5249,Z1479,Z1479⟩,⟨Z2348,(R Z6410 u30 30),Z2348,Z2348⟩,⟨Z3209,(R Z7197 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4632 u45 45) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1749 106),Z5556,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2681,Z6694,Z2681,Z2681⟩,⟨Z3493,Z7384,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R Z7398 u16 16),(R u1 Z8 1)⟩,⟨Z882,(R (R Z4647 u45 45) u109 109),Z882,Z882⟩,⟨Z1773,(R (R Z5564 u45 45) u109 109),Z1773,Z1773⟩,⟨(R Z2692 u56 56),(R (R Z6706 u47 47) u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z169 68),Z3778,(R Z7479 u16 16),(R u68 Z169 68)⟩,⟨(R Z1102 u30 30),(R (R (R Z4841 u45 45) u78 78) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1962,(R Z5800 u112 112),Z1962,Z1962⟩,⟨(R u120 Z2890 120),Z6870,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4091 u45 45) u109 109),(R Z7715 u47 47),(R u68 Z367 68)⟩,⟨(R u120 Z1221 120),(R (R Z5035 u45 45) u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2167 106),Z6138,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3013 57),(R Z7043 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z605,(R Z4310 u90 90),Z605,Z605⟩,⟨Z1495,Z5263,Z1495,Z1495⟩,⟨(R u106 Z2391 106),(R Z6440 u47 47),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7205 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3583,(R Z7425 u16 16),(R u65 Z26 65)⟩,⟨(R Z942 u27 27),Z4691,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,(R (R (R Z5617 u45 45) u96 96) u109 109),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z6747 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3858,(R Z7512 u30 30),(R u65 Z214 65)⟩,⟨Z1122,(R (R (R (R Z4876 u45 45) u78 78) u109 109) u112 112),Z1122,Z1122⟩,⟨Z1984,(R (R Z5836 u45 45) u109 109),Z1984,Z1984⟩,⟨(R u120 Z2906 120),(R Z6907 u30 30),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4142,(R (R Z7747 u30 30) u64 64),(R u65 Z424 65)⟩,⟨(R Z1311 u30 30),(R (R Z5107 u45 45) u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2186 106),Z6210,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3078 u64 64),(R Z7078 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z705,Z4416,Z705,Z705⟩,⟨Z1561,(R (R (R (R Z5344 u45 45) u90 90) u96 96) u109 109),Z1561,Z1561⟩,⟨(R (R Z2480 u16 16) u64 64),Z6510,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3317,(R Z7253 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,(R (R Z7446 u16 16) u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z5656 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z6789 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3880,(R (R Z7596 u30 30) u64 64),(R Z279 u78 78)⟩,⟨Z1156,(R Z4902 u78 78),Z1156,Z1156⟩,⟨Z2021,Z5974,Z2021,Z2021⟩,⟨(R u121 Z2933 121),(R Z6941 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z515,(R Z4192 u90 90),(R Z7790 u64 64),Z515⟩,⟨(R u91 Z1387 91),(R (R Z5166 u45 45) u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2226,(R Z6314 u16 16),Z2226,Z2226⟩,⟨Z3099,(R Z7132 u30 30),Z3099,Z3099⟩⟩,⟨⟨Z743,(R Z4468 u96 96),Z743,Z743⟩,⟨Z1599,(R Z5387 u90 90),Z1599,Z1599⟩,⟨Z2602,Z6570,Z2602,Z2602⟩,⟨Z3375,(R (R Z7297 u16 16) u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3691,(R Z7462 u16 16),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1929,Z5720,Z1929,Z1929⟩,⟨(R u53 Z2817 53),(R Z6836 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z327,(R Z4016 u78 78),(R Z7675 u47 47),Z327⟩,⟨Z1179,Z4973,Z1179,Z1179⟩,⟨(R u120 Z2059 120),Z6038,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2950 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4250,(R (R Z7831 u47 47) u64 64),(R u4 Z560 4)⟩,⟨(R u91 Z1430 91),Z5226,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2264 u42 42),(R Z6362 u30 30),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3183 u30 30),(R Z7172 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4590 u45 45) u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1712,(R (R (R Z5513 u45 45) u96 96) u109 109),Z1712,Z1712⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,⟨Z3422,Z7349,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R Z7403 u16 16),(R u1 Z12 1)⟩,⟨Z897,(R Z4654 u112 112),Z897,Z897⟩,⟨Z1789,(R Z5571 u112 112),Z1789,Z1789⟩,⟨(R u120 Z2699 120),(R Z6716 u16 16),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z173 68),Z3793,(R (R Z7483 u16 16) u47 47),(R u68 Z173 68)⟩,⟨Z1107,(R Z4848 u78 78),Z1107,Z1107⟩,⟨Z1966,(R (R (R Z5817 u45 45) u109 109) u112 112),Z1966,Z1966⟩,⟨(R u120 Z2894 120),(R Z6875 u47 47),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4103,Z7725,(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5055,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),(R Z6158 u47 47),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7053 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4372 u96 96),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1499,Z5284,Z1499,Z1499⟩,⟨Z2446,(R Z6454 u30 30),Z2446,Z2446⟩,⟨Z3247,(R Z7224 u47 47),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R Z7433 u16 16) u64 64),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),Z4704,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),(R (R (R Z5627 u45 45) u96 96) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z6761 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3862,(R (R Z7528 u30 30) u47 47),Z228⟩,⟨Z1126,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1126,Z1126⟩,⟨Z2004,(R Z5846 u112 112),Z2004,Z2004⟩,⟨(R u120 Z2910 120),(R Z6917 u16 16),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4157 u45 45) u109 109),(R (R Z7758 u30 30) u64 64),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),Z5127,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,(R Z6230 u64 64),Z2198,Z2198⟩,⟨Z3086,(R Z7085 u30 30),Z3086,Z3086⟩⟩,⟨⟨Z722,(R Z4422 u96 96),Z722,Z722⟩,⟨Z1568,(R (R (R Z5355 u45 45) u90 90) u109 109),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6536 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,Z7265,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3639,(R (R (R Z7450 u16 16) u30 30) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4755 u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z5675,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R Z6796 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,Z3884,(R Z7620 u47 47),Z301⟩,⟨Z1162,Z4920,Z1162,Z1162⟩,⟨Z2025,(R Z5990 u30 30),Z2025,Z2025⟩,⟨(R u121 Z2937 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4206,(R Z7796 u64 64),(R u91 Z525 91)⟩,⟨(R u91 Z1391 91),(R Z5176 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2233,(R Z6326 u16 16),Z2233,Z2233⟩,⟨Z3103,(R (R Z7136 u30 30) u64 64),Z3103,Z3103⟩⟩,⟨⟨Z747,(R Z4488 u112 112),Z747,Z747⟩,⟨(R (R Z1628 u30 30) u64 64),(R (R (R Z5392 u45 45) u90 90) u109 109),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2608,(R Z6598 u64 64),Z2608,Z2608⟩,⟨Z3382,(R Z7301 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,(R Z7466 u16 16),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4814 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1939,(R (R Z5729 u45 45) u109 109),Z1939,Z1939⟩,⟨(R u53 Z2821 53),(R Z6843 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z332,(R Z4027 u78 78),(R Z7682 u47 47),Z332⟩,⟨Z1183,(R (R (R Z4983 u45 45) u96 96) u109 109),Z1183,Z1183⟩,⟨(R u120 Z2068 120),(R Z6062 u30 30),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2973 121),Z7014,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4266 u90 90),(R (R Z7841 u47 47) u64 64),(R u68 Z577 68)⟩,⟨(R Z1470 u30 30),(R Z5236 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2271 106),Z6378,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3199,(R Z7188 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4614,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1734 u42 42),(R Z5525 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,(R Z6664 u47 47),Z2665,Z2665⟩,⟨Z3428,(R Z7358 u30 30),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R (R Z7410 u16 16) u64 64),(R u1 Z16 1)⟩,⟨(R Z914 u90 90),(R Z4671 u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1803,(R (R Z5591 u96 96) u112 112),Z1803,Z1803⟩,⟨(R u120 Z2709 120),(R Z6733 u16 16),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3800,(R (R (R Z7487 u16 16) u47 47) u64 64),(R u1 Z180 1)⟩,⟨Z1114,(R Z4854 u78 78),Z1114,Z1114⟩,⟨Z1970,(R (R (R Z5822 u45 45) u109 109) u112 112),Z1970,Z1970⟩,⟨(R u120 Z2898 120),(R (R Z6882 u47 47) u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z387,Z4118,(R Z7735 u30 30),Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5076 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2178 106),(R Z6174 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),(R Z7068 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4391 u45 45) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5291 u45 45) u109 109),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6474,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3260,(R Z7237 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7438 u16 16),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z4726,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R Z5632 u96 96) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6776 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3868,(R Z7549 u47 47),Z251⟩,⟨Z1134,(R (R Z4887 u78 78) u112 112),Z1134,Z1134⟩,⟨Z2009,Z5861,Z2009,Z2009⟩,⟨(R u57 Z2920 57),(R Z6933 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z461,Z4166,(R Z7764 u30 30),Z461⟩,⟨(R u91 Z1375 91),Z5139,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2216,(R Z6284 u47 47),Z2216,Z2216⟩,⟨Z3091,(R Z7108 u30 30),Z3091,Z3091⟩⟩,⟨⟨Z735,(R (R (R Z4440 u45 45) u96 96) u109 109),Z735,Z735⟩,⟨(R u91 Z1591 91),(R Z5362 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,(R Z6550 u30 30),Z2560,Z2560⟩,⟨Z3351,(R Z7280 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R Z7454 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4763 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1881 53),(R (R Z5686 u45 45) u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6805 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z306,Z3967,(R Z7648 u30 30),Z306⟩,⟨Z1167,(R (R Z4929 u45 45) u109 109),Z1167,Z1167⟩,⟨Z2029,Z6006,Z2029,Z2029⟩,⟨(R u121 Z2941 121),(R Z6970 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z532,(R (R Z4224 u45 45) u109 109),(R Z7805 u47 47),Z532⟩,⟨Z1405,(R Z5194 u90 90),Z1405,Z1405⟩,⟨Z2238,(R (R Z6338 u16 16) u47 47),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z751,Z4510,Z751,Z751⟩,⟨Z1659,(R (R Z5397 u90 90) u112 112),Z1659,Z1659⟩,⟨Z2613,Z6614,Z2613,Z2613⟩,⟨Z3388,(R Z7305 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R (R Z7471 u16 16) u47 47),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z4825 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6847 u30 30) u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4044 u78 78),(R Z7688 u30 30),(R u4 Z340 4)⟩,⟨Z1203,(R Z4990 u96 96),Z1203,Z1203⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6086,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7024 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4282 u45 45) u90 90) u109 109),(R (R Z7850 u47 47) u64 64),(R u68 Z586 68)⟩,⟨Z1475,(R Z5242 u96 96),Z1475,Z1475⟩,⟨(R u106 Z2282 106),(R Z6398 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3205,(R Z7193 u16 16),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4626 u45 45) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),Z5541,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,Z6682,Z2670,Z2670⟩,⟨Z3488,Z7366,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R (R Z7420 u16 16) u47 47),(R u65 Z22 65)⟩,⟨Z924,Z4683,Z924,Z924⟩,⟨Z1814,(R Z5599 u96 96),Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R Z6738 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3830,(R Z7502 u30 30),(R u65 Z207 65)⟩,⟨Z1118,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1118,Z1118⟩,⟨Z1974,(R (R Z5829 u45 45) u109 109),Z1974,Z1974⟩,⟨(R u120 Z2902 120),(R Z6898 u47 47),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4126 u90 90),(R Z7739 u30 30),(R u65 Z415 65)⟩,⟨Z1291,(R Z5082 u90 90),Z1291,Z1291⟩,⟨(R u106 Z2182 106),(R Z6194 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3072,(R Z7073 u16 16),Z3072,Z3072⟩⟩,⟨⟨Z670,Z4398,Z670,Z670⟩,⟨Z1553,(R (R (R Z5332 u45 45) u90 90) u109 109),Z1553,Z1553⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6490 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u120 Z3292 120),(R Z7249 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,(R Z7442 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z5646 u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R (R Z6783 u16 16) u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,Z3876,Z7576,Z270⟩,⟨Z1151,(R Z4893 u78 78),Z1151,Z1151⟩,⟨Z2014,Z5958,Z2014,Z2014⟩,⟨(R u57 Z2929 57),(R Z6937 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4182,(R Z7775 u64 64),(R u106 Z470 106)⟩,⟨(R u91 Z1379 91),(R (R Z5157 u45 45) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2221,(R Z6302 u16 16),Z2221,Z2221⟩,⟨Z3095,(R Z7118 u30 30),Z3095,Z3095⟩⟩,⟨⟨Z739,(R Z4450 u96 96),Z739,Z739⟩,⟨Z1595,(R Z5368 u90 90),Z1595,Z1595⟩,⟨Z2585,(R (R Z6560 u30 30) u47 47),Z2585,Z2585⟩,⟨Z3357,(R Z7293 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3680,(R (R Z7458 u16 16) u47 47),(R u4 Z146 4)⟩,⟨Z1023,(R (R (R Z4776 u45 45) u78 78) u109 109),Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z5701,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z6826 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z317,(R Z3994 u78 78),(R Z7659 u64 64),Z317⟩,⟨Z1175,(R Z4951 u90 90),Z1175,Z1175⟩,⟨Z2052,Z6022,Z2052,Z2052⟩,⟨(R u121 Z2945 121),(R Z6989 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,Z4234,(R Z7812 u47 47),Z546⟩,⟨(R Z1415 u27 27),(R (R Z5201 u90 90) u112 112),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2242,(R (R Z6348 u16 16) u64 64),Z2242,Z2242⟩,⟨Z3158,(R Z7164 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z755,Z4530,Z755,Z755⟩,⟨(R u65 Z1698 65),(R Z5407 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6630,Z2639,Z2639⟩,⟨Z3415,(R Z7333 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3762,(R Z7475 u16 16),(R u68 Z165 68)⟩,⟨(R Z1097 u30 30),(R (R Z4833 u78 78) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1955,(R (R Z5793 u45 45) u109 109),Z1955,Z1955⟩,⟨(R u117 Z2845 117),(R Z6860 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4068,(R (R Z7696 u30 30) u64 64),(R u4 Z353 4)⟩,⟨Z1209,(R (R Z5030 u45 45) u109 109),Z1209,Z1209⟩,⟨(R u121 Z2125 121),(R Z6098 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),(R (R Z7035 u47 47) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4294 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R (R Z5250 u45 45) u109 109),Z1481,Z1481⟩,⟨Z2362,Z6418,Z2362,Z2362⟩,⟨Z3211,(R Z7198 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4638 u45 45) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),Z5558,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2688 u56 56),(R Z6698 u64 64),(R Z2688 u56 56),(R Z2688 u56 56)⟩,⟨Z3495,(R Z7389 u47 47),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41459 ok41459)
