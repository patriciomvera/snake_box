import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s20982 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13690830878) (lf 155659) (lf 155659)) (node (lf 3020251147) (lf 5903624714399380570126) (lf 3020251147) (lf 3020251147)) (lf 13758931085) (lf 8121098337)) (node (node (lf 7453250302387237781643) (lf 12080332852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 7010609506107596963860) (lf 3691421747) (lf 3691421747)) (lf 14564384979) (lf 3227961)) (node (node (lf 83418980840614172431630340) (lf 13825114190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 8560226083593100328986) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1892455) (lf 3506547)) (node (node (lf 34636696870935) (lf 9298239994716249522262) (lf 34636696870935) (lf 34636696870935)) (lf 1613893) (lf 974965) (lf 1106010))) (node (node (node (lf 1597603) (lf 1135024762163740702) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 6789095451536813932558) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 936862535504150670) (lf 3293453)) (node (node (lf 1171471) (lf 8264979114614571089974) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 6493974572352735019030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 103972048106303450790821912) (lf 3227975)) (node (node (lf 2214797335) (lf 17046683732) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 8560081971703559094304) (lf 1548349) (lf 1548349)) (lf 16712081641) (lf 3539327)) (node (node (lf 123156108083344) (lf 5903597691702104670220) (lf 123156108083344) (lf 123156108083344)) (lf 8486466154191170060422) (lf 8121131061) (lf 1008919575289135182))) (node (node (node (lf 1368199) (lf 11543461932) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 7969714093854136991758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 132505178595529) (lf 3490077)) (node (node (lf 2214731789) (lf 9298122883533751631926) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 7969849206241004863510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12765696388194831515674) (lf 3473751)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 8560226086891635212320) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 109412288176133264657432618) (lf 9060433950)) (node (node (lf 6641602578041397330052) (lf 7010438364923710062604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15638012103) (lf 8121032793) (lf 12080021532))) (node (node (node (lf 1646745) (lf 11677679662) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 7674539170375017906196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5839167571) (lf 3457325)) (node (node (lf 1543675923) (lf 1008908577555513402) (lf 1543675923) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 6936768489915630878746) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 6510288977) (lf 3408231)) (node (node (lf 33537051025421) (lf 1008919572671791182) (lf 33537051025421) (lf 33537051025421)) (lf 140200551866543) (lf 8523735087) (lf 95666572050478)) (node (node (lf 3825541157) (lf 7969714092754625363980) (lf 3825541157) (lf 3825541157)) (lf 13893197963) (lf 8389566525) (lf 17046683676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737310) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 5682272792713718054926) (lf 12550774955) (lf 12550774955)) (lf 12322920481182758551622) (lf 3162371)) (node (node (lf 42334217805837) (lf 136351522422836) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840787) (lf 5903651740395191353366) (lf 3959840787) (lf 3959840787)) (lf 14564384919) (lf 3359035)) (node (node (lf 98966248267908) (lf 126457662455886) (lf 98966248267908) (lf 98966248267908)) (node (lf 105016045559987) (lf 7010501426313609642016) (lf 105016045559987) (lf 105016045559987)) (lf 108203214782563297027211302) (lf 3219847)) (node (node (lf 10551816850933027127310) (lf 792714904921833492) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 11953832472922519257092) (lf 974947) (lf 16107233392))) (node (node (node (lf 303109) (lf 1135039055815114782) (lf 303109) (lf 303109)) (node (lf 103915460059301) (lf 7305604285601620901902) (lf 103915460059301) (lf 103915460059301)) (lf 62128917192783) (lf 3260687)) (node (node (lf 81605370723237347941498886) (lf 113261912113206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996995749) (lf 7231844335302459260950) (lf 103915996995749) (lf 103915996995749)) (lf 136903762043081) (lf 3490125)) (node (node (lf 3825410069) (lf 131955757547606) (lf 3825410069) (lf 3825410069)) (node (lf 33539064438813) (lf 7969822190140798730272) (lf 33539064438813) (lf 33539064438813)) (lf 136905372803241) (lf 9059942428)) (node (node (lf 11476967587) (lf 5682263784414951669772) (lf 11476967587) (lf 11476967587)) (lf 5436416071) (lf 8523817079) (lf 139647037456468))) (node (node (node (lf 598033) (lf 138550008840236) (lf 598033) (lf 598033)) (node (lf 105015240155307) (lf 7969930266636251168782) (lf 105015240155307) (lf 105015240155307)) (lf 123709085556937) (lf 3522847)) (node (node (lf 5436088337) (lf 117660227125306) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 6493974574551758274586) (lf 105015777091751) (lf 105015777091751)) (lf 2064608) (lf 3227993)) (node (node (lf 50031738740763) (lf 138553901154406) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 8560226095687728234544) (lf 1564735) (lf 1564735)) (lf 7584194637) (lf 139646903238686)) (node (node (lf 88859811084653856798556166) (lf 6789095450437302304780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15638077641) (lf 16712007896) (lf 12482723868))) (node (node (node (lf 1006739467) (lf 136351119769646) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849709) (lf 6789122476433113088020) (lf 132503030849709) (lf 132503030849709)) (lf 14430134419) (lf 3457327)) (node (node (lf 12013707411) (lf 9298122885732774887482) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 8560081968405024210970) (lf 136901614297257) (lf 136901614297257)) (lf 1585320401054597152) (lf 3359083)) (node (node (lf 33537050976269) (lf 1117005965339344974) (lf 33537050976269) (lf 33537050976269)) (lf 139650796044470) (lf 62129856716849) (lf 100064618512438)) (node (node (lf 11879653543) (lf 6789194529629104635916) (lf 11879653543) (lf 11879653543)) (lf 12248998395249496195084) (lf 8523735103) (lf 11543085086)))) (node (node (node (node (lf 1204359) (lf 16643981342) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 7010438366023221690382) (lf 12550758563) (lf 12550758563)) (lf 14027448523) (lf 3514795)) (node (node (lf 81000834017453136398098436) (lf 9150503893848021368884) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170899) (lf 6936669408524805292054) (lf 12148170899) (lf 12148170899)) (lf 14430036119) (lf 3506491)) (node (node (lf 118209782145171) (lf 139651802185806) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648923) (lf 7010510433512864399392) (lf 103916399648923) (lf 103916399648923)) (lf 15503769766) (lf 3441021)) (node (node (lf 53328528793629) (lf 1130507970812559392) (lf 53328528793629) (lf 53328528793629)) (lf 47834058006599) (lf 811059) (lf 17046741118))) (node (node (node (lf 1351813) (lf 98967589650476) (lf 1351813) (lf 1351813)) (node (lf 103915728511117) (lf 6125039686479826386958) (lf 103915728511117) (lf 103915728511117)) (lf 101553901283135817486237712) (lf 3293461)) (node (node (lf 7600842263877932630150) (lf 123157516910646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996881045) (lf 8560009908611962896406) (lf 103915996881045) (lf 103915996881045)) (lf 1117015867454570648) (lf 3244369)) (node (node (lf 10268893333) (lf 15435874394) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 7231979448788838760480) (lf 68723570810925) (lf 68723570810925)) (lf 893003) (lf 95666571690014)) (node (node (lf 1351717) (lf 6936642381429482881036) (lf 1351717) (lf 1351717)) (lf 5973286981) (lf 8523800663) (lf 1144046255808168048))) (node (node (node (lf 1187975) (lf 8855473077860397006892) (lf 1187975) (lf 1187975)) (node (lf 105015105904783) (lf 6789077440436839301140) (lf 105015105904783) (lf 105015105904783)) (lf 132505178579089) (lf 3178789)) (node (node (lf 14026940559) (lf 131953878499386) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 7231844337501482516506) (lf 100617327796375) (lf 100617327796375)) (lf 17114603727) (lf 3440987)) (node (node (lf 12483518602) (lf 139654083887216) (lf 12483518602) (lf 12483518602)) (lf 34638576082975) (lf 7315497005) (lf 963864887317676076)) (node (node (lf 8486285992611741450374) (lf 7674539165976971395084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6107537483) (lf 1024123) (lf 688156))) (node (node (node (lf 10403029131) (lf 1008901980485746734) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833297) (lf 7969714097152671875092) (lf 132503030833297) (lf 132503030833297)) (lf 12544308436063486623812) (lf 3326257)) (node (node (lf 14161207443) (lf 13690896460) (lf 14161207443) (lf 14161207443)) (node (lf 833265998702641304) (lf 7969822186842263846938) (lf 833265998702641304) (lf 833265998702641304)) (lf 15101272273) (lf 3506539)) (node (node (lf 10478020867438799912972) (lf 1144031961552699476) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 4765294659) (lf 62129454063665) (lf 12483354682)) (node (node (lf 15637749925) (lf 7010591487311040937996) (lf 15637749925) (lf 15637749925)) (lf 114912724082885) (lf 8523849841) (lf 100061195714590)))) (node (node (node (node (lf 1335435) (lf 117653516222494) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 7969669057857863204878) (lf 26941055082509) (lf 26941055082509)) (lf 14027448463) (lf 3260681)) (node (node (lf 918813498284261508) (lf 9372062981116543303732) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 7674539171474529533974) (lf 12550824099) (lf 12550824099)) (lf 66526426882133) (lf 3195205)) (node (node (lf 963870386017198214) (lf 15435874388) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029082) (lf 7231916398394055458848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136905372803303) (lf 3383707)) (node (node (lf 10805772432) (lf 1130512370738184252) (lf 10805772432) (lf 10805772432)) (lf 118211393151171) (lf 1728691) (lf 1117004866834595916))) (node (node (node (lf 319495) (lf 112161729380396) (lf 319495) (lf 319495)) (node (lf 846771849111306380) (lf 7010483402019495477262) (lf 846771849111306380) (lf 846771849111306380)) (lf 114912858317001) (lf 3227927)) (node (node (lf 1140973581) (lf 138550679928886) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 7969786155846221561878) (lf 1499191) (lf 1499191)) (lf 1558312547387064394) (lf 3424597)) (node (node (lf 12416393365) (lf 17046683738) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 8560145022098342395936) (lf 139100906021045) (lf 139100906021045)) (lf 909355) (lf 1105950)) (node (node (lf 10773132750418941878276) (lf 8559955859918876213260) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 7047159881) (lf 7986667575) (lf 131948911771676))) (node (node (node (lf 1253521) (lf 112161863598126) (lf 1253521) (lf 1253521)) (node (lf 855780697969082510) (lf 6789095454835348815892) (lf 855780697969082510) (lf 855780697969082510)) (lf 8855446076609906966672) (lf 3162407)) (node (node (lf 11879587985) (lf 918836584202731578) (lf 11879587985) (lf 11879587985)) (node (lf 855785096552431766) (lf 8560009910810986151962) (lf 855785096552431766) (lf 855785096552431766)) (lf 17047486678) (lf 3318163)) (node (node (lf 18143888236557) (lf 1117004865827668044) (lf 18143888236557) (lf 18143888236557)) (lf 69823216672799) (lf 8523735143) (lf 1144008872412823596)) (node (node (lf 2751782949) (lf 6789122472035066576908) (lf 2751782949) (lf 2751782949)) (lf 13893214411) (lf 2072827) (lf 15435874332))) (node (node (node (lf 11476787339) (lf 112162266251316) (lf 11476787339) (lf 11476787339)) (node (lf 1080961229026328720) (lf 7674638249566820237332) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 48934106488855) (lf 3359031)) (node (node (lf 29139004465171) (lf 126457528238156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1116994424628641944) (lf 7969840201240773361690) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 15637979301) (lf 3359091)) (node (node (lf 18144022421519) (lf 1135033558256894036) (lf 18144022421519) (lf 18144022421519)) (lf 13624729795) (lf 16175136944) (lf 13691314252)) (node (node (lf 1400875) (lf 7969930265536739541004) (lf 1400875) (lf 1400875)) (lf 13758980237) (lf 8523751521) (lf 102260219002910))))) (node (node (node (node (node (lf 286731) (lf 13825064990) (lf 286731) (lf 286731)) (node (lf 3959808043) (lf 6936642382528994508814) (lf 3959808043) (lf 3959808043)) (lf 936861435992506508) (lf 1729451534465302640)) (node (node (lf 1155085) (lf 123157382692916) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 7674692292762348781588) (lf 3959857203) (lf 3959857203)) (lf 119311441748167) (lf 3277113)) (node (node (lf 83572884127876) (lf 117661569302606) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 6125057710773940551712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 57731273252903) (lf 3252619)) (node (node (lf 34636696870927) (lf 792710506875322380) (lf 34636696870927) (lf 34636696870927)) (lf 42336097181763) (lf 958563) (lf 15033475168))) (node (node (node (lf 7158066364012550996100) (lf 123151745499166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 6936669404126758780942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1712209) (lf 3326221)) (node (node (lf 43433863667727) (lf 9150422830154240180278) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 6789122477532624715798) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 103972048137830297584074776) (lf 3260743)) (node (node (lf 3825410071) (lf 14362034262) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 6936804522011184791584) (lf 33539064504365) (lf 33539064504365)) (lf 16712016073) (lf 3277185)) (node (node (lf 1335331) (lf 6493893502061884063756) (lf 1335331) (lf 1335331)) (lf 8486466157489772093574) (lf 8389566549) (lf 117656804573268))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 8560009904213916385294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 132506252353743) (lf 3522845)) (node (node (lf 3288473613) (lf 112162668904506) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 8560226081394077073430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980385997) (lf 3490135)) (node (node (lf 32437673631771) (lf 139653010145376) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551150198964) (lf 7674638258362913259556) (lf 138551150198964) (lf 138551150198964)) (lf 1663147) (lf 126450682544135)) (node (node (lf 1368103) (lf 7969669056758351577100) (lf 1368103) (lf 1368103)) (lf 14564270277) (lf 8121032761) (lf 1080962874132037660))) (node (node (node (lf 1646761) (lf 123156980039726) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 7969687075554907602964) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6107603027) (lf 3506477)) (node (node (lf 1812127763) (lf 1080966172667183162) (lf 1812127763) (lf 1812127763)) (node (lf 11511308765289750265880) (lf 7010555466210603302938) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 53332287299617) (lf 3424615)) (node (node (lf 18143888187405) (lf 1080977167783460942) (lf 18143888187405) (lf 18143888187405)) (lf 140200551833775) (lf 7449731119) (lf 12080701492)) (node (node (lf 7046766629) (lf 8560009903114404757516) (lf 7046766629) (lf 7046766629)) (lf 1679437) (lf 14020088513050675347516) (lf 1080977167783411740)))) (node (node (node (node (lf 1138821) (lf 15033171998) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 5903633721598635327502) (lf 11611234443) (lf 11611234443)) (lf 12322920481182758551566) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 138550545711156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 6125012669280108625942) (lf 12282405043) (lf 12282405043)) (lf 119311441649815) (lf 3391803)) (node (node (lf 47832447049751) (lf 131955220676686) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559979) (lf 7305649331493499338784) (lf 105016045559979) (lf 105016045559979)) (lf 128108608413863) (lf 3375485)) (node (node (lf 10551816850382935736334) (lf 828743701940862996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 13758931139) (lf 974931) (lf 16644104312))) (node (node (node (lf 565253) (lf 1144046255204073502) (lf 565253) (lf 565253)) (node (lf 95119232770189) (lf 7674539167076483022862) (lf 95119232770189) (lf 95119232770189)) (lf 62128917192781) (lf 3293455)) (node (node (lf 96216999387275) (lf 12214501430) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996995733) (lf 7305631311597431685142) (lf 103915996995733) (lf 103915996995733)) (lf 136903762043033) (lf 3408207)) (node (node (lf 5972893717) (lf 136353804124246) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 7010609512704666730528) (lf 68723570860077) (lf 68723570860077)) (lf 9150666052579047833768) (lf 1105948)) (node (node (lf 12013838499) (lf 5903624713299868942348) (lf 12013838499) (lf 12013838499)) (lf 5973286983) (lf 8121147479) (lf 136348502523994))) (node (node (node (lf 598041) (lf 139649520484396) (lf 598041) (lf 598041)) (node (lf 97318524510351) (lf 8560226076996030562318) (lf 97318524510351) (lf 97318524510351)) (lf 132505178579145) (lf 3178785)) (node (node (lf 5436219409) (lf 12482986042) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 6789122479731647971354) (lf 105015777091735) (lf 105015777091735)) (lf 2064588) (lf 3277145)) (node (node (lf 102264984453258) (lf 139653412798566) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576148527) (lf 7674701319752812838968) (lf 34638576148527) (lf 34638576148527)) (lf 7584194605) (lf 139646432690183)) (node (node (lf 88859811120682653817520134) (lf 6936669403027247153164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15638143177) (lf 16712007864) (lf 1008908577555300380))) (node (node (node (lf 1812045835) (lf 138550143057966) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849705) (lf 6936696429023057936404) (lf 132503030849705) (lf 132503030849705)) (lf 117661905731730) (lf 3506479)) (node (node (lf 14161191059) (lf 1008908577555562554) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 6936804518712649908250) (lf 136901614297241) (lf 136901614297241)) (lf 1843417) (lf 3391851)) (node (node (lf 10478020867438799962132) (lf 117653784674388) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139650796044462) (lf 7584194609) (lf 1008906381149601846)) (node (node (lf 12416524455) (lf 6936768482219049484300) (lf 12416524455) (lf 12416524455)) (lf 12249124497688531386380) (lf 14093884496544902529086) (lf 11677319198)))) (node (node (node (node (lf 1335431) (lf 16912449566) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 7231799294908138962958) (lf 12550758539) (lf 12550758539)) (lf 114912858300559) (lf 3383707)) (node (node (lf 112711552835723) (lf 98962086985780) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550856883) (lf 7010456384819777716246) (lf 12550856883) (lf 12550856883)) (lf 972895731106496662) (lf 3522875)) (node (node (lf 819738705199775878) (lf 14362001492) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399583387) (lf 6789194540624220913696) (lf 103916399583387) (lf 103916399583387)) (lf 1908841) (lf 3473789)) (node (node (lf 10625473221738958618640) (lf 1130506871703568422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 56630687948871) (lf 679987) (lf 17046683655))) (node (node (node (lf 1613957) (lf 100067101294636) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 6493974567954688507918) (lf 103915460010125) (lf 103915460010125)) (lf 101553901350691461298487312) (lf 3326229)) (node (node (lf 927837190414786694) (lf 126456051843126) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 846777897163571364) (lf 6936768487716607623190) (lf 846777897163571364) (lf 846777897163571364)) (lf 1117012018962432152) (lf 3260753)) (node (node (lf 12416393367) (lf 16107044954) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810909) (lf 7305766425083811184672) (lf 68723570810909) (lf 68723570810909)) (lf 892971) (lf 98965106622494)) (node (node (lf 88253503491431971867082756) (lf 7010429357724455305228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7047028805) (lf 8523800631) (lf 1144050653854679160))) (node (node (node (lf 1253511) (lf 98967723868206) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 7969669061156398088212) (lf 105015105872015) (lf 105015105872015)) (lf 8855446076609906966728) (lf 3195173)) (node (node (lf 10805715085) (lf 136351925076026) (lf 10805715085) (lf 10805715085)) (node (lf 855785096552530086) (lf 7305631313796454940698) (lf 855785096552530086) (lf 855785096552530086)) (lf 17114521807) (lf 3473755)) (node (node (lf 102264984453258) (lf 138555109113976) (lf 102264984453258) (lf 102264984453258)) (lf 69823216705583) (lf 8523751535) (lf 94567060422700)) (node (node (lf 8486322021408760414342) (lf 7969687071156861091852) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6107553867) (lf 1040507) (lf 14362001436))) (node (node (node (lf 11476770955) (lf 963865983809404974) (lf 11476770955) (lf 11476770955)) (node (lf 797232803100295312) (lf 8560009907512451268628) (lf 797232803100295312) (lf 797232803100295312)) (lf 12544308436063486623764) (lf 3375413)) (node (node (lf 12013756563) (lf 117661435084876) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424628740264) (lf 7010609509406131847194) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 15101272273) (lf 3539307)) (node (node (lf 18144022454295) (lf 123151745499220) (lf 18144022454295) (lf 18144022454295)) (lf 13356277955) (lf 7583965233) (lf 102263641817146)) (node (node (lf 12416589993) (lf 7969822179145682452492) (lf 12416589993) (lf 12416589993)) (lf 14027432139) (lf 8523849825) (lf 963870381587218462)))) (node (node (node (node (lf 1597579) (lf 123151745450014) (lf 1597579) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 8559964868217642598414) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 13893198023) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 102266795671606) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6863008549520194945170) (lf 7969687076654419230742) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 66526963769431) (lf 3227973)) (node (node (lf 963870385950048390) (lf 16107044948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 7305703374689027883040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 132506789404873) (lf 3408255)) (node (node (lf 123156108083344) (lf 1130531062436134972) (lf 123156108083344) (lf 123156108083344)) (lf 127008023109831) (lf 16778936498) (lf 1144026464598868044))) (node (node (node (lf 581639) (lf 113261241024556) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 7231844330904412749838) (lf 1433647) (lf 1433647)) (lf 123709085573325) (lf 3277079)) (node (node (lf 2214731791) (lf 139650191573046) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930791) (lf 8560081966206000955414) (lf 34638441930791) (lf 34638441930791)) (lf 1558312547387064346) (lf 3473749)) (node (node (lf 14563877013) (lf 126458870415456) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 7674737335355692335136) (lf 139100906021037) (lf 139100906021037)) (lf 811083) (lf 113258757996574)) (node (node (lf 11611185315) (lf 5682272791614206427148) (lf 11611185315) (lf 11611185315)) (lf 13490512069) (lf 2039929) (lf 11543085084))) (node (node (node (lf 1384593) (lf 113261375242286) (lf 1384593) (lf 1384593)) (node (lf 855780147877691534) (lf 6936669407425293664276) (lf 855780147877691534) (lf 855780147877691534)) (lf 8855446076609906933904) (lf 3211559)) (node (node (lf 14027202705) (lf 9150503897146556252218) (lf 14027202705) (lf 14027202705)) (node (lf 855784546461073558) (lf 7010501423015074758682) (lf 855784546461073558) (lf 855784546461073558)) (lf 17047486670) (lf 3375457)) (node (node (lf 33537319477275) (lf 1144026463994544204) (lf 33537319477275) (lf 33537319477275)) (lf 69823216607263) (lf 7449927759) (lf 11677319175)) (node (node (lf 3288670247) (lf 6936696424625011425292) (lf 3288670247) (lf 3288670247)) (lf 13758980291) (lf 2089211) (lf 16107044892))) (node (node (node (lf 13624270987) (lf 113261777895476) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026295952) (lf 7969786154746709934100) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12618104419557713788998) (lf 3424567)) (node (node (lf 46731190542357) (lf 131955086458956) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116994424494424216) (lf 7674701303260138422298) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1900740) (lf 3391859)) (node (node (lf 34636831121431) (lf 1144050653250650196) (lf 34636831121431) (lf 34636831121431)) (lf 14161600707) (lf 132506722107568) (lf 13825531982)) (node (node (lf 3154485291) (lf 8560226075896518934540) (lf 3154485291) (lf 3154485291)) (lf 14027432133) (lf 8389599345) (lf 963872580610506782))))) (node (node (node (node (node (lf 286739) (lf 688158) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 7010429358823966933006) (lf 11745468587) (lf 11745468587)) (lf 1695823) (lf 1729451534465302624)) (node (node (lf 24740957921293) (lf 126455917625396) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873587) (lf 7231979442191768993812) (lf 3959873587) (lf 3959873587)) (lf 119311441748119) (lf 3309881)) (node (node (lf 810731505810817156) (lf 13825163342) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 6493992592248802672672) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 108203214782563847118798918) (lf 3449251)) (node (node (lf 34636696838159) (lf 828740403405979662) (lf 34636696838159) (lf 34636696838159)) (lf 46734412161093) (lf 958547) (lf 15033491552))) (node (node (node (lf 106501) (lf 131948912263198) (lf 106501) (lf 106501)) (node (lf 103915728511147) (lf 7010456380421731205134) (lf 103915728511147) (lf 103915728511147)) (lf 62127843434573) (lf 3162383)) (node (node (lf 81604190059559036492267526) (lf 9297996782744185028662) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593222676) (lf 6936696430122569564182) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 136904298930391) (lf 3375437)) (node (node (lf 5972893719) (lf 123159664394326) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504349) (lf 7010591498306157215776) (lf 33539064504349) (lf 33539064504349)) (lf 16712016041) (lf 3309953)) (node (node (lf 2617548835) (lf 7674485122781442850828) (lf 2617548835) (lf 2617548835)) (lf 1646665) (lf 8389566517) (lf 9060434004))) (node (node (node (lf 598023) (lf 131952938975276) (lf 598023) (lf 598023)) (node (lf 91277957943850287122137102) (lf 7010555459613533536270) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 123709085573265) (lf 3408159)) (node (node (lf 5435957261) (lf 113262180548666) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 6051252716781923729434) (lf 105015777091763) (lf 105015777091763)) (lf 16913268940) (lf 3178841)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (node (lf 138551150198956) (lf 8560081973902582349860) (lf 138551150198956) (lf 138551150198956)) (lf 16778870954) (lf 126452897726494)) (node (node (lf 56628540203047) (lf 5903651734897633214476) (lf 56628540203047) (lf 56628540203047)) (lf 15638012101) (lf 8120901689) (lf 12214255644))) (node (node (node (lf 7379454317793767374980) (lf 126455514972206) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 8559982885914686996500) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6107619411) (lf 3408175)) (node (node (lf 10134659219) (lf 963872580879171642) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 7674638252865355120666) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6510288929) (lf 3457383)) (node (node (lf 33537319477269) (lf 1135020364117213262) (lf 33537319477269) (lf 33537319477269)) (lf 105015844192430) (lf 1974385) (lf 1144013270459334708)) (node (node (lf 3825606697) (lf 7231862344203410636812) (lf 3825606697) (lf 3825606697)) (lf 44535388872717) (lf 16980590780) (lf 123151745450012)))) (node (node (node (node (lf 1204357) (lf 15435874334) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 6493929531958414721038) (lf 12550791339) (lf 12550791339)) (lf 12322920480632667160590) (lf 3293443)) (node (node (lf 81000833945388945089052676) (lf 139650057355316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 6493947550754970746902) (lf 12550840499) (lf 12550840499)) (lf 14430134471) (lf 3440955)) (node (node (lf 84023517438318590189256710) (lf 136353267253326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559963) (lf 7969732118148251156512) (lf 105016045559963) (lf 105016045559963)) (lf 15571148998) (lf 3391869)) (node (node (lf 18144022470681) (lf 792718203456716826) (lf 18144022470681) (lf 18144022470681)) (lf 918844288368394372) (lf 974899) (lf 16912539772))) (node (node (node (lf 1155205) (lf 1135043453861691422) (lf 1155205) (lf 1155205)) (node (lf 103915460059277) (lf 7969687072256372719630) (lf 103915460059277) (lf 103915460059277)) (lf 101553901350691461298487368) (lf 3195157)) (node (node (lf 783705509597364358) (lf 117659958689846) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 7674566193072293806102) (lf 103916265447589) (lf 103916265447589)) (lf 1117015867454570696) (lf 3457359)) (node (node (lf 3825475609) (lf 138552827412566) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860061) (lf 7674692299359418548256) (lf 68723570860061) (lf 68723570860061)) (lf 909421) (lf 9060433948)) (node (node (lf 11476983971) (lf 6493920523659648335884) (lf 11476983971) (lf 11476983971)) (lf 7047028807) (lf 8121147447) (lf 139647037456474))) (node (node (node (lf 598057) (lf 918828887621337132) (lf 598057) (lf 598057)) (node (lf 97318524477583) (lf 5682272796012252938260) (lf 97318524477583) (lf 97318524477583)) (lf 132506252353741) (lf 3244321)) (node (node (lf 9731956877) (lf 123157785346106) (lf 9731956877) (lf 9731956877)) (node (lf 105015642841255) (lf 6936696432321592819738) (lf 105015642841255) (lf 105015642841255)) (lf 15101255887) (lf 3359067)) (node (node (lf 10403070090) (lf 136355548954736) (lf 10403070090) (lf 10403070090)) (node (lf 34638576148511) (lf 7969930289725995352120) (lf 34638576148511) (lf 34638576148511)) (lf 8389501005) (lf 139647037456414)) (node (node (lf 127005875364007) (lf 7010456379322219577356) (lf 127005875364007) (lf 127005875364007)) (lf 1663051) (lf 16711876792) (lf 13690830876))) (node (node (node (lf 1812062219) (lf 139649654702126) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849681) (lf 7010483405318030360596) (lf 132503030849681) (lf 132503030849681)) (lf 64327403610181) (lf 3211569)) (node (node (lf 10403111059) (lf 9298239979323086733370) (lf 10403111059) (lf 10403111059)) (node (lf 136901614280873) (lf 7010591495007622332442) (lf 136901614280873) (lf 136901614280873)) (lf 1843409) (lf 3441003)) (node (node (lf 10478020867438799962124) (lf 1080981565829988436) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139650796011694) (lf 7584161873) (lf 1116992772206690358)) (node (node (lf 15637749927) (lf 7674638245168773726220) (lf 15637749927) (lf 15637749927)) (lf 12249124496039062568972) (lf 17114808510) (lf 12080021534)))) (node (node (node (node (lf 1597575) (lf 17046683678) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 7305586271203111387150) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14027448519) (lf 3178761)) (node (node (lf 112711552868493) (lf 1144013269855010868) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 7231817313704694988822) (lf 12282388643) (lf 12282388643)) (lf 1777753) (lf 3350935)) (node (node (lf 963853893275631750) (lf 737364) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 6936768493214165762080) (lf 105015911276699) (lf 105015911276699)) (lf 16175145191) (lf 3506557)) (node (node (lf 87046200935750735069642768) (lf 855785090914435128) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 98530627489893313900199942) (lf 111830139851395718072385586) (lf 17046757502))) (node (node (node (lf 122887) (lf 8264961094718503436332) (lf 122887) (lf 122887)) (node (lf 846773498580123812) (lf 6789122473134578204686) (lf 846773498580123812) (lf 846773498580123812)) (lf 101553901350691461298454544) (lf 3162391)) (node (node (lf 927837190347636870) (lf 131953610063926) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 828761849185206420) (lf 7010555464011580047382) (lf 828761849185206420) (lf 828761849185206420)) (lf 9150593986187843141784) (lf 3342673)) (node (node (lf 14563877015) (lf 16643981402) (lf 14563877015) (lf 14563877015)) (node (lf 68723570745373) (lf 7674701306558673305632) (lf 68723570745373) (lf 68723570745373)) (lf 909411) (lf 100064618266654)) (node (node (lf 10773096719422698307588) (lf 7674512144379207122956) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5973352521) (lf 7986798679) (lf 245788))) (node (node (node (lf 1384583) (lf 100067235512366) (lf 1384583) (lf 1384583)) (node (lf 855780697969082534) (lf 5903651739295679725588) (lf 855780697969082534) (lf 855780697969082534)) (lf 8265082710607389065360) (lf 3227941)) (node (node (lf 11879456909) (lf 138550948364346) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552530070) (lf 7674566195271317061658) (lf 855785096552530070) (lf 855785096552530070)) (lf 139653010866382) (lf 3490139)) (node (node (lf 102264984453258) (lf 139654620758136) (lf 102264984453258) (lf 102264984453258)) (lf 69823216705567) (lf 7584211023) (lf 1035922481355735084)) (node (node (lf 8486322024707362447494) (lf 8559982881516640485388) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6107521091) (lf 1007707) (lf 737308))) (node (node (node (lf 13624254603) (lf 100067638165556) (lf 13624254603) (lf 13624254603)) (node (lf 1080961229026328744) (lf 6789194534027151147028) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12544308434414017740820) (lf 3424565)) (node (node (lf 14161240211) (lf 13690945612) (lf 14161240211) (lf 14161240211)) (node (lf 1116994424628740248) (lf 7305757414586021543962) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 15101272225) (lf 3285391)) (node (node (lf 18144022454287) (lf 1080987063388209236) (lf 18144022454287) (lf 18144022454287)) (lf 13624713411) (lf 132506789224625) (lf 1116994971229945914)) (node (node (lf 15637815465) (lf 7231979437793722482700) (lf 15637815465) (lf 15637815465)) (lf 114912724082829) (lf 8523817073) (lf 1135007169977434142)))) (node (node (node (node (lf 1335443) (lf 131948912214046) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 5903651735997144842254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13893197967) (lf 3195149)) (node (node (lf 918828891447050372) (lf 7600896327959819272246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 8559982887014198624278) (lf 1482805) (lf 1482805)) (lf 66526963769429) (lf 3342661)) (node (node (lf 1253401) (lf 16643981396) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 7674638256163890004000) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 132506789404841) (lf 3473791)) (node (node (lf 15033704600) (lf 5460875833932270125068) (lf 15033704600) (lf 15033704600)) (lf 7896134315035445444742) (lf 8389599349) (lf 113258758045774))) (node (node (node (lf 1171591) (lf 11543412780) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 7305631307199385174030) (lf 26941189316623) (lf 26941189316623)) (lf 132505178595533) (lf 3293463)) (node (node (lf 3288473615) (lf 7896134305132256542774) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930775) (lf 7010609507207108591638) (lf 34638441930775) (lf 34638441930775)) (lf 1558312547386998810) (lf 3408215)) (node (node (lf 14563942553) (lf 131956428636256) (lf 14563942553) (lf 14563942553)) (node (lf 139100905971885) (lf 7969885240535582031904) (lf 139100905971885) (lf 139100905971885)) (lf 811051) (lf 9060384798)) (node (node (lf 12148056227) (lf 5903633720499123699724) (lf 12148056227) (lf 12148056227)) (lf 14027399367) (lf 66528440164409) (lf 1116987273641295900))) (node (node (node (lf 1646737) (lf 11677630510) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 7010456383720266088468) (lf 1450033) (lf 1450033)) (lf 8855446076609772716176) (lf 3227943)) (node (node (lf 7674638256168252850316) (lf 7896134307331279798330) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 7010510430214329516058) (lf 1515577) (lf 1515577)) (lf 17047404750) (lf 3490145)) (node (node (lf 15944730714125) (lf 1117004865827717196) (lf 15944730714125) (lf 15944730714125)) (lf 105015911309487) (lf 7449927727) (lf 11678048302)) (node (node (lf 3825541159) (lf 7010483400919983849484) (lf 3825541159) (lf 3825541159)) (lf 13758980235) (lf 2056379) (lf 16643981340))) (node (node (node (lf 11476885643) (lf 12080283700) (lf 11476885643) (lf 11476885643)) (node (lf 1080961228892078224) (lf 8560081965106489327636) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 12618104419557713788950) (lf 3178809)) (node (node (lf 46732801187861) (lf 136353133035596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 7969849208440028119066) (lf 1531963) (lf 1531963)) (lf 1900708) (lf 3424627)) (node (node (lf 34636831121423) (lf 1035945568885227606) (lf 34636831121423) (lf 34636831121423)) (lf 14161633475) (lf 16174940336) (lf 14362402902)) (node (node (lf 3020251171) (lf 5534689832924518449166) (lf 3020251171) (lf 3020251171)) (lf 114912724033677) (lf 8389599329) (lf 1008908577555300382))))) (node (node (node (node (node (lf 548899) (lf 14362001438) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 7969660050658608447502) (lf 11611234467) (lf 11611234467)) (lf 44535523106831) (lf 1729451534196801632)) (node (node (lf 42333143965709) (lf 131953475846196) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959840803) (lf 8560226080294565445652) (lf 3959840803) (lf 3959840803)) (lf 14564384967) (lf 3326265)) (node (node (lf 98966046916740) (lf 123159127523406) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124557991190806554) (lf 6789140497428692369440) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 108203214782563847118798886) (lf 3187075)) (node (node (lf 10551816850933027127318) (lf 693635713119502356) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 97926090784102505085681668) (lf 958515) (lf 15436144742))) (node (node (node (lf 172037) (lf 1135030259721961502) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 7231817309306648477710) (lf 97318390292621) (lf 97318390292621)) (lf 53331750412361) (lf 3244303)) (node (node (lf 81605370651179753903570950) (lf 112162400469046) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103916265447603) (lf 7010483406417541988374) (lf 103916265447603) (lf 103916265447603)) (lf 123709622509721) (lf 3457357)) (node (node (lf 2214797333) (lf 126458199326806) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 7674674284960909033504) (lf 68723570860085) (lf 68723570860085)) (lf 136905372803273) (lf 3342721)) (node (node (lf 11208532131) (lf 7969633027961332547596) (lf 11208532131) (lf 11208532131)) (lf 4899528773) (lf 7852433461) (lf 136348502523988))) (node (node (node (lf 598021) (lf 136350985551916) (lf 598021) (lf 598021)) (node (lf 97318524510375) (lf 7674638246268285353998) (lf 97318524510375) (lf 97318524510375)) (lf 132505178595473) (lf 3490079)) (node (node (lf 3288604689) (lf 12482936890) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 6125039693076896153626) (lf 101717107957911) (lf 101717107957911)) (lf 1835212) (lf 3211609)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (node (lf 138551150149804) (lf 7674728336952530599984) (lf 138551150149804) (lf 138551150149804)) (lf 8389533805) (lf 136348502523934)) (node (node (lf 88858040197222780681601030) (lf 6493947545257412608012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14564335817) (lf 136904835801273) (lf 1116992771199516700))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (node (lf 97318524526737) (lf 6493974571253223391252) (lf 97318524526737) (lf 97318524526737)) (lf 14430134467) (lf 3440943)) (node (node (lf 10403094675) (lf 9150548933142830039098) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 7969786158045244817434) (lf 136901614297269) (lf 136901614297269)) (lf 6510223393) (lf 3506535)) (node (node (lf 33537319477261) (lf 8486466157483194499150) (lf 33537319477261) (lf 33537319477261)) (lf 1144019321196298414) (lf 7584210993) (lf 12214919222)) (node (node (lf 11342766245) (lf 7010510422517748121612) (lf 11342766245) (lf 11342766245)) (lf 59928820162573) (lf 2089087) (lf 123151745499164)))) (node (node (node (node (lf 1138823) (lf 16107044894) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 6789077437138304417806) (lf 11745452171) (lf 11745452171)) (lf 114912858300615) (lf 3416479)) (node (node (lf 81000834017446539126980612) (lf 918833285667848244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 6789095455934860443670) (lf 12148170915) (lf 12148170915)) (lf 14430134423) (lf 3473723)) (node (node (lf 84023517546404981246148614) (lf 138552290541646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399648939) (lf 6494001599448057430048) (lf 103916399648939) (lf 103916399648939)) (lf 15571148966) (lf 3416479)) (node (node (lf 18144022470673) (lf 1130507970409906202) (lf 18144022470673) (lf 18144022470673)) (lf 1630279) (lf 811091) (lf 17046683653))) (node (node (node (lf 1220741) (lf 95669054717996) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 8559982882616152113166) (lf 103915728511141) (lf 103915728511141)) (lf 101553310987325458780586000) (lf 3227925)) (node (node (lf 927820697673220230) (lf 12214550582) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916265447573) (lf 7969714098252183502870) (lf 103916265447573) (lf 103916265447573)) (lf 1008925627905540248) (lf 3490127)) (node (node (lf 5972959257) (lf 15033172058) (lf 5972959257) (lf 5972959257)) (node (lf 33538661785629) (lf 7969840204539308245024) (lf 33538661785629) (lf 33538661785629)) (lf 893027) (lf 94567060045854)) (node (node (lf 12013854883) (lf 6789068428839538032652) (lf 12013854883) (lf 12013854883)) (lf 5436416069) (lf 8523800679) (lf 1144037459715145824))) (node (node (node (lf 79791760605869320014184452) (lf 9150503889449974857772) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 5903633724897170210836) (lf 105015240155279) (lf 105015240155279)) (lf 123709085556881) (lf 3277089)) (node (node (lf 11879456911) (lf 126456320278586) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841239) (lf 7010483408616565243930) (lf 105015642841239) (lf 105015642841239)) (lf 17114603735) (lf 3391835)) (node (node (lf 12483518610) (lf 138554572243056) (lf 12483518610) (lf 12483518610)) (node (lf 69823216705591) (lf 7969930291925018607676) (lf 69823216705591) (lf 69823216705591)) (lf 8389500973) (lf 11543830572)) (node (node (lf 6715398561535624495238) (lf 7305604284502109274124) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5302231115) (lf 136904768684216) (lf 13825064988))) (node (node (node (lf 9597722763) (lf 918829987132964910) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 7674566191972782178324) (lf 132503030833321) (lf 132503030833321)) (lf 48933972254741) (lf 3309873)) (node (node (lf 12013723795) (lf 113263388508236) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280857) (lf 7674674281662374150170) (lf 136901614280857) (lf 136901614280857)) (lf 1843361) (lf 3457387)) (node (node (lf 10478020865789331144716) (lf 1135024762163740756) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1597507) (lf 7584161841) (lf 1144014369970962486)) (node (node (lf 11879653541) (lf 8560081960708442816524) (lf 11879653541) (lf 11879653541)) (lf 12249124497688531337228) (lf 8523849849) (lf 12214255646)))) (node (node (node (node (lf 1204363) (lf 1117004865827602462) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 7674521152677973508110) (lf 1417261) (lf 1417261)) (lf 114912858267791) (lf 3227913)) (node (node (lf 774698310208405636) (lf 9298122882434240004148) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 7305604289999667413014) (lf 12282388627) (lf 12282388627)) (lf 53332287348821) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 15033172052) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 7010555469509138186272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16712016103) (lf 3359103)) (node (node (lf 10625756950164884619280) (lf 972878681226281016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 98531217821732469624815622) (lf 2056403) (lf 112159246417996))) (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 6936696425724523053070) (lf 792728653582860428) (lf 792728653582860428)) (lf 101553901350691461164236816) (lf 3211543)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (node (lf 846776247694688404) (lf 7674638250666331865110) (lf 846776247694688404) (lf 846776247694688404)) (lf 1117015867454455960) (lf 3375445)) (node (node (lf 10805780629) (lf 16912449626) (lf 10805780629) (lf 10805780629)) (node (lf 103916399665325) (lf 7969849211738563002400) (lf 103916399665325) (lf 103916399665325)) (lf 909387) (lf 102263641554974)) (node (node (lf 10773132748219717271556) (lf 7969660049559096819724) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 7047094345) (lf 7986798647) (lf 123151745007644))) (node (node (node (lf 1646727) (lf 102266258800686) (lf 1646727) (lf 1646727)) (node (lf 792729753094504590) (lf 6493947549655459119124) (lf 792729753094504590) (lf 792729753094504590)) (lf 8855378520966094717072) (lf 3309861)) (node (node (lf 14026940557) (lf 139650460008506) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 7969714100451206758426) (lf 828762948696850582) (lf 828762948696850582)) (lf 15034138830) (lf 3539291)) (node (node (lf 18143888236565) (lf 139654889193596) (lf 18143888236565) (lf 18143888236565)) (lf 34638307647519) (lf 7584210991) (lf 1116987274648551468)) (node (node (lf 8486322024707295297670) (lf 6493974566855176880140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6107521035) (lf 1007675) (lf 15033171996))) (node (node (node (lf 10403045515) (lf 102266661453876) (lf 10403045515) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 6936768486617095995412) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1761367) (lf 3473717)) (node (node (lf 1220629) (lf 123158993305676) (lf 1220629) (lf 1220629)) (node (lf 9150418326558640242840) (lf 7674692296060883664922) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 843875) (lf 3482023)) (node (node (lf 34636831121435) (lf 1144037459110920276) (lf 34636831121435) (lf 34636831121435)) (lf 14161584323) (lf 16175136976) (lf 1144016568994218042)) (node (node (lf 15637881001) (lf 7969849200743446724620) (lf 15637881001) (lf 15637881001)) (lf 13758980293) (lf 8523817057) (lf 12482723870)))) (node (node (node (node (lf 1597587) (lf 1117010363385823262) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 6493947546356924235790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 13893165199) (lf 3244301)) (node (node (lf 918828891648401540) (lf 7896044233139708969014) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 6125039690877872898070) (lf 31339638464533) (lf 31339638464533)) (lf 103971162662587912732344344) (lf 3162439)) (node (node (lf 1677910037) (lf 16912449620) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 7969786161343779700768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136904835915945) (lf 3506559)) (node (node (lf 15033704592) (lf 5682236762817187397644) (lf 15033704592) (lf 15033704592)) (lf 8486430125394151096454) (lf 8121131093) (lf 113258758094926))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (node (lf 91276186993368266130636814) (lf 7674566188674247294990) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 114912858316945) (lf 3375389)) (node (node (lf 5435957263) (lf 963870381855916086) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 7674701301061115166742) (lf 31339772698647) (lf 31339772698647)) (lf 12765696388194831515674) (lf 3424599)) (node (node (lf 14564139161) (lf 136354475212896) (lf 14564139161) (lf 14564139161)) (node (lf 103916332548268) (lf 7969930276531855818784) (lf 103916332548268) (lf 103916332548268)) (lf 614443) (lf 117656804573214)) (node (node (lf 12148121765) (lf 6124994649384040972300) (lf 12148121765) (lf 12148121765)) (lf 14564270279) (lf 8121131097) (lf 11677319196))) (node (node (node (lf 1384601) (lf 117659421818926) (lf 1384601) (lf 1384601)) (node (lf 62125695688749) (lf 7305604288900155785236) (lf 62125695688749) (lf 62125695688749)) (lf 1728595) (lf 3375405)) (node (node (lf 1204243) (lf 8855364999165921312826) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 6789194537325686030362) (lf 66524279136309) (lf 66524279136309)) (lf 1843297) (lf 3514795)) (node (node (lf 33537051025429) (lf 963883575726997582) (lf 33537051025429) (lf 33537051025429)) (lf 140200551866551) (lf 8523735119) (lf 95666572001326)) (node (node (lf 3288670245) (lf 7674566187574735667212) (lf 3288670245) (lf 3288670245)) (lf 13893198019) (lf 2072701) (lf 16912449564))) (node (node (node (lf 13624369291) (lf 117659824472116) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 6936804515414115024916) (lf 1466419) (lf 1466419)) (lf 12618104419007622332438) (lf 3211577)) (node (node (lf 83417800140907063963435012) (lf 139651667968076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 7969930273233320935450) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1605796) (lf 3473779)) (node (node (lf 17044242358287) (lf 1117010363385856086) (lf 17044242358287) (lf 17044242358287)) (lf 945866985711370435) (lf 132506722107568) (lf 737287)) (node (node (lf 3959791659) (lf 5682263785514463297550) (lf 3959791659) (lf 3959791659)) (lf 14027432077) (lf 8389533793) (lf 1135009369000722462))))))
set_option maxRecDepth 524288 in
private def p20982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x303601e8c0c933700fc4cd4bbb807a2eea1a0c5d90681130610284c0812f035404b4b918bba2e420e7c041039d074602081d083a701040e941d78082075a1d0c04307410e7e021839e873b010c1ce43a380860e8a0eac04103a90c7e2ee831e813b00b404e4099805a0262083c02f020d040e0178102816300f405840b5807a02d208ac03f0229045e01f8116823700fc08d4119807e0462059c03d016502b601e80ac815f00f4057409b805a026a04fc02d013d04160178104822700fc0894109805e04220e0c03103810e36019838c862f177418b43198bba0c6218dc5dd06350c762ee831c882700f42094c17865630560a48b7b16a918263048008982702b403c8c1180f61512607c3a106f6166a4dec9bd149e05745444213842608442cd8b4f88ce11a40114b2f969e2cb42708b2e969f139c2728b4e96ff10442768454882703442098c0c84af081406880d704ae2dfc11b4c0d80f602ba605c03d0082095a604c1cd17dd301e29085c8980b14641cd4c038aba16bc2f54bfb85d62fea5b1cb6309f5300609e81a097ff04d409985cc97fb17242e5813f05e12fee174806497f314a417485ca85b700fc02082da955328744d0815d140128ee51d8aa902fe2b425fbc00f00220532344c43d0af9110629384410aed141e27b855d0b6e071428346138c261a225fac03317b9198637b866097e70f4c5ab4bf19592299c0ae89d68dd7080c3754bef8a32143a5f6c2250a8909065f481c304ba09025f5c4430af92fa628c85788bdb0d7c2f64a8588ca12ea356c6f70d5927d6017802d00662a14598816313e9276e4e589db02ba2b324e5c15702c6272a5f3c5d704060d2c17f44f589ea03aa5f2c6690d1d2db65b68594856b0a2c15a46678aba16dc0e2866704890ad617382b497c7092c127831e97c3110c2bb4bdf894a17225eec52109f52f6e2ed85dd049e0daa5ecc3591135193e0cb86b30dea193a30bc7030c2e013a5ebc435179b2f340274bd58fd60d4c3fb4993871e1082364c12f0d9118d638386348df71b9436946c989461b24381864d8c9a065a363c70f0df616520cac1950c73264c31c462d8d8e1c243164b8981c204324cdc135022519ee382867a933317741a246fd8e0a1bf42ca46258e0e18924c9c7030c991876384861c86832f5c2ee834117aa14842bc857709f6172c27e81f301b600cc0328b890086143c3c687710f0e264c19583270e9e06fc3b149939336264c281899897af149c2bb83c70b912f5629085c9027e172a5e9c61d0e1218da5e6cbcd0c2d2f4621b8bcf8d922f3638186b09797189c32ac7030ca90d062ee8521179615e427e822f06811b5609f806482a316c423284bb0daa1b7c348871f060614e42f5414f82a2005c0a74bcb8a42172c15684fc898309a412c42d386062f1c26040ed85b60b4c076813302292ede2ed8bb697931754142814916c212ec5e3c6930d2e1b5a5e2c5db0bd91afe38286be8d5f1b7c3574bc3827e07cc06d806496ef175c0a38b7697831a5c34946e58dee1b925d0c5d7069e2e821cdc39b0a192efe5b3870a977b018c13e45e58bba17925d3c4f7174d2eee06780ae8e1b0e4c28246ef887a108236ec3c500c9186630c804e8d031c0c34046858db21a12366c46508f9184e309865e8d071bbc2a0460f8c1e1c32308c20d0a8912c638c86cc833f0e6c0cf44ad8c221b721f0c04f0d060b9213cc4ad00c212c213ac27900b609d21efc3e107be008a284c4f70a112ee61ec8b8a976f0d842f64bb586c617b2374c1ed03ce13f2354c6130dd21502331c6a90dbe198a5a9c6d516a62dca5d9c6110da92ec638786ce975f0f741ed802288b311643674bad803e05325d5c07f06fa03d401146a78dee1a9a5d4c54b084a0f3c04483ea8ccf141c33386e38e0a1b8a17ac2f50a812e9e1c98508974b1b9437b86c09747150436986f70ddd2e8614282fe973f042c0c54b9d84060a141834b9b89720fac5ccc6cd0e321a925cbcb17156a05cc5714b958d9a1c6438546698dee19a25c9c2e3009e1a0e34186198dea1862075c0d90341025e0168231012d03a607580e90b352e46146831685ab0a2c16a4b8f8902166a59dcb3b167a0ea459f4b3b87560ed459d437980860de41ec839c971b13c422a43ad96660eb459c4b8b8bba08242a24b0387b215120edc1db03be2c0a5c4c04103d60192246c48d0b350ef61de841508b52e1e02183c100c92d062b7857316812e162ed859a970708cc5c0c02d012d19b633686538e12194a5bfc1e70082069c0e9469f8e0e1a7a224c44900c91a2e345870f0c892df62e88b7b097a0c0436685870c261c2c2f14b7b8ba21a2434886130c221c2c36a84bb097a161429885e296f30d44051818896ef0c142c984be96eb17642f24b738ba616cc1ac85ea96e30f240324b6f96de178c38586130d121be417f853d0b292dbe29785330b2a0bfc5b6c6fd0e0a1a325b5cb5b0a7e0fb25b4c059095d2d9e38c868888b3183c38d445388a6017422c4b5b8aa22d6a10ec1b104ba08725b2c5d306aa050c19481ff06052d8e1e185c896c305241834b5f8e362d76387868a96b7022411046eb85060bfa17ac70f0dd50bce17a805f05e52d66142830496af175423184b896ab17540a483028e2f1c6438b4b538c221c7a0cfc1cd0a2106760ce8059033d2d4602c805f04f9) (ReplayFast.packedGroup 6 0xce45ba4c55899a242c638855f116a32a44a685a90bd60d241ad886718aa0d544684c558526308419083390676221c62a88449953173416e82e7110e169c07e84750702329e5ba84ff064206c41524ca19326061c6508950991f246c2318c8e994b0a4c2cd4ca19236118c64786d7178232844688ca3985a1b3a650c6d70c86246c49e8c810fb605145ba8321067205ac07e8886993b32544434993830e25444a7891b08c617bc4a68c9d09da13ac3ed84cb028a12ec36886d717661a7433a86bf0c921c7c2d189511946137449483d9132622d42e682dd1941264e2d883590216062c23f80a11325328e2d184cd1216173463882dd116a32861738887066603f41528475193f06c41c084fe993b253c0c38951193717cc49e4c55811203f40b7496d864a1b3a4b1c2810df9238e19386ea830f061c468814912c6238c25d84d312d9258e62a8963030e23440a48285069a1b5c5e08c99985a0c0262ac963030e2344142834d129e31543ed4c8f98a212ea0c3c9630572061a4b1c963191e22d44a788d10df2219c48d820306a2052423184bb0dae2f046168b54992f0d441018702992b0b9c2e64c938a66178a12cc20504b13246102854492c7323c45a88d1178a052448d846309761b5c5e0834906c6219c1018b55065a1f6a471c9630292238c5f988de991f17b445a4c8d828a322e23184ba856f06fc15b4b91851a084c5c84c89871e124a643c3d30ac610324b1c4bb097a118c1e9896298d30c442cd4187916a061c26784d118d232161a48bc498d322d44b68c690dae19245db8c5110ce24a4085818b0146242a0c3c18706ae2edc4334c838bfa25320c3c18718a305143ed418798a22edc0c34c51897a0f4c25d84651905061e49e88670dae1924640818702163144641c92909a6242a640c1910fb5318e142834d18c531fe1ef854498ab0cb40a38c5498fb084c18e4c7b8a7612e263cc0a30ccd31de1018c5e98eb051c0a84b638b4a2d8a639c32d16f61b3a638c55f16e531be085849908f931b624c847098d7028c0c54c69897212ec1e981450fc5319e085839308fd3196098811298c71b5c5d98bc10e3e1c0c29c8b7296a7052438384bb0a722d4a615c4630b660a042d38535097214dc29d8c2b16e514d62d986d117661bf438f853516e5318627b85b70df92a162b18a8498a30d5c6284c5f8146158c1214ac182e605dc5604c5d978e12f262dc10b0d9930a629e8c2892db1194231896c98b30f4c05185630815315e142830098ab2dec1804c53826a0462628c3d3014612f40c486490dad07ae1ec84d683ab07ac0ea4c4f8a7e12fa626c1430601312e186814e9893016425b4c4783fe0c0a5e6c28d0b3510c65e68430988b01e405a4c4384122e42620c073170105b6320816c987f145c2e44c3d8b4e1bf261dcbb3097530de07e816a8dd31ba461b81ce987306ac0e04c37834e13f261ac1c3071e1442619c37307391aee35386ba977f050c5df40ab841e02ac12c4c31978e1b3a617c1ed039d30b61908b7496c70ccc2f145238a462d8a615c6c70e3530a65d985948dcf0ce41b246e1827e12da35cc1f305e11abe1e984650dc21b9c5d886af0d7212fc206817f08fd2d5e232849916ae11ee23d8c278d7e1b42612c66f009d308e09c81049843083418b469386aa1a4c3674c1f80ee02d260ec0e90209098e027866f04c5306e0df82b298331c6c5d88726982f2e542f14c138a9e178a601c283060d2efe101832d0bc62efc1814be381a202ca5cec3d3173a2d5a5e4c6ad0da52ed61e884b8973b1b4c356840a97370f4c25c4b898d3a1b425bfc14516ef0f4425e4b6f84060c1a5b0c1f50a552d6606780b2950b07ec34143a186e60e824e5c12d17251c9e1e88b5685a7175c16947258baa2e6a38cc5d116dd1c3e0ff8c168e1b00f4609425784ce095a384c3d116ed1c1e1a68bc881db0b6c07641518bae0542333c4f70ccd1c162da870c8e07175c5b0470187e62dfa37fc5d3180517b62ed85ec8df3176c5da46f78bba2f8a37ac16513951bae2eb86ea8ddb00dc5c446df8ba62a121a5c34b17390c0e2eb830281ff009c07f450589ee14120dac029036906de01481b6836700a40d9438980560e221c3c02b070d023e012808e81170094045408d804a0232048c0250121043e01b810e821b00dc0864101804e0402052c035014902a601a80a8814f00d405341c9807207220e5c0390395071e01c81c6837300a40dc46c38bae2d621cbc03b072d0e5601d83948d671c6437646798e3219e2314c6f50c511a8e37a86b28d431bd4351460b8e06182a34dc7030d351976381865c8c5f1c0c31746978e061a82324c6970c91190e34b86428d731b7c36146478dbe191a320c6df0c811a0e37b86828ceb1c1433a469d8e0a1ae234ac6950d391ad634a86b48db31a54393466f8db219ba32bc6d90cad1bce36c87248d331c2434c46098e0e182232cc7070cb1165638085948de31bfc2ca46ed8df216522a0c6f30a81186e37885408c2b1bb42a0404f8c36013a306c615009d002630680088c17182c00446938d261a5c39085ea8d9f0d540a483010b26174c181853f0b1a14e42f5871b0e1e1b3c25f42ff8bae0bfa183c5d7060d0c062eb8300860b175c18245e38ba2178a2f5c5d30bd512f62ea84bc8973175425c44bb8baa12ea25fc5d5097d)) (q (ReplayFast.packedGroup 6 0xc0f68b11034a026c024804d074a040c084801f01ce0a741c68acf03660f8c03586550009000e017809b074a019400881028003019c010821901360e94000816902ba2cac56780031622069426a8b3113ea03fc51c8069047a02445c38065166600541d48ce9071902460db8b370136012402683a503ee02445928b35053e33740d98bcb015103fe0db8b3701360e9401e80770dba024459a83a9166614940dc409189e60fec25b852908b9001630f808e8007026c1d2804103da019426a89f48003019c0108219036e2cdc04d804b00920e940008003000a06940458b110c3e01040f6862f0dba03fc598829f03a62c942e384b68003019c0108219036e2cdc04d83a500020a7c59281f70b8e12dc0e98b3101221b720e9c1b7166e043e1d784f3166900060258049009a06cc32b86310c4203fc000808a81230124026803d147201a41714067836213f2010c1b109fa008426a8b308043016c10c809b009201341d2802100ce0004001806900d628e456780d1166a0ea45998373071a0f8c0da86510ca6195431a867f0c3e024408781c981ce040a087c1b7166e012c0268a6d02d22cac087839f03730e940db8b370136264425984830b360c440798154821f06dc59b809b00960e9414e829f164a171c17b84b3057211dc245810f154d068e163859a8043016c10c8049009a00841f1808f0c3e188c32a86b5036a068c0028007034a2c440dc84df089e2cd466e8573085906e60db8b3701360e944c881b9095e2a9c24281d280430e941c68373166600841d48a3901a22cd2010c3a5071a0ddc1b78021003e016c041825d036e2cdc04d8991014203740e48aa701f2069458884f103a712dc28b859b05a2074a07cc219036e2cdc04d804b0092011c022804d074a06d432886530caa182433f861f0116040c53680f909e612dc1cfc5bb0b8e0b9459242e38116072e0da86570c41072610c804d039206d4328809b008e01141d2838d003e0dbc081860901c229b20e4c25d0106028406e805b036e2cdc0d18005000e069458884f1037306dc59b809b009601341d284af096e11dc2dd85c70a2e33ac59281d30cfa0ae417141b7876a0eac59a8b330392034451c81b7082a06e20e4c457154e0ec459883ab1666010c1da8b3507722ce404d83a513221b740f681f103ee07d45888b09164a2c5c0d282bf03920f8c1fe83f113ba08640e58a39082e01e603c854483970124026823d00d2196c0e341c986e6072a0dcc3b916720ec459883ab16660dcc1d284f916120ed459a804d073e06e4280850b01ae036c58889dd162e069411e81c888af0e941da8b3507562ccc1d88b3106e6115a0e4c219039219640da465b811e187432d4457882a12441ce409b81362cdc1d88b3107562ccc1da8b3507722ce402c83a5082a0dcc1fd81b8839710540dcc39f0a2a115a0dbc3b116620ed4674407980f202ba04dc04d026a04fc09d8aa7164a29b40dc809b166a0ea41d783b716662cc459c83a10a16140458882bf09f22c2414f81a5036e072c32cc6590ca1026e04d8b8d037201641d28ce709e209e4676c52108b933ae0258047008a18d4304810f034a0ae40e98b1099cf105459983a719cd30ce28b83a0971b10541d6422b8a8a08ac27e44a78bde17dc4a043998bee202a04dc1b9074a0e6459a809b16620ecc1d38b3916660e8c2538059171a13c422d4b8d889a146413c44a780b22e3204dc1b907322cd409d8a6d027e2c9402c83a518660eb425384570aca15d427c8b1716120a7c04d44a7837233a41ccc3a507520ebc5998c33166106e609d8a6d027e01641d284a703720e6422a8b3507520ebc5998b310cdb0dcc1c641b98cda2cc40dc8ce987f62cd20dcc3a90371339e1fd8b3099c717f44ab4ce1921a241c2fb8910873333941cc8b3519c62c2427c8ce087330e941d483af07322cca672c3a516720eb41d9839987320e345984ce3874a11742b28b25053e15d458b809b19c32cc4336c3a70373121c599409b874a0e3400d81b9042e086404d89dc8373012402681b90cda099266fc069015113561d38b33075e2cd420a83b1166e121c2798bc509a933761d2840507520ed45998b3706e6121c1ce4bd780de033405746dd80661b72271c3b509c603245eb4cdb850a1c625edc0bd01762c7244cc06d014d10ce06480bf146510b6216804908652256067824f17b61c32165c2cb02310eee1dd88990b4e25ea1ddc59f0b4222521d0c3bb0741336619487c099af335c19183250f75335e41b832f0f91335619987ba8d170d441018b790d160c0a669c5f3129d32962ee8ca499a304ec084431b84120c6a667c40708fd05c60448170999b326c4a74cb5852632d2665c49701fa11842394cc981a6027a663c35b198b15842f54cc382fe28e2660c0fd054132fe1408c60830f061c4994cbd866a304a65dc46118dd304e2d18c1299730a4c1af83188837106c2494cb780b209ea65ac35d041a0c7a659c3d107d932c607e8474995f12c431f4cad81ea11ac00d814c99430cec5ba4c8f85020b0a62ac14f159d30ae1018b5493270d945e24187830e25444c98c8f0da21b5c5d9869d0cea190c5e0871f194213ac26187db11f6051465188d11236118c62a892908c630ac4a6859f093211cc5ba80fd19530ce44434c2b88c630ac65488b49857175461588871957) (q (ReplayFast.packedGroup 6 0x337e5d18cba99bb154434141c98272072266cc15f15953356104828d066e0c72621c3371885334e23183d3097d2a162a58a849977118c65bc3d1097d32060398098846b08d4038823898fb035404f42f983e60be2342c35d0d0930460f88c1107192eb600d8bac98df2e8c25f4c2f804205325ddc05d17790df61be846a84ab09545dd825a984b0a64449831e984707c4019859b17561512608c1f100c60f140e084fc83e313fc0f881c08e131b94284454187a215043418bc10da61c22227cbb309791126227844881cf224c07345758bae15d218bc209062d09061208bee9127006400e814c86e7097c0fd8373043d223e44983d1111d303e14183251899026e1e5809a8357149c0d54bf58bba31f2271c12f09c52d5e2d58b5697b716e463745358ba614d2109c5dd04252f360218c0e8e4b0f44392419581c606525e5c5b919752e1e1428b868c9b02fc32640918756024207cc12501f12e462fc8cd286470c8c66c433186623352328c41917c5024e1ee809289e313c432843878ab60e1a5c6c0bf17b510ce0658432859704cc16546ed823e1bb21a5c5d70695092e037824a8397079c0e54b8783fe0d3c17f46f185221bc25b8c33d16e92da628a837907f613ea59ccbc706092cc622c85ea94730f2c25b46d583e61b524fac1390005266e06b809e8e9b083c608474984a21512382c0db04f918be0fa862e80fb01fc03e85448deb04ec00146f1851e008a36ec5dd1799102629f85390d5a1b94204856d0a091ad6147829107bd1aa61118695819e1c32121c55704851a161498c208cff0c94180465b80e22e02049c0930c33082c04041b58c321b2c2514007800e06d20e3c3710cb506960d281c68c5b002404c43bf877e0192250c62d094119f6277819c8b9f035c2e7429f85720d9207ac29f05c9008607a80208cdf005c5c0466d82ba023232fc401013112ce09f85c7079612ca046c06b0119196e1d48394832b04840b981950219029e03480b9014d196629085788cab01bc0668098858b0b142cd46538e9a1d24032407583ee0bea006c00d00220192005c00b001e0192039c07300ea1512328c3c7026a122425743b783ce0eda326c407014d0b860bf8898822b03bc08a424b819a2e02111c24b0a89086e10d85330445013e027868505c103c624780f1022918ce09d8102873b107c1ce463180ba2da220ac0c7082918be06d8b708c471bd44d4815b136108d611a823901aa0262310c8cd069e22c230bc0cd00de02b2045c06b011504c609880e5020518260a388d28b9f0ffc04c4585801e014404c45758d061a3c182451f80c2018c17d450b826e0422280c6410d21135609880e5020912d65b386728917005c04c44859902203a241cc4f060911f65c4847288af051c222c465097510ee138857c885b1c6c5ae8300809b035c02644158c2e1932130cc2504c10ff6134857887eb07dc17843f18dae2f0418043bd87a612f21dcc0db08b50ede0d381c0875b1444617850c83e313fc0f884fa87170e2c27f43a581aa036c201437b97de2fa41d181e906f50e8e28c8576873f11342bb438789ee1c121c1c56d08110dee06d8272862f0a4c18b43798a2a15da1b9c6a90cbd0dbe34186f086230a0435942f798461732171c6ad08110b462c385810b0a19ec35f82c308fa0b3e16e84950b990b1e2ed81ed8516166a0e9c1b109fd072e0d381ce837306fc11a41b78bba2e420d9c0ef026a04544cd8485059e166a0d5c52917ea019208bc3790a89043e08b80ef81e203bc2cd410180de03345c0809917ae02b407fc3d9192103e623780e1020103ce1fc854481cf0a64108831c813712dc02f85110a5502462378371070d019e06d845c809b0ffc22e404b80be32da024c1f50b9d011e1e083a2808b1a54319402f81a63002016c06304f500261fa8544800b0784014803702461862000c1b7166e13ac0008b17000a036c59a83a9166606dc59b809b074a121c257400580022c5c0028b3107660e9c1d78b3916662cd42ba83bd000a074c598400580022c5c04d8033000a2cd41d483b716662ce40fa8b86800b06dc59b809b074a13cc1fd84af096e117422a852119c900060db8b3701360e9400089dd000a002459983a9074e2cd459880d707fa13cc67684b6801306dc59b8487001206dc59b809b074a12bc1d0810f1661002600089dd000a00b40db8b3701360e9400484b31866147c5988b87075e035c59a4005874a2ce41d683b707662cd459883fd0cd900060db8b3701360e940008b39075a0edc1d98b3516620dcc1c68487095e10ec1ce400180022c2400284f9166100160db8b3700022c240f8809b00620e9c5998b87075e2cd40688a39008a171c59285bb074a012c024804d132200142cd81ab005e145c02386270c561a0433782e504c20a7410b81c0808f06dc59b8049074a337c2028487074501161d38b33036e2cdc04d83a5001212ca017c23b047a2c4428581d0804303cc2cd4009836e121c59b4005808616641bd8483181e0e7428b84450969000e07481028003026c0008a6d000607245674003843201340338021000229b400181ed16220694048829d0366195c017800516620ebc59a8049008e0114035808f0706002406f80f88123026c084402f80ce0864010800114da000c0f68b11034a01340e5400580ce0864010800114da) (ReplayFast.packedGroup 6 0x150233bc29d0ced19e633c8b7110f919e61908915107a2e1c34884c30fa22ecc478814716ed170e0a38cb685830b04190859f0bde0d3c2d68285094e24dc23186c70e36116448787df18ea15fe266892c86df10b440942c18582167c1a785ad050a17dc2fa81b71266130c3ed8cf311f50b061908679067a170c2cf85ad0afe0a145f084c317d6097416087d50f761f3423181ff07a215441b785150fb10b061a7828505822104679883885830a142eb8b8705821a3434888f51766118c0a38cf48b8719e419e83210afe16b42618cf70b862e1c347869117662e842af8d3911ea34a416084f704ba34bc4984ba191de33f448246798afe16ec15c82f30bb20c841a785e7050a0bf433b867917d609a4112836716062e8416f89951a861a3462b86eb0f7e051c4304d438b3e16b414285d70cea1bf416184630fa92e8644087c110a621e40a38203167119e61a785ad0cf233dc16186730e2e2d9c5d08cff8a7217aa67bc7d51a721f3a33cc8811a7221ea33bc2fd067d170e4208d39107515fe2fb803288b3157c2f542c38b3e0a146a142c183fe0b0469d416d82da1a42160c61319cd0a86226857e836f06dc458803388b20d242cf85ad19ee33fc01983611016218c6a3832106721f5c44182df050203f415086770ce61ab437286790b860b0c160893b0216070c492851109a60e3c483892f1a93028c643403399fe33dc2cf89430ba624bc23185f5127a32ac44182df0502351c19087d701fa0a84339803309ee131c5b4893a9a8f2dd467fccf708b20d244a084a712860d8440588630bf624f44978cff124a309c3eb4c8f85be323a67fc4d3120e2fcc2b180a30da62e7433486ad0dca108c643857d0aee0e3c12e8513048a141c0e185111275309e23185ad0932309a67bc5ad08b20d242cf88cd0bae0a146a383210fae24bc231814719da33dc67f4d4796ea233422c83490b3e25043eb832d03a2118c4974d45894e250a63dcced19ee31ea69fc59f1a7d208e0a388229a870b7c6a0c0fd064a0a8262dc5ad0932316a5b6c2850baa2db2691ccbd028a348c385457b8b3e15ea69fc2df05020ccc6604493896e124a69ec34d181d34ee1948b869a730d3c68b4d2b81fa1acc6954d2d887a15da384c0ef02351b0638486c08b8716b40e285070b860b02677c32d0e3131ee0a385e5989e0c1a22cccef08b206dc458859f125e118c655888305be0a043eb80fd18f619cc15083210bc931ee2ea84b118f600ca695c6730541309e08581450d9a309c25d4d298bae07fc66ec3cf19b9345e2af85eb0e362ec45f94cef919a06dc45885ad0b3e202c4978c23869a0a142eb846316db052416984bf0f0714fc29d8b6d0e051166694894085a70d34142814919d906de49787d705a6118c46681b706920d7469688631016250c2b081450b5211642f541b7925e1f5c231859f036e249424c8783110603f423986b70962322c0a2880a8f070b4c4668cab1a5506de69587830f0a0b4c46681b719de0a4c2ec8213063e309461141b7867206da2cac6fd176614ec25f42d385a624bc23185d50fae220c0a380fd064a165425d42d39a5624bc23187d7028e0b4c1a48b7516e20c8442181ff1a2d0b4e49784631a562f144a185a90fae051c5ba8b710642210c0ff880b06aa1a4c29b82d29a2f345c1814d3789a6241a674c32903fe152c6744d358bea250a216c55f02860d5421685ea8a03050c5b2850102dd34ce60c8cc688b3116425d4d318e3e331a5c4c473171212e21b7c5d309ee15641b74d2b9a562502697c5150af134ae2f78d291a56250c696c35f119934ae2f7894306921be4431892f1016080c0a48c8b0dae2f04181832d0fad341e1e98d069a5317bc5e289429a4f118c07e859f0506051c1928595097e14fc29d8b6d0609102e211840a9a4b1a1407f83468a13156428445958506167c36886d717661a7433a8bc108e60a8418285bd0a7a1652691c4b1191530ae1a88c2a9a43166c680c2951a01347e4cd8c7d0af934761428bcb08c21af636386bc9a370aa42cd4d19962e2ad40bc8a449a2f2f1c25d46c78bae2d743634d1588b22e6a047c0690172023a685c5db0c2100b602e802c896b12d4607468b82861a2a684cd0b063d1b1e68486c69a2710f4688c3d90805343e0a48cba99df0cec18b4c2182862b320aac07d02a91b860b489c486230d8461040338b5a0c42018c033006213fa28fc51f0dc115ee2308cee843b15ec10e84fc9a1b01cc04e4719850a168c38c4d0b84120d1a674cce9060933c62d185d108c233c2684c53d0b220bfa38cc4610e31333e08585b9199e062a683c5630d051c662dc871899b70104021851083a316b466d41a7834e074223ac027005611d234dc6b10d360e22678c4f719e1122e02c848a9a0b03a408344e3879e138a681cbc70605340614b802299ff12fc29f830298db11846364cfd828e32ea241c4b116ce120a67dc017020533e6321816a995f32ec657816e96732ce465d4cf78d1a33d625f853b0df933ce231814719da32ea678c5b50df9337e23185570406175c2a48cbb19be16242c88cec99df12642394ced8bae1b4436b86fd178214f41834ceb82920b4a357c3930d5e0e1a66fc3d119bd08e62a18238878b0ddc1e2838c82ab00840aa4ce98b221a0a4b1c5ad12c5339e0448551043d339602f805904e5)))) (q (q (ReplayFast.packedGroup 6 0x2df62318c3c8d83080c62f8be516a90fbe10186c087d30fbc29883e893e30cac2a781ff0d221c540a385e30b0e0c1214cc29904220c7a04bc073012d1b8e4f8815916491aae2588717097a12ec29b858b0bd518562ad8ba68707169c07e82a2856f15345b141c9866e335414682b70392306a17ac55b072613dc30a82f50dc61aac1c183868ff7037c45d47f38ff600cc3f946e98dd2143a5b7cb6f11692dde464803311592dbe01988d096d706443ea4b5d899e24b2359c5d70d652ce62c984ba966311940a484be93171344480494b929612fa359c14907a61acc34786d3192e164c25f464582920f4c5bc864517622d7425f859316dd252e36b86490315227e190868485fb028c17e8bf2913b07ec0a183290d811e4e1f985768f230cb43f0472386a22efa22ac5770af2036c22a46a38d461c8a3c7c359115d1c662f788128c9f032432784368dfb12740db46df8d0a22e2360c35106051af613484b48d67080c68346b1982e2fca357cced097d1a961968b7c8b5b16e461145958d8211fa297c5f1129914162da86ae886b10d439344ad8bfe24fa23ecb5d0c1e324c18142fd8da61ab46434039807600e417e444d891209e2221cbf3086b2f2462c43b796621b7a1cdc5210cb2301c29185771786172a11ac55101121c9210ecbf301fa118c23e4201867e2dd20fec1ad05ad0296052889c83d307a40d68247039d02961cd889e80d301a405241d1845e0eda0dcc0ef0225037e0dc80df0b2906e6490859f0fc2037c4ab81b911ae17742d685bb05720c8419c82f3095a223414080fd198219cc49c85d508c61acc682898a837b01f40a640df8fc207442ce81b911ae14bc22688ff0a9a037c4a581bd10960cd42f187130d4e1984044851509f613f41c081b116d5037e226852f0372235c06f884b037b0cdc66a8209037e08d206fc44d11fe153435284df0372235c297859d0f2a1e443c9878f0b5a0cd42f187130d4e198437286bd1222110c10e886d041a02242b285dd0a120f341f683eb07020ebc27f84fb036206f4289821b16b631fc0658539040207f406f84350a0a1ac41b8860a8d7b113447f8335124216742a685e30e1612c45f989388ba311945cd444d889a16740dc88d70ba21a9210ec1fb0a0e144c10e45d190960cd42a7839f0ba214241ec89391222178c38584b117e624822e8c84b066a153c43685e30e26144c37285070a2a252a226c6a5089a14bc0dc88d70572310c2be826906d914be2d684ad0b3a223449c828112420ccc2e88cc108c619cc33a86b30e2214bc5b146a58bfa250a0dcc03303722482341c6a5096212f2308c3d10d0514262ee8610876717640f6438987660e221a5c21118490bf62d7850883a317ec4a84033806607442fe81b7037224e43ea832d099e248c6428718806716b42cf81d1184600cc14287b510020cb435e41d18066131c1a582fd03a220242678bdb12450d2e1a582fd064a0ca449b888116e221021a5c7d505fb167c2d682850bae118c1a582fd028e2f9c64542fd8b5a0bf21a5c32103a216b4142834b16ea1f7a338c6d90ce11af623186478bae051c67e8c29167107463238033037216b4142893912ae23fc0e8888d16e21f840a38b771095191e0dc83210b2b2dd44ab44ad85be2232161c60112a100ce0198595058612b43ea4595901212b62eb80330b5a349c17ec59f18461ed2161c34d058507462eb8d270fc100ce0e8803311010746019859f0b5a308c3f6403383a200cc5d086fd0b2a17f424e819d05fa17f42cf85ad050a24dc491880916ea118435e42fd85fa134c4828937029e20245ba834d0322050c1908ad7170e121c3488ad3095a191c274840703112e863ea86fd8b2a167c2d6828508c62d2c3da834b990a0d2a2cac1d1006617f42ca41d18dfa074460c44b5889a15f20e8c4b50b3e133c3ea892310120cb4230834d03a112d62d6859f08c62d2c2fd84cf096a201c22684d1174130660dc89390b3e06e42d684631696205237ec4c3126e167c2d684631696204a29ec6d10dae1bf45e0853d06092f9e36886d70dfa2f0429e86c28b2b06e449c84630b3e06e42d682850bae255c3f08b7116ea051c425832103fe1b0c34685950d212f6e1a6859f0b5a347235ec34d17b60c8435e4ba188c20a145a5880317e61b446788379101912d64078b4b1265017602e8c48858712d41614b87850a0d346264b7783fe2ce25b6c88710a6097c4184b4b869a2db233fc28517cd17965ae8bb10bc919e60a3867e8cef11341bc436f8bae07fc2a586828697051c5a542c18bb232420dcc36f0bde24dc2fb8941069e16b433c81b917822654390892d099a19da0dcc36f0bde19e43ef85f5129e0b041a782851a760c1c1a58c57109207e4435832504d206e44454b4b8bae167c2318c7a8d8f30642f5457f9a2a11621b7cb7505830b0425385ef05820c841a786c706de17bc16085ad126e0d3c3ef81470afe26565e087210d222ecc23285eb0a6e12fa363cc570cf324dc0a387de86df17bc16085ad050a0c84487836f0fbd19de22c890e86cf09a45f542c18bee0b041b3891687cf317418043678bea17641608321069e179c2d685bb050a175c17e82b90cf20a7416f82f30cee1f4448a891b028e0c045e0872108b224042218beb04d20894118836710ba2c0c4f889951696158410188f107ce) (q (ReplayFast.packedGroup 6 0x3382304c3d90a11103e2f9851b0e3e17dc5d084df119e2354207845588aa131a207c4c7081e234a052c405014a228a17fc6090c7e17e426f851b08c61a4435b857f0b1a23441908c5305fd1ade46f81470fc518fe26f85f908c6239c26446098a361c7c2fb8ba109be18fc26384c908aa1aac207860888ab176435584550c1318243ee46ab919e051c3ec463f89be1c7c2648339098e17dc5d08b69121222144a387d90b4e087424a8c068a37137c264871f1a061aac35b8d410a36309426f84c70bba17e419c863f1a5e2c0c1878b690f121f6c4438213193624a2697cd0308c6350428d85f911ce340c6a0851b09be131c38f8c2516d218fe19c83210e3e17e45d089450c7e2424670c33b0bba0f6421e8d2d0d1207d413980cf1a5e1084581830f0919309626f84c70bba0834581819f06422e8426f84c90672242431fc6ab0c7e118c5d0857f0b02221461287d8833f137c26385dd033e115410685dd08c617e426f84c911ce302658184c691cf0ce44858887186e15fa0cfc20d0bba118c2fb84df0bce067c263857f160633820cfc4c90bce16cc2d8819f080a083469d88b7098e0f740e6835d04a9067e67088b7033e24aa451c8a3033e239a052c5191812029228dc5f311aa1c7c5d088cf0bee137c2fc8d45098e234c5d088cf11a2103e28d840e9a8b137c26388d30bb2137c46884558a322fbc28d8c0917d234b422a81e90a89350e2c682a2974315645d04d4188c61c7c34886730642340e26f8cff96ea1322339c3f10606163467f42cf8d6e19cc2d380fd19960b3c23941e79a06334a0d3c1e7034d34ee2ec85449a7311ac1d9440f8bb22dd4207837a9a5f0f641d280cf07421082308c5d50c210dfe1ed837e9a5714842bb4d29894a301a1dfc029004e0efa611c5130a091aee2a88cb288eb00940158cb30d7611d22dbc5b718452f862908be09a4f0cb41f7447588c611d21dfc69d0cea11d42c982a2806300c41df4d21806234821cdc031073534060188d00889300c422446b580621ad2378c0310de12fd60188bf4969f00c45a742138062084a5d5c03117552fee0188bfa87bf00c41ef4baf80622eba011c03100450196018806499c717740a74c8780a60662384c5970e112df60928479080e10ba352c1470d490dce2ab837283c717545be400783c6001a360c3510d8119161a88644876f16c41db4c238b46308a391c5a30e4531b61ad8ce28a9f153c643455b8b3e31b2282c55b0a090b0e2fb82c29997169c6654395874e0e52076c35d01d901a605c806899d3175c67443738a960dca280c3290a01332e1418d409983169c66049638baa349a2d0c5a112c5074615881d0882b079420a433186620cd4199883098a30cb45c34c37806216cc45a82930b6224a42c585dd0f122e441098c3707a60f444858b0311f530de40784b90dae190c5ba832118a230da64dc5a7199530de3ed8485186e246a629c1ff0406211443389331936253c62986d717822dd4190833b11a21b3c4074c538bb2314c47d80ff12162fcc48d4c5387a212f43ed8145101d0fbe0a183ee837310742a241a38912314a099c13301e2068c0dc411789822fbc1a08be90a3607a408b451d8a3a15e203cc41300f10cc619887c08c1b009405c860c9a3b01c40a6408d8182023236ac027004a26aa317c03100ca1b540fa85ca81b700c406d862f0daa172a68ac52109f92f2662c8bc919a5146e225851b0aed34264e28d07937605e44cf467f83f60ca467386130cfd320e2ff8c82938f05f40c28aa08f27058c0ab89c68dff052423283f08c2b071430a45418baa1502279c3530dd62f0439086fe88ab1e4c22a440f8a322fa426083a3044a17242a284f3081e0fcc22a4c1781fa15ea358c5a30d6115362d1854d182e1c9a67dc7170ce503b665a8293033e07340764cf794e227840ae8ad699eb0b0419f4cc3959e330c5534a6b88c60a140a483f187e212ea52dc5ad02160b424d8c9b114d6056452d4cf395ae11bc52a4cf181fa29521c4c041007a150c12d4007800e0e22676c86d19c70d5442b46398c72064a649c5d90bba0d0a5e7c2271881127e44585ef11110c1e2d98285060d0e561b88394832b05640ca408d82b20232217c3b5085e2f3c24f423d89c224fa0d2c1df047a0692643c32b0bc5306667d8b80834310f426d413797223062069c13701a6068263fc49f0dfa128a63dc3ff133521462a9855910a113d609e84f497cb04e45f24c5d92a231744a14c7583e61c123fdc7fb12a91e4646b879112ad31960058b8098bb17fc4ab4bbf8c022efa62bc05d189b0f1c22d497792ee24fa624c95712a217ec4aa452f8bde14ba4bbc1b712ed311e2fb8c3c894f129c6a2893e894f129c4a985f312a9129e2538ce2987b06dc48b4c2987a20f4c4774c2581fa0874272816a9837218412f8840983324f42f8894097cf342418c4be5855e0bc2377c043007a0f643774a85950a1b4a286c393119d130628c850c881709a4260857d0142102a5edc8d111aa17ec46946e98a2e1ba25e1c11f02422952072c0e518c90efe02183be977f17e44aa44938226124a0b6c329011205b45d84679850619e25d8c329188d091637d8614847f091429c823e932b175423185a71a5517962a783350bc50c1e23289950bca0c1c38d8cfe974f16c42f546158b6a18525d0c5af0bd5) (ReplayFast.packedGroup 6 0x1b8452a4ae38f26295a4e4c9c902c62962541c7f7065a204a528c7f7032223324dcc15702b226e24fec7dd0f820b7c3e243e1864a0ccc46a412d825a0f82113c2270a89277e541815715ed08a652889fc81bb08a42a240b582ba277a005c0dd001501ee03d80b493d30d545ec49a390b6097c41d40cb9346032a01dc03b13d127f64fe8a4f024629a255acae302ee05cc55a4ae395c605ec54649a3818e268a065c9a30196030c4ef4315862a166a291c7eb04be1fa20c1c52303052a560c08acc944f289c0bc8a949693031c0648b488867031c21941839986060c50e81851511301605e843294a3049c5284b0783be079458340bd819602f25c6c0b708ba268a55dc3091669282601b8a08941711945a549ff963a2b940b98ab6905b20b44ff4a09806a282a500ca9b02f62bf2413c4ad104d27f60948127023e2a8a416c82d02ea05cc4fe482d949e05fc50045238306148c0be817b14111d263a48364904f20b4300882693df15b455d49a593de15b44f649a39346030406489ec9347275c0628b1c9343268c51980b913ad02ee05d89a5018a02fc4d049a593be02e451f40bb8182032405d89a494a304b40908a50819b00f4066806488672e342198a4696432c742b68b2094fb29f42b68a78975f1fdc1a788149347030405d89a2974f1e342f88794949b2934256c5fb09592a762b28a9c972b07fc3834b678fd6218442f88650a0a216a4fdc9fb0f092d56423825f10d12a76624852f0bea254a3a7c75d04be1d3a529c80b0bfe204a09bc565026e3172526c9410c02254a095c127025527fe4ff8a5502f2293205ec0bd147d28be2958cdb00c928965158a1182f22a624fdc5ff0f1927a601a8a1493b702f406189a0936317ec423412b8256047c557412f824204bc52949479086097c43147178ae627ea389c573150d1c26247870881eb078407a47118526084a311c52d02ce188a373c089196519de1e88cea8c7f15bc54e454d8ade28ba29fca37159a05fc552453182be05844d5452d93b626c2291ca93159e05e451241838a46060c0bb81811415148e661817502e6284228cc7c90f6a05243ea447b8fda220c0c887c088e30b9c373444993d229d40ae8ade878b0f142cd43e787a605241f3431788ca11ec2e84307829212c45b38c4f16a90a862d38cb084832ebc5c5423782920c1a052c5ef0b46153411b85f3014a1b4c5d986690e2a1c7c2f18c13174214cc2968ba7048218fc4a389271a5224ea120c5f10be6177c2f382410a5e04dc49484a5187d090612088fd11ee34a44794241848219dc25342418a3209041cf831707fa218a052c2370be2118c2f785a317e6322c25c81410292051429f85310a6e178c389870b0cd21c5c5d08ba716e60a84485890d1212090405242a18bbe1f4c3ec84cd0bce129c6028136814b0a8405288b7115222b460288b2854321a442d885f180a2192052ccb5119e0294462423786b60d541ac854d0bde177c2f38237094e14bc46988b710d223f465a8141096a2e541348846846f17c42f9835b06aa0d642a682a108e222d449e88fb10ce1e244688929194a32d41068bdf094a148c0a085250b9a2e541758bfb108a112404a8267112608dc5d584f9080511c623b85f106b60d541ac82a1116a219c468837d994a32d42ee802106fa1422150c5f30a9a168c2318bdd1a2a14841c082a1062e304c388869d08e212542e4431790720e7c42142a186b60d641a483fd18da21644318855054208bc18b4c2584d215f25cacc8b172a304a0e0c12508f2128a0d4c1a9038104f609e84ae943f287c564817915192ed6212823496f3303c5af8ba696d311842dc8c66969b29745678163139910262328bb50da61a9c3308b4c85eb102417a4b4d8112152c3928cb30ae60e04593c1d304352c060a383f090472bfc2738ad68ffb05740ac8a6c8f6f23ac3db88230ff923ae58087cb028a23aa580c14302921f9a574cae9165213845934ae989ce13945a649e587b2108216cc03f00820b624a2c0890a9607fc1e88cfd028e15a636986d70d4e19845e083eb19ce15a46744483832232340a28cf90dad113e1418463028e120c1674415825a105217bccd105ed0bfe0a38325089e0bfa473c28507e120960c388248cff097c33f4703850a07fc38146138c261b0a46fcbb31915228e45185730ade2c02451cae50ada2ba2209c329082500ae0158029004a27920cfc147033d018e031805f095d104e0ff85510a81094612884130a8908762d3821c8fc70b9c2e546b7884a10d21aec05905e1096e19780fd04ab022465741cd8baa31ba076c20d06ba073465a80ed04aa01dc12d46ab8a2a13ea316c0730c5919ce09283ab08f231fa335c8fb04be216231fc5f11289067e61d819e8ac315ec5bc81651855115636986d7178233a2207c35319890bfe0a3840e833f0bfc22a851b033e1c7c5d089188a3714645f483a319b6172c2e483c7027e036a22ac19f08a913160a38bb088ab17e448d440f8e3e1a4418085930ce50bfe0cf85f71239067e681871f09be0bfc20784c90bf211544688ba10bf225140cf8867186e331222acca911a1103e17f851b0bf2051c3ed42ff85fe17cc28d871f0bee2e8433584df0bce18fc207856108aa131421e89490746129a2b0c1470f7e1aac3ee82030ac2090231fc2ff09be131c264860916d2))) (q (ReplayFast.packedGroup 6 0x22c0318aa1159208541848518811715cc55680b515aa060455d851880ef09fc1908077156a27fc03183490612139c3f287cb0fce23ac4d040778ace15cc05a87d50fa21f5c2fc87e109a62e743e74069800e1494034840109fe08cc26485d9186e2e3a037c42b101501a6003852509560f2c00584c90bb21bd41ff87b4809b05244d0400b805e01dc005402f99c630ba009cd1b1495001e0098565000e15c2009c489027a01a4017804d000e01740378012809b2c841d5817902f6338c0808c4b009901be51384c8802704f4590812108ee1c4c37686350c96209c14781530866004c0c940698e2e1204003805d1802032c4f4808c800f06742448006809b29145234007832a1d0c254856508ee001c590806f009a01a42b780c880d327445fe404d8aca2c84026806913ae2b2453386ed0c6e18ec30e86290d42022c05b84f1171a31341fd8405082e2c641ca8b1a811719b41f1845d08a6034420282e1146501a6034856f15b101a606380c3011601a2063c56f13c5022e2b789e302ba29ca034c5650ade278c53986ed0c6e18ec30e86290cda022c1f1825f08ba01a40688a4280df2ac42b78aa0800f1d0c2b2800700de0324063817302f227442a640c78aca032431f81750ade031a064c9d1143d031e4e88a1a80df1d0c2b284a9000e013431c400788ee04f4009871307561bb431e86370cae1a6407080b7018e03245a480cb08661954125806f0cbe2e0c1f18217168e001c14d40e1827a11dc1d580e08e8728ec66846398f6a018c3a186390ade26e23a1c16302b215bc53246398ade2752215c5f9102904f64f7813c832b12044f440e181c2049c0ca408d964211dc1d588a302b2023409e812101c6065631c810c811b27bc090819501c60434215808c80731d2c01c874293a310644e84a0d987a24fa40dc5650ae3315c2698976875712242b841d5927e06dc40d41cb83aa072a11bc34f046d03d609480f483830eac0e0419581820652381c34d0e050efe2d383be8c1b00d430640bd818e02f2097c127025d036e1e380da8ccf0d5c33349c79a32271c506817b146527a644c814e917727a445d4a3f99da31b41a888d6826f134c09b4a278276334419e8c1893b7176437a408d97a602324bbcbbf127e311c4bb49d181a2313244cc5dd18d1196e4ee82191611054e2ec802100e2196c19d81528c2f2c1c58281e116250a3e5eb86170caa092c1ec82c08397072c0eb828f0565029e44c80a7138927263f085f90fad26d61e58b60837706ec27f470d84a21c3231fc63f1519268623183f08db7058c68344f193b62682274c9c902b2055c4d743ff816a15cc03140b5816a29844e88ad4816b02d44e88159136902d605a8a6e860f2edc13a41fd86520cb442441a98352151209fc91f0bf6247209eca7d156d00c62758031178a312c67f403189d6289c01883ff0bb600c41e384af027615943188c4d083213c45e28a2707b204f4211849519fe0c8409f8bb70df203fc19f854507f607e427f8d1b08be07f418387d50f921c1c3e24307869228fc45888af1136064427483070db528fe4168a3f0322055c52888e7125d28fe4de8aa9021605fc46488e7124507f61a487b510121fdc3f78285160104fe1e384af0aca18c46268bc5027e28fc5e283d90bb613242a2833d067207f44c9801b002e34e251fc3d90bb615141fd830b067e269606e84fe89671ed43f688051012113c3fb42cb845a151214dcb450ada2d0a031c79317e100c63188063144e0a6c09f8031059628fc1e1c9e509ad0b2e14d813f095e0f0c5138d1109ad0a6e1658631144e176c14d84d700e603fc5c0429b944e09e431882cb178a2edc2e584d718760f6414d42cb8c62300403185db0aca09ec4d284b3059615c437a80130f6926963188a270bb630144d28b7507f2285e0398a170a892696602861700c61594318827b18022f144d285db036530163188279144e176c2e584d707b21c3414dc40318661082009cb211146004c0ab829a947f176c0804a17845a2e024edc0c713b510ce2198c04942328fc50b81751421285e5158173142d2ff65218ad902fe2ac2561c5cb058a2ff2543c10b1531093e1278b5894f329e43ee42cb85962f122b8cb21114605cc2b889ef8ae627ba2b8cb2113fe15bc2b849a5944a294a38bc9a50ade1c5a53ec56f15851c4e53e856f0e2529e62fd87de9497037461c4a3b855e172a513c4eb098d284e51d8a2702ea05cc5094a25943e292c53c8a87144918be01e862e987f08c463e4c3b8bb6107438686f90e9111761e3845c968309f4160827a8ae315c44514a4b8ae6287a523ca470ade292a522c57314892a1e0ba81730ae6285a53cc573147d287e50f8a7902ea05cc5064a79946605fc550462f819e18ba51fcaad147e05fc56a457182e62b0a14dca7d0ae21c4a009c8a3164229e40ab856f150d0036032800d00260a6c2cd4a7995ca29e40ab8b1c96432d045904c37855230e24d6cb35155a060456a4215962e0604564416982d208544d6816714ed05a658a89d702d2299a4f5c87710fa21d40198888842b058c0b289ea83fb0d9410a829503f902061ee808095c7053c296479395c61e4c0ac89ac93a3055c0b189d098270c341a24bd98f76097c3df46e18bb630ba311c8110bf6204a298c05700a612ba01dc037007514b6311852d0a62) (q (ReplayFast.packedGroup 6 0x18f616f88b08c7324fc0db88708c6f23f416f88a68c6b2bac53f8157164514a650181571445128e1da84a286bb03545e780f2844f016c1ae40738bb614b41fc840100e6173c2bb857d0a520e9411382728ba31194580400d801a236216cc05500a60bec16c400d92b6003443742e387a6174418b86d309c20b8a1d4c3a9086118be47880891079094e66b825310ed188660d89328c3b0f642ec8b7517da1a221f0c3e110ee0cb444545c18b82255a30bc8fb0bea23f2309c46508c6244a306c87d123a0b7c45545fd920a109447a45d784be217229ec53d12390dce04483d106e50cd619a88468b97220445782df12691706199888c8b4b24cc2b8c5fb12690bd61c982f48adf22345b185698a8e25422a6c91316ee24aa2a0c8bf12d600cc4bf44f5915e13d448a43db8a9607fc0a383db07a202242b4453d8bea246a209c3d108260ca4229452b86522102292c25f10bd13f62a5825f03f6087a27ac0331269127624e8ce689d311cc25bc5bd19950f7619282830b4e0f72227c325089d12ce1948944895721fc5b8883e895317d449a449d8cc62ea224ac54108a7160c229448391e200cc453445d83fe184c67344538b1e16242c883dd097d11462f78934886717bc469442b85ba3302122c5d1038a0912210ca9d129d105e2d185a510f9103e2f88932801b0c9400643e788ca16ac1c98b9b062e1b4c37285c1070d0dee5ba837b19c10f762eb853c87b711942e1415d89d205721e5c0f3013d0f1e49f8d3512790ee60a383b6801b0d4c00686ea86370cec18d43ab865a151c1cac5a30bc50cc64a3893c86571bbc2c24323969a1ff44ee81571365057653489d902ba2b2a187c393062d038e52680e2860f139c52442e1825e04ac53842cd97da026c139426f80c2016422d40498e0a31d4024406d80da26b20c0c26f15ae2cdc0c08aae84e3139413842c3841e02020cacbbf03290a6e1aa88c284ff026c1b5427b8ed2042c3d1427189c22b52036c06d02ee05cc55f406d95f605ec54c406b80da01ac4d3426f95822802136c4e715fd002606b899b18820022135c8190fe6207a133c35506b22292127c24f12261274495425399ae0c8c418424f8936125c48e40e185de0382124c3310fbe2124197888a83fb09240fe8837066a2352124c7c90f760cac3ef424788a2112c0324023840e008a111c6250c1908764a088cd064e220a10ac0630c2e079427440b7887a02dc344419f833e2532109c24f17c615f20f9c8d1028e24ca0f3c0090af9067e5b7891a832b0b0c4a6407981a201e20a9c153102505565478a2102f22b2a0a9c5fd1021038e641894e81931b741a340b78d521082016c02d01921e141cd402d816e00b42ee84c701c62e3c1848135978a136a075c4631711038e2ee8b030dde0c3c10940b7805a02dc19c8007033d02de0168007064202dc19b80e2816f00b409a830702a500b609a825d095612a41908495005a176c0648bc509a60d24127848901d613245c7815504fe02dc5b8826904e206545f687710e02079c39e87a50f3a1b043af41e783ce284402684e70e5a1d84345879e83cf1ca4399873b043a1d0205bc5db016e2e3a0d7c14703cd02de05b8d14819300b426480070642032419e80e28193176c09a8b8f0192131a0d0c1830e7100b60168135095612a431784c70342121c4f284da835709ac1368064832b09bc138806482a72e4462e4135826a176c0ca81531789067e19080e2832b04d42ed832109a606545e28349171e09fc4638805122a0f9c48041958cb204d42ed8007171e09fc46889330642203c642804c8327196c58b415386122e3a09ec5f3102504de1c08bdc826b00b4090c4c70d12136a086c35511a90386176806481b7061c407402d81c2036c0038321005a0ce4071c91b12661f6c49e880f019a221a016c0071236234449987db127a203c1aa802c81c3001c4a840db800e333462e40cd81fa120a033c5790afa11440d5402d88c6067a006cb5f081d002e1408cc0800f003426485d9000e15940058067005a03fc263400b800e003400584a9095618bc24389e5098d02c6227888c801b13242ec80070aca131c0068067005a08bc05884fc801b159400384c909b6131c2ec8b8f090227a427a8489064212a4255862f01920cf419d800d0b9607cc56180da801b18bc0fa80cd04ce1be400640cd81261594190827b00a2033406dc183096503361b28bed07b63402064c5d904ea02dc5e2809b018f0fdc27f40b783de30da058c487090226d4058851107ee091c2a240b183ea13fc2cd822f186d012e6068222805b012c01684b6811b18844a1407787ba02c2033cb5100ba2ef425b400b8aca001c1e383b900ce0f64005808d0bb22fb43828055078e01dc25b409b84921512046cb510582012a03bc4ab01b5002e2b28007078e04dc1dc4007833a001c0058c4b178a25da003c0770aca001c00583cb1472017c2958135149a25dc2ec8bc5171e121c04d81af059a0eb41298a2503aa022e300881080ef002c40d40718dda04340718a548017002c2634069802628f4555817f15a5004e0098a2902f22a5a009c17502e62852005c489000e002c1fd84ff0a4a0fcc26485d90902004c5c7402f82ae1b6a005c0070a4a12ac1e580690992176437a8077144a00bc038800a80ef001c25583cb014203340058b8f00ee) (ReplayFast.packedGroup 6 0xabc269833903ae0a740aa80131422283411e84e7058a04840d64013830600ec08e805900be0fec1f9826f059a00ac009856509e2287c0f28263009e08ec14f404583ae0114038869910221bf440240a78b8a2042038c4c9098e01140ea81db08ee01d419c822503ae2e3c243848105520a9c0ae822901f202ec05a84e7137a2aa4038863b0c52029c2038427000a2c2a07cc28b036e0fcc1248bc50a8a02461078364808b076c23b8075098e0f8c0eb829d105a00bc4de8aa9023e05fc4e280b9040e0a9c5c7848d0d32058c0228a1307f628441388407127e1bf4217404581f20114048420783ae20b401789bd155205fc08f8a09004e060c0ed847700ea131c14e815d049e1a6410385c5016a0fec509846f0762128407c424f83ae2aa44e280b9044a1324263807507c60ce43898b8f090e120414582a902c60d9456282c303c2093c05a8249036d093e20383a884930a2c14883fb08960dfc24980530de1076e263807503b60aac15880e90b360e2c23541db83ae076a116c2bd0b8a0b620edc27903b6283203dc1e7188a01ea112c4c7094e01d426d83d909b20ce40eb8195016e1a240f3869b092209fc0c1828b0731079e20e84190d5215f20edc24f0d31075e03a81d70672053a0ebc1d7012e304c5e241d780ea053c19c84a6835b270c557815915350346068870c824305fc520410f8516043a050c1ad03ad004e50983b1074e004c59e409780ea0cf4264407580ea2dd404b40758242025c03a833b014217742f68bb70012028463d82f3033a076c16f81d515d21c4c40741db84ea061c3898a0d032218045aa86ec8243025c03a833b014217740ca8d0d0972136a04bc313014201d42ee8101012e129c65c812118f6076c26a8cd105e6121411641db8142048463d8249012e0c4c03a84a719720bcc0ce85dd0202076c16f863d0a7e068c5974121814201d42ee820901e6089204bc12101420d1c1188075041217740f380e28013002404b857c8973025c344431b8cde15f2090c0e301420d1c03a85dd01ad028609080a1057f202c045880e857b2cdc57e815913ed0aee15f82bd057626fc5458159153d0afe18d82bf13ce2c440ac8adc814302840c48074814304840ca8bc5062604840ce81950a5a01d41af82f30142057203dc545037201ea090c0750312048224dc70515e106262ee8d04824301d409085ed05e60674189815d05be0674189852d00ea04842f682f302ba2f14050c63d03220bcc03a85dd06920c2418585450b360f3422f87090b9612e40a286d70c920624050841b171e131c1f98484883707ac263412182422dd425342df8fda204416f87ee86372a9c4e0815915250b663718aec8243136c27082d909aa01d42ee84d90b2e3344090841b0a89048625384e105b201d418981210636135424d819d0bba150c354818307331fec1cc8810893732d4672810885b30674189832305b20bcc0ae87fb0c7a126c2fb8359116d0b66189807505b20a4c26c8711063d138603a830b0bba302426d449b8ff618f42fb8810890b06740aa863d0b960514162415582aa121451a817f154512160ba8173141d0c361868bc4862713245ba8075061a0c4c2ee8c09026901fe03f814c80eb132403a820082ef1c5c0bb8a9515490b16138882280eb01d467f4265828e2022116c1531015089607180d79902035c21d40759926341403a42159016067404580c6840f055411e8ad680eb324c03a822d01e6131a063c94d125224f40f9849b104501d603a8c93029e067410380b5098e08542b98063045e031c5f64215833a253409584851236221c0f98cf0840f131c1fd83f3134906de13c84d318ad01d66498075046208b4316857c80eb324c190814f033a131c03a80b50afa15dc12e822517da09a434a8b03010207ac1fb813506ca099434c84e1127e07540db89730c722384360896080eb131c0ce814f0aca0d0c2ef8c93042e0fec21e83f3026a136c26b8079192203742a28bed0c320d942f3857909e2081c1328699042a01d432f82c484cb28e4240848700a60dfc690421580c6057410a85c504ca19c4301417b8a5228da0bcc143159a2a440bc8a2282ef05ec0bb8a908e2f2cac55e817315e508f62e2823c8caf1c5c32b815b02ca295a38bcb1514ee055c570453f832214fa389c007006101de5ac841900ed1c16594815913e50e8668983d9074202da34dc5d909190ebe1d7869b086d128e1da8bd109451bb658f84e116391bae53d84e514cd1b6e19f852c8c6b03f41978cae83b7076c31a46a1894a1732297c5cd005a2dd21e3c889064a234a0cac195078d1086624852f0841038e52680e31279058e4e78a5f02c62b4a34cc69919ed09b627384e513f2056413645978b2e341222ec32908b9147605a84e109ce33da0ebc1cf0a3a075a337c0d506ba320232fc053169d1966084810700b219ba316c0d70c5918f649f863d1105076e32c816519b104be4f68ae502b22c72092c12f024907660ed8b0f03b22c12170c65f110504ae0db8974824b04ac1708125149d1a6634c89b702b2298a34cc16302ae274a32bc6571591196e31f865a80ef344403b84028cc7269c3318a4089f7145c27d466d96562bcc0ab8a808cc7058c503465f864a233232dc9df1659196652c815b14d1195e0af8a668c7f18fc0ad816514c118fe56a815f14dd))))) (q (q (q (ReplayFast.packedGroup 6 0x144c07c8967117a257c28386fb191503e60a284450da61b9445485071211036e5db80da81db1afc5db810b0b720b4423f85e3071e0c8407383ac81b7216c07680db120503b61ab88a881b7051422286d117661c54454854716c6042c16885e5039221ea064c357199d01fe2a387228043008449b8021102601fc01080ff01b6132c0a28953123e16a464586d717662f0438f85f5198e253c43580c911aa0a7c36740c98bea253c2d4850907b2243c638845911720d2435e8cb50d0a0d2c5d580c880ff008449b802101fe036c03f8813028a13340ea86d717662f0438f810d121e2354638867905e901fe03f8021102501fe2658021028a03fc06d84cd03aa2ecc38f86d70c861b4434e86d30d5a11dc26f8207121e157c1e98c7111720a4c44580ed06920d6c5f3891f10d6118c07e82a10d0a0e04190816b02fa01fc206846902223222076c1450b7611645d0858b0b0203e407e82a108e625240e080ed10d503e607c83a312f1081e64a8d29042a154c16a41d5877a322c4b241c187620f4c17e80a306e20e5c4a5869f0d8a0702010c0ff040e114426580ff040e00820e4c1c9107500862f7891d04e202940ea832106660a4421980e7093e33542ee8021048103060b7816b01821b2211bc32d1195081e06d82071a520c52103c0db01fe17c4694818683d3051425d41d5828a31ca07fc957099603fc06d8939102a2a7426683e309be051449084631916348c36986d10dae1ab434e864317822544488884b0d7a21b462c82fd1a4e235c0e485c1111a03f4150816b06e2063c1d740ff9272036c40a8d29028a24846458bb30e2a15bc4a881451242322c5d9871506a60eac0e488d680ff01fc68e840281b7132c06d80ff03aa24dc13881d509ba0f640a28a9d12a6253c49685a9088a2ecc38f8cc710d6247c2848c250932053c0fe834515f1075626e845104e217bc48e80a504da2ee414840ff89ba255c49c8a9d102a03fc1bf86d717662f0438a85e512a2212c35e8bb90f2209ba07fc59d0b4625ea06dc4cb09ba036c1a0868907460d741d040db8996036c07f8957126e08dc64a8315021a099c2a9894e81ff03fc20785f1101e07540a28b7b0d9e234207fc9390f2220541bf8bb30e2a15a41ca892081b703fc06d8215126e255c26e8315028a07a4103892d0aa60edc1ad886a840f177469240db81b6103c49c40db840e17c406d4207840e0c4c38584b1062a0dfe0a2837e8627151c5b1888c81ff137464a80ff062608540f4895686270c4c49c81e910490c4e18981e901b50c4e1a9831286ff322c222897086a72484691884a81ff177462180ff06d9099e13387ff07722082133c145076e25bc474889705060c94026423784ce154c4c0882911da08dc45a426784ce1ffc41087f5028e0d3c1db4267828a099c1db896f11d223042318b52868f0d34677410f8caa043a19ac14708250c9e04486ba862b205440785f110250c4e40a81e9101d0b360838109003e0b3217ac88b192a22e216acb7311710b36030838c8587176c18a42bf809e099613287f6857b200c48288c50e1e20ea154c8ad115e1414459429f86421334612890f03fa31c436f4291866a254a13fc4990af603dc34c41ad835a2012138c719102109be43683ef11ad09b6196843284c7051411e425185160b5a087c10f0305093e416846f142509264648c51115908f65688ad507ca2712114c10b199e2a62112c5b505e9088e62888d0842b061c414420f8ab20eda103c187105507e62ee86dd183907b65bd8c5083d3154c2f88813117224dc4968359028a0eda067cbb70f7d012e067804a83b722bc2fe8a871245075e01987c4815731f405541d5865a23420dbc525107d02ae04e80ab013d06be61f8655021e28920d6c8110932201a095c7b506aa1f22090c7b506b21f1208fc81306661fb208ec3530f91046e1aa88c6822704cc2e6410f8232122c08d410380d61f8207cc91f0be2246a078c32907b502860f480a081df1a8429740d18b6a165205fc0bf16f9031e1aa8b78817717bc3ee402d894a00b2057c9c90fb5029e3a78788812f1f543ec87b50fa614143e740918ee21d8c193878c81030d6c3da406b80d601c60c387b880d717c43ef405f805a12ba022c01100a6040a01dc00319fd004e5db827280070674001400983da123c16a4003812e000c2ec8998800701d42648003067208940eb800909a6004c01d8045141a0b1415f804f828a050c465404597c609445e2403b978a00ae06888950af9004e02e80b30e9a02ba004c4d704f210640f38013057e283430082c50286234a001c4c700ea025c0018009080200ac15f803b091e346c27f403b898e01d4264800307f2025c63d80090672075c1ae8a17144a01744a6812b03e60b12015c4c700ea132400183f9012e31ec11280090672075c13c821506ba285c02c8013144a043c0788b84802709e406340038992131c03a8339044a075c0ed84d3000604c4099848f09121244077815d170a0b1c34c8113047a02d41378249178a02440404003844a076c26984c9098e01d419c81d70642011415782ab05621bd4001848d023a004c0ea802b15d20b1413680a700d62cec59e8b0d1482278459f864d03c2088a015c3f3178a15141a481f910061fdc40481af1009004e0ed8075008a0aac24684c9098e089400186f50562) (ReplayFast.packedGroup 6 0x1b5c5e08ca2812f080c64b85910c2102064ac8817191a257203dc4ed004101de16f81ad093501c608588b880d705141de402180421f5401087df00d6008426584d1099e01c43e8807b14f2134426787d10f9e2fcc5d987150da21a741e985a3029e176c3e985190fba1f243ed803309322d5c2ad854f096a1f1457f840707021eec21d866f0df201dc516407b8f6a1f3c5f986d7178201ec37c8c95178a0d243e487bf11c61f0203dc5a30fa61f142d687c880e3133c268807b14f201c42bb84b50a2609743e887cf17e61b4c33487b50f9e025c5e280cf06920bf40518c35047d01ee2f687b5099e033c3e8807b17e6158c17e80a30da60e3c5ce866901022f1408b8511069203fc03840818fa601fe1c987d880f713443e7406b80421f7c01084cb00fe1f4403580bb08c6168c0818341074601ec3e787c90fb20f4c5f9855f0b5e1b4c5d9857f0d5a1c541a4811d0a9e1efc20587ba80d7132c010807f0fa202ec03585dd00f60e8c23187d90b5e1f3c2bf812101021ed43df889f014901ee266807a80ff00843f0407b86f21374039c3a106ba1a22010c0c9126e132c01080c900f6053c26784d1122a01cc40485a3046e176c06886f900fe12d45e2825d0cde0d24465814308fa199449188611a4e080c3468c5f0d3a09fc4b440d1915e036c06840738192202401084cb019201ec0a789150bb6039c37c8c95068601cc03fc8cb10c201fc49940e7819222bc01080c900f6133c48a892301b70d1c46540d18a82239203dc0c9126e00842f680c91012132c01080c901a222bc5db84d1120a133c48a85db01b612d403d866f1246042c43080a301ce126449a40e7943204c433140db8ae2061a068c8af09a22edc48284cf122a03445e28577074612d41a4851304ba036c4398c7912f9036e06d893081a32edc2678915030e248c06886e91261034608584610aaa0e4c06881c510c1036e5b48ba5070d032606488130192008426580db0bda053c54183e309be1344267880501ce168c4038811035a200c3fb85ab062e0f4c3588147072203ac2a38ad715fe03ec32740e7900a3254073407380e627d42e640e78fee113c3f640db81b6032401084cb1506053c2ed84cf09a220144018bf30d621b442a3869d101e12d4337839b04d609fc40840db8192008426584d1099e036c40184cb01920084267880517e61b4434e85db178a039c40784b50cde03cc408827f100d036e5db880510062fcc36986e501b6045c40780e797e62ecc38a8cbd0a8e1ac43f48321023e2e2c66a80e717561b7206dc8070fde1fac30a880c8193008406480ed01f2036c26886f9099e254c0a281d50dae2f0432486d10d3a247c46a890f10d6158449640f9804203242f680ed81b6051426884cf03aa1b4435f892d12a6247c5e588b881b7051426881d50dae2f0406d8c950df217b41f0886b1856235206dc4d1028a075436b86490da2133c06d8bb7178a0d2449688b90c26235408585b905a22d2a06dc145125a21ac45c890f01460d5c5cf40c98042132c06484cf01b603b40a781450bb6184c07c84b5178a1be4268825d0cde0d2425d86d10dae1a745e0810d02220f4c09f832d182a14cc352413f91a609fc464411190b6349c462410d918e240442e832d0d8103e630981450df212ec36b8bb317821c5407c8bdb1a4e0eac43340db899e03b406d8145077a1b5c5e086d10d3a053c2ed854d021a12d4337811104fe234c62888b68223231c62888aa821b05141de8bb30e2a067c07c83ab17b503b62f684cf01d903e609f891a81db051406d83bd0da219d4076892b115a244c69f8d2310fe20fc66a8c4301e732b416140ed8bb603b425a866f028a0ef436b86490da21afc34e840501e62f145db8349042603e445b8855093215ec05180f70cc503e62328145184e333c5e4886881e722ac0858bc5176e0d24635885c81db05141de8bb30e2a176c0c3854716c604fc69186b1136217ec19082091716222407981bf0471036e2688903028a111436886bf115224345e589008193051401085e709960f8c26f85bb099e03240a780db192a0f841a18acd15ee2be40c783b50c26105c25d8bb30e2a178c2a386070d4610da06dc14f099e13440a280ed022e2f141a480db077a1b5c5e08249028a0ef436b8bc101f2088c45a40f988ca05141de86d70c921b4435f83d30a8e1a9444d88c7199e08a435881310c7d036e06d890281db133c076839b028a0ef436b8bc1099e09240a283bd0dae2f0436886bf08ca2f141a480f9116a042c2dc8c510a1a11fa07cc145077a1b4c1e9854701f21a9446740ed89a203b406d899309a22f141a486bd057903b64b388bd12be16dc46e40db828a11145d98715121624041d588c4819317b426784d1028a036c1de86d30cd21ab407680a318b235241c780c9022e2f142888187069203fe0e18573047d03260a283bd0dae192405186d30cd2133c0648187178a15dc25a83490a2609740c5823f0552042c0e28926819305141de86130da61ab462c80a30192249c45685730ada199a064c3bd0da61ab462c86d70c921b4435f80f9019222ca076c145077a2ecc38a86d1176e03fc08b8bc5030e0d242a3861310be03b442a40ff976e03fc0c385770a262d9a07fc145077a1b4c432885f01f3151c1e985d50449036e5db814510b6036c0c385770746)) (q (ReplayFast.packedGroup 6 0x2024006814f12720074465891506aa050c5b8888101fa0c941418c0f0d1a1a445e086750c821c84665816f05ba020c01389350b5208b4216836b06ce2412013c51b174224c200ec4c3001a24e461689151196210447a83550286053c2b28b65011215440ff816d0d1e140401c86a70cc2009c237877f19ce2d6c1f683e903be138a006c4c3001a205400e88050fee20045b884df19fa1b5c32186d10d3a051c23187ed01fa169c19283dd054232bc239816b0b5216c41c280870d91007640088050fee1fa467e86d7178202ea006c01d001a02945b8814519161b5c5e08ca3028a322c36886750d3a118c43b80fd0b4e0a84239838117ba329c2e288d2814b051400e814f001a322c36b8bc10da61a9c2618c2d0d9e20dc46181450112030419340399a3e274a006c1450986176401c8b71014a07a425e858b079a0f444478c910019029636b8bc110fa25b44634039828a00e446c884d16ca0ca43488bb303d212f42c585370d2500e60a283d1097a1b5c5e0811b118e2ec441e401d898623fc01c8b711242118c0a28cbb0da21a7433a80a50776223407e847311ae00744aa40a5924200e45b88b75064202c446b4039898623fc490814f185a051465d86d30d4e0f442ec884b011215443738caf07d611bc211831b13a5007625b83dc801701ec00c84c3003a002c3ea87b50fa21f346508cab180e118c39387c10b4e00e43ee87c50b52020465a8d330f7d00e61408534801701ec00c84c3014a00e447a8809003a034405584c3194221041978089195624d404084ed06f216a449884f70ab2036c4308cb50b961e3c4578ba119f6002a06dc5510ba6331c0fd871d19ba1984482821f04ba2faa068cbe11a521372055ccab110100e600c807b003a029426180391002118c65581e90da22ecc34e86750e3e02ac43c80fd0b4e0a841c088fd0b52331c42c8ca10102329c65a86368157118c2e9851b10f2169c47c85af197e2e8466388a706922164652834b0a122eac65a40398986328465584df01561fa43f68089065e03f42a885a708ea0f442318727046a03ac36986d10dae0ed435386610dca19d4321832702e20e0427f86ab194e06c401c8415043502ae1e88463194232ac0a281e90da61a9c0558089018f0c9c5ba80810642030668f89d308de32ba055c46303d21b4433a869d015620c407e85a70542211c07583810b8a329a055c46303d21b4434e8831026e0a82052c07b098623c448a807b194220141e88cab028a12f436986a70cc221f441e80890aa20cbc19383eb0702108c2be825d164d0076261801d0fc1027627b855d0c3502065d68893182100766508cab102a248449c88ff111a212c0a2825a803301ec00c801d010204ac03d84c30f6a1f6c3ea87cd0fa21f242a986c70b1a30b40264081803a130c26f80810fee202440788051002051c2598cfd08c61fa436886d716e21a7432187ed05420c9407e85a707ba0e1423985a90b620302040c4c3010224cc48a84a90aa6232c1aa804f013a22041928283181e031c34689230cea10ac350409d919623d40a78b71192a21041b488af011219fc4e680ab10c1020602784c3013a23ec47888c30536322c63186d7114e17d45e080810cf2325443c409d809e0f4425e86d71782027429e80d1014a2342068c5f511a612cc367884716e20f1a04ec04f07a212f40a7809d11a2318c1aa88b505fe327204ec3d1009e12f404e846317661c7c36b8bc10da21a742ec855316e603445b88b7506421b3c43b80fd054232bc1f28d0509da2982068c0c9192a0802064c89b096620ca04ec8c70236318c17f88ab192a21f200ec7e1098623fc00e88151242254449c895511ae118c2cf8d0f09661b44425869d0cea2dc4064888c803b205449089511272235c2318d0f096612c44258b71059e223200cc01900f6130c00e87cd0986328465585d90f6a1f6c3ea87d10aa61c9c5d9871f16e617d43e287dd0526172428b83c50fb207c45d08349069500763f0801980f6006426188ff11ea130c2ec880111f623c40a2855319161b445d986750e3e185c5b98ca1114e20e4655829310f217342e480fd0b4e0cbc16e83c503a60a9200cc0d100f6036c2618b7506760ce44998841011213b448a888101fa20242ec80ed003200744498211013a041c4d489ab016a05d42fe81b9133903b648a888101fa20240f88c11059a006c1bb8375013a32943c789b30a120db206dc0d100f6130c5ba83390676036c076880f0bea2042076c32107a2051425e86d30da21a9c34e853d01ce0e040f88019003a224c04e81070d3211bc2768caf07ca02d206dc07b06760ce419080db100a174c40787e90fda022407e8409195e201c0a08bdf0d42145c16e880d09ee16bc1b989950fd60a0465a87ee81b70cec19c832107a2130c0a284bd0da61b445d986a70cc21a7433a871f01b6039c1c084ff09f603b40d8853916b62142076c38103e213fc27d8019003a0d2c44981b1013a041c1a48699174217ac236846f1a862212073c463064e0a8441840db8c5e20f448d84fd1752154c42e890116e613341be88aa81a301ec49c8ca112422dd41908339102a051444680fd04aa212a040c959102e236c4ae8463028a0d5425d80810dae2dc45e08c0f112103264b180fd09d1020640b8081109e1b5c5e08b6481770cd42f484c4814b) (q (ReplayFast.packedGroup 6 0x1c042a2405d80ba00b43184079883201e2052c521073d0276029805103310076277801c812f2ebc1ac834d11ad021e2dc8a0a80f71294018407781d20bda023cbff022900e609d81a7056900ce1968b7b03fe27c41828bb31671009e1418c968047082c011401d89d6002a00cc0a30cd21ab462c8573048500365ba82ad09fd002e00e87d5003a202400e807b0016006448a802702861764261800d0066133c0a780391246050c27a893509a21be424c8bc5120a218410980a3145900e626785d90a3613442e485cd13ea248c498804700722412013c0191196007603d84c3003a1f3403d800b0032003400e814f0f6a17642618033099e1f240a487d11a1e1b4434e839b0fba1f4c24c855b13a613b41f28afe803b01ec0058019001a053c00e802680730e4c0b140278986200426184cf1186051c013803900ee134437c8bc511de216410988f311fa028c24c8a2c80ef130c24188fc8073133c28d84d10b9223cc47c8c2311dd009e26188f0803b01ec2ec84c3001600640068033099e053c01c801d19fa1b4434e8027100e09fc1cd8810804f01ec0058019001a00e400e8cfd0dae2f04368869d0da619a42ec84c30066133c0a7802709a21be45e284ed069215f433c84c504ba0e6c03b827f095501de4348c771219009e03d800b0032003401c801d19fa1b4434e85d9098600cc267814f07361534013827f116d00ce06b8d1e804f33f436b8bc100662e1c3818097078d00764028147099e053c2ec801d09a21be45e2890110ba084c30984ed0692080c32280a3063619dc0b3899e803b133c30988ab0b861b5c3838bc103fe00740134039899e231c01c84d10df2231442b87f7119213b417e83790a1900e63fb88c7099e051465d86d10d7e232444d8c5b0736234a006c00d0faa003426188f5001a2024006814f0bb2232c0a1803909a21be448a8933120a21842a48555079e080c0438b71110203f4192828300ee15d2043c861040624cc31088410a56127201cc4c3001a232c0a1814f0bb224cc27a84cf09a2173409984ed03b50036261800d0f9a00343da800d0fa21f240a48d0f0da21b5c3248bc10072021c37c87bf04060d4464b8c030b0e337c3e140878d7e0524231808703ae1f72043c14f0bb213442e687cf099e1f1409987d3069a13b411440398fb6343c36b8bc10da6152404386f900721efa043cd0f0dae2f040438b7103ae1ef438187c6810f2dc464a87bb0e061f12006c4c3001a021c46188f1100221e42d383250506027437c885906a2013204ec8011186133c45385ad11e5021e261814f001a0f4405282b909a21be404387ed101e1fdc40187eb064a15240a3855504061252043c1450156118c65d86d10dae1a7433a86431782027405880fd0b4e0c9414183bf0542332c1ee847318560a8c657816b070a07842de875b010e272a058c88710f61adc429409d918a027421a8856815705141e8887d118e246c480885d064a152422986b2814b00342678613014a1fb43f787f7100a201c2d38325050616e432340a58c26051465b86d10dae1a745e08027014a02ac4f5854d0b4e305c2d688b68157113c43a887f069a296a052c1450bb221dc44d88c901fa0a042dc81e300ef34144c3402790fa22ac69e88c6801b2dc40068839004e134437c88ef10b219ac461880106521b02013cb71001a20e44788463118620045ca88a6801b2dc401384d10df20b1c22f800d101e1fdc3f484b3100900361e88145196e1b4c36b86a7178201dc2a8808907d6003404e84b3113a219a04ec8c5084a2342006c00d123501de417883b107a1adc422402796e2009c3f48077101e12cc3fb407796e21fa43fc881d0fe2051c22e85670669009e5b8802700ee133c0a28cbb0dae2f0436986a707a2025c2a880890e060fac468842509a2231204bc14519761b445b88837107e00cc1a685ad02160b444234077819222d201cc557012d009e267801d118e244c078891a803b2dc441e401980f6002c26185ed003200743ea8ca11a3e32ac4408841122a23d407e839b01120bcc2e58189135d007600e87b500f6002c5db801d0f7e006426785ed098632ac2ea87cd0fa21f043e287d30c26169c1408357021616e439386d10cf6318464787d90a361f7200ec07b0016130c65080191a3e133c5db85ed195600741cd808105e601da00ec4cf028a32846558027003a00e445388f3184e0e6c47e4039828a022465d86d30d4e031a013c613028a175442e8913107a23c4317844503f60f442a887251766108c04e85770a2a246200cc0190faa130c00c87d10f6a1f6c3e680cf09a21adc3e74019803220242618ca1195617b400c893316ea13b40408bb709a2133c31082750bfa06bc09740198986006440280270baa3284655880f0fda200407e832f01122edc29182750fd60dcc4c186591311009e65087e8803300640a284c3195600740138ca11956118c00e887901fa23ec2a585d50bb213445db8d05185223bc13a866b10b212fc2aa898903f62e8a013c463028a02242688187176a18d443d401d994232ac418883919761b4c36886a70d3a19d4073838116ea13fc19085ed036220cc1408382803305142618ca1123620f447883d10d0600365d4898a801701ec00c800b001a1f5403d80190016003461687b50f9205243f086cf0d22237c3e8400d801a) (ReplayFast.packedGroup 6 0xf7a009c00f00c9004600885db00262f1418583f30a89004e00883370afa15dc0fa801501b2004a00ac28d0bb600845c78021002213ac00a4021801e32ac01084c8802b176c5e2830b03d61512008c00f051a176c00a802f00210056007828d0bb60054017cb8517ea11a40de4015896a17b400a4011851a0c442f6802f014a045c0f581cb002100be007828d062217b40178cd5063a33942a182f9056607bc1398247074a13e42bb402f8bb601f437040158bb6135c0f580b70a12176c58180a11a5a0f0414685db01da2f32008c5db17de135c2208bcd016d003e39c803300a60144008800f007a00fc02a8057002a066c0178041022a010c22d84111716053413b80a7143d010e5fb802f0082045402a803300a2010c13b8053002a066c01e803f144a1e22021c02f002a00cc650811e80830054020402f802a00bc020c11d00661e22017c0150066047c00a84c7002a00bc09f804500a601440cd803d007e0044007814b0bb600cc02a83e316ea010c5448a1d1786013c4e280b900820cfc13e80f100d214c4079827b15ae0fec1274069805e16ec008800f0296014c0288015033600cc01e803f00ae11dc269802d08b62b5c1628a11144a128a020c011001e052c00a813f00a601440cd80430bb600f401f8b75009e271450e83e300d2015c10b808f0c3e1a5c020870103d60fdc50884771426101c0e340418022003c0a58015027e014c028819b0086176c01e803f03062dd402789c507c6287410b808f0c3e19745b88041006601545a080dd01b6287c56282b90349013e029805100aa015c63283f9059500be3958011001e052c0298051002a066c019805500ae000c01785db145e0114296858518ca0fe4115402f802a00cc0ca4015817e0054019804f0112005601e809d007e2fdc27584ed0e560144007801500ae130c04c838d008a1a64416824f005e1e941318796811302fc5d3404f826e1ec2021c72b028a050c3b9403380a2321c5fb80330e56014c028800f007a00fc02a80570122010c3298183009e02643cd80ff0eb202243d681451a11013e019804301f21ebc048876f014a037c3d94043812203e4021876b0066013c2f780d10ed9010e02785df024216cc01e803f0e72060c1a4804f00861bbc052877b0bde1eac68b87a68087013c0488739007a00fc0c18349001e014404c80ff008617bc01980fb0f3234a408684dc8087013c2f7804281ff00cc095836c80871cac02187570ea6130469481450eaa083c3a840fb809e00cc395803f0112040c3c0810b028a26ea07cc03301fe013a048c091006604440274091812203e41a4805300221cac0788105007e00f466d80330e7220b407d876501fa1ea207dc787009e177c3958ba10e36183c09080a50ec60adc3bc4091809e177c048811b02d603ea08dc0910066013c2ef803d007e060c1b5812b06890246019804f012203ec08d87750bde1dda08dc72b007a00fc196817881f700cc027805300a2015402b813b0ca5024666d80f10e56014c0088105001e14b42e7865b00ae014402a8c6502561614052832b0066013c01e8771065a05ec04886530e8a1ccc279873081231cac01e803f00d214fc20387a08067013c2ef872b00a601440198739033600ec5fb80fb023603c409f87710686024461040fb80661ce409f805300a2066c66d812f01f6010209fc72b03221e12097c7390066014c39580510336013c2ef803f178a00f41b0812b03fa0d1429f878481f703ec3c3403399b6013c2ef872b0086004400784cf09a2053409f80bf0e8a1cfc39d87370e820e4c196814715ea00cc39783e702561d1c097816b81e20d0a05fc4d1099e336c05f413f89a2133c66d811b022a02fc097c7350e8a1cfc39d8731048a1d0205fc05100a606640078011029a01a43c3877d07261dea020c041007a00fc097404f8f1a0044007813f0296013c2618771002a015c1c6800f00a20264022805303321ce426f872b007a00fc034882d1426050c27684eb005e02d411e8ad719e6287405f8a88809f1e1439c813f0e56013c0c88011001e052c0288053033205ac034804309821e1c0208ac70a06148456c416b80761caa09fccab17ee04fc0298051033200f401f81a0827f014c02a813f16ea0c240b582f101de1764008801508d6166a0b5c011002a32940b58d2908d505ae2f68ca10162131a09fc053008200fc02a82fb027e0a4c16b416386760c7209fc72b00ea17640288011001e005402b84c301320e340de805500a60bec008872b020a01440cc803d007e057416f860d049e13ac34c413b8bde1d1a09bc5e7174e1e22097ca9f146205fc563412b840a09a460541218f1a17cc3c2411586c2045208fc9fb0f1104763ca85f90f09046e1af80f8822b0e2468541038bbe04443be8d2902061e12088c7950bde1e2a078c041007e03c2086c6ef0ef1040e3c680ff8be61e5207dc767038a1d7207cc29305b503ce021803d078503a62ec80e881e30b9c1284069808600f401f806881db145428740eb96ba2502074cc2507fa32441348be904ae0f2438040e786422dd410e408782921194142834d010e17841f840db99ea0d9206bc7d701931f84063c5f70fb903060a2892e817732ac03a40b189b60f64284837a8073176c5e2836505ce0a2c3f18c950a4e06cc5c782d7007212ba055c3c900b2)))) (q (q (ReplayFast.packedGroup 6 0x2f6c59886d30da21afc00c886b0df2015c45c86cd0b7e01ba00cc203003102162b2842100e22f141af856501c6108404284d1121d0216311808510d622e41ab892d08ca015c05183d30113252c0a28a78810b15945db842080e315942d2893680df0a141a684650f062cc423282d280cf24d44698067121901b6153859a80af01c449640518fc202243e240259272250c00f888d06420334490401f803e003c405401f89be131c028800f00da007c012808f001e007c4058057102617fc01e880e80af20144048bf30da219d434e805100da007c5ba87b519560c8400987ed05ba169c07e8057193e0a92012c4db102a202c09e8609004a01bc407401f801e0144408801f188e205200fc811101618044078011003d01b60078051010a203c037806d10060f6452980918bba2dd45e2830b0a890216007805100da200c2ee8d2d0a2a01ca036c40509ad0146007809100a2203c03685db010a135c21e83788133176c28d808481230144407806d0fee003c4058805012200f40a940919012134c4018bf30dae2f043da8bc5069219e42628b750fda0cf43f4406d80da2054028880f001e202c2f985f710262044045cb75005a301a036c81500a2203c007880b100a201c24b85f30bee204c40885d90a362034039880900da200a028c00f00de003c529800f10160144045408f89a6200a028c805001e023c02c87b510121fdc5ba84d3089e0c8440180510fda012c2aa83d30da62dc41b787e8811f202c4038a53011e20243da87f708ae1b4434e8c9b16e21fb2047c80b100e125c01887f70fd21ed40ce832900b2053c57c84d700060cfc16285cd087e10e4022408d812e1fba044c34f0f91021603984d680ff2dd4263861d01620cfa036c5b1061d018604d827480b72024457810b12450006046800080b30afc28c403b899e00ea025c53b08a5010600784c8804b18741bd401f80ea1ed2009c02d0b9900161e4843f002500060ce8001141a202c03f87d7000a04c4191804102020222002c7d710162b3c0c6818f0b7601fc0c18a9302022734191802502ce2bcc00282d90096007c03c86f500da0ed40c0404b83ca07840ee8ab515b6074456e401f806e2e4c096810b053a06d466881808003202c03f87d7011e067419180e500b605dc04c8001164a001609c82af18390006405807f033a1f5c047832301ca060c04c89dd0096000450685bb00b605dc04e8025154e00dc02c81430246007c58481e1000a1b2c0308b970326021411d8260810b2a9c4058183016602b420f8017166618cc339818080c3202c0c186950dee0934048404b8186031458b8b350ca21064025401f954e048c4ee802503061f5c19182b119a20604050801f0186021458b81d1045e0aec41a401f800200dc0da847708f204240838b3300c2007c1ce40a183ca077458b81d11621027640587d7064601fc1558d04813305cc0ac89c0800b2a9c0028b0880b705840ad89dc80b3202c0ce87d7011e0c8c02c805b0b3207e4475405b833a1f5c047832301ca016c45887b7063e083419182990632073c5f282bb05b1024615d88a0811f0674405807f0202023c3eb81830082022604481190cda043c02c81eb142d023e07280d3030501fe2ee807e811302240ce8a0d1016060c244808f1322044a047c80b0fae023c0ab81751409023e405819d141a060c244898f02250106020815b02ca2972044c80b001202064a1835b06aa0d6443188cd196a22c203fc8eb131d002650684c900fe2f14004823b1016176c3eb867d16ea00ac62580ef026611c44fa8917105a03f4441407f801208ec40587d70992134c040892f0112053c03f833116e2039c48383bd119a1b5c5e083ee80ff19f4269823b101601fc5648b59143a028c483407f90162944483807f0d81022600484c909a6020449785d50476202c650833104ea02244c68907127a210c1e98a850779022633e84d3183e02245ba89c7091e2262044cc4b16e9020640580c10fad002640587d70012218c5db86f9011e2332004c00910c602045068bb7178a1be45ba802d0b92173449e801d96ea03a4293801d067d020623b80ea801300244318bb71199002604084ad0fae02042a3880b10c602240048363011d00262ed8009011f0cb40a1892f03da22c2004c2e70011022640587d7028624bc4418b630e1612c41de8d368103218c4058941178a1be41a4891716ea22c4497832114d501fe190832d16ea250203ecbd90fb501ee1f184c680d308c462083ca80cf0d441e981490d66163c2c185890b221aba032c07f0f9d015e23182a080ab32ac005c055001600f448d40558fa2014e00780748017328465587d100ca002c16e80530bda1832029c5cd16ea00b4018400b80ca15940058055122e130c02980810bda0bcc5db827500ae2b7c53a844902ae3324589400b96ea01942b289150cfa2edc005827500ae245c38984c7100a05140c88ac90dda224c1fd81f080cb248400785f9122d002e33e807b0015015e2eb883c80ab180448e405399a2142c0054051900609946698804809f0dac62a4041959e057c536403f947e2f5440a401d96ea0bbc2638471008200fa007c00f0039008e00780228017003c0054045801e0382021c00f048d010600781aa807f003c033403d801e0e6a019c00f0d6900be0078b4e8043003c5fd4015801e) (q (ReplayFast.packedGroup 6 0x1f5c5f986d71782180401387c10fb62f14008834900b2008200ac015190a003c00587c1002a32ac3eb87e100a217e4063802f0fb500c60038bba805f14843f140158faa005400587c11956016200ac01508ca12ec36b8bc10043001c3e487bb03fe30b41814015801632ac3e04007802a003c00384d8802b001c007801508360b0200ac007001e135c00a8ca1000e003c5b8808d178a0d94023814f00b6176403b8b750cfa101403d84c703d60b2c06e8bed0daa26f401b80210b9a1724092869905d60ba4164800503b202d406583ff076a10c2010cb71000e0084011c03100450086003800f002a0264263401580a60232003cb7100ca02045ba8b710042021c02d800f033a0c8419d80150012134c02c802f0016007c43b888710f61a2c0038853058a131c1f982c0805f003c0048bc50076010c00e40158676003c00a823109b60054147800f033a00bc12c804e802b003c0ce807f005e0c8c02a8015007d021e2ec8d04805f0dac1b4801585820a5414b80148043023401080528047002c443402196e2021c0078009011a328426985d91a0a03bc5ba802d01160674047846908ce008c2e484c7029e00841fa80ab0a3a08cc20084fe80431be401080950a3a2f8c1fd8093037600ba047c5c9029e003c0ce83c900b20b12046cb7100c9022e2ec859a80a72dc40294087810e022600784c6810f02040438b7100b6003c0ce8089040a013a044c5d9160601fa043c20902c5013e01f8059009d0206650814e80ff003c26d407d801e002c441406b8bf22dc442240478bb2011a032c00b0f81016e007800b08f5015604b88bb01190136005888c804b002c00780750f81002e013829d001e01f402a8b750642003c14e805b033a007c00585d9004a053c02c804d0322136c2fc807f1a0a33c448d404d801e007c466892f01020a0c026891680ab2dd4007805b003e002c032806b125e051426c84db005a172402a84c70a2e322c304893b1766218c2d78d3080d7016c032801f00162dd400784d9005a301c2fc818680cb2dd4007829d0016009202dc00f00b61f3c005829d00fe003c00580ae80b71f5400587e100b61f4c007800b0fc21f5c2fc808b0fb5016e2af8405001e1f5c2fc85b10fb60b8c28d80648017002c3ea805b00b201ac3488bb3088a0ef43e9806f89a61f3a035c00b00b601645e283490f920a0c64c400b978a016c14e82bf029e01bc2ec80770cfa007c043819114aa03f448a834900b60a7415f814f00de176403b867d003e021c0c88a5501fa022426988c71202002c1418301178e01aa044c34900b60a7415f814f00de176403b867d003e021c0c88a5501fa231c19282830dfe244a043c05b053a003c4668009124a24bc1708283178a0d242e8406f804e0a74037405b801e009c14e805b007a01f603a87dc80b7003c00f805b0fb624f44998ca1010e211202dc00f003e009c2ec805b127e1f5c0048925125e32845db8145008e2f142f68843066209d4458832f02162acc6258a8c80b70064044801f0bb232845db827500b606443e7807d09a6139401880470bda1f4c55c810b0f89016e5db8ca1003e009c044805b011e01f44d1814509a606dc22286d10d3a326c02a408f9942007c013808900b6023c26987cf010e20ea047c00f19422edc13a819d0062135c37684110121016e007819d003e1764482893516d6134c6508bb7008e17b413a8c1b00b62a82044c00f033a007c214808916d632845db827510c2306c0518b1d0ca228ca044c429003e0224067844300a902261e98429003e051425e8bb719421b4c3568c59105e021e19780cd00a900ae00780d6804f003c01380890fad009e2dd8019004e02243ea40278112003c01386fd0fa1009e04487db001e1764013802b03ce04d2013c00f010e007c26380890fa2118c0ce85d5011e026c5208307087a1f3c5f986d10dae02745e080268137003c3e884630baa16ec14e851f04f2134c3e78bf30da21b5c5e0802713fa1f144c285a0811f02243e88463003e175404385bb053a023c64586d10dae2f04013809b0139009e2f686f90f92009c3df409d8b760a7417989fd0f8a265c2d0409b801e067428f8279089a134c3e780a30f7e033c37c814f13fa0552047c00f033a050402c81750bda0bcc4fe8b2903460552044c00f0111021e0078087011316ec14e8074810f16ec064400b801621f419288c6810b30c40f4401d803a131a021cb7509be06740a78bf9098e026401680ef058a0bac02140398df2146c01c401d81320d945ba802d01de00742e44071803e064449740198032180402bc00f1419006600c805700e2211a02bc01f00ae00643ee80850aaa24d41e98145077a115405d88d2810b1f7449a808516fe2e645d44085898623f2038cb7100df014c3ee40578032243402b84d10fba019e0018b7480af159400781948033159421080e3003217ec02b84d11219015e2b280e30842133c00f80190aca169400c85fb1256019c45b810b00ae1594210846507a62f141a4836110d2028c044406780ae15942f6842080af00642a385fb0aca038c21080570df2134443480670c45015e00c85fb11a6159445b80571256188c04385a480af159407184cf084100662b284210032133c07140198aca038c21084d10aca24b42108bc5069201c431189530baa16ac48783d3010a) (ReplayFast.packedGroup 5 0x13945728ae718f61bd43c94005800a004c0038011001631ec00a800f0036005c421883700d6051c42582c50e2633fa00bc007000a004463d8013003615ac2b98567049602f4007825f002e01645288ad4803715cc008800f00b201c456a401780220ca40ff80190b76001c0058c7b0496020c00785df0bb2051c02588a315aa28ac57b80170d1e1a44330836f0c8208841eb83d302de06c405480f7024e0ad4313862b0c4a1a04379864b01ea2bbc15385c70b360b1422f88b10c0a2d4c0cb4017806a00441948147009607fc04183050b260a2414381cd07ae0f4c1ea80a90976189c369860b0cc200a41104013800e00440058c7b002a003c46881f3108a24cc49e81ff06520b145ba891b00ba000c6458b81005a1b5c00d8017178211ac36183b31169001600780070022004c00f81911086005449e854b14a207fc194833100e2016400585d90096015c2b3833511ee2dd448b8463010a07344a183cd07a61c4c5e280230df21d2448381130b920bbc17680051449004e007801100b2002c4e28b750042086456282b1055a29540ae812903ca000c00f832100160a7400a85df0b76004c17286870db2009449988d10c0624a41aa8150804b004c00784d90047003c38985cc80432dd4003800f00b2008c2b98ad51086008400583210022001c00785d90bf2007c41b884110961c4c03c85cd00da044c64a8a1d055e117c4de8833030a239a011c015000e2112010c015000e0064422400b804e00840078011033a001c01180870a5a0cfc5db8025004e00840078011033a0054003800b00c500960138021001e00440ce8015000e17645a8802500561ae401784d91a0a004c296402f804a001c00a800f04ea0084008819d0bb22edc19f807715c500ae003800f002a2d4413a8027004200440ce85d9196a307436d40278046053c1868007002a003c0118011029e01d45db8275004206742ec807702d2002e0058b6c8043003c0ce805b000e0084129833f029e01645664021801e009c26c8bc50042001c1af8227013e07ac04840278bb200940108007001e2dd401685c903ee131c1fc8401035213fa011c0150016013444385f900f90086012800f0a5e0094007801509b2008c2e6401d8bb203540348b74802b00542dd8020802b00440078067002a2dd419c800f004e2f1401c801c804f005400784db004e111c69540278a362dd400785d900fe1104022801300e6131a010c011001e019a00ac00b007a2222008c011000e1eea008c7d10faa00443da8b75002a118c00587d30f8200b419c8c950f922e543e24011802a1f4c008806f005500463ee800f0fae1f5404480c9001e))) (q (ReplayFast.packedGroup 3 0x3c1b480008007003c00880030026001c00a80050022007400b80490a39005e00a8031000e003c5a8805e8027002c2ec82af0026003c001801080271bd42e64005802600140058011000e006400b801b003e00842e68023055e018c3758c7b02ae1bb2011c00f19fd0086008800f0bb21c4c37a8656803f00445648191003d006e00980170bf2001400880071272235c0a38ac909ce13945728ae718f6276c3c94017802600640028011000e003c42188cd125e0ca40a38ae1122e118c00b8943010a202a00bc00f000e210c0ff892f00161c4c00f8c950e0e22c2009c005002a0044003800f0bb207cc49e8ac909ce) (q (ReplayFast.packedGroup 1 0x19f40a78b75000a000c02b8015000e003c00585d9000200245e284d700c2005c0f580330b9a17241e2800c800300540188007001e2d4402f800b192a) (ReplayFast.packedGroup 0 0x20800b1956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20982 : (runProg 6 (evenMask 217) (s20982,get4 s20982 0) p20982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h109 h110 h111 h114 h118 h119 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s20982 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1033 53),Z6886,(R u53 Z1033 53),(R u53 Z1033 53)⟩,(R u110 Z1968 110),(R u64 Z3281 64)⟩,⟨⟨Z225,(R (R (R Z5344 u32 32) u96 96) u109 109),Z225,Z225⟩,⟨(R u57 Z1239 57),Z7128,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u111 Z2216 111),Z3583⟩,⟨⟨Z464,(R (R (R Z5598 u32 32) u96 96) u106 106),Z464,Z464⟩,⟨Z1470,Z7386,Z1470,Z1470⟩,Z2613,Z3840⟩,⟨⟨Z717,Z5812,Z717,Z717⟩,Z1712,(R u57 Z2914 57),(R (R (R Z4440 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5027 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,Z6921,Z1101,Z1101⟩,(R Z2026 u119 119),Z3378⟩,⟨⟨Z281,Z5424,Z281,Z281⟩,⟨Z1311,Z7190,Z1311,Z1311⟩,Z2266,Z3645⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,Z7432,Z1500,Z1500⟩,(R u114 Z2703 114),Z3886⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6716,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z1815,(R u57 Z2950 57),Z4528⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,Z6941,Z1151,Z1151⟩,Z2062,Z3456⟩,⟨⟨(R u4 Z345 4),Z5479,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1363,Z7260,Z1363,Z1363⟩,(R Z2321 u47 47),Z3721⟩,⟨⟨Z599,(R (R Z5636 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1548 u96 96),Z7477,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2736 53),(R (R Z4092 u79 79) u109 109)⟩,⟨⟨Z911,Z6755,Z911,Z911⟩,(R u68 Z1854 68),(R u64 Z3069 64),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),Z7062,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u57 Z2086 57),Z3531⟩,⟨⟨(R u1 Z389 1),(R Z5544 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1415 u32 32),Z7333,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u64 Z2471 64),Z3786⟩,⟨⟨Z660,(R Z5710 u106 106),Z660,Z660⟩,Z1594,(R u53 Z2821 53),(R Z4224 u109 109)⟩,⟨⟨(R u4 Z984 4),Z6788,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u117 Z1913 117),(R u64 Z3171 64),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z6901,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z1998 u47 47),Z3317⟩,⟨⟨Z248,(R (R Z5349 u32 32) u96 96),Z248,Z248⟩,⟨(R u57 Z1254 57),Z7173,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u111 Z2222 111),Z3589⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5603 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1474,Z7402,Z1474,Z1474⟩,Z2639,Z3868⟩,⟨⟨(R Z729 u47 47),Z6121,(R Z729 u47 47),(R Z729 u47 47)⟩,(R Z1735 u50 50),(R u57 Z2920 57),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5052 u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1107,Z6925,Z1107,Z1107⟩,Z2038,Z3386⟩,⟨⟨Z304,(R (R Z5432 u32 32) u96 96),Z304,Z304⟩,⟨Z1319,Z7194,Z1319,Z1319⟩,Z2276,Z3677⟩,⟨⟨(R u4 Z560 4),(R (R Z5621 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1508,Z7439,Z1508,Z1508⟩,Z2710,(R (R Z3976 u78 78) u79 79)⟩,⟨⟨(R u65 Z843 65),Z6732,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1825 4),(R u57 Z3000 57),(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5125 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1157,Z7022,Z1157,Z1157⟩,Z2067,Z3467⟩,⟨⟨(R u4 Z352 4),(R (R Z5512 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1372,Z7295,Z1372,Z1372⟩,(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),Z3727⟩,⟨⟨Z615,(R (R Z5645 u32 32) u96 96),Z615,Z615⟩,⟨Z1553,Z7676,Z1553,Z1553⟩,(R u53 Z2756 53),(R Z4118 u79 79)⟩,⟨⟨Z940,Z6768,Z940,Z940⟩,(R u68 Z1863 68),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5244 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1212,Z7071,Z1212,Z1212⟩,(R u121 Z2125 121),Z3540⟩,⟨⟨(R u65 Z421 65),Z5557,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1429,Z7341,Z1429,Z1429⟩,(R (R Z2476 u46 46) u47 47),Z3801⟩,⟨⟨Z669,(R Z5729 u109 109),Z669,Z669⟩,(R (R Z1602 u79 79) u96 96),Z2869,(R Z4332 u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6818,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z1946 u46 46),(R u64 Z3220 64),(R (R (R Z4908 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z6908,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u111 Z2005 111),Z3337⟩,⟨⟨Z254,Z5360,Z254,Z254⟩,⟨(R u121 Z1271 121),Z7178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u111 Z2233 111),Z3595⟩,⟨⟨Z535,(R (R Z5607 u32 32) u96 96),Z535,Z535⟩,⟨Z1479,Z7414,Z1479,Z1479⟩,(R (R (R Z2665 u113 113) u119 119) u123 123),Z3876⟩,⟨⟨Z762,Z6316,Z762,Z762⟩,Z1770,(R u57 Z2927 57),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5075 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1116,Z6933,Z1116,Z1116⟩,Z2053,Z3418⟩,⟨⟨Z330,(R (R Z5436 u32 32) u96 96),Z330,Z330⟩,⟨Z1331,Z7200,Z1331,Z1331⟩,(R Z2291 u106 106),Z3691⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1518,Z7453,Z1518,Z1518⟩,(R u53 Z2724 53),(R Z4056 u79 79)⟩,⟨⟨Z864,Z6738,Z864,Z864⟩,(R u4 Z1833 4),(R u57 Z3011 57),Z4720⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5183,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1169,Z7042,Z1169,Z1169⟩,Z2072,Z3488⟩,⟨⟨(R u68 Z367 68),(R (R Z5517 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1381,Z7299,Z1381,Z1381⟩,(R u111 Z2435 111),Z3737⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z5649 u32 32) u96 96),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,Z1567,(R u53 Z2763 53),Z4156⟩,⟨⟨Z966,Z6773,Z966,Z966⟩,(R u53 Z1879 53),(R u57 (R u53 Z3110 53) 57),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5270 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1224,Z7077,Z1224,Z1224⟩,(R Z2157 u46 46),Z3551⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1441 u96 96),Z7348,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u111 Z2485 111),Z3808⟩,⟨⟨(R Z678 u46 46),(R Z5760 u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,(R u1 Z1663 1),Z2878,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z6830,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1951,(R u64 Z3266 64),(R (R Z4956 u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5012 u79 79) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z6912,Z1088,Z1088⟩,(R u111 Z2012 111),Z3355⟩,⟨⟨(R Z276 u78 78),Z5416,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),Z7182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2245,Z3633⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1496,Z7426,Z1496,Z1496⟩,Z2697,Z3881⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z6544,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,Z1802,(R u121 Z2944 121),Z4504⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5115 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1127 u118 118),Z6937,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2057,Z3425⟩,⟨⟨(R u4 Z335 4),(R (R Z5441 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1341,Z7233,Z1341,Z1341⟩,(R (R Z2316 u46 46) u47 47),Z3710⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z7459,Z1533,Z1533⟩,(R u53 Z2729 53),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨(R Z890 u50 50),Z6746,(R Z890 u50 50),(R Z890 u50 50)⟩,(R u4 Z1838 4),(R u57 Z3015 57),(R (R Z4747 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5235 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1179 u119 119),Z7057,(R Z1179 u119 119),(R Z1179 u119 119)⟩,Z2080,Z3498⟩,⟨⟨(R u68 Z377 68),(R Z5522 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1392 u123 123),Z7305,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u111 (R (R Z2450 u79 79) u109 109) 111),Z3756⟩,⟨⟨Z654,(R Z5669 u106 106),Z654,Z654⟩,Z1572,(R u53 Z2817 53),Z4188⟩,⟨⟨(R u4 Z973 4),Z6782,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u117 Z1900 117),(R u121 (R u117 Z3136 117) 121),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5340 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1232 u96 96),Z7112,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2198,Z3572⟩,⟨⟨Z446,(R (R Z5593 u32 32) u96 96),Z446,Z446⟩,⟨(R Z1445 u96 96),Z7357,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u114 Z2602 114),Z3833⟩,⟨⟨Z710,(R Z5781 u106 106),Z710,Z710⟩,(R u65 Z1698 65),(R (R (R Z2907 u118 118) u119 119) u128 128),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨Z1023,Z6869,Z1023,Z1023⟩,(R u110 Z1959 110),(R u64 Z3272 64),(R (R Z4969 u79 79) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),Z6891,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z1973 u118 118),(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨Z228,(R (R Z5345 u32 32) u96 96),Z228,Z228⟩,⟨(R u57 Z1242 57),Z7131,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2217,Z3585⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5599 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1471,Z7398,Z1471,Z1471⟩,Z2623,Z3854⟩,⟨⟨Z719,Z5981,Z719,Z719⟩,Z1713,(R u57 Z2916 57),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5029 u79 79) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,Z6922,Z1102,Z1102⟩,Z2030,Z3380⟩,⟨⟨Z301,Z5428,Z301,Z301⟩,⟨Z1313,Z7191,Z1313,Z1313⟩,Z2267,Z3647⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,Z7434,Z1505,Z1505⟩,(R u114 Z2706 114),Z3890⟩,⟨⟨Z811,Z6719,Z811,Z811⟩,Z1816,(R u57 Z2952 57),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5120 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,Z6944,Z1153,Z1153⟩,Z2064,Z3458⟩,⟨⟨(R u4 Z346 4),(R (R Z5509 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1364,Z7281,Z1364,Z1364⟩,(R u110 Z2388 110),Z3722⟩,⟨⟨Z602,(R (R Z5637 u32 32) u96 96),Z602,Z602⟩,⟨(R (R Z1549 u78 78) u96 96),Z7506,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2751 117),(R Z4103 u79 79)⟩,⟨⟨Z917,Z6759,Z917,Z917⟩,(R u68 Z1859 68),(R u64 Z3070 64),(R Z4795 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5240 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),Z7063,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u57 Z2089 57),Z3533⟩,⟨⟨(R u1 Z398 1),(R Z5547 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1419 u32 32),Z7334,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2472,Z3787⟩,⟨⟨Z663,(R Z5713 u106 106),Z663,Z663⟩,Z1597,(R u53 Z2822 53),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u4 Z986 4),Z6791,(R u4 Z986 4),(R u4 Z986 4)⟩,Z1924,(R Z3183 u46 46),(R Z4855 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),Z6902,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2001 u47 47),Z3321⟩,⟨⟨Z249,(R (R Z5350 u32 32) u96 96),Z249,Z249⟩,⟨(R u121 Z1265 121),Z7175,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2224,Z3591⟩,⟨⟨Z512,(R (R Z5604 u32 32) u96 96),Z512,Z512⟩,⟨Z1475,Z7404,Z1475,Z1475⟩,Z2649,Z3873⟩,⟨⟨(R Z731 u47 47),Z6125,(R Z731 u47 47),(R Z731 u47 47)⟩,(R u114 Z1744 114),(R u57 Z2921 57),(R (R Z4460 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5053 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1108,Z6926,Z1108,Z1108⟩,Z2044,Z3388⟩,⟨⟨Z310,(R (R (R Z5433 u32 32) u96 96) u106 106),Z310,Z310⟩,⟨Z1320,Z7195,Z1320,Z1320⟩,Z2278,Z3682⟩,⟨⟨(R u4 Z561 4),(R (R Z5622 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,Z7444,Z1509,Z1509⟩,Z2717,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z845 65),Z6733,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1827 4),(R u57 Z3002 57),(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5126 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1158,Z7025,Z1158,Z1158⟩,Z2068,Z3469⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1373,Z7296,Z1373,Z1373⟩,(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),Z3729⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5646 u32 32) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1564,Z7699,Z1564,Z1564⟩,(R u53 Z2757 53),(R Z4119 u79 79)⟩,⟨⟨Z941,Z6769,Z941,Z941⟩,(R u68 Z1864 68),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4819 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5245 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1215,Z7072,Z1215,Z1215⟩,(R (R Z2131 u106 106) u109 109),Z3542⟩,⟨⟨(R u65 Z422 65),(R Z5559 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1430,Z7343,Z1430,Z1430⟩,(R u111 (R u110 Z2481 110) 111),Z3803⟩,⟨⟨(R Z675 u46 46),(R (R Z5753 u106 106) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,(R (R Z1603 u79 79) u96 96),(R u64 Z2874 64),Z4344⟩,⟨⟨(R u68 Z1004 68),Z6819,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z1948 u46 46),(R Z3237 u47 47),(R (R (R Z4924 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z6909,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2007,Z3341⟩,⟨⟨Z264,(R (R Z5374 u106 106) u109 109),Z264,Z264⟩,⟨(R u121 Z1274 121),Z7179,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2239 u123 123),Z3596⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1481,Z7423,Z1481,Z1481⟩,Z2666,Z3877⟩,⟨⟨(R Z779 u32 32),Z6412,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1782,(R u57 Z2928 57),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5089 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,Z6934,Z1119,Z1119⟩,Z2054,Z3420⟩,⟨⟨(R Z332 u79 79),(R (R Z5438 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1336 u122 122),Z7228,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2292 u106 106),Z3692⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1519,Z7454,Z1519,Z1519⟩,(R u53 Z2725 53),(R Z4060 u79 79)⟩,⟨⟨Z885,Z6739,Z885,Z885⟩,(R u4 Z1834 4),(R u57 Z3012 57),Z4728⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5195 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,Z7048,Z1172,Z1172⟩,Z2077,Z3489⟩,⟨⟨(R u68 Z371 68),(R (R Z5518 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1389 u123 123),Z7300,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u111 Z2444 111),Z3738⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5650 u32 32) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1568,(R u53 Z2808 53),(R Z4160 u109 109)⟩,⟨⟨Z967,Z6774,Z967,Z967⟩,(R u53 Z1885 53),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5277 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1229 u96 96),Z7080,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2159 u46 46),Z3563⟩,⟨⟨(R u65 Z430 65),(R (R Z5589 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1442 u96 96),Z7353,(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R u110 Z2491 110),Z3809⟩,⟨⟨Z706,(R (R Z5761 u106 106) u109 109),Z706,Z706⟩,(R u65 Z1689 65),(R u64 Z2879 64),(R Z4392 u109 109)⟩,⟨⟨(R u68 Z1013 68),Z6834,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u110 Z1952 110),(R u64 Z3267 64),(R Z4957 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5014 u79 79) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1097,Z6915,Z1097,Z1097⟩,(R u111 Z2014 111),Z3357⟩,⟨⟨Z277,(R (R Z5418 u32 32) u96 96),Z277,Z277⟩,⟨Z1282,Z7183,Z1282,Z1282⟩,Z2248,Z3635⟩,⟨⟨(R Z545 u79 79),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1497,Z7427,Z1497,Z1497⟩,Z2698,Z3882⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6564,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z1808,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z4512⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5116 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,Z6938,Z1129,Z1129⟩,Z2058,Z3427⟩,⟨⟨(R u4 Z339 4),(R (R Z5442 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1346,Z7236,Z1346,Z1346⟩,(R (R Z2318 u46 46) u47 47),Z3712⟩,⟨⟨(R u68 Z587 68),(R (R Z5633 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,Z7468,Z1535,Z1535⟩,(R u53 Z2731 53),(R Z4080 u79 79)⟩,⟨⟨(R u114 Z897 114),Z6748,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u68 Z1848 68),Z3052,(R (R (R Z4755 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5236 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1181 u119 119),Z7058,(R Z1181 u119 119),(R Z1181 u119 119)⟩,Z2081,Z3500⟩,⟨⟨(R u68 Z379 68),Z5529,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1393 u123 123),Z7311,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u111 (R (R Z2451 u79 79) u109 109) 111),Z3758⟩,⟨⟨Z655,(R Z5671 u106 106),Z655,Z655⟩,Z1573,(R u53 Z2818 53),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),Z6783,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u117 Z1903 117),(R u121 (R u117 Z3142 117) 121),(R (R (R Z4834 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5341 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1233 u96 96),Z7113,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2210 u47 47),Z3575⟩,⟨⟨Z453,(R (R Z5594 u32 32) u96 96),Z453,Z453⟩,⟨(R Z1446 u96 96),Z7364,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z3835⟩,⟨⟨Z711,(R Z5787 u106 106),Z711,Z711⟩,(R u65 Z1700 65),(R (R Z2908 u118 118) u119 119),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z6872,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u110 Z1961 110),(R u64 Z3275 64),(R Z4970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),Z6892,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1977,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨Z242,(R (R Z5347 u32 32) u96 96),Z242,Z242⟩,⟨(R u57 Z1248 57),Z7137,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2219,Z3586⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1472,Z7399,Z1472,Z1472⟩,Z2634,Z3861⟩,⟨⟨Z722,Z6057,Z722,Z722⟩,Z1723,(R u57 Z2917 57),(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5032 u79 79) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1104,Z6923,Z1104,Z1104⟩,Z2033,Z3382⟩,⟨⟨Z302,Z5429,Z302,Z302⟩,⟨Z1314,Z7192,Z1314,Z1314⟩,Z2274,Z3671⟩,⟨⟨(R u4 Z555 4),(R (R Z5618 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1506,Z7435,Z1506,Z1506⟩,(R u114 Z2707 114),Z3891⟩,⟨⟨(R u1 Z814 1),Z6725,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1818,(R u57 Z2953 57),(R (R Z4560 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5123 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1154,Z6973,Z1154,Z1154⟩,Z2065,Z3462⟩,⟨⟨(R u4 Z347 4),(R (R Z5510 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1368,Z7293,Z1368,Z1368⟩,(R u110 (R (R Z2395 u106 106) u109 109) 110),Z3725⟩,⟨⟨Z603,(R (R Z5643 u32 32) u96 96),Z603,Z603⟩,⟨(R (R Z1550 u78 78) u96 96),Z7510,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u119 119),(R Z4104 u79 79)⟩,⟨⟨Z935,Z6764,Z935,Z935⟩,(R u68 Z1860 68),(R u64 Z3071 64),(R (R (R Z4800 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5242 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),Z7066,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u57 Z2095 57),Z3538⟩,⟨⟨(R u65 Z415 65),(R Z5551 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),Z7337,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u64 Z2473 64),Z3789⟩,⟨⟨Z664,(R Z5715 u106 106),Z664,Z664⟩,(R (R Z1600 u79 79) u96 96),Z2859,Z4312⟩,⟨⟨(R u4 Z987 4),Z6798,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1937,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R Z4861 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z6905,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2003 u47 47),Z3325⟩,⟨⟨Z250,(R (R Z5351 u32 32) u96 96),Z250,Z250⟩,⟨(R u121 Z1268 121),Z7176,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u111 Z2226 111),Z3593⟩,⟨⟨Z515,(R (R Z5605 u32 32) u96 96),Z515,Z515⟩,⟨Z1476,Z7406,Z1476,Z1476⟩,(R (R (R Z2660 u113 113) u119 119) u123 123),Z3874⟩,⟨⟨Z759,Z6245,Z759,Z759⟩,(R Z1760 u106 106),(R u57 Z2922 57),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5054 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1110,Z6927,Z1110,Z1110⟩,Z2051,Z3413⟩,⟨⟨(R Z328 u79 79),(R (R Z5434 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1325,Z7196,Z1325,Z1325⟩,(R Z2289 u106 106),Z3684⟩,⟨⟨(R u4 Z563 4),(R (R Z5623 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1510,Z7447,Z1510,Z1510⟩,(R u53 Z2721 53),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u65 Z849 65),Z6736,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1828 4),(R u57 Z3003 57),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5128 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1161,Z7037,Z1161,Z1161⟩,Z2070,Z3471⟩,⟨⟨(R u68 Z361 68),(R (R Z5514 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1378,Z7297,Z1378,Z1378⟩,(R u111 Z2432 111),Z3733⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5647 u32 32) u96 96),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1565,Z7718,Z1565,Z1565⟩,(R u53 Z2761 53),(R Z4120 u79 79)⟩,⟨⟨Z961,Z6770,Z961,Z961⟩,Z1871,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5246 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1218,Z7073,Z1218,Z1218⟩,Z2150,Z3546⟩,⟨⟨(R u65 Z424 65),Z5582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1435,Z7344,Z1435,Z1435⟩,(R u111 (R u110 Z2482 110) 111),Z3805⟩,⟨⟨(R Z676 u46 46),(R Z5757 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,(R (R Z1604 u79 79) u96 96),(R u64 Z2876 64),Z4360⟩,⟨⟨(R u68 Z1006 68),Z6823,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z1949 u46 46),(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z4939 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z6910,Z1070,Z1070⟩,(R u111 Z2008 111),Z3351⟩,⟨⟨Z270,(R Z5381 u106 106),Z270,Z270⟩,⟨(R u121 Z1276 121),Z7180,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2242,Z3613⟩,⟨⟨(R Z541 u79 79),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1485,Z7424,Z1485,Z1485⟩,(R u114 Z2693 114),Z3878⟩,⟨⟨Z780,Z6497,Z780,Z780⟩,Z1787,(R u57 Z2929 57),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5095,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1124 u118 118),Z6935,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2055,Z3422⟩,⟨⟨(R Z333 u79 79),(R (R Z5439 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1338 u122 122),Z7229,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2293,Z3696⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1520,Z7455,Z1520,Z1520⟩,(R u53 Z2726 53),(R Z4064 u79 79)⟩,⟨⟨(R Z887 u50 50),Z6742,(R Z887 u50 50),(R Z887 u50 50)⟩,(R u4 Z1836 4),(R u57 Z3013 57),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5209 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1177 u119 119),Z7053,(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z2078,Z3491⟩,⟨⟨(R u68 Z372 68),(R (R Z5519 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1390 u123 123),Z7301,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u111 (R Z2448 u109 109) 111),Z3739⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5651 u32 32) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,Z1569,(R u53 Z2809 53),Z4172⟩,⟨⟨Z968,Z6777,Z968,Z968⟩,(R u53 Z1888 53),(R u57 (R u53 Z3122 53) 57),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5314 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1230 u96 96),Z7107,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2161 u46 46),Z3566⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1443 u96 96),Z7355,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u110 Z2493 110),Z3823⟩,⟨⟨Z707,(R Z5770 u106 106),Z707,Z707⟩,(R u65 Z1692 65),Z2904,Z4412⟩,⟨⟨(R u68 Z1015 68),Z6848,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1954,(R u64 Z3269 64),(R Z4964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5017 u79 79) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,Z6917,Z1098,Z1098⟩,(R u111 Z2018 111),Z3373⟩,⟨⟨(R Z279 u78 78),Z5420,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1288,Z7186,Z1288,Z1288⟩,Z2254,Z3641⟩,⟨⟨Z546,(R (R (R Z5614 u32 32) u96 96) u106 106),Z546,Z546⟩,⟨Z1498,Z7428,Z1498,Z1498⟩,Z2699,Z3884⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z6713,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,Z1813,(R u57 Z2947 57),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,Z6939,Z1135,Z1135⟩,Z2059,Z3428⟩,⟨⟨(R u4 Z340 4),Z5455,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1347,Z7248,Z1347,Z1347⟩,(R (R Z2319 u46 46) u47 47),Z3718⟩,⟨⟨(R u68 Z590 68),(R (R Z5634 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1544,Z7469,Z1544,Z1544⟩,(R u53 Z2732 53),(R (R Z4084 u79 79) u106 106)⟩,⟨⟨(R u114 Z899 114),Z6749,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u68 Z1851 68),Z3062,(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z7059,Z1182,Z1182⟩,Z2082,Z3501⟩,⟨⟨Z384,Z5533,Z384,Z384⟩,⟨Z1394,Z7323,Z1394,Z1394⟩,(R u111 (R (R Z2453 u79 79) u109 109) 111),Z3762⟩,⟨⟨Z657,(R Z5684 u109 109),Z657,Z657⟩,Z1590,(R u53 Z2819 53),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),Z6784,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u117 Z1907 117),(R u121 (R u117 Z3149 117) 121),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1234 u96 96),Z7116,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2212 u47 47),Z3581⟩,⟨⟨Z459,(R (R Z5595 u32 32) u96 96),Z459,Z459⟩,⟨Z1447,Z7365,Z1447,Z1447⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z3837⟩,⟨⟨Z713,(R Z5791 u109 109),Z713,Z713⟩,(R u65 Z1703 65),(R (R (R Z2909 u118 118) u119 119) u128 128),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u53 Z1030 53),Z6884,(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z1963,(R u64 Z3276 64),(R Z4972 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),Z6896,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1984,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨Z243,(R (R Z5348 u32 32) u96 96),Z243,Z243⟩,⟨(R u57 Z1253 57),Z7161,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u111 Z2220 111),Z3587⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5601 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1473,Z7400,Z1473,Z1473⟩,Z2635,Z3866⟩,⟨⟨(R Z728 u47 47),Z6105,(R Z728 u47 47),(R Z728 u47 47)⟩,Z1734,(R u57 Z2918 57),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5040 u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,Z6924,Z1105,Z1105⟩,Z2035,Z3385⟩,⟨⟨Z303,(R (R Z5431 u32 32) u96 96),Z303,Z303⟩,⟨Z1315,Z7193,Z1315,Z1315⟩,Z2275,Z3675⟩,⟨⟨(R u4 Z557 4),(R (R Z5620 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,Z7438,Z1507,Z1507⟩,Z2709,Z3892⟩,⟨⟨(R u65 Z840 65),Z6726,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1822 4),(R u57 Z2956 57),(R Z4580 u106 106)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z5124 u32 32) u96 96),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1156,Z6976,Z1156,Z1156⟩,Z2066,Z3465⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1370,Z7294,Z1370,Z1370⟩,(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),Z3726⟩,⟨⟨Z609,(R (R Z5644 u32 32) u96 96),Z609,Z609⟩,⟨(R (R Z1552 u78 78) u96 96),Z7661,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2755 53),(R Z4112 u79 79)⟩,⟨⟨Z938,Z6767,Z938,Z938⟩,(R u68 Z1862 68),Z3098,(R Z4810 u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z5243 u32 32) u96 96),Z175,Z175⟩,⟨Z1211,Z7070,Z1211,Z1211⟩,(R u121 Z2123 121),Z3539⟩,⟨⟨(R u65 Z418 65),Z5556,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1424,Z7338,Z1424,Z1424⟩,(R u64 Z2474 64),Z3791⟩,⟨⟨Z666,Z5720,Z666,Z666⟩,(R Z1601 u96 96),(R u64 Z2868 64),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),Z6809,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1940,Z3211,(R (R Z4876 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z6906,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2004,Z3331⟩,⟨⟨Z251,(R Z5353 u106 106),Z251,Z251⟩,⟨(R u121 Z1270 121),Z7177,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u111 Z2228 111),Z3594⟩,⟨⟨Z517,(R (R Z5606 u32 32) u96 96),Z517,Z517⟩,⟨Z1478,Z7411,Z1478,Z1478⟩,(R (R (R Z2661 u113 113) u119 119) u123 123),Z3875⟩,⟨⟨Z760,Z6260,Z760,Z760⟩,Z1765,(R u57 Z2926 57),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5060 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,Z6930,Z1113,Z1113⟩,Z2052,Z3415⟩,⟨⟨(R Z329 u79 79),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1326,Z7197,Z1326,Z1326⟩,(R Z2290 u106 106),Z3686⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1517,Z7448,Z1517,Z1517⟩,(R u53 Z2722 53),(R Z4052 u79 79)⟩,⟨⟨(R u65 Z851 65),Z6737,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u4 Z1831 4),(R u57 Z3010 57),Z4672⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5135,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,Z7038,Z1163,Z1163⟩,Z2071,Z3472⟩,⟨⟨(R u68 Z366 68),(R (R Z5516 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1379,Z7298,Z1379,Z1379⟩,(R u111 Z2433 111),Z3735⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5648 u32 32) u96 96),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1566,Z7754,Z1566,Z1566⟩,(R u53 Z2762 53),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z964,Z6772,Z964,Z964⟩,(R u53 Z1874 53),(R (R Z3104 u122 122) u128 128),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5248 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1221,Z7076,Z1221,Z1221⟩,Z2151,Z3550⟩,⟨⟨(R u65 Z427 65),(R (R Z5587 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1436,Z7347,Z1436,Z1436⟩,(R u111 (R u110 Z2484 110) 111),Z3806⟩,⟨⟨(R Z677 u46 46),(R Z5759 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,Z1659,(R u64 Z2877 64),Z4368⟩,⟨⟨(R u68 Z1008 68),Z6827,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z1950 u46 46),(R u64 Z3265 64),(R (R (R Z4953 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4999 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z6911,Z1076,Z1076⟩,Z2010,Z3353⟩,⟨⟨(R Z275 u78 78),Z5388,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1277 121),Z7181,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2243,Z3620⟩,⟨⟨Z543,(R (R (R Z5610 u32 32) u96 96) u106 106),Z543,Z543⟩,⟨Z1495,Z7425,Z1495,Z1495⟩,(R u114 Z2694 114),Z3880⟩,⟨⟨(R Z783 u32 32),Z6513,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1789,(R u121 Z2940 121),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5102 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1125 u118 118),Z6936,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2056,Z3424⟩,⟨⟨Z334,(R (R Z5440 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1339 u122 122),Z7232,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2294 u106 106),Z3707⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1531,Z7456,Z1531,Z1531⟩,(R u53 Z2728 53),(R Z4068 u79 79)⟩,⟨⟨(R Z888 u50 50),Z6743,(R Z888 u50 50),(R Z888 u50 50)⟩,(R u4 Z1837 4),(R u57 Z3014 57),(R (R Z4744 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5222 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1178 u119 119),Z7056,(R Z1178 u119 119),(R Z1178 u119 119)⟩,Z2079,Z3495⟩,⟨⟨(R u68 Z373 68),(R (R Z5520 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1391 u123 123),Z7302,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u111 (R (R Z2449 u79 79) u109 109) 111),Z3741⟩,⟨⟨Z653,(R (R Z5652 u32 32) u96 96),Z653,Z653⟩,Z1570,(R u53 Z2810 53),Z4180⟩,⟨⟨Z969,Z6781,Z969,Z969⟩,(R u53 Z1891 53),(R u57 (R u53 Z3123 53) 57),(R (R (R Z4831 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5327 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1231,Z7108,Z1231,Z1231⟩,Z2189,Z3568⟩,⟨⟨Z440,(R (R Z5591 u32 32) u96 96),Z440,Z440⟩,⟨Z1444,Z7356,Z1444,Z1444⟩,(R u57 (R u53 Z2518 53) 57),Z3830⟩,⟨⟨Z708,(R Z5773 u106 106),Z708,Z708⟩,(R u65 Z1694 65),(R (R (R Z2906 u118 118) u119 119) u128 128),Z4420⟩,⟨⟨(R u68 Z1016 68),Z6851,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u110 Z1955 110),(R u64 Z3270 64),(R (R (R Z4966 u32 32) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5026 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z6920,Z1100,Z1100⟩,(R u111 Z2021 111),Z3375⟩,⟨⟨(R Z280 u78 78),Z5422,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1302,Z7189,Z1302,Z1302⟩,Z2264,Z3642⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,Z7429,Z1499,Z1499⟩,Z2701,Z3885⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z6715,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,Z1814,(R u57 Z2949 57),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5118 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1150,Z6940,Z1150,Z1150⟩,Z2060,Z3451⟩,⟨⟨(R u4 Z341 4),(R Z5473 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,Z7259,Z1349,Z1349⟩,(R Z2320 u46 46),Z3719⟩,⟨⟨(R u68 Z592 68),(R (R Z5635 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7474,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2735 53),(R Z4088 u79 79)⟩,⟨⟨(R u114 Z908 114),Z6751,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u68 Z1853 68),(R u64 Z3064 64),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5238 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1186,Z7061,Z1186,Z1186⟩,Z2083,Z3527⟩,⟨⟨Z387,Z5538,Z387,Z387⟩,⟨Z1398,Z7332,Z1398,Z1398⟩,Z2454,Z3763⟩,⟨⟨Z658,(R Z5708 u106 106),Z658,Z658⟩,Z1592,(R u53 Z2820 53),(R Z4216 u106 106)⟩,⟨⟨(R u4 Z982 4),Z6787,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u117 Z1909 117),Z3158,(R (R (R Z4836 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5343 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,Z7118,Z1235,Z1235⟩,(R Z2215 u47 47),Z3582⟩,⟨⟨Z461,(R (R Z5597 u32 32) u96 96),Z461,Z461⟩,⟨Z1469,Z7383,Z1469,Z1469⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z3839⟩,⟨⟨Z716,(R Z5793 u109 109),Z716,Z716⟩,(R Z1706 u113 113),(R (R Z2911 u118 118) u128 128),(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨(R u53 Z1032 53),Z6885,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u110 Z1965 110),(R u64 Z3278 64),(R Z4977 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20982 ok20982)
