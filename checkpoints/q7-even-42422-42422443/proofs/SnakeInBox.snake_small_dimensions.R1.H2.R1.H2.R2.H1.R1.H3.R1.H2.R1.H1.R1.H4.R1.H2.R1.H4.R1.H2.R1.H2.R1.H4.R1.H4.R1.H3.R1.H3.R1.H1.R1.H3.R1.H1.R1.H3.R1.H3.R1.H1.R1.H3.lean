import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s16975 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135030259721961524) (lf 155653) (lf 155653)) (node (lf 1405189058262794264) (lf 6493992592248802672672) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 136904835915977) (lf 3482023)) (node (node (lf 918828891648401540) (lf 119861129461846) (lf 918828891648401540) (lf 918828891648401540)) (lf 7896134315035445444742) (lf 7852564533) (lf 688133)) (node (node (lf 10404368996933625331722) (lf 8486511197877514797142) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 8855378520966094717072) (lf 141304359002353) (lf 688156)) (node (node (lf 12416589993) (lf 6493974567954688507918) (lf 12416589993) (lf 12416589993)) (lf 139103322218715) (lf 3522875) (lf 138550143057966))) (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (node (lf 103366643826842) (lf 990888686051000356) (lf 103366643826842) (lf 103366643826842)) (lf 2072749) (lf 3506557)) (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 13490512069) (lf 2023639) (lf 16107217008)) (node (node (lf 1269903) (lf 9372081019704308629600) (lf 1269903) (lf 1269903)) (lf 1531287650685304900) (lf 3514795) (lf 113255335444508)) (node (node (lf 11879686285) (lf 828750302298964000) (lf 11879686285) (lf 11879686285)) (lf 1794263) (lf 3457357) (lf 8265105211006091182126))) (node (node (node (lf 335889) (lf 8855446063959214129210) (lf 335889) (lf 335889)) (node (lf 16912982202) (lf 1044956071641022512) (lf 16912982202) (lf 16912982202)) (lf 13577312605488242360368) (lf 126452763508764)) (node (node (lf 14161191059) (lf 139654889193596) (lf 14161191059) (lf 14161191059)) (lf 1495237412451287052) (lf 141303956054201) (lf 981897977390645326)) (node (node (lf 55528894275619) (lf 120958896332860) (lf 55528894275619) (lf 55528894275619)) (lf 1777753) (lf 3227927) (lf 1144008871808237612)) (node (node (lf 11215841098488869093392) (lf 972878684514615352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123709890961617) (lf 3227993) (lf 9372062977818008420398))) (node (node (node (lf 1812045835) (lf 123159127523406) (lf 1812045835) (lf 1812045835)) (node (lf 4765294659) (lf 1153049060572987452) (lf 4765294659) (lf 4765294659)) (lf 811059) (lf 1008901982968873006)) (node (node (lf 3825410071) (lf 9298276019115222040654) (lf 3825410071) (lf 3825410071)) (lf 13893165199) (lf 1711436586065756220) (lf 1135030259721961479)) (node (node (lf 1384489) (lf 1153006176397639692) (lf 1384489) (lf 1384489)) (lf 1117015867454570696) (lf 3375405) (lf 9371909854331165917228)) (node (node (lf 12550824099) (lf 17181671572) (lf 12550824099) (lf 12550824099)) (lf 108203214782563847118798918) (lf 3424613) (lf 17046683700)))) (node (node (node (node (lf 548883) (lf 1144046255204073524) (lf 548883) (lf 548883)) (node (lf 1531963) (lf 1153018272367902752) (lf 1531963) (lf 1531963)) (lf 1117024664621220008) (lf 3252619)) (node (node (lf 13892968591) (lf 131955757547606) (lf 13892968591) (lf 13892968591)) (lf 8486466157489704943750) (lf 8523817079) (lf 14362386518)) (node (node (lf 981886983751221386) (lf 9298276023513268551766) (lf 981886983751221386) (lf 981886983751221386)) (lf 1728595) (lf 141304358904033) (lf 819228)) (node (node (lf 3959791659) (lf 1153024868229808142) (lf 3959791659) (lf 3959791659)) (lf 1135030266232520908) (lf 3178821) (lf 9371864819434403758126))) (node (node (node (lf 1155205) (lf 927843783457488954) (lf 1155205) (lf 1155205)) (node (lf 33539064504349) (lf 1153029267752779812) (lf 33539064504349) (lf 33539064504349)) (lf 7584211023) (lf 3408255)) (node (node (lf 14026940559) (lf 139653010145376) (lf 14026940559) (lf 14026940559)) (lf 14027399365) (lf 13872496543863466164312) (lf 16912523388)) (node (node (lf 1564815) (lf 103364025933884) (lf 1564815) (lf 1564815)) (lf 48934106488855) (lf 3227913) (lf 139646433132572)) (node (node (lf 34637904994347) (lf 120957017686048) (lf 34637904994347) (lf 34637904994347)) (lf 17114521807) (lf 3457359) (lf 8265123225404600696878))) (node (node (node (lf 1187973) (lf 113263388508236) (lf 1187973) (lf 1187973)) (node (lf 69823216705583) (lf 1153024871048380472) (lf 69823216705583) (lf 69823216705583)) (lf 141303419314385) (lf 783720902088310828)) (node (node (lf 83572884127876) (lf 1144027563506171982) (lf 83572884127876) (lf 83572884127876)) (lf 121510062301325) (lf 9187586568371679461560) (lf 126452763508820)) (node (node (lf 774711505958748292) (lf 6493893502061884063756) (lf 774711505958748292) (lf 774711505958748292)) (lf 48934106603545) (lf 3195163) (lf 113261241024556)) (node (node (lf 797232803100295312) (lf 120958896734268) (lf 797232803100295312) (lf 797232803100295312)) (lf 123709622460577) (lf 3440987) (lf 1144016568389681204))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (node (lf 97926681079912863791333380) (lf 1153049061109858372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007219) (lf 1144009971790233646)) (node (node (lf 5973155865) (lf 1144031961552699476) (lf 5973155865) (lf 5973155865)) (lf 62127843434573) (lf 141304224522429) (lf 1080990363332509798)) (node (node (lf 3825541157) (lf 1153009474932572172) (lf 3825541157) (lf 3825541157)) (lf 9150593986187843141784) (lf 3244337) (lf 1008901980485484590)) (node (node (lf 11363716799950966136882) (lf 7305658333195195957270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 135255501365446) (lf 3424615) (lf 1135020364117164084)))) (node (node (node (node (lf 1335429) (lf 12482936890) (lf 1335429) (lf 1335429)) (node (lf 94905178115550791936065562) (lf 7305793446681575456800) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 811083) (lf 3449251)) (node (node (lf 2214731791) (lf 123159932829786) (lf 2214731791) (lf 2214731791)) (lf 5973286983) (lf 7986798679) (lf 14630469639)) (node (node (lf 33537319477261) (lf 9298167939321234718810) (lf 33537319477261) (lf 33537319477261)) (lf 5704933395) (lf 1157564759124410592) (lf 16912449564)) (node (node (lf 26941055082509) (lf 828744804740825110) (lf 26941055082509) (lf 26941055082509)) (lf 1843419) (lf 3162439) (lf 8265069182209072152622))) (node (node (node (lf 122887) (lf 9371873833230728282170) (lf 122887) (lf 122887)) (node (lf 68723570860061) (lf 990895283926171696) (lf 68723570860061) (lf 68723570860061)) (lf 8523735119) (lf 3539327)) (node (node (lf 11879587985) (lf 131956831289446) (lf 11879587985) (lf 11879587985)) (lf 15638143177) (lf 141303956299961) (lf 963882479369502796)) (node (node (lf 1297054836503805968) (lf 846766896543399972) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 14564384979) (lf 3178765) (lf 123152013983772)) (node (node (lf 34637770711055) (lf 882795696850763812) (lf 34637770711055) (lf 34637770711055)) (lf 1144037465285902542) (lf 3424597) (lf 9371927869829187059758))) (node (node (node (lf 1253521) (lf 123158993305676) (lf 1253521) (lf 1253521)) (node (lf 17114325179) (lf 990900782289698876) (lf 17114325179) (lf 17114325179)) (lf 974965) (lf 1035922481221517356)) (node (node (lf 1252013892092182534) (lf 9371909873022863589454) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1695823) (lf 1040507) (lf 117656670470230)) (node (node (lf 10846892702916925472774) (lf 738671712144752652) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 66526963769429) (lf 3178785) (lf 123156845821996)) (node (node (lf 1080961229026295952) (lf 1044942875622441028) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 811075) (lf 3318163) (lf 14362001460))) (node (node (node (lf 42334217805837) (lf 14630469716) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630279) (lf 140752254074968) (lf 1630279) (lf 1630279)) (lf 8389599349) (lf 112159112134708)) (node (node (lf 12416393365) (lf 1080987063388209236) (lf 12416393365) (lf 12416393365)) (lf 62128917192781) (lf 14093884496544902529086) (lf 94563637493788)) (node (node (lf 7046897705) (lf 990895281510252556) (lf 7046897705) (lf 7046897705)) (lf 1558312547387064346) (lf 3424565) (lf 113261375242286)) (node (node (lf 12416508055) (lf 990879889286758426) (lf 12416508055) (lf 12416508055)) (lf 62129454243941) (lf 3359083) (lf 139646433132596)))) (node (node (node (node (lf 1597579) (lf 12483067962) (lf 1597579) (lf 1597579)) (node (lf 103916399648923) (lf 1153035864554209312) (lf 103916399648923) (lf 103916399648923)) (lf 2072817) (lf 3391869)) (node (node (lf 3288473613) (lf 136354072559706) (lf 3288473613) (lf 3288473613)) (lf 7047028805) (lf 2040055) (lf 1089636)) (node (node (lf 1319063) (lf 9298194964217533874272) (lf 1319063) (lf 1319063)) (lf 981902380672499858) (lf 3162371) (lf 1080976068271767580)) (node (node (lf 11068316686594672459788) (lf 846761402273595418) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1843407) (lf 3342663) (lf 963865983540953134))) (node (node (node (lf 1171591) (lf 8265105217603160948794) (lf 1171591) (lf 1171591)) (node (lf 68723570745373) (lf 1153029268558086192) (lf 68723570745373) (lf 68723570745373)) (lf 62129856716849) (lf 1089564)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 1679437) (lf 136905641238745) (lf 1080976069681348684)) (node (node (lf 123156108083344) (lf 882808887701962812) (lf 123156108083344) (lf 123156108083344)) (lf 119311441649815) (lf 3211535) (lf 1144050653250650140)) (node (node (lf 104465350049934) (lf 140748629639206) (lf 104465350049934) (lf 104465350049934)) (lf 193520556769312) (lf 3424599) (lf 1116988373153382446))) (node (node (node (lf 1646745) (lf 139651667968076) (lf 1646745) (lf 1646745)) (node (lf 1564847) (lf 990910677894496316) (lf 1564847) (lf 1564847)) (lf 974947) (lf 11678031918)) (node (node (lf 1253527) (lf 8486511193479468286030) (lf 1253527) (lf 1253527)) (lf 12322920480632667160590) (lf 208915598884980) (lf 1135026961791287386)) (node (node (lf 11745419427) (lf 936830095749414924) (lf 11745419427) (lf 11745419427)) (lf 136904298930391) (lf 3309861) (lf 138550008840236)) (node (node (lf 3557187603) (lf 140751448211536) (lf 3557187603) (lf 3557187603)) (lf 13134604255219359170596) (lf 3490145) (lf 15435874356))) (node (node (node (lf 774698310208405636) (lf 16107044948) (lf 774698310208405636) (lf 774698310208405636)) (lf 98531217821732469624815622) (lf 8389566565) (lf 102263507550266)) (node (node (lf 14564139161) (lf 1144050653250650196) (lf 14564139161) (lf 14564139161)) (lf 132505178595533) (lf 17249067255) (lf 12482723868)) (node (node (lf 15637749927) (lf 140752253452300) (lf 15637749927) (lf 15637749927)) (lf 14832853147) (lf 3391803) (lf 123156980039726)) (node (node (lf 1107989974287270038) (lf 1153024869035114522) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 66528037642341) (lf 3539307) (lf 1135026961187029044))))) (node (node (node (node (node (lf 548869) (lf 1144037459110920244) (lf 548869) (lf 548869)) (node (lf 16711622825) (lf 6789140497428692369440) (lf 16711622825) (lf 16711622825)) (lf 136905372803273) (lf 3359091)) (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 8486430125394151096454) (lf 7852433461) (lf 1089620)) (node (node (lf 12550627475) (lf 8855446079352376918102) (lf 12550627475) (lf 12550627475)) (lf 8855446076609906966672) (lf 141304359002337) (lf 14362001436)) (node (node (lf 15637815465) (lf 990888684574605326) (lf 15637815465) (lf 15637815465)) (lf 139103322218701) (lf 3309887) (lf 139649654702126))) (node (node (node (lf 106501) (lf 139650460008506) (lf 106501) (lf 106501)) (node (lf 104466155454618) (lf 1153018272636338212) (lf 104466155454618) (lf 104466155454618)) (lf 1679533) (lf 3539325)) (node (node (lf 9731956877) (lf 131956428636256) (lf 9731956877) (lf 9731956877)) (lf 14027399367) (lf 2039929) (lf 16643981317)) (node (node (lf 1564827) (lf 9298276032309361573990) (lf 1564827) (lf 1564827)) (lf 1531287650886656068) (lf 3383707) (lf 963883575726948380)) (node (node (lf 103915460010125) (lf 846764700808478752) (lf 103915460010125) (lf 103915460010125)) (lf 17114554575) (lf 3490125) (lf 8855401021365870575662))) (node (node (node (lf 598057) (lf 9298167921729048674362) (lf 598057) (lf 598057)) (node (lf 138551150198956) (lf 140752253747248) (lf 138551150198956) (lf 138551150198956)) (lf 1657386792661942320) (lf 136348368306204)) (node (node (lf 12013756563) (lf 9371873843126332932172) (lf 12013756563) (lf 12013756563)) (lf 1495239061920055308) (lf 136904835801273) (lf 113258623959118)) (node (node (lf 55528894341157) (lf 1044938474623098940) (lf 55528894341157) (lf 55528894341157)) (lf 53332287348821) (lf 3277079) (lf 102266124582956)) (node (node (lf 11216124826914795094032) (lf 120958628298808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 141302345474257) (lf 3277145) (lf 12482723892))) (node (node (node (lf 1812062219) (lf 13825245262) (lf 1812062219) (lf 1812062219)) (node (lf 13356277955) (lf 140752253861950) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 1080959577006932014)) (node (node (lf 5972893719) (lf 9372062995410194464846) (lf 5972893719) (lf 5972893719)) (lf 114363102445710) (lf 208915598835772) (lf 126452763508836)) (node (node (lf 3825541159) (lf 6493974566855176880140) (lf 3825541159) (lf 3825541159)) (lf 1008925627905540248) (lf 3440941) (lf 9298167914032467279916)) (node (node (lf 12550824083) (lf 140753058824296) (lf 12550824083) (lf 12550824083)) (lf 108203214782563847118798886) (lf 3457381) (lf 1144026463994478644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653250650164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94905178124558541550665770) (lf 7969822190140798730272) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 909411) (lf 3375481)) (node (node (lf 7600842263877932630150) (lf 136353804124246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1646665) (lf 8121147479) (lf 14362001415)) (node (node (lf 18143888236557) (lf 9372062999808240975958) (lf 18143888236557) (lf 18143888236557)) (lf 5839167571) (lf 141304224751857) (lf 15435874332)) (node (node (lf 3959808043) (lf 990900779202691086) (lf 3959808043) (lf 3959808043)) (lf 138553297944780) (lf 3195205) (lf 927837186387722286))) (node (node (node (lf 1220741) (lf 7896134307331279798330) (lf 1220741) (lf 1220741)) (node (lf 68723570860085) (lf 1153018272770555942) (lf 68723570860085) (lf 68723570860085)) (lf 7584210991) (lf 3441023)) (node (node (lf 10805715085) (lf 15435874404) (lf 10805715085) (lf 10805715085)) (lf 14564270277) (lf 13872496543863466164280) (lf 17046741118)) (node (node (lf 855771900466610318) (lf 846759199962005526) (lf 855771900466610318) (lf 855771900466610318)) (lf 12618104419557713788998) (lf 3260681) (lf 1117010363385823260)) (node (node (lf 26941189316623) (lf 140748226986016) (lf 26941189316623) (lf 26941189316623)) (lf 1761487) (lf 3342673) (lf 981880382990008366))) (node (node (node (lf 1253509) (lf 13690896460) (lf 1253509) (lf 1253509)) (node (lf 174826577149998) (lf 1153025970828460092) (lf 174826577149998) (lf 174826577149998)) (lf 132506789224625) (lf 11543085061)) (node (node (lf 10000416900) (lf 8043744299713359953998) (lf 10000416900) (lf 10000416900)) (lf 14027432077) (lf 9445854497302006923448) (lf 131950321729620)) (node (node (lf 92370051022980) (lf 6936615359831718608908) (lf 92370051022980) (lf 92370051022980)) (lf 53332287348809) (lf 3244315) (lf 11543412780)) (node (node (lf 1080961229026328744) (lf 140750106034236) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9445746396616225063072) (lf 3473755) (lf 13690830900))) (node (node (node (lf 1155085) (lf 138552290541646) (lf 1155085) (lf 1155085)) (node (lf 918844288368394372) (lf 8560226107782356140102) (lf 918844288368394372) (lf 918844288368394372)) (lf 2023603) (lf 102263507337268)) (node (node (lf 12416393367) (lf 1135026961187029076) (lf 12416393367) (lf 12416393367)) (lf 62127843434569) (lf 16980353213) (lf 1135033558861054054)) (node (node (lf 7046766629) (lf 7231916387398939181068) (lf 7046766629) (lf 7046766629)) (lf 1117015867454455960) (lf 3260721) (lf 1144009971319865390)) (node (node (lf 11363716799950764785700) (lf 1153018271696814102) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 135255501365414) (lf 3457383) (lf 1144027563506122804)))) (node (node (node (node (lf 1597573) (lf 117660227125306) (lf 1597573) (lf 1597573)) (node (lf 94905178124557991190806554) (lf 7674728328156437577760) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 811051) (lf 3187075)) (node (node (lf 3288473615) (lf 14630551642) (lf 3288473615) (lf 3288473615)) (lf 7047028807) (lf 17114800375) (lf 15033171973)) (node (node (lf 1279055281669775386) (lf 9371954915616207143002) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 6107619411) (lf 1157564759124345056) (lf 17046683676)) (node (node (lf 11068316686594672508964) (lf 120956346597398) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 17114603735) (lf 3211591) (lf 8855364992568851546158))) (node (node (node (lf 188423) (lf 1008908577555513402) (lf 188423) (lf 188423)) (node (lf 33538661785629) (lf 1153024870511509552) (lf 33538661785629) (lf 33538661785629)) (lf 8523735087) (lf 1089543)) (node (node (lf 14027071633) (lf 136354877866086) (lf 14027071633) (lf 14027071633)) (lf 5302231115) (lf 136905775325369) (lf 981896877879017548)) (node (node (lf 10625756950164750401552) (lf 846767996055027750) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14564384967) (lf 3195149) (lf 1080987063388209180)) (node (node (lf 97318524477583) (lf 936838892379308068) (lf 97318524477583) (lf 97318524477583)) (lf 1843297) (lf 3473749) (lf 8855446057362144362542))) (node (node (node (lf 1384593) (lf 13691027532) (lf 1384593) (lf 1384593)) (node (lf 12819325103) (lf 1153030368875036732) (lf 12819325103) (lf 12819325103)) (lf 958563) (lf 1116987274514333740)) (node (node (lf 10256777027746147745798) (lf 981897975176052814) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 44535523106831) (lf 1007707) (lf 1080981567239487574)) (node (node (lf 88859811084653856798556166) (lf 792714907673296908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103971162662587912732344344) (lf 3211553) (lf 11543543852)) (node (node (lf 1080961228892078224) (lf 140750642905156) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 811043) (lf 3375457) (lf 14630469684))) (node (node (node (lf 80999653353768227677749252) (lf 15033172052) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 56630687948871) (lf 8121131109) (lf 8926167092)) (node (node (lf 14563877013) (lf 1135030259721961556) (lf 14563877013) (lf 14563877013)) (lf 62128917192777) (lf 1720444884832141374) (lf 11677319196)) (node (node (lf 11342766245) (lf 1153024868095590412) (lf 11342766245) (lf 11342766245)) (lf 1558312547386998810) (lf 3277113) (lf 11677630510)) (node (node (lf 12819259559) (lf 1153009475872096282) (lf 12819259559) (lf 12819259559)) (lf 66527500755045) (lf 3391851) (lf 1117010363385823284)))) (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (node (lf 104466222637234) (lf 140752253616160) (lf 104466222637234) (lf 104466222637234)) (lf 1974477) (lf 3416479)) (node (node (lf 5435957261) (lf 138553095848026) (lf 5435957261) (lf 5435957261)) (lf 5973352521) (lf 17114783975) (lf 15435874309)) (node (node (lf 1319055) (lf 9371981940512506298464) (lf 1319055) (lf 1319055)) (lf 48933972369477) (lf 3195139) (lf 1117004865827602460)) (node (node (lf 97318390243469) (lf 936833394821169178) (lf 97318390243469) (lf 97318390243469)) (lf 2089185) (lf 3375437) (lf 981880382318870574))) (node (node (node (lf 1237127) (lf 9298122885732774887482) (lf 1237127) (lf 1237127)) (node (lf 139100906021037) (lf 1153030368069730352) (lf 139100906021037) (lf 139100906021037)) (lf 62129454063665) (lf 1105948)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (lf 44535388872717) (lf 136905641107641) (lf 1117004866700378188)) (node (node (lf 2617548835) (lf 891816086956720188) (lf 2617548835) (lf 2617548835)) (lf 14430134471) (lf 3244303) (lf 95669054717996)) (node (node (lf 1450033) (lf 120958091427888) (lf 1450033) (lf 1450033)) (lf 193520556703776) (lf 3473751) (lf 1144009971320258606))) (node (node (node (lf 1646761) (lf 13825114190) (lf 1646761) (lf 1646761)) (node (lf 17114325167) (lf 1153040264479834172) (lf 17114325167) (lf 17114325167)) (lf 974931) (lf 918829990421299246)) (node (node (lf 1237139) (lf 8855446074954330406990) (lf 1237139) (lf 1237139)) (lf 14027448519) (lf 1711436586065756220) (lf 1144034161046044762)) (node (node (lf 15503515811) (lf 120956212314124) (lf 15503515811) (lf 15503515811)) (lf 136903762043081) (lf 3162407) (lf 139649520484396)) (node (node (lf 1532083) (lf 120960775782488) (lf 1532083) (lf 1532083)) (lf 13134550210374361710628) (lf 3514795) (lf 16107044916))) (node (node (node (lf 918813498284261508) (lf 16643981396) (lf 918813498284261508) (lf 918813498284261508)) (lf 98531217821735768226848774) (lf 8389566549) (lf 13690830853)) (node (node (lf 1269787) (lf 9150566962934502342742) (lf 1269787) (lf 1269787)) (lf 132506252353743) (lf 17249067199) (lf 1008908577555300380)) (node (node (lf 11879653541) (lf 140747421630478) (lf 11879653541) (lf 11879653541)) (lf 14698569883) (lf 3440955) (lf 11677761582)) (node (node (lf 1107989974287171734) (lf 990906277566218266) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 108807751456828358694338600) (lf 3285391) (lf 1144034160575987764))))) (node (node (node (node (node (lf 155659) (lf 1135033558256894004) (lf 155659) (lf 155659)) (node (lf 16711622809) (lf 6789194540624220913696) (lf 16711622809) (lf 16711622809)) (lf 136905372803241) (lf 3424627)) (node (node (lf 9961448974183116652550) (lf 14362116182) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 8486466154191170060422) (lf 16980582645) (lf 1106004)) (node (node (lf 12550627467) (lf 9298167937122211463254) (lf 12550627467) (lf 12550627467)) (lf 8855446076609906933904) (lf 141304358969585) (lf 14630469660)) (node (node (lf 15637881001) (lf 1153018271159943182) (lf 15637881001) (lf 15637881001)) (lf 123160135155916) (lf 3350935) (lf 7896125293534955274286))) (node (node (node (lf 303109) (lf 7600977394952135344186) (lf 303109) (lf 303109)) (node (lf 1548349) (lf 990895283120865316) (lf 1548349) (lf 1548349)) (lf 7584211047) (lf 3359103)) (node (node (lf 10805715087) (lf 136354475212896) (lf 10805715087) (lf 10805715087)) (lf 14564270279) (lf 66528440164409) (lf 16644087928)) (node (node (lf 1237135) (lf 846753702403866636) (lf 1237135) (lf 1237135)) (lf 1761367) (lf 3178761) (lf 1080977167783411740)) (node (node (lf 846773498580074636) (lf 936836693356052512) (lf 846773498580074636) (lf 846773498580074636)) (lf 1794255) (lf 3359055) (lf 9298122879135705120814))) (node (node (node (lf 79791760605869320014184452) (lf 9371954898024021098554) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16912982188) (lf 1153049059767681072) (lf 16912982188) (lf 16912982188)) (lf 17248952529) (lf 138547391594524)) (node (node (lf 14161240211) (lf 9298167931624653324364) (lf 14161240211) (lf 14161240211)) (lf 121510062301381) (lf 9445854497302812360920) (lf 117656670355540)) (node (node (lf 88255274378863047984037892) (lf 140750105632828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 48934106603593) (lf 3293463) (lf 8264979109117012951084)) (node (node (lf 11216124826914660876304) (lf 140749837598776) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 123709890896033) (lf 3359067) (lf 927843783054671924))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (node (lf 55531042086981) (lf 990906280384790596) (lf 55531042086981) (lf 55531042086981)) (lf 111830139851395718072385586) (lf 1116988374025961518)) (node (node (lf 3825475609) (lf 981902372551442516) (lf 3825475609) (lf 3825475609)) (lf 1712209) (lf 17249050845) (lf 139646903238756)) (node (node (lf 7046766631) (lf 7674566187574735667212) (lf 7046766631) (lf 7046766631)) (lf 1117015867454570648) (lf 3457325) (lf 9372062976718496792620)) (node (node (lf 31339638579237) (lf 7305631311597431685142) (lf 31339638579237) (lf 31339638579237)) (lf 108203214782563297027211302) (lf 3506533) (lf 963883575726948404)))) (node (node (node (node (lf 1138821) (lf 112162668904506) (lf 1138821) (lf 1138821)) (node (lf 94905178124558541550665754) (lf 990895282852429856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 909387) (lf 3408249)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 4899528773) (lf 8523800679) (lf 14630469637)) (node (node (lf 33537319477275) (lf 9372081014206750490710) (lf 33537319477275) (lf 33537319477275)) (lf 6107603027) (lf 141304224751841) (lf 16107044892)) (node (node (lf 3959775243) (lf 990910674807488526) (lf 3959775243) (lf 3959775243)) (lf 138553499295948) (lf 3293509) (lf 7896134300734210031662))) (node (node (node (lf 1351813) (lf 8043708259921224646714) (lf 1351813) (lf 1351813)) (node (lf 33539064438813) (lf 1153024869840420902) (lf 33539064438813) (lf 33539064438813)) (lf 8523735143) (lf 3473791)) (node (node (lf 11879456909) (lf 16107044964) (lf 11879456909) (lf 11879456909)) (lf 14564335817) (lf 13872496543863466033208) (lf 927853682350473292)) (node (node (lf 53328528777241) (lf 846761398985261082) (lf 53328528777241) (lf 53328528777241)) (lf 12618104419557713788950) (lf 3293449) (lf 1144031961552699420)) (node (node (lf 34637904994319) (lf 792723704303190052) (lf 34637904994319) (lf 34637904994319)) (lf 2089175) (lf 3375445) (lf 9150566940944269787182))) (node (node (node (lf 1384581) (lf 117661435084876) (lf 1384581) (lf 1384581)) (node (lf 12819325103) (lf 990899682778054716) (lf 12819325103) (lf 12819325103)) (lf 141303419117745) (lf 11543814188)) (node (node (lf 10201768068) (lf 8855401038958056620110) (lf 10201768068) (lf 10201768068)) (lf 121509793800333) (lf 9445854496202495295672) (lf 136348368306260)) (node (node (lf 94569275629700) (lf 693635715870965772) (lf 94569275629700) (lf 94569275629700)) (lf 66526963769431) (lf 3375389) (lf 117659287601196)) (node (node (lf 8855234388183685070992) (lf 120959030951998) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 827491) (lf 3490139) (lf 13825065012))) (node (node (node (lf 42333143932939) (lf 139651802185806) (lf 42333143932939) (lf 42333143932939)) (node (lf 109964384813188) (lf 1153040265822011472) (lf 109964384813188) (lf 109964384813188)) (lf 1728691) (lf 425989)) (node (node (lf 14563877015) (lf 1144034160575987796) (lf 14563877015) (lf 14563877015)) (lf 62128917192783) (lf 1153060609204125884) (lf 1144046255673950320)) (node (node (lf 3825606697) (lf 7674638245168773726220) (lf 3825606697) (lf 3825606697)) (lf 1794139) (lf 3309873) (lf 7600896323561772761134)) (node (node (lf 11363716799950966136868) (lf 990895282181341206) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 135255433986214) (lf 3228009) (lf 123151745450036)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (node (lf 105016045559987) (lf 7674737335355692335136) (lf 105016045559987) (lf 105016045559987)) (lf 614443) (lf 3219847)) (node (node (lf 5435957263) (lf 126458467762266) (lf 5435957263) (lf 5435957263)) (lf 5436416069) (lf 16712130791) (lf 15033475168)) (node (node (lf 1279055281468424204) (lf 9372026973210245202010) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 14430134467) (lf 1157564758855909600) (lf 927853678659469340)) (node (node (lf 11068316686594672508940) (lf 140747555897366) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1843415) (lf 3227975) (lf 9298086850338686091310))) (node (node (node (lf 319495) (lf 1144016568389894202) (lf 319495) (lf 319495)) (node (lf 68723570810925) (lf 1153025970023153712) (lf 68723570810925) (lf 68723570810925)) (lf 7449731119) (lf 8925904924)) (node (node (lf 14027202705) (lf 138553901154406) (lf 14027202705) (lf 14027202705)) (lf 6107537483) (lf 141303956283609) (lf 112159112331340)) (node (node (lf 1297089471455625232) (lf 846773493613166640) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 16577667287) (lf 3244301) (lf 139646433263644)) (node (node (lf 104465417232550) (lf 120957286121508) (lf 104465417232550) (lf 104465417232550)) (lf 53332287299617) (lf 3490133) (lf 9298167915131978907694))) (node (node (node (lf 1646737) (lf 131955086458956) (lf 1646737) (lf 1646737)) (node (lf 140200551866543) (lf 990906279847919676) (lf 140200551866543) (lf 140200551866543)) (lf 958547) (lf 1144008872278605868)) (node (node (lf 1252047977019793414) (lf 9150566958536455831630) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 12322920481182758551622) (lf 1007675) (lf 1035947769988956250)) (node (node (lf 10847144904496058220550) (lf 846758103201841164) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 103972048106303450790821912) (lf 3244321) (lf 126455380754476)) (node (node (lf 1466419) (lf 140750777122886) (lf 1466419) (lf 1466419)) (lf 57731139018789) (lf 3408225) (lf 15033172020))) (node (node (node (lf 81000833945388945089052676) (lf 819284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 98530627489893313900199942) (lf 8121131093) (lf 126452763508788)) (node (node (lf 12416458905) (lf 1144037459110920276) (lf 12416458905) (lf 12416458905)) (lf 101553310987325458780586000) (lf 1720444884832075838) (lf 426012)) (node (node (lf 11879653543) (lf 990906276626694156) (lf 11879653543) (lf 11879653543)) (lf 12765696388194831515674) (lf 3309881) (lf 117659421818926)) (node (node (lf 855785096216887446) (lf 1153018271965249562) (lf 855785096216887446) (lf 855785096216887446)) (lf 66528037642343) (lf 3457387) (lf 1135024762163740724)))) (node (node (node (node (lf 1597603) (lf 131953878499386) (lf 1597603) (lf 1597603)) (node (lf 855787295844221082) (lf 6936768495413189017636) (lf 855787295844221082) (lf 855787295844221082)) (lf 1974445) (lf 3441021)) (node (node (lf 3288604689) (lf 139652607492186) (lf 3288604689) (lf 3288604689)) (lf 7047094345) (lf 2089207) (lf 15436128358)) (node (node (lf 1564833) (lf 9298240000213807661152) (lf 1564833) (lf 1564833)) (lf 12544308436063486623812) (lf 3416479) (lf 1135019264605519900)) (node (node (lf 103915728511117) (lf 120956615032858) (lf 103915728511117) (lf 103915728511117)) (lf 14698602703) (lf 3391821) (lf 1144009971320127534))) (node (node (node (lf 1368199) (lf 9371909862027747311674) (lf 1368199) (lf 1368199)) (node (lf 12685099180) (lf 1153035865627951152) (lf 12685099180) (lf 12685099180)) (lf 1657386792662138960) (lf 8926167068)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (lf 1495239061920104516) (lf 141303956185305) (lf 1144026464464650316)) (node (node (lf 11208532131) (lf 936852083230507068) (lf 11208532131) (lf 11208532131)) (lf 14430036119) (lf 3162391) (lf 11543150636)) (node (node (lf 26941189365801) (lf 140749300727856) (lf 26941189365801) (lf 26941189365801)) (lf 15101272273) (lf 3490135) (lf 9371981913024715604014))) (node (node (node (lf 7379454317793767374980) (lf 117661569302606) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 2089151) (lf 1044956072446328892) (lf 2089151) (lf 2089151)) (lf 974899) (lf 95666437783598)) (node (node (lf 1761431) (lf 9298167932724164952142) (lf 1761431) (lf 1761431)) (lf 114912858267791) (lf 1711436586065756220) (lf 1080987064797626464)) (node (node (lf 15503581351) (lf 140747421614092) (lf 15503581351) (lf 15503581351)) (lf 136903762043033) (lf 3227943) (lf 1144008871808499756)) (node (node (lf 1466531) (lf 1044953870738718808) (lf 1466531) (lf 1466531)) (lf 13134604253569890156580) (lf 3375461) (lf 16643981364))) (node (node (node (lf 7527046280383705464964) (lf 16912449620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 127008023044291) (lf 8389566517) (lf 13691297868)) (node (node (lf 50031738724379) (lf 9298140915524447191126) (lf 50031738724379) (lf 50031738724379)) (lf 8855446076609906966728) (lf 140754603131070) (lf 13690830876)) (node (node (lf 12416524453) (lf 5903633721598635327502) (lf 12416524453) (lf 12416524453)) (lf 120960977617050) (lf 3473723) (lf 126455514972206)) (node (node (lf 1107989973884518550) (lf 1153035864151556122) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 108807751488355205353373736) (lf 3408241) (lf 123152013983796))))) (node (node (node (node (node (lf 286739) (lf 1144040757645852724) (lf 286739) (lf 286739)) (node (lf 136351858360472) (lf 7674638256163890004000) (lf 136351858360472) (lf 136351858360472)) (lf 1080992019110232232) (lf 3506547)) (node (node (lf 9961593089371192508422) (lf 126458199326806) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 8486466157489772093574) (lf 2023543) (lf 14362001413)) (node (node (lf 14698373275) (lf 9371954913417183887446) (lf 14698373275) (lf 14698373275)) (lf 8855446076609772716176) (lf 141304358969569) (lf 15033171996)) (node (node (lf 3154485291) (lf 990895281644470286) (lf 3154485291) (lf 3154485291)) (lf 138553499295962) (lf 3547567) (lf 8043699246124900122670))) (node (node (node (lf 565253) (lf 9371864826031473524794) (lf 565253) (lf 565253)) (node (lf 33539064504365) (lf 7674728330355460833316) (lf 33539064504365) (lf 33539064504365)) (lf 8523751535) (lf 3383707)) (node (node (lf 11879456911) (lf 138553498501216) (lf 11879456911) (lf 11879456911)) (lf 15638012103) (lf 66527500640313) (lf 16912449541)) (node (node (lf 1564823) (lf 846754801915494414) (lf 1564823) (lf 1564823)) (lf 65426915254343) (lf 3211529) (lf 117653516222492)) (node (node (lf 1433647) (lf 972865490375082016) (lf 1433647) (lf 1433647)) (lf 2089179) (lf 3440975) (lf 9371909855430677545006))) (node (node (node (lf 1384583) (lf 1144016568390025274) (lf 1384583) (lf 1384583)) (node (lf 1564735) (lf 990895284463042616) (lf 1564735) (lf 1564735)) (lf 17248952497) (lf 139646903238684)) (node (node (lf 83572884127876) (lf 963883575726997582) (lf 83572884127876) (lf 83572884127876)) (lf 114912724033677) (lf 9445854497302812229816) (lf 8926298196)) (node (node (lf 774711505958748292) (lf 5903597691702104670220) (lf 774711505958748292) (lf 774711505958748292)) (lf 66526426882133) (lf 3326231) (lf 112161729380396)) (node (node (lf 132503030849709) (lf 936852086518841404) (lf 132503030849709) (lf 132503030849709)) (lf 141302345441489) (lf 3391835) (lf 1008908577555300404))) (node (node (node (lf 9597722763) (lf 131955220676686) (lf 9597722763) (lf 9597722763)) (node (lf 97926090784102505085681668) (lf 8560226106682844512324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023669) (lf 1144009971319816197)) (node (node (lf 5972959257) (lf 1117010363385823316) (lf 5972959257) (lf 5972959257)) (lf 53331750412365) (lf 17249050813) (lf 139647037456484)) (node (node (lf 3288670245) (lf 990879888347234316) (lf 3288670245) (lf 3288670245)) (lf 1117012018962432152) (lf 3178801) (lf 11677368366)) (node (node (lf 33538930286629) (lf 1153009475603660822) (lf 33538930286629) (lf 33538930286629)) (lf 128108608413863) (lf 3359079) (lf 1080977167783411764)))) (node (node (node (node (lf 1204357) (lf 113262180548666) (lf 1204357) (lf 1204357)) (node (lf 94905178124558541550600218) (lf 1153024869437767712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 909355) (lf 3424633)) (node (node (lf 1140973581) (lf 139652339056726) (lf 1140973581) (lf 1140973581)) (lf 5436416071) (lf 8523800663) (lf 14630821978)) (node (node (lf 33537051025421) (lf 8855446081551400173658) (lf 33537051025421) (lf 33537051025421)) (lf 5704933443) (lf 141304224686305) (lf 16643981340)) (node (node (lf 1417261) (lf 720658413683736598) (lf 1417261) (lf 1417261)) (lf 17114603739) (lf 3342661) (lf 8043708253324154880046))) (node (node (node (lf 1613957) (lf 9298086856935755857978) (lf 1613957) (lf 1613957)) (node (lf 68723570860077) (lf 1153022671488221232) (lf 68723570860077) (lf 68723570860077)) (lf 7449927759) (lf 3506559)) (node (node (lf 14026940557) (lf 17046683748) (lf 14026940557) (lf 14026940557)) (lf 15638077641) (lf 141303956299993) (lf 112159112200268)) (node (node (lf 53328528777233) (lf 846764697520144416) (lf 53328528777233) (lf 53328528777233)) (lf 12618104419007622332438) (lf 3326217) (lf 1080983764853276700)) (node (node (lf 25841409253391) (lf 846766899831734308) (lf 25841409253391) (lf 25841409253391)) (lf 2089167) (lf 3391829) (lf 9298140893534214635566))) (node (node (node (lf 1646725) (lf 119860458373196) (lf 1646725) (lf 1646725)) (node (lf 1564859) (lf 1153029269363392572) (lf 1564859) (lf 1564859)) (lf 1153054011328954544) (lf 1008900883457245228)) (node (node (lf 1237015) (lf 9150548944137946316878) (lf 1237015) (lf 1237015)) (lf 990906280989720716) (lf 1024123) (lf 139646903238740)) (node (node (lf 1368103) (lf 720657313635237900) (lf 1368103) (lf 1368103)) (lf 53332287348761) (lf 3490077) (lf 119858310889516)) (node (node (lf 1080961229026328720) (lf 972885281584382020) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 843875) (lf 3539291) (lf 688180))) (node (node (node (lf 42333143965709) (lf 14362001492) (lf 42333143965709) (lf 42333143965709)) (node (lf 112163609419908) (lf 140752254009424) (lf 112163609419908) (lf 112163609419908)) (lf 135256306499762) (lf 1089588)) (node (node (lf 10805780629) (lf 123152013983828) (lf 10805780629) (lf 10805780629)) (lf 62127843434513) (lf 1720444884832141422) (lf 11543085084)) (node (node (lf 7046832169) (lf 1153018271025725452) (lf 7046832169) (lf 7046832169)) (lf 1558312547387064394) (lf 3375413) (lf 112161863598126)) (node (node (lf 12819308695) (lf 1153024868766679062) (lf 12819308695) (lf 12819308695)) (lf 1908841) (lf 3309929) (lf 6711574580)))) (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (node (lf 105016045559963) (lf 990906277968871456) (lf 105016045559963) (lf 105016045559963)) (lf 13355992208999971373098) (lf 3375485)) (node (node (lf 2214731789) (lf 131956025983066) (lf 2214731789) (lf 2214731789)) (lf 5973286981) (lf 16712130775) (lf 819205)) (node (node (lf 1319067) (lf 1135030259721994336) (lf 1319067) (lf 1319067)) (lf 14430134419) (lf 1157563659344281824) (lf 981896874993221660)) (node (node (lf 11068316684945203691532) (lf 720660612706992154) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 17114603727) (lf 3260743) (lf 9371873826633658515502))) (node (node (node (lf 581639) (lf 8043744288718243676218) (lf 581639) (lf 581639)) (node (lf 68723570810909) (lf 990899681972748336) (lf 68723570810909) (lf 68723570810909)) (lf 1974385) (lf 229381)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 6107553867) (lf 141303956283577) (lf 1035940073407561804)) (node (node (lf 10625756950164750401552) (lf 846777891659677752) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14564384919) (lf 3162383) (lf 1135039055815114780)) (node (node (lf 104465417232526) (lf 140748495421476) (lf 104465417232526) (lf 104465417232526)) (lf 193520556769360) (lf 3408215) (lf 9371954891426951331886))) (node (node (node (lf 1384601) (lf 138552156323916) (lf 1384601) (lf 1384601)) (node (lf 17114325179) (lf 1153035866433257532) (lf 17114325179) (lf 17114325179)) (lf 958515) (lf 11677319173)) (node (node (lf 1252047976952643590) (lf 9371927887421373104206) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12322920481182758551566) (lf 2072701) (lf 1080983766262743130)) (node (node (lf 10847144907794660253702) (lf 882786900220870668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 103972048137830297584074776) (lf 3277089) (lf 131952938975276)) (node (node (lf 3959857203) (lf 120960238911568) (lf 3959857203) (lf 3959857203)) (lf 13134604255219359170628) (lf 3440993) (lf 819252))) (node (node (node (lf 81000834017446539126980612) (lf 15435874388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 98531217785703672605851654) (lf 8121131061) (lf 12483338298)) (node (node (lf 14563942553) (lf 1144046255204073556) (lf 14563942553) (lf 14563942553)) (lf 123709085573325) (lf 14093884496544902529086) (lf 123151745187868)) (node (node (lf 12416524455) (lf 1153035863212032012) (lf 12416524455) (lf 12416524455)) (lf 12765696388194831515674) (lf 3359035) (lf 119858445107246)) (node (node (lf 1107989974287270054) (lf 990895282449776666) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 62129454243881) (lf 3506539) (lf 1144031961552699444)))) (node (node (node (node (lf 7158066364012550996100) (lf 136351925076026) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104466222637210) (lf 7674638258362913259556) (lf 104466222637210) (lf 104466222637210)) (lf 2072781) (lf 3473789)) (node (node (lf 5436088337) (lf 15033204832) (lf 5436088337) (lf 5436088337)) (lf 7047159881) (lf 2023655) (lf 16107044869)) (node (node (lf 1269911) (lf 9372026976508780085344) (lf 1269911) (lf 1269911)) (lf 1531287650886656082) (lf 3449251) (lf 1144026463994478620)) (node (node (lf 12685025453) (lf 140747824332826) (lf 12685025453) (lf 12685025453)) (lf 17114554583) (lf 3440973) (lf 8043744282121173909550))) (node (node (node (lf 1630343) (lf 9371927876426256826426) (lf 1630343) (lf 1630343)) (node (lf 138551150198956) (lf 1153040263674527792) (lf 138551150198956) (lf 138551150198956)) (lf 1657386792662138928) (lf 8926298140)) (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (lf 1495239061920104460) (lf 141303956185273) (lf 113258623828046)) (node (node (lf 12013838499) (lf 972880880249536572) (lf 12013838499) (lf 12013838499)) (lf 9076770979996205891734) (lf 3211543) (lf 963864884029063212)) (node (node (lf 62125695688749) (lf 936849887495585848) (lf 62125695688749) (lf 62125695688749)) (lf 17248821465) (lf 3178841) (lf 9298276001523035996206))) (node (node (node (lf 1006739467) (lf 119860592590926) (lf 1006739467) (lf 1006739467)) (node (lf 17114325167) (lf 140752253845564) (lf 17114325167) (lf 17114325167)) (lf 811091) (lf 981880385204600878)) (node (node (lf 2214797335) (lf 9371954909019137376334) (lf 2214797335) (lf 2214797335)) (lf 14027448463) (lf 208915598884924) (lf 1135030259721961477)) (node (node (lf 8486285992611741450374) (lf 990876589812301836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 136904298930377) (lf 3309863) (lf 9298122878036193493036)) (node (node (lf 1466515) (lf 127558113984616) (lf 1466515) (lf 1466515)) (lf 57731273252903) (lf 3391845) (lf 16912449588))) (node (node (node (lf 918828891447050372) (lf 17046683732) (lf 918828891447050372) (lf 918828891447050372)) (lf 127008023109831) (lf 7852564565) (lf 13825515598)) (node (node (lf 50031738707979) (lf 9371927891819419615318) (lf 50031738707979) (lf 50031738707979)) (lf 8265082710607389065360) (lf 141304359002361) (lf 13825064988)) (node (node (lf 15637749925) (lf 1153003977508569102) (lf 15637749925) (lf 15637749925)) (lf 123709890977997) (lf 3506491) (lf 131953073193006)) (node (node (lf 1515577) (lf 140752253567002) (lf 1515577) (lf 1515577)) (lf 136905372803303) (lf 3457393) (lf 1080987063388209204))))))
set_option maxRecDepth 524288 in
private def p16975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b22aec6090ab9150630485408b2b18242ca45bd8bb616f22dac5db0b69168e2ed85a28a9f176c2a745d18c0217d22d8c6010bfd16ae308860e8ae318442b8458f8c2216c22c2c5850b1d16662c285aa8b1716142cc45838ba217ba2b6c5d10b05157e2e8856c8ab717442af45598ba21562005c6150015152630a858a8a5f18542a445198c261462296c6130ab5119630384648a4f180c23244178bf2105a022c52f0089149629680448a37149c02244f78a4a0112005c51b00151096124843309a203f40c584f687c710941e783e28b8f186c2e383748a471344291420b89aa082a109c4d50425083626a820c8423135410844d9899e136226fc4cf09bd0dce269837286df134c1b7437189a60dc21bac4d306e90f661e683d887b70f341ed43dd879a0f72598c43115a92abe0158aae818f00ac063415f807a057a142c03f05090a2601f8288850700fc1414281807e0a02143c03f050d01fe014807e80f700a403d40cb8056032a045c039011502ee01580ba80fb00a403e408180520202064c02b0191051e0168146829b00b40a6414b805a052a135c02f04d509be017826e9517133c545426d805e09b228cc51900152ca645d8781037e1d62578c315062e007a55aca0f14ae0ed452d44cd82ba2ad20c9c14303250b5e0ed824f15e109fe24b83ff04fd081615982e705ad080e1028202899727d4085896e88cf132c23384cc8b0f03dc09c42038406017206cc499040a03640fc45818b02161c59444e1899e1382583ca790bb91866583861889b7133c26d4b2f88f21372596c49309f91596300856496570adc53d44dd899e1372543c18b150d2ad61ff849507d516a6189837089b7136c278cab509e115de30085a889c313842bb4b298c622bba2b1c56308c929a60178a68964f125c1ac84c48bd317a430885a68bc718042f145298c1214a40224b2582d215ca2f0c5e10c221872591c0eb00b9170609a85c106ad16fe2df853d8c2614f2590c5eb0b952c7e58f874304561cf258fc22f046a1f0a099c133162b2c542a041378aaa04da58ec03b007a07f258dc4810c0b184430284649633154429bc6130a6d2c5e09985c18b822c5630485548b77124419585bb07c114ce30a85328dcf16b418f46e58dca1b9c02e420f831208bc1074b13838e06da588c47b09b10dde1078377161f16042c385ce953b126c27e45c5953a17122dcc6110b7129f6213848f14f92a9e26a80fd154d18962c385808bd718042f5427f84fe0fa2278c6250aee117626884f108ba082a586caa10c2d2c2e21f81bb03692c2602d81d28b3b1674583c61b0ba9169631385a4957b0f3c55e4b05891a10b42774ad984e60f8222ac45515b12a6e0388a9a9607155c295c52b008915d62e8857496030c4c1964aed95da13ba57fc42709dd17d62fa84168a3b147430c4afd85d2110a57dc1db15852bb62698aec9597134c15a8aca95f3115431085cd15b12bde31385c495b3134c1b98371081a2b6227ac4d109e9176613f8a148a4710c427a4455899e189431485230a3a185c2e384548a4314842ec445586e2115426c4af5849e2b5a54cc1db15312bce1a1832c86cb076c127821c86c32bb427741cf86c201641b241cb839e014c0e54af1894203740fe4aef89a2123421684f087cb0f3c1f244e388f6138a576cac109bd2bae28084fc95d3095427e4ae784b613f253eca7d09dd17c629185f1082d2b9620b86170c4e17c22e6c5210b992b8e2688adf09b22b8630b85230b8a18945484adf856e10c4268845108aa13bc181836e95bb186c2e34adb89de0c0e18185c687c70fc41f14abf957e18aa56cc45b09dd2b5e0ed822295ab123c2774ad38c3e168630085a095a30ba41598071057d2b3e30c861b0bf92b3615a84d1159718a428e85c70c4a148c30b84d908aa0dba564c427158f13442784ac58112094c0db4ac3894203740fc4ac1956a189255fc6110bd117ce2f98416957b09cc1f245bb8bd618042dd4abb882e172c30085f49533093c10d44f7953213da277c4d109dd2ae61b782bf0b8a189c2cd4ab78b8a2ad631386168ae7080402285730a5717ec2954ab3805a05cc09e814a8183025c09840bf818202fc2374a7788360202066c02b0199285624f8a7694270cc419a846e829304f40a44a1194220a3c1468a129423285414a8a10956300f40bb805c818f02f40634aaf817a03c40634aad85460b6c1824aab893611ba03cc02900f11646309859089c3148c30b84e09553133c2bb857f0a46148430b85cd06e211542704aa78422118c1ba459f828608cc28f457b855e01722b1c6050c2215ea05dc0bb0195147e132847f00e20f341ee85e10a3e158c2cf8197082a0b02552c05106c517de2d184170a4217da551c30b06860caa550c6270aed2a7e54683b6953b189c2e943038a3a18a217ec2fd00aa0c0a54dc2e705660afa54cca89041d2a0e1e6848115052a5e1a183b6952b050c5124a93894211ba548c4d108620adc277845b06dd2a3e0ed846e951b29e42e94a8b88fa08d426d4a898c5215e630d8578832f01c40cb4a8783ae082a542c1db04352a0e0a183dc95030b9c1db4a7f89a21714291861709b129f620b86290be7186c2f94a7b89a60c341b7426d84c60a841364a798c4e18921bec37d08da088253bc15d07d929d6159827305a929ce028805703a5) (ReplayFast.packedGroup 6 0xfcc2dd40c3818a030a5fdc05717f530e61308c38988b150c0694c43854a0172616c06318592f56011809f01be2f52259c4b3097602fa620c37907092f560198bd4984302bc61043eb87d614ec5da4c3f86f20e1a135c263054209aa61ec2c705fd30ee030807498730a3c13a413381be04cc0694c3780be023c0434c358a0a2cb2619c2a5050130c603380a300f50fae01b83ea80ab014402a836a84cf00dc1308266985f06c4042414982e60522616c2d3010d09de13083df04ed30ae0518078878f0ab41e383069853064403b4b97804a038c019829f172d2a9606f80b9026603422cbc0551549000e2cb852b000609d2613c2a105c22d3a2bdc0b50af530960318084929b25340868954979f2f3c0984c2380b2303a610c2c900f5307e033808a983b168415f4c1b80a601441034c1981de033260bc0d30b7e0d4a05ec0bd0195305629b8084979f2f3c2a84c13802a01ea608c0df01a5303e00a80c8981b084420a83749817186c18f4c0986260dc2603c2c5180b0aa41354c0381e20332600c2a9015e0b1c1834581849216042f64bc9815e2f222afc55f03812ffe05782fe97fb07640f44bfb80a604e2106c5cf0c4a08325fcc2b706e52fde157844b17eb02d41824bdd884e1224563497f806625fc05d897a97b703cc063447388e62f72058c0b10b0d182e5ed860a829b05f40a64b63891e0c4c5b14bf38b9a18bc5984b5396a613ba53ec31314f917d61e785f486f711b41bd822294fb136455b8a748b8b171453e4b4589160d3426c8b450951179e21483cf07ea179a5f8c61f0b6210f209bc529026d2a3e24c8a8e97df01a410f4bed87420e1a5f5ca7916092fa608383648bcb178c2e545a38b4617925f3c17f02992f9653a8be38b9a188426f44c783fe0d042634be1884e0bc421e4bdf96e21d9a2efc5df0bf92f761fc83d697b729e42774bd988fa08ac26e4bd7836205425eacbcf09ed2f4e07780c897a30f7c0a94bcf8a7a03425e6c023013613da5e5c58b0a8d2f261648306978f016c02b8362978b2e0c0e540f581ea04e25e1c0ab0b0d0fae149852883f7127c0ae83ea83eb07ec23581f488df0ca406940c3818611ba5e0c32506c52ece034807a8afb017c04380750a6614e20efc1df003d152e5d9853a8a8302e408080d30a82152a22ec5d10afa18b422e4bbf88b211845decac715132a241054bbb8a5601142a1858b01a6002413a4bb98fbe1d64113882091d70c4c18588ea976f02e40684bb580c6021a5d9c54101a12ec6292858307f92ebe1a1834d10f52eb6189830b11d92eae5d5880b090623e25d5c47508ee1fc25a8c47d16a12ea611686f4974f2e9c11382290ddd2e9e3a182330df12e9611b86ee974713d454683ba9743032c24c80be9527076c5494b9f81e603325cecac109bd2e6e0ed8b9083c7078c1104b9986860c2c18f4b73814602022f7c433158d16960ed81f88b370b9c54d85ef0b4a166a579c34306162bcc2418b72972f05ac2954b9588e213725c9c23909c52e46126822285830ad416043558a560d522a6caf70a99170e24484f286ab170c1aa4b8f890a13120fec15d03f92e3622d840d06dd2e2e317862109e6114426c4b5986822d625c4c14309020f625c3c22b0bd92e160ff81f8970712745734b8183ba057a5bfc30d06e12df613283dc96f70adc21a82d8843308642374b7989b22b042794b778b5e18a25bac41106dd2dce18f8a7f8b5e16da22ac47d14fe1152308c4350c212dc611b8b6f88fa13725b6c5270c2d2c0e581813095e70c2c5794b6b80a20c1a5a4c30b16912da62c7831e96cf12242388b6296cb11e426c4b5b861a2d6a5b1ca7f06de103426c8ac109dd2d86241860496b711ec59b8a7f06de18a45ad4b5f8baa147426c4b5d94f20dbc5adc40d09dd2d661f784c496af0fbc13883e896ab17341b84b539582137209fc13f028d2d4611b832109ba16d43104b4f84c60a025a6c34308fe0c2c132831d057a16ce2d085b2880311cc18983470c4d0d7e1af84010989164e2c9854904d12d2e56e836e84cf099c2c2804496930d1c19545e78bea12a42f3860a968f1734232462784ca189a5a2c51d0c192d0e19585b90b91157e2af8524968305942944b3f81e2032259ec0bf01912cee292855f0385189e3138606967318a456e8606966f14742fd4b35801614e2599c53d09ed2c4618e85b50bc92b6655b84dc957329ec553cab709b12a1e2bb85ca94fb0d441db4a7b862629de15a836e94eb0adc1b74627863a186e2c785c8838b14942af81c48c2b09941eb46138316084a2d3c5a70b720caa308c1870ba1183e28c84f68c130d1c2544607856a29ea1bbc4d506ed180e2688a7c8c03134c55c45bb879e16ea1b0c4cf06c117fe15a8aa68bf7133c58845f9805229da0a4c02d029117d62488ad88bdf10bc53a45ed89aa2a1a2d4c4d10b51083e26a820e87af0f341eb43e1879e0f820a2c025028909a6013826884cf009c1334077804601da039c02300e501d6011807481a700cc06940d78066035a06ac03301a9034601980d0810b00c404240878062021a0a9c03502a5055601a815482a300d40a84157806a055a13bc03704ed09e601b827884eb00dc13a427b806e09ea279c4d109e516be30d85ae8bbf186c2ef45278c4e149a2f3c6270bcd15ae2fd856a8b2f17ec2cb45db8c12)) (q (ReplayFast.packedGroup 6 0x17845b24cd581fa2fe22e8c2b50ba1334e11587e0997311ec65c4c8f8532323a643c48f190d2df623f8b7c87cb12341f2461588fe18525b4c47716d1334615a82be999f08a43f04b75861a2dd426e4ccd89360fa2665c5c90b9e1814312841304213326186830b11fd16762ce83b6989309946244cc780a20bfa2fbc2b30bed31261738c48998b18941084cc38316082a221c2f108852cde2188b36982f038c60b42ef85de0b52660c3cd19771354219818b0ba132de26a81890ba12ce659c8ac6995332a46434cb58e2203f444d4cad869a0eda1fac3f50acd318e07e8c62994f0bb41db47e788621f9a643c431158d1e56219879498db043c4b4479588621e5218ec3cd04ca0c725dec2310e0d07a611481e88bbf0fe42ef4b57884e10c446d443d856610f45ab82d496eb187430b860515ee2dd25c2c4d503122cde15985d095e306fc4de40cf89122bfa062c0c5102e093c06747318b521bee1818ad4819f031440b80cf19361d4438387d5113e167c20f88508def109c56a460b89a613bc3158cad0c510316062830d09a61c1c3ea80fd045232ec1b844ab845a062463640c5818a227c37b84ab1106109c24483f90c161822255c4ab11511bde1d0889089570e9c448449f95e20cfa062c89f095622441d08883018a0e9443040c5868e0c2c2188b31018a18ac450849f196912ae45184ab11510f6624583d88dcf0924219818b177912ae06784758a023282239c43309dd0f6623a830b068e149c37341e587f2122423a862d0c5611cc2f185ab07b20794255461b8c0a0dbe2e4836e8c1b0c7c30d836e88e70fe41e6848909a211d4316862b0bc616ac23986048bdf172c2b1c2b7190d033e06788a688230c3423a81d701fa08a465d8375082a10442b182108b6f2c5406a40cf819e322c23a85b706160d1c30686fb0f8e17bc5b8460d88ea183465c86f704562cbc398460d868e0c2c23a85ee8b6f16dc44145ef96d218722dbc3a1019d12b621884ee87cb10b41f2421d843a02f44e4432d849217ba067c0cf1122329c45440cf914e127406783a3073e220c430830b068e1c1c25688a1196a187419644ad891609cc19585b707531474196cb710fa9033e1d48cb704a2076c24e84751122220c1868b37068e122c2db860d065a12b40678b8487530ea4383889110c22cac2e687d5197f18845b84cb7874e32da65ec18b042132ee0eb84750b92173c2e6858f0ae2189418f81e9042212942098464997308c426e4cb788ea205c45388910e0e03f41188ad916fd32d62458347061616e42d5832b16ae18220efc1dd03bd32ce52d8a61094e2922658c38d14b132be56d8606960f2f745838c7c995b181456e8b748f2310cc3c84cab936e13a44da4ca9860629d25dfc413177d1e462188790994f12245ad41c985560daa0bac175039132965538b2a86ef03f41bb4ca38bda1ed2650c49d193f097427e4c938af2324a64ec2a904dd326e11d8a84993313ec09545c585da17145954c7997760ac463c4c97855609ba2fbc5f71891189e1868626857b168415e4c95879e10bc15b85d098db31b41084c6f88f6133c1858c6e9927104c230820a9923091410f4c8f87aa09a2646c2651891322e0838af484a7094c10f4c89892a0fa2235c46908d61322643c4350ba1321607e8c6888e712a418d84729907009c1904c6f879e31ba05fc0bf019532061748c48863b0c7463fc5b508c9182623a860898fb09942394c7b81fa3192606caf715423032304c48b0c1131e602b84088a9b31942a681148adb15b42a24c7788520fe413282e90bbf11cc2ef843c98eb291c60189c898e731146324c71986204aa637c4910c09084e186842b031613546328abb08b2118426a85c90b9e1814312841304252aee15a8aba98db11842e8419580e2065255dcabb18c931ae0c081c898d30c34633c2b706e92bf62148afc98cb0c34631c2b506e9317e11d8a988bbb149c2ee4599849a2a1217ac01b019509f6022859905e906d601f827d003d05ee0a481b5037205ec62f41fd893e07f2630c30d06e9317e05381d28bcf11d42f348e7838e2b122ffc489091e239a20bc2b5082e174431285cb0bfd2d2e56a8313169618a203fc06900fd07de0ae849f03f607dc1f781ff0955315623c83d898a7061c0c945f1879a050c0c382330be215840cb4c2d8a0e2cb2585c1fb02ba0fbc58542a7942a07ec153828097df2fbc03f4b8797b22c345c3400185220002133c28d04cd180615a860098570a7c6294133817204ca5eac0b917a92efe2058bbe8c4f11fc3134c29812a30b260ac099185109de14c827688df038c237457d811e15f25e8c16517a12ea61138ba8974b08d45d2435f892a0d7a2fac2a718a9159e21785f48387024c0e18c150acd019e0338c2a983f03bc063497f806225fa5a7c0a3183d0a861508b4e98bb09445424c5b81fa0dca62cc25118693116587821097770ac41b54003815e0202000c03706522eec00180011889315e01980e30a5131561f3828298a705c4628c0e90a5102b60568c46816702cc09c456b815e0b245d945578ad6155a2bdc0b30b0d060e0c1857a989f098c6034c4d85be312e05482fe98930acc15e4acf959e110a2a5cbb50172152a318c63109e90f7630f85e307b9311e03480788bcf12441a385e68b7709cc1f885ba87e729e459840c584e6) (ReplayFast.packedGroup 6 0x225443281b589120c0a06cc3ad1756036444e886d19fe302a0adc87f10f621dc438885b091210b4277806d056e18a418485c682b30ad415b884881b30eb445f40d788f621ea036c33f04e22c1455f83e480430314452401f8942056c0da849e80230e540ed824f0742004464d8af501f603640668021075a0e1c00f806d1122229c63289e110a2106c289406d849e0e84010801119362bd407d801f1532089403687050e220c341b88ab709c501b60ed824f0742037457d801119362bd407d838701b2033454c822503fe0c94036889b0fa611f45b889e11326187431084c1097e15c42a789db13be2ff40f68b5d03fa035a036c1db049e0e8406e8afb001a00840088c9b15ea03ec00f8103020a128454c8225163a0b5c18683710b9a188431784a109c62c1445a815b036a01b424f401f8e0221f443887cf15f22dc2008c2d70942076c1278b1d001a08742428a93062a2bd40828317003e056c0ac80fb01b2033457d8a99044a00841d0821b09d2142c268801107560fa2008c1cb03fe0c3c1d58010861f0c3c2f783e31162225c20288788bdf1d2c3aa84050e9d0c3e18783e307561d221f1c1bf1375086e16b84a103b6093c58e800d043a1214549831515ea041418b801f02b6056457d8177072a00841d0821b070a106c1f143e98f9a1f643e7873d0ece1f4c59583cf07d100463bd87710e761dcc3bb8c6908fe050c0084405891a0c0a1f1c21d049e076c1d084a1163a0b5c0a7800d00420364066848515262bd418a8105062e007c0ac815b01f610140e583e30eaa2bc43be43e387c62c1225dc777037e1d3a1f1c48d0c5a18a42f58add07c621d45bf8892880b093c0ed83a109422c7416b800d004208742428a9315ea03ec18a8105062e007c0ad88b1085a123456d889716fe21e21f4c1870bdd0c3e1d588668437121420c841f022e0cc425084c5080e0abc1d5821b09a21e4438388910faa1d44430877910a2227c15b85f0843b091454c421b943629c41da8a6e80430eb4006824f15f6076c2508b1d05ae008464d848504362a4c57a8315062e041400f815902b6087427484bf0a16072c1878783116e22f445781bf07e22902187c021049e326c1d6875a843b0b5c12781db01b200840668c9b02920eb445787e10eb6050c4db402180420eb44604021875a00820fecb970a8507865c881e102bd01b625d8a128043093c1d087e1113a21fc23e802109ba185c57b83ab1a0900861128a84802334342e4400d83b6093c1d08011075a003436d80dd03fa1b54246842d00421b642cc822506c1003601080dd049e076c00881fd075a003432086450c8e12341d6864716b618f2006c06d0042093c0088599001a04841d683950a262c4c122406d804200341d08117009600a41ca8387061e25e2010c66f049e326c00885990c9a00ac01683e91955004612782d715f605dc0258207049e004454282251936003407d86830c7219bc35486990c660084036808b884619f2008c24f05ae2bec250808b090a0044549408b8c72093c337864d0466076c122833b04390046015866f0c9a19640248c6b002205dc0af802d01161a840df89ad07d3050c34c433b87420e541c3408b87fe0cec1f4400d8092093c57d81db01ba2e44006839501e90036024800d0756022c095432386262d9a188c403080a0172187ca1b0216278406389fe82d710c466d4141856e2d2a08ac3ff1911044e2428a8e80df2cd4043406d96e218842a7811500da01bc089861d0b1e187c2f1847b04ca33cc5be8b51064605ac14f8141061e0c44073860e8d0b1a0c342805c81031074040403f807e310a18ec47f0639306e60d80f49a1f076c5cd811f03f907ae315857103ae089c240814303d5115e2198456950f0adc66b8a8705b1319e23e8ab896c30c4c6334abd89222af2572c30d16c12a260df8afc89c30f345728b2e89b71384108445789b6343c22b8a889a1f2b1c22884da8aff08bc0c4857f0c4203f426e8457042107860f082229a1b15c40f64abd885e2af2685c48303d5078e06580bd03c5342653c8ac8961b0e9c438420f845e083c5868b2e8c230f3430845f78bee18524c6c0311319341e1c8889c8bc3178430a4d05965621b25a4ca3907aa288a0bac48b1691029e05381b302e9340e1388ccc9a0319dc32c84f10c7131f663e85e18bc217ea5aec12f022512b657b8b5c86072cac18184ac99ff0d440624cdd99ba2c123b6c43108661db2660c2b319811e960fd87a48e57123c39545f78b4631222eac2650bed158e0c585628b5f16bc2ea445d89a210c4159845c99fb0c3413286070b92163c1904ad384ca2b4c2fd4cdd99ba18a267dc48f16b533e621384f499ef0fc42b34a9785da17ec30c8a9694cf0fc45334cf5816a0c02569cad3190133ce30a85e109b933c61a18a3e98cb319455b85fa97d72fac30b44f18866062c124823109e232e2677c2b719c533b6214842b0f2d33ae44c83f9112533a602c8057080e119a5a6c2e705662d320f2c1e5019d339e1788a9e99cb181c2f28b7c850b0a941424aa788b611445538a7695972b2c5c584f30b9a116c53b4ce388622d2a670c427169518060388600899312642644b5f85da2d7c1db4cdf8a0a328266ec51d16c9336e24484ee98172cac1868c0a99b3017c0424b4789a629ec1898b4699af0c4c53a4c5598aa))) (q (q (ReplayFast.packedGroup 6 0x20cdc02704cd02b60cd80ac86df0aec027424b849608e411b873c86cf2294062887286a7105420984d3061a2b941b7434789062e6219fc26514c90c6630385e50c290c062fd8ac10ded0aae58b821a8507008c1a9424b974a1bd20f9c295004e027c072851a83a303cc155836b09662cfa0e6c0d10ada092a0c8c3e10bd20b5206bc1f5170207e2061c47101ad022e25884b70185013e04b833e809b008c4a7404b885216c42bb82e908790126159842905a900be00c801b021100b607180d28057003401d8b22805311ec56c8c60801f06fc629400d8cde0034355800f08fa0eb41d383af0aa219fa007c6a90cde00a4024804f001e106420f83070116013421081cd005a196434c86a10c9a19f40a181bf095100a602484190116013421081cd001e198436e81d10c9d007e210823c8027124c27f8c9e801f1064025802b0a1a107c242800d0092004c026804f00521b3c35786cb071e124c1cb800f0d7e0c043648283080e0ba41f8801f14d609cc3624029801a022c01786690dda012c20f86bd009201342108655039a06fc0148646805f012c015850d083e1214045804d009e0e3c2498397001e101c2628341032200bc32d86270cbd064635686270d8100be026804f00561214286838f0926003c2038049083e0e5c180804b005e10d40c886b30dae1b5413283dc801f0e5c0078013009e2a741c9831905022aac0f983ec83230c3401584930096143420f8485009a013c20384c5003e0d0431386b90d6216ec35b404b801a01340258049009e0e6c372402b8d32022c024802b009a013c1a38665083210241b3865b070610840e68649032226ea1b3c08b0832198c32e83f9005600bc13289d0868f106421083470c8622e4366804d009e10240458049005a00bc0e68653037e00a435d8383148228dc1ea8a20805300a4017849e868f0fa400686ab06ee0d1c20c8393009a013c2048265009600ac017836708ae0fe420b86d288af09945344347872601340278457081200ac1a386d30d620fe41c189de868f013c0258367009a115c2048347083e00ac35c83f913b9115e20d867c882f0d1c4e743d789a6105a1bbc00d0a061aaa103c24903160dda0e8c1bf005200bc20f81d1040e050c3398635093e19c2103c02b005218fc35a807112a50746015802d135900361eb800d040e1a8422b864d037e1a640458049009a0744016866f0286288c2738a1d046618e2254c2f1143d115e2108206880b075c373400d801a106435442078d52003610383e9001a1a246458cfb0d1d0f5e0458658846b092411a4207840e022c32e867904922e1c33942358316115a103c08b1a0107de56084d883c3050c672408b8cde022c34c864d02860784354841f07d207dc024802d005e013c33e8265145214342858695060e140435041e18c9a081c11a8b2f0c3e185c2f18a7903c20fbc0fd8b050d39022e34c808b083a1a841eb84210d510f5e1f485e107de0fc40fd869c863706ec5624209892a0ffc26241f787d2101431e820704121a943078cdd0c3e185c2f18a79019e07dc1f781fb0dd2106c35b8265150619d20fbc20704121a94244860f0c2e29e427982470c3a16ac30f85e3080a11c466e83cd0c7a063c26b84d107ae12a418d860503aa07dc2f34405840e183c30b8a79160a1a94103860f0c2e29e420283ef02d618742d586c70dc61b0c30485d90da1183e104863d0d4a11c426e82250b32183a31ec64d083a1a841f482090d4a108c34c8c7d0cf90f962138b5284131aa410484210c99082635486990cde050c0c783e50412089c11e802b005a26ba1f2c6990cde050c1f2802b005a32aa319c47f19f9183e54584dd045e19aa2f7c2b51695179e37586510cea050c62a45c7950215ee546816a8aaf0f3458d45518d1229f4347425b86262f92103c20704b61aaa106c20d06e1096e0258049009a013c342825b09260eb412f8ae7075e30d427f86950d1219fc3508a970d51096e12d8c2c8a9f13fc5c1450185e2289a0c8c02b005200b44ad81911369127e132807112d50a9e4aa89a30216266211fc0e51381081e3558b830d4a081c15383e90a12140420e841b0096013c1b586a919fe08fc58f8cb0854f1a841f48013093e03141c983970d120a9c33f85e70d39127e026804f08120fa4025804f07660dac1a8869907f200ac4ee440583f61b8a1f4c04b009201340278684840f081c355425588e22d12103c04d009612740ed82551736047c10381f887cb166433b43e383f6057426181f487bb0ba4533427584c201142c58bc104e90c5e18b81348793037c5e74359962a04c21a9c51b0a660cfe0858c3a862f155c0e043158172305a0e1c05f03850c3e1488c5086130f242bd40038592000a181cc0f00f10b5e07780b2843b015c063421b86a633fc1ab407380c2026403941fd81c2152a0f6c89302861d3a0f0c699171219320bbc5510261057e23c8ab88207040c45e415b88f20f745b2414f9182334c411410582f2057a081c783037e1d6a06cc05500db0ab4182401f86b22e3a008c01105ae093c57d817700da081c00684a103b6093c58e8afb05ae037407c8af5020a040c00f406d80220b5c1278afb02ee053c25081db074203740f080fb040e03e41d683ab072a056c06c81ed160a01b4315862906122b741b888990fa633fc5b441ed9166) (ReplayFast.packedGroup 6 0x73c27f84c1097a13e427d8017187e165c6238121023e10dc5e381d300da0b3c15081b701ad068601f8bdb077e073c27f803f002e130427c8597023e161c6238251071a10dc18a85e6807f0efc0e784ff097a13ec00b8b9f007e019c2cb8587086e324412182a70bcd00fe25a85970b0e10dc5e381d306820e9c095803f199a277c31e8c910341079e0f38971021627da0f3c10d0c8d068618883f110361d5443288b5045e22520afc6ef037e1bca00bc423002e0efc0e740178a0e165c00b80f309f6057c2c380c7017631c20a5ca5d07aa289200bc5070b2e2f1c25e815f0b0e2ecc6188017199a00fc64c401782be141c2cb807b186210dc1e38019050a0b8c27f84bd002e0e345e384c108da0d040a581a1074e18f40f3415f973e0efc0e784ff02be12d61d3838682bf108c1df81cf08da13fc2cb8587062a10dc0af83a30bcd057e2cb8587062a057a236c3bf08d912be01b803313c911b60e7846d0982047c27f84af04a111b60e784ff09f6169423684b50c85183e4ce810b12b50a9e30a82a70c1e265a323c11112bd19164b3810f13e1057e38487050e061c440af86fc8c7f08a411b882081af333406b41e783ce0c4431f87cd0fa21f4c23c8a7c8c8713fc54782408c7b26ec21d89de8b4b088c120425184a2090218ac9a9139204444ad405d80ba18f2117c189045e0c52128c2510b490c46455888510c60c4444941e7938e26fc0f389b28c832fc45b7463f8fd220143fc83110fe918e6013802312ad14d629a86388c7b263c07089a08a6b027429a46398a6a028404c89648c6f0bb417888488c6b127406b461b8066186a2dbc0df0b6e04c20b3c16702da280a30dc037006a27a2300c033006225f211fc0e9047d0dbe4fa896f06de28e228bc4bd0a2d14d629a8097013e25b229ac9630136281a0fec5351302023c4b140a38c0207f202ec0e501be264201cc0390146017229ac097012225221b4c7470e9e131c3a6433985d221820bbc0930132251a043c0870a6e05da152c751037e1de2076c2a5067203b41b44075813613dc29485370a6a30dc17380748c3304c458c8084807f03b401f427b865211bc5e5827a89530c342544615854e04444a6460f821e253a305c5970b0d18164c282d3147518064bd82d313a917ee1d0838483fb27144bd899f03fa26522f4c70314f61c12255c4ab0c15179e37f870d0e0e1c0c3808a970e21126e1898b4319ad0fb624d8aea8643120c1904315856e10a41f6402d81720a6c18a8cff005903a607380e91341179605782a9187915ee2bd8ca68ba30ba43004353891e075c1a985d08bc71bdc5bb8b988bc30d0c54f86f68bb30d0c67386f68adf2e7c2b745d181fa084458785a88b87050c4da45578aae172221ec2f10c010d5e4d5899f12ba0d5c4ca4439884e1f9a01ec189087900ee01d803d03e90e4e0388189056a31ec07e85cb0b9e16842b28625057e065421c83928b7700f40bc805c8b4f075c18680fd181a115a2d1c4130c522c12259c5a115ba1484259456f817e300c066849519d115b654f8cf88ac7107c1c244179892099420b455183d61bda2a6c47f0c15149e07e87308a47149c22b451f81fa12a2209c57915ba03f462d8371082a104a281c229080914062418c0a89670ad417884b306e513d61dd861909bd13b61328b1116f91386038854c87af0f5c2308c7289af01645b544c797c629ea0dcc1f70ded05760ae81b8896f0b6c1d8435782160f22016c0e306ae16fc01644b38776042c66844b1856a3382255c40d0816186a080c0b9020112a65aa827e893f09fc27984f50b9a2e32238c31916b2189a228c5cb0b9e18941c941b9811209640dc427f8c5e13cc31784f508a210c4247862f0b8633e45c5827f11722bbc458849f08e223340fd815d01ba09640fa84bf14c511c6228862f15de33e45c5827f1162123c2ec888888a318bc67c8b8b04fe10c4219848f0f460eac3c942dd85460b74625427f88e2114420c862f04fd11c620c862f15de22d213fc4f309ea123c13f4451883218bc2e1862109e6123c577852309e613d4228843309b211c224fc3b306da127c1c3427f88660ffc3d2827f099a1e5224fc419093d11c62388922893f18bc279862f091e33e457788b10a4613d42198867111217643bf447192121efc2ec88e088af16b42b7848303d2131c18f443d94f603f4622443589a61742208c023004a009c4da8951059a26c2160c34709060b021edcb9d0ded0b061858c7e82b70b0434d86930d2e104433d83db0d3e056c20c86a687b70f6c2d182c28823056c20f86a68587008c01382c285830b040ad869685831a9c35182c10842192a160c6810a1a107c24280250cf60b04346838109da1a5c112851f0c6d0b0616084830cd90b060118027058216cc208415b804a009c0ad43db804a009c1f883da85870bc416144178b462a0a209c463042110461868c828813123c6544311892209cc21782b70626169c16a400d801a0c4201fc00d007d077e00681de830700340c14203801a080a203c00d15610176006805c81a3038406843f9899e2dd21e4c0b907910c3e01b830e87db133c27043e989a6158a1f0c47b19490126174804883d3120c0f443dd884e33b21cbc08f19b10e4e26a84aa871f134c55d42ef88520bba1bbc4d1166d07a60eb81e884cf134c208400181c6)) (q (ReplayFast.packedGroup 6 0x22444548873091e106420f88a310a2109c65741c3884e1bec1ba41a3834602c40008421083e220c40b88a9113e21cc42887510616123c23f82650faa0f3426a81d70bba2a0a058ca990161053610787db0b9a18bc37b41478e961d4c1328746816300040e18147102620441a1841f0161051e20f8147111e22bc44e885910fe0d0c31341478842051c44088850e9a21343e881e110dd051e2108289028e106452c8baf090a05320a3c48f09aa051c3e987d70c661f3a144c84b055a0a220cec4270e6105360ce88850e9a1f440a18a25029a2f9c264419d891e0b3c158818905be0bcc3e9819d0fb50bce1e6848f03ae12045a38551112d0b7e44988ad056a250430142b189aa1cf43a7846d0ea6075c15842cf90a61d1c3e5855110a9067615a819c85630c4c2ab42ad8e8e089c3e541c38386223c41184210eb61f84113887f05130d0c52c41c3883e070a143cbaf10de0d44445422f974e2ea439e41c38842070c442874d109a1f441d2885d082e21ba0e1c421045e1f0c20c8ba7038508be21084190386123c26881470f9e1f2c2ec87da828f075c113814683870e9417e81c2828f1d2c3a987470686051a10cc3510b8d085611487cc841f1f4c53d87ca82b716bc1db414786160c72000c1470002220c45488a711461c1c37b83a90c51000610781470a2600040ad83a514be29c42f3823102f3204c1a1881082b7051c289888d14e20d0c43e41478002068c0a3414b914e1c1c11b87d4828f056c00088a702ee05e4454881711060e94430821504921de420e84cd114209cc52882a105120a1c526801d00b6100c44f8147029508564308883190e18a428e8b2f113d056e0ad820f834600020fcc24b0e221d6411987de82b710741ea815a838b0d8c3a182391041070e52c8a0d076a29520e0c059198d068e083837c80032a6400041798a22297a0adca59141a0ed452a844514bd03fe56f8b628003056c410817902b6068c52c8a0d076a0ec452f8a5505a20b7c289844d089212dc4c38a3109f62974528816f1136039c07f800113d903fe08f89f701fa03fc04341a3913622340a783130e2232d428f8731049210b42188781116a0574435419d879a180a0adc17902b6204c40a882319f620420adc19d14b228341da80e714aa297c1d884b705be144428982d114a2169408a8987094610dc224844d0522056c0488a5d146205bc59d81c50a522ec40d6853b176a083a0cec2310e2608c4382822b0fa233ec3e741799106224445488a719f621ca0bbc8a7177a205a0b3c81d01fa225a0a9c30d095505266518800827f10b42188791142a236207bc6250c610366186860c816302c440a4007875a001a058c80d0c4e2062003c011000d029e59783e90c3d001e00380a58832090202ecadf15c21372003c0110742001c1128879103a225c38688a3117a01742d188b101ba091c1f1881d04921dfa051c1ad038502365c98b2f0ea501b627e87b480ab075c19c400787560294046806d000e01540ce81f9173e028a02ac08d086e001c02a8337066a02945cf89e1090a284c2608331042a029c10c823c814f02c409580a703e90296275808c81470b8c4eb405594e60154584836a811b10dc2c38bed00ef2e7c4f0406d886e001c15683ab17e9002656784de800f141c21b8007001213a428b40098012045c004800701ee2eec09c80a5011a0c242618b9f01ba0ccc05189d88013001c004843718f1002606e800880bb03f4254403984c20a3413c40098a0e00242758c3e8013141c2fd8437000e0ac42838009179212e45cf84c3097a0d7419283330756284c06c8411059a01744ec80391412279c2578a1102ce02845998076807301744de809d0146027401c8067169e05840bc818f034e186c0e083170ad20bcc2944009800e2e7c25e8437001201b40bb8356801312f400440d982fe068c09f407781a602e44cb40098a6a0d5a003c007045e10dc06c4007800e0c241174007866e0b3c5cf89ab045e141c21b82cf0c1e2e7c31a89bd06b62e7c19289e3013a037c019843717920b1431c82b902de25744e982990a4a146c27b855b0a66152429e80d3000a001c0048077182a09a40c781bf136e0fc40a48153137118d65cf8994845f0b3c5cf822e8c1f183c1c2461581720d6406945818172304227ec921108620042c08918859f141c2748387086e0e7c289406d85be01b20fcc4fd059d077e0ef81f889a7134c64a424d849a343a0fec0ab03f9064621781908507025c141460f873a0bf22d2c0370062262a2c3c3ad0a25141e5cf89e1075a10dc273c4e70a25085610a823c81b30eac06c406d815201b2080c063020113f620f8c9689f7024404e898282cf059c5008169140913e64e489a9021a267225ac091012e252a236c7470e9a29ec3a742e38c6e0b8a1fcc48f08090f7e31e89d687ab2c7c5dc41fd98262f4a04dc0950142261204cc099013628f20bbc17703f90f1e2cb806c877f0ba437f438d93362694085895886c708b4118875881f303e41b140178736005a188c31114890ce623d83f8802f09740e78493002e13f20bbc09d02ed094654e8250862328ac1ef8a3a85c70ce442841e783ce19145064285821625d2128cb830c6908be4de89e3087627620d0cb491489035e30789a8802f0ebc00b407d84860c5201fc06900f9005e0d0803f077e) (ReplayFast.packedGroup 6 0x8c401488e882272234089883715c620aa089c23110ba01744404065801e0194460814f10da0e4412d889c80cb003c0328821091e22ec21384ef0c522b741c880b190d601b444d406580ca044a053cad5014e18a456e80b08227203c4088b3108f607da058ccd71029019600783910462123c032889701620f9203cc31301fa01e403640a7905233ec416406581fa149c22a843880970f340534019846e08c43e2400f8e0e00061b38001001e006427f825716590066007800108ea00041d788830002003c00c83a700962e0c44888a3102e218445084ff062603f415b88a506ea2c841fa404b874e224440b886111421de418980fd056e062c1ba84d30b950066000825d001e000454e84ff06cd003e007800119be0d9a00bc313003229d2007c3671146000400b83a7075e003c08989050dbe244447988eb11ba24642148b2b056e124413985cb0b92126c54385770bd616e41a282ef157a159c197816518ae134c29d8065035e0212007c0010226124c1d788dd074e24444798b2b0b96012c4628565049a20040a58423001d044e00083a7075e052c08940c589ba185c57b80fd06e60dc420a846309b5005e0008177074e0524421891d100223cc24180c5122203f40eb890506261b8436f83af11ba005c15b85cb0b9201dc06c85770ae20c9c1a2834905de07a45928d0a829300040bb83a7075e044e441889104b62182010c07706e9000600087068033173465f4001800222a200bc90512222d8446e40018226106c00c8001041e005c3ea88830ea20cdc4488851091e0c4c119840f086212b443085610329005e3bc8433066d000600c80210226106c10780190442091400b83890292094c08b80008293006410782210296052410780190442052c0ea4221848a2fa20f5c62915ba07ac1ba420f883a044a0f5c0fb15e9078630b84de829324143da8911091e10cc0a441d589be185c441848f14f213bc21987a9062612b2089c1131145065618d81948227044c0ea841f0475044e00c81d5004321cc010824f06f6044a0eac01919160e1c28989e1017a2bd20e9c3870a26091452f400f8ec61ed40078916832311f45b1414995da078209fc4990a45006600c841f027e21cc3ea88510ea2167c44f413f88420062046c273032101f618980770b5101e60eb847700ef1354665406d81fa2d82035c31318c5006640b88a711520d9c00c806b099a074c3ea88a1110621cc0eb83cf00ed01ae1988231177e21cc27887a1091e13c403b81d70ed10066454806b048e006442088391086109c2478ac70c52147426c847b1065006619a806b048e006448e8905091e2b24314857904b2091c0a4401980da08c403582590032240a036c23100d6091c11a82590f422f7c2478d090c2d01ae0358907108a01b4401891b03ae01e2036c06b123e211449082311006075c5b78617154201b4422840f0852084446f83a5061101b648f8845124208c44018b6f0c3e16c45858845124208c44018b6f0c2e2a843db83310bd901ae03e806b03a601b448e88b1046210b4576890f074a0c72036c06b011a246448281d3084e13bc31685b10bd605dc036891707e233dc21f88dd037602240db408d83a6109c27786290a3a2dc465c87ec80d701ac03ec8411072210c37b86290a3a2dc43e3406b80d6240c48e8231091e1ffc00c847d02ba2d5c5a9406b884e05dc03589051002123c20284ef0f6a18b450a815d0aee09c448b88dd009207ac46284230ec501ae213806b16a6123c4414079924223d4637861d197101de267847b06162db465c406b88fa11e43fe4019923e21043d983f90ffd005e0e7801919be006400b88a280331c1c45482e300d6106400c838700fa182c03b401980d6106400c4077973e090427c4019874a01ac03e80770486083c2cb860b173e0a9c03c8019186604540e9813f09de18a428e808d114d074e247848d120101de20e806b80d60c0c03b8b9f178e165c1d8842103a62b1415289bb137a01f403b84e903aa088203bc3870a2601da181c06b1146109c44888830a4e205a035c06b05c701f457a406b80d601f4305841f0b2e144c211820f0486283c4fc810b13960c0c4b9406b80fa0e941e3860b173e228c430888305c62144598838d056618b40358c1c8673132c504423b884e0cda10fc23b043d0cde44888830bde214203ec7070c16165c03e8bdb083a311c20c8c3f048a0c5203ec07d07622f6c5e3859706720d5c19b81d3158a26ec152c2a511450d5e19c8bdb0b2e182c1ab8c47047a0c521abcbdb066f108419b433980fa158c61f407d97b6165c3058379074a041c19c8419083a17e403e4339878e2f6c19c841f06ad0d6e210807886af275c1a8c2e311450ce65ed83378a26278219ac8a70462205a181c0f3060507560ea8883115222444518873113e0c2c24784270a9902360468b2f11dd0cc640b88a904921de218ec91f0e66240c48e88db108223c45988ac119710c5e139849a8613244c07e8844860b0b8c43382e710a90b7e44482df11750be642b889b14f6223202cc05900a20c12179c8790686222216fc8550fb6319c44b42cf92d20ed44bb42b190b60d0c42e42ad87fe0412144c2f91809083e107823904621d12107c763045a210a0f0c5ef1189068e04f83c8810f024404340b188f611e423e87ee8003000405881a31106)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c59882b703d502c6007801900fa02c411b87cd0fc203fc3e840b1801e006403e8017816221b43f08017111d02c602e87cd0322217203ec07d01620e4444d40b1846e0e443e9407d80fa322c44d407d872202c444e839100fa137a058c39110bd01f630b8a791662220203cc7f504661d7a036c81d102a12c44064019801e0e6400c406b8b3e224a010c7d30a0622540ae87768033003c1cd80210032003c0358831107a20d41858391107e2cac2e4858f083e209c423826506421f22035c00f003200840358813083e01b4671880e80db0adc15a882480d70e4440a4021801e0e6c00c800f016201b41c8806b00f22eac01088d111d2242c47f87f71992099c64285c90b1e15c418f84a503d100865d58195031a333c44e80fd190a0adc01085c90b7201f4405817504e209cc50a880680fb13540a588be80f301b41c8806b00f20504437888101fa0c3464285cd0c5e01f40b587f280fb01dc244888a80ef08a40eb848300ed01e6058806d072201ac03c87cf0fa603f42d481650b9216e43ee817504e209cc50a87d880f301b41c8806b0452075c03c8483019e123c07e807c80f308a4247885b10e201e443d413f83123312035c50d090a107c0d7806b11a223a447f81f70fed01ae0d7806b08322022035c1af175a333c242820700d604fc20c8914840f106447b41af822606bc3e8848510ba22040fbc229061a04fa0d7c1af03ab10643ed41af82260c2c242822902ca04fc067c419112d01b6067839100da06bc46888e911fe10a407e8c85056e11442108760835f2eac0ca818d0fc210a426a8229113a03f464282b7004211440a584210ec906563f888f911da23240a7c229029d01b62868485083e333c03688d111d223fc3fb8cc9027d01b6667806d032a1fec3f1839308421d020cac485199e2eb4035889d027f120c0eb80fd035e3212035c8d70fd6230c07e85a703ae120c0ca806a80db23b446480fd056e01b4214845108421d72067c391027e07540fb886f110232142e6862f019e222a0fbc13f084e07dc2938899019e18ac2d58ceb0c1107de438806d0b9a18bc067887a83ab0e4409f84270282149c42f4141918e1f944678141119504fe286841f090a04fc43787d111022134241822903ae03f41868c7b035f169c0cac48700ed04fe2428437084208f4117856f027e1f3c39e87d307261f2a09fc1951252120c18581d7091e135409f419583ae123c43880fd00fa120443a4165842a216c3e6885f06a62172087c85b0f9a1d24424859f10c502c61c8810f0f061dc421880b0821f0e44087841f02c90636468818d11ad059643f818b199e216444e80fd02ca31ca0c6c8e30fd6122c133410f883e043a0a0c48904cd043e0878391031a08a43e681130fa20924247830b190e32a4316884f1982224a089c41910f1043e20f83910226043c0a087a70f821ec43ce848b04ce1daa0a0c3dd035e05040ca8c7b0b9617342d0862f03aa0ba464680cf0f71075637b878c832b1eb43c78c770f5505063c5879b0f320acc5a5410f87ba13540c581d503160f74124818d0282043c0fb8194821f09242ff885b15920acc174810e83ef03f41098453071d0656124819505660ba40878bdd190e23ea087c2490c5a18a42d08cbb0af20afc230810f0c25065646a8b0711a50506124884b109e2124426830d0811044e1c883dd0a1a12140a08ccf032a1e5c3d387890cce1ec43ce8bad18f6044c57b87bd092a115c3b541958316216444e887f01fa0f5a0a0c141032906be3c385270f09065624287770ede195c3b887750ee60c3463d811315ee1df424a84570ecd05061ee8249031a08b421087470e961d3c0a0874c831b09240c5818d035e123c64381950c52324c22e418d831a21720eac85910da21fc45782e9079a1752058c7770ee202c43ba414f891601e20a0c48f1671029e5078973021627e2032c48f0a05006600c80558732003a014c48f092222da00cc00f005200642848ca0803300a4007839100aa0064460889b00ca20bc15b8431169620ea032c89b111a21ac5f9806c80330e44032814f102a204c191881f099a206c2168141091e00645764065814e0194447823110da335c2e686210afe2cbc20e8752814f341c032c0650462029c02e885c814f03f411885a90b9a1884597805d10c501961c8885f0462029c2668895079e019420d884e80cb10c43e98b71083a187c5c2874e80ab01544108055001e0e444608065111a123c435806d0b9a18bc196878080cb23f43d7848f00ca0cb20bbcabd03622dea010c45f08b2118401040a782ee226202ac00f07220154053814f907e20f44188cd70b9a18840a78b2f108d029e02a881300aa1db41c880a680ab0e4402a888f10da08c444e80fd00da2aa42e68621165e1eec07e8cbd02cb075c3f0405584620e4402a816500ba1e7c27888e4835f22043ba886f056e0c34103416582ca1e3202ac48f046206bc3bb876700aa1dca0d7c503084a1f4a0cac84f084a1dba0c6c48f10be10943b8417782d62b045ca416589e2231a0a5c1d707b100a6007839b005105265f584dc822709cc2178491079e0c4c15b806d0b9617242bb85eb0b720b6416a82ef0ace0cac19782eb07ee315c1f484d30a76063404240b18df601b2032c62915ba02c2014c00f00ca0e44089883d11fe03f446882b7121a) (ReplayFast.packedGroup 6 0x107c0ac40198042005c3e6886d091e1344158885b0616120c1a3805515e616b42c785b50bc609c453c85d710ce13bc2798089077204542058433025a21a4232814b03b2073200bc16500d62a6400c400980121f4400487df007a002400b83a70fa6335c2e68621019d00f601087cd0013008400b803d10ba223411b800911162e5430b8af701fa22045fc8cd501f6204c12b8ad6801300f44468237004201f43458687002e217425180fd110200244448c3504ae097c442881300961dd2004c23708fa10a41768b5f07c2002432084f5053e05bc097812d06a900a61a18028807b03dc010807d01b6005c1d3889b19ae00f42e440fd874e005a07bc0db004201f45b8861715ee335c30e858f068e2c3400b40db804221ac010807d16e218742c7834710b5005e00b87d1002e1f7c00b80210fc21f3459886290a3a033e5b287d6818b2ddc1a3409385ce167454d406d849203dc66140498dee18bc290862d0b6215dc2d0843105862f846408049040a2bf45408a9b053200dc0b78093069e157a032c27300a900a60ad8346802f00a4010807d002e090431f83b300d901561a38a7f154500a6010807d002e01540328029011218ac314858f0a3a0d1c5b8887c81132c1459888648053019401488c1104622dc26781d70111015600b863f00aa008403e80c510ba223c4468431099a07ec44483ef05da1902062c02100aa01f406780c510d62cc4315803d8b1e00f2062c4cd0189033e010807d0322230200bc0211916005a062c47d16e206e430b83f310cd005e00b80db018a21ac677889a818b11f45b88b630c2e0fcc42f4017802e2272032c88f111a221c5f58b70802f05ac00b88c080ab008403e805500ca223c3ba881304920312032c065019e2dc2032c8c10f02019441040cf8c3a185c2c78a79068e033c43f40558042076c127822301f6041c02a80db90ba223c44680ff1101015602a8c090b9a18843178b7110d62cc446040cf891e2cc427784330ee1015644e8055113500861d78020818b22344098b870ee901de5d3822f0f8501b6288806c80e32da4315406d8766073c1438a5a8077163c1a340218042106c01d4055891e2dc423e861716c629e42398776807700ec1d2802100aa108c20f874d0fa208cc1d981d2807701b402a803b074a008420f83b30a2607e41228071113622ec0ce80fb00ee03f4129882080ef072c5948a3280e30f6c0ba889680db108c010403d868e21f2010c03b00aa00f4010841900ee0e9403683b30712223444087d1109a1d34122847d159601c412380c512e22fbc409407788320e9444688810fa22134067847d154e2bb406284331026239c3ba4021807a106402a803b074a036c0fc8077020607e401082f910421d642e78cb503ae04fa010c48f08fa2d8c1b08815085a0082081c1f9048a0ecc1c4814102061f4c26387ca82830ecc1c4889b10ae0be43ac80710b9a25c413f824717dd040e247847d06d22d8c4278b7900e2091c5f7897081b7107401e40798c7e1f0c11887de80ef1f4c3e584c70fbd01b60a08078807b00ec02a83a5007a22044268889084e01b424f8aff160a116c22c888714ee05742e587750b6210d40d4844280db18b431484b30c5d00f61d2803b00aa053406d8077174e01b440e88970eae00f442a406d829a2e9c21386f7020601b4293862d0312213c2b281ed032d01de247818f0206207444b8167062616a403b88788207123c21386f700da18b431785030a4e16c4290868d0d22213c5f0844305e205bc1db83bb06960d3c097855e81b700ec06d83a5029a317c08188970eae21541198a7b00e20ad42e58565028e1dfc56281bb0332050c456414789a210cc2f888ac8207015421386f70c5a18a42b285b115ba11b411981030886213c5a584150326214a081c1bb158a063201ec1d70079036e1d2803b01b62204446884d11122b345538afe81b70e9401d814d05be1bdc3148add0a3a2dc417c403b874a00ec447889d01b610643ad87e1048a2304545861715ee302407d80fd06ca208a06dc055111e0e9444e831300761d6c45e843d10b2107c3ad87e104660ecc12288c10a26137c23e81030c2e031457b8823181203ec129403b832a106401d4089879e0b0443f403b828e208c3f081d70452223c02a88bd074a227418980fd041a104c60482470bfa173c3128211197a103c3c18089084606dc42c81bb05e2110445783f102ba22da017c02f0076042406d81de832b1f8402a88c1111e06465b8861d0b1e0d1c43f414798be051a0b5c16b1181051e64588c10fc2223c44e8b710c2e2bdc57a80fb1811043e18981c280d705dc20c8177037e015400c800f0722317c0ca839109a2089457a80fb042e02f420f810f035e01ac0ac81910b9616840a387470f96214c2e1861102f61dba035c06b109d07a6189830d10dd06fe275817680d71d3c3e9806b10e106be44b875710aa138443c414795a2051c64041958fc21d6c4578143113a107c42c8ce510fd06460ac8372831b06442198195097606fc0c641959112225c2f7885483231e0c3bf87750eee12c43b7418d8eb61d342f7874682ef003c1cc807c820709140e58103146505d644481910fb505ae11b87e080fb01f40b2c39b001d050611b82390e7d03fe02e80cf846e1f42058c27302ed01f60078019016201f4460888d10d6)) (q (ReplayFast.packedGroup 6 0x4da02cc1ad00b102861a1808b8b9a14842de8c0907720edc0d18b0080ff0adc087407980f21cb42458738809301fc02483810113001c382407f8736001c0248383014e0e54044808b00fe0e64050871b036a1c5203fc399072a01fa044c71f0e52022439c83950e5a100439a40898a1e121404440a7800e028c38680490706001c37e8427000e0ad45a580a5872a1c0a045c70109321214286808b0df9028e003871281431c04387870308021c22049c701011711c43844089893211c439a407d884e09942ef4049809201f4044837f0e0902261cd807d0e2201f4044870119f60e641ca8ae30e45022603e871280ff1c84677872680fb0ecc1ca817680f31224395406d886601b203ac289089d01ae013827480d300c403a406581ce0aaa02cc0910c310156148827a809b11fc276404b800e1bd2024c391071500ee003870680530c643824021817604aa00fc2a3002d004e4e580131355005e1648bfe801300a405340078012004401080070076300c0048007003e047456184690942005c0088021007708f403b89ca804310840104029805231b44f94029821a04444b0401f80120044010801f001200440038029004200bc4e540298012004405e8021000e00a4053802f884201da014c08900430024025800900420044003807914bd004e086899e800f001c223801280430cec004401380120e84009401987ce0412009c0090022001c0528029023a046c00483950022001c010801303fe306c28580790031004e0038419000e10dc009800909422b0c23480dd002e00ec0fa8011038a2acc0d24021800e10640148009023a0e5405580f5158603740ee81f5000e046c0db8021015603d42888bc3055a11aa014c007083200241ca80110942004c01085110092048c05e8029002a022c017404989460024008824100f20374009832509f227dc5068a3113da037c2c080cd0a8a03c42ba8a4702da080201dc9cd148e28c44c3897102da028a009c0090742004c003838b0a1e0e12009c41b000f001c60c8009075600840328513009a1084003841f0026002400880770076271a003c009000e019402483ab00b20332024c0650092015427c802109cd015600380490042002403285130a2a121424b804d00fa107c18a84d71679001e024802100120194026800709f2144c28a8485092e02fa003c04d000e019402480210012144c28a807d090a125c210831514e62cf2026c02100ca139a003c04900d6001c18a80bd03cd001e0048069092e001c03280210a26121405f400780ca0084004800700d601240328069094626ec4eb89db009a12fc4ef843b11460ed44d4404d93ae276c14d89bb01ae14d44e1805502da01fc1da8121023e0134300857280ff002419289d713b60a6c02a85350b8226a2035c06500420124035807f09f2144c044c0cb019a0054028835a80d70194010800900d6001e003851480d7019401080090a2614542428497017e00840328515009201ac25f89d707be0224451406b8092008403285150946144c4eb8089138626ec4eb806b0842019a035c16d00aa0284004832513521a4c035829b13b502264d483b513b501fe032802100fb144c210841f00fd01ae09a85550b822634294406980ca008428a4065872a002202ac23f01d2282c07289a680970044120402d876a00b2024c009072a0084272851280770c141a8402984820424034831480430eb40044019870e31d200bc0ef1679004e26b80b28013004c20c80088027004c0048021002e220442e8889083e10840f4884d0ba21d3200bc3a70012107c00c80131112223c010885d05da10a400b83b300120bf401d804909d200a45cf89d88093004c3e880190012222c2428049045208cc409874d020e087c12381e3174604344cd40499742271a01dc9d7183202f406580cd142e27ec00a805100f60a12014c3b305fa29b453789d906f2306406580cd13fa286400a8051021601ec16740198722000200bc4a30026008442e8889050e15ec1d3888e8027005c00c8009007600a402487d319ae2bdc2e980130fba019423a87da805300ec0048013009200ec00b801900122ebc035848b0096095c02a802919ae140457b88790ba601961768cac8053225c43882ed005101561f680550a02126c139887680ab2254032887080972ebc035849d04ba2bac02582ed00520152035c87b0a02226202ac871029e2042025c897103a053c45c4049874e00ee01d87e10032005c00487cf03aa00f617685e08077002400b801900760d1c2d68a7908322cc401482ed117900ee01d8009002e006443f841910f22cc43178521194d00ee004803b002e00641a1817910fe123c281841f10960124089403b802e0064004803d083e0d3462f807d1662171c315803b109500f600b8019007a335c2e485cd0b1e18bc1a38b3110fd00f600c8017007a22fc035887a807b005c00c8009004200f4025889d10e2123c24180550bc609c41398897022a2252025c419020e107c025406b818a2cc2025c3b3060a012c035407d90fe21643ad83470b662a6a035c0291096024c3a5404b843e091c014887f0ada21e201ec48506820d0c43f803d0a161084104841f0e9621dc2cd884a807b0d0c17986f70c5a168401e841f109500f654d84210e95006600c80210f9a005c00483a710be0ac442d848301b2) (ReplayFast.packedGroup 6 0xa006c00d130a03d40068985007e28f400a8a09006225bc04b80250a66008451f80db13d6037c06780b90216013c15c82dd14760d64237403f806200942998021147e036c4f5800d130a005450480cf008e27d41b7802d064a0ca46138a3a806f00dc0324031804228fc00a8a09006228f41da803e806300344c28053004228fc06d89eb065228ec067803105b900fe067803f00a700344c28c31004228fc00a8a0901b627ac067804713ea00b40188a3c808f003402f40258a7e005450480db13d600344c2802501e900865cf89bc801b00844fa800d17b626f2006c00d064a00844fa811f13d600545048007012216da006c02113ea290c0238a3d0ad625bc1bc8007019e003406e857c801b00844fa8a430246047c1bc800d019e0b441d88251155e26f2023c015141228fc0038091019e0ed414d8065007f0c94007403781be0ed414d8001064a03542df821a8043033c00a8a090042036c4f58007006e037c048825d004a152c29f82d10a5e0ec41b68100806f001c00a80db13d6282406f8091064a1852010c9bd01f6020c00a8020804b037c5db4017800e1bca00acc19137900364de800d043a27d2006c025002e005400680318592290a006c00d006228f406783b5147e0ccc5e340318062261400680cf001e001c19280910266011a018c017002a108c0334017802a0ae407d801712de03a4504833901ca013c299855301810056006801700a6016c0678037130a03a400a82db05fd005650480e501f6058402b8053147a00fc018807b002a03244de4031941225bc19c8030808f0cf44f5403f852a033201bc05700a6033c01b8139141100de00680cf05ba28f4618896f02c204944f580bf17a90036006802581d22822006c06b147600dc00b816101ca00fc4b784cb0046025c0068a3d051e2c0a006c05b008e014c02b8161002e28ec012806b13ea00fc4b784cb001a26140678c4c801b025c01180e5019e01d451e82ff001a0b441f58a4480eb0a3c018400d806e033c17f830705a200345da853b0a520c3c1468a3f039228e201fca4300ea016c0678003074228f400783b5007d01d601280cf070901ae08f80251476014c5d9806b022e2822035c96f13d6033c04b806b13d6001c2db4025804a290a035c325065200fe5e38a3e804b28ec01b801702c200944b78023007e282408c89eb01c201ac51e8099051e14ac08b854313ea02e4068406b802e00fc504811913d60384012896f004628ec1628a39022e27d405c806b011e046c4c2406b851a00dc0b080cf0a56150c23780d3147e0c945e3403f804a25bc15c8a3b006e005c0b0805701ca00fc51e82c514720a3414189f5018e26f201fca3b006e0a3c1418bcd13ea14dc01f8c3700bf04844c2403f82421812012c2b9147600dc00b816105920b3451e8a39052a009c02f8a0901ca027c012803f09ee288c16886050a5a05fc0b98b4f14560c440d3815680bf28ec00b811913d6038402f803f0236026a02fc11b0c09009651d8261004e0a5401b801702c2015c029805b01ca027c0f984f70a9214b46478a450b7628ac09d803f05a218145a781a7004900fe01b8295004e058427b85910336015c02d80cf187209f40358cf0804b05840a8401780ae014c02d8a2f080e05f40c28a2b1446291409d80e91412017c03a8017147a00fc51d80250572290c1668a3903420984134858d0b12156c2c88bd104ee069c1688b4f0c09009651e818500ea05f4511805300b6015c2038a2b02c2014c5d989f5004a037c06d89ea804b027c012803509ee14dc61480ca807f28bc0c2805f00ea05f4511802500a6016c02b8407145600d40748a09002e28f404f8161007e033c0038137076a28fc19980f8807f014c023805b019e037c07389eb147e080c076401780be016c067803f002e290a01fca2f02fa061402f8081034228e403a80e914122914029805b00ae101c51580cf05a200fc18382b9018a28ec130859304ed0316517805f0102014c06780e914122ab401fc2d102fa06140d08a3900ea288c012805300b6015c2038a2b006a29140b080cf086e106c20e803f01ae2dcc4fa8985176a14ec2ca85db0a5209dc1fe80df01ce28ec25189eb01da28fa040c0cf0102300203aca45019e0a7414c8293147a28e451d85e51802098c03a405f945e03a4504817d14460094029805b00ae101c5158035030a29144b7805f01de049c091812913d627d44c280f7053a0a7c14c8293147a28fc51c8a3b0666031207bc09702c2014c02d80cf09ee2f541418537147a0ae461b82d105fd03be50480df03de27aa02fc0e9141225bc0be8a2300a6016c02b8407145604ec0b08a3500be2614077812513d503be0b0805300b6015c203818502fa288c515813b01d228244b78a3500be261404b8a4501be03bc51f8b970a862edc07ac12113e903be06f896f012e0614522805300b6015c2038a2b02fa05844de8a23004a00d406781d114720a642958543176e2abc4fa405f812e28ac02f8c2f0a7615745eb40e9819e2fea06ec2b90709036e05d89bc81af025c048896f16e62612067c049148503361358a38819730c44c240c585b60a8205fc29b051e0a5451f8a3b14720b8419982a0810302bc16380808007000c20e8bc88167001c31d40ab8e22029e11586f480d30924389403180be00c404b802300d2))) (q (q (ReplayFast.packedGroup 6 0x24015802509fe001c37c870503ae0ebc2a786ff0de6062c01780310b96173c2bb85eb0c4a082c1238a9d075a1c2c058870280630ebc02b402b800e0e8c20f800b0e0e1bfc37e8701073e1c0c5a68708804b00740134009803a001c12b870f092630d427f842100110076003800b0e0e007402f8007075e1bfc24e825d15d61c342e283a70e090076005800701460094382801d0e01009601280070e26001c380802b074a1bfa015c0070432107c37e4025800e009200ec47719fe007420680d8804b1c1c005c39b004a00ac1c189e1006600940248c19001500ae023802b00be00c400387090e1e100405240338146001c015805f00661c2417281b50dfe0bec17b870d00fa1bf2019c0070e1e00c620f8047000e1c04003870900560094242849908e100b601486fc80570e440444025804a017a013c0070e1d0096287850d004e012c0038024804f0e6c05140258e1a1c240f2870e8047124418b401f800e1c3200ec30d00e2336a00dc0a10c5d00161138005196d006638b80290e5d00061208000802b1c5c38f871500fe1c62004cae90011004e0188620801f123c18984ad03c100060558000801b1c74014873680172e7c1e540098396016c00640038462029a000c9cb1832002c4f78a0f000202f44fc80030766003c5524003817a27e40008b9f14b6283c00589ef14be1c1c55a800312e60024192832914a60b6c15182f5050100262c0853f0a66037c030804f0a820ae41b68384800302f45cf89f90012297c0248003141e297c024800b13de296c52b8ab5000200b2007c09f14ae025c048897313120b2c618400b8232283c00980190036007c52d8ab514be003c011811f03de27e4525812501d6039c4c4806300b228cc0158035149e2984013801d184a14ec00a800a8047283c00f8a5b01ce006c55a83b30032004c524811f13f2049c0928a4b12fe26240318131010e01642aa82d114662fdc5308cb308ce1a8c615401f973e272a00ec1b10015006e009803f14bd006604881251311004e05d811f0025003e14b8291149e313c529400b83e228b2002c929173e002c002893900ea24ac49f800f12820b146278c071276006c148803717a6162c49785470b02007c496400b8016019c49f400b803224bc49e8005127201d4495803300d60f4c1e889291282307c0128bd3125a249405b802300c2002c01c853f124e00740694039812a001449c8075125600cc03583d307a2002c01c853f05a20b4c069893b064a0a8201cc3d307a201ba00ec005127201d449583250652309c49d4019927a007400c403787a20f3c1948278803b01244a04019876a027c14d8075125600dc007c005127201d4495832904da24ea002c3d1079a0014033893f052e09a449482b91282006449e82bb124a07f44978049076a0e141d0800e8033019c49f807512560f3c01c892d0172006400e893a80730014033893f079a0f4414b894104d20ae400fc049188100660028067127e00641e883cd052e09a415c801f05b6070200fc9410786251200cc067127e2504494807512560f3c063892d0172007449d8049003100762378bcb0071006600e800500ce24fc49483d1079a0a5c13482b91282006449780751256031c49680b9004e00cc03583d305ba0a8c00f892705fe249425a8063016a042c0058519126a14e428d853100e606f41cb401d80ce24fc49480751256031c49680b9079e0b4402a82db127500661e282d6800b16342c4855b0a6e00141458043052e0a5414c828d127e24f44a1893b008224d44948045015202bc4938925072e30dc0d381ab05a224cc2fa801d003101161e983cf01e616ec0324041800a0a3449d829912860a5449e8297127e02d4225894107822ab2002c929000a2e7c49f400592520f3c03a892b0b12164401c893b004e1614040892f010624b429e85370b1a160c2ac803300d6022c02880f1126e01ec4a18041008a05a40b1816d126224cc49a813d0032069c0d9892701a200140424039865200e2020c3d3079a010404e8097126a249462380ad031e05144984001864a0002045c0c7011624b2040c589004e0202045c589010714f403a892b00d62eda040c075125600cc1e983d1022e046c49689270172018c28c402b83020aa405a802a80f70f3c1e684a702e20a7c1fd4075817624a2035c067127e038c49480bb1255019e5cf892880cb0554499405b82be1c32014c0290e221bfc3808ad30e1100a637f80290e1231dc380402980521c3a01fc0490e0d00a637f84210dde1c241e680670e2600fc0c481870df21bcc01484eb0b3100a60148707057210dc17e87090dfe0efc38085f7067e0fbc1f8826b19121c2a01fc4d1056610a41bb85f30c5a17f467c8b051512091c01f870a8053012402d84850a1a0efc38482b90e020994014826f14c900a61af870b07e20e44014405b8a1a1c2424286ff05660efc1de805b055e0d7c59384c50e161c0c243806480b71c2438082b9193a10dc67a805b07221c1202dc26500b628da033c4ff084210dc033854f02be0032033c4ff178901961f8808c80bf001c380405b84ca0ad430383190b9610ec15e40578e022cac37f405389a21c042418153091e0eac3814047800e1bf201fcb0b0de500d6059818280630d34245808a804b0b340fe40218b9618b45484015806a2d02001cc211846) (ReplayFast.packedGroup 4 0xeb400c800d001200a412d884c80430e6c01d40058e06006c002871300421c1467d870080430e94002871300361be437f8b310c5214745ec86f4800b328400d839b0e0e0014282870f09160d341d786ff074e1c1412a802309360fbc681870a800b0ebc37f839b0e0e006c3868a970e01000637c80010a0a107403b80210de61bd403485ed0c4a188c002801a8043000420e80770a0a133400d86f508fa1c4c0a4870a8003000437c40059516138c3784001800a0002006c0050019007600281f880370014388400b800a0912004c71500521c92002c04b003a009c01580070016002438980050a161c34383801b0dfe0e84381803d0e01006e1d28005800e0024389870500361be40eb8053000e006c37c802b005a13a438280090e26142c38684270dfe0adc01080050049006e015800b000e1c1c00487130e0a142c3868427003500b600580070e0e002438987050056142c3868427005a006e02f80110e06123c00d8ad4805b001c00487130056142c37c81d708421bbc5d3823d00da1bcc384825902f62a52015c007083e00bc016802a805f002c017841f0e021bf4383839d0e060c2c1a18709009a050c012402f890a1c1420f86fd005e125c049402f883e1bf400487130e0617a424785cd0c5e2bfc015c4190e19009621086ee8013)) (q (ReplayFast.packedGroup 3 0x24006800b003a004a006c003001900261d687128007006c001870300120c04380400980060014004871280070044001401596b61c02005c0071532322c008822500160084009c01b0e1e1c1438180c300261372005c007002201e454c82250096002c00b801908561c4c27786290a3a2dbc00d400b95ea03ec54c8007049e0044645801f001604840db400b801600a421180151099007e0cf8ac48007001c37c8005075a0eac1d086ff0e0a006c389800300b9002621b80088003000400f4015886e005200cc41d003d003662c801e8017071c00f400980160e9c62e82250011002e211800b18b9002600f83af000e) (q (ReplayFast.packedGroup 1 0x1bbc37f8b310c52147454586f48007000c00c400180020e8438240018022001400180010e1e122400a400580121c4c1d6800480131c4c1cd8707074e) (ReplayFast.packedGroup 0 0x700360004381800500060024382824b001d00261d28003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16975 : (runProg 6 (evenMask 217) (s16975,get4 s16975 0) p16975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h114 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16975 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5401 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1419 u27 27) u32 32),Z7399,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2700,Z3830⟩,⟨⟨(R Z280 u78 78),(R (R Z5617 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,Z1813,(R u57 Z2955 57),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩,⟨⟨(R Z621 u15 15),Z5797,(R Z621 u15 15),(R Z621 u15 15)⟩,Z2079,Z3292,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106)⟩,⟨⟨(R u68 Z1013 68),Z6934,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2377,Z3596,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5519 u32 32) u96 96),Z35,Z35⟩,⟨(R (R Z1498 u85 85) u125 125),(R Z7508 u46 46),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R u118 (R u117 Z2788 117) 118),Z3878⟩,⟨⟨(R u4 Z353 4),(R (R Z5633 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u68 Z1848 68),(R u121 (R u91 Z3041 91) 121),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5852,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,(R (R Z2161 u10 10) u46 46),Z3337,(R (R Z4849 u78 78) u106 106)⟩,⟨⟨(R u118 Z1118 118),(R Z7071 u10 10),(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R u111 (R u79 Z2440 79) 111),Z3675,Z5278⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5568,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z7683 u46 46),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R Z2882 u54 54),(R Z4030 u78 78)⟩,⟨⟨(R u65 Z422 65),(R (R Z5652 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1949 u46 46) u54 54),Z3097,Z4522⟩,⟨⟨Z873,(R Z6553 u46 46),Z873,Z873⟩,Z2242,Z3425,(R Z5087 u90 90)⟩,⟨⟨(R Z1203 u32 32),(R Z7123 u10 10),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2491,Z3727,Z5311⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5601 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u1 Z1663 1),(R Z7768 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2927 57),Z4226⟩,⟨⟨(R u4 Z554 4),Z5750,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u111 Z2021 111),(R (R Z3183 u46 46) u54 54),Z4667⟩,⟨⟨Z970,(R Z6778 u64 64),Z970,Z970⟩,(R Z2289 u106 106),Z3527,Z5164⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z7169 u10 10) u46 46) u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2634,Z3778,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5414 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1447,(R Z7433 u64 64),Z1447,Z1447⟩,(R Z2718 u114 114),Z3854⟩,⟨⟨(R u79 Z327 79),(R (R Z5621 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,Z1817,(R u57 Z3000 57),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R Z650 u78 78),Z5814,(R Z650 u78 78),(R Z650 u78 78)⟩,Z2083,Z3298,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114)⟩,⟨⟨(R u53 Z1032 53),(R Z7000 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2398 u78 78),Z3632,Z5257⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5532 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1506,(R Z7545 u64 64),Z1506,Z1506⟩,(R u53 Z2809 53),Z3882⟩,⟨⟨(R u68 Z367 68),(R (R Z5637 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1857 68),(R Z3073 u64 64),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z6129 u10 10),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,Z2198,Z3353,(R (R Z4867 u78 78) u106 106)⟩,⟨⟨Z1131,(R (R Z7078 u10 10) u46 46),Z1131,Z1131⟩,(R u111 Z2444 111),Z3684,Z5285⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5587 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1568,(R Z7696 u64 64),Z1568,Z1568⟩,Z2902,Z4122⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5716 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1965,Z3102,(R Z4570 u106 106)⟩,⟨⟨(R Z913 u114 114),Z6719,(R Z913 u114 114),(R Z913 u114 114)⟩,Z2246,Z3443,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R Z1229 u96 96),(R (R Z7133 u10 10) u46 46),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2498,Z3737,(R Z5339 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5605 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1735,(R Z7817 u64 64),Z1735,Z1735⟩,(R u121 Z2934 121),Z4250⟩,⟨⟨(R u4 Z566 4),(R Z5760 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,Z2033,Z3200,Z4694⟩,⟨⟨(R u4 Z984 4),(R Z6792 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2293,Z3547,(R Z5201 u90 90)⟩,⟨⟨(R Z1311 u10 10),Z7220,(R Z1311 u10 10),(R Z1311 u10 10)⟩,(R (R Z2660 u113 113) u119 119),Z3787,(R Z5371 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1472,Z7461,Z1472,Z1472⟩,(R u53 Z2731 53),Z3861⟩,⟨⟨(R u4 Z339 4),(R (R Z5625 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u4 Z1827 4),(R u57 Z3013 57),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z666,Z5821,Z666,Z666⟩,(R u57 Z2093 57),(R Z3313 u96 96),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨Z1088,(R Z7042 u10 10),Z1088,Z1088⟩,(R u111 (R u79 Z2431 79) 111),Z3642,Z5261⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5541,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1510,(R Z7648 u46 46),Z1510,Z1510⟩,(R u53 Z2820 53),Z3886⟩,⟨⟨(R u68 Z377 68),(R (R Z5643 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1864 68),Z3085,Z4478⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6361,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,(R u111 Z2216 111),Z3372,(R (R Z4883 u78 78) u114 114)⟩,⟨⟨Z1146,(R Z7087 u10 10),Z1146,Z1146⟩,(R u111 Z2448 111),Z3710,Z5291⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5591 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u91 Z1592 91),(R Z7750 u46 46),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2914 57),Z4170⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5724,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,Z1977,(R u57 (R u53 Z3116 53) 57),(R Z4598 u114 114)⟩,⟨⟨(R Z938 u27 27),(R Z6734 u10 10),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2254,Z3469,(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R Z1233 u96 96),(R Z7150 u10 10),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3756,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z248,(R (R (R Z5609 u32 32) u96 96) u106 106),Z248,Z248⟩,⟨Z1765,(R (R Z7845 u46 46) u64 64),Z1765,Z1765⟩,(R u57 Z2947 57),(R Z4266 u90 90)⟩,⟨⟨(R u68 Z586 68),(R Z5770 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2044,(R Z3233 u64 64),(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R u4 Z990 4),(R Z6844 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2318 u46 46) u47 47),Z3566,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u91 Z1375 91),(R Z7303 u46 46),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2667,Z3801,(R (R Z5381 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1479,(R Z7478 u64 64),Z1479,Z1479⟩,(R u118 (R u117 Z2781 117) 118),Z3874⟩,⟨⟨(R u4 Z346 4),(R (R Z5629 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1834 4),(R u121 (R u91 Z3029 91) 121),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5845,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,(R Z2131 u106 106),Z3317,(R Z4845 u78 78)⟩,⟨⟨(R Z1102 u54 54),(R Z7058 u10 10),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u111 (R u79 Z2436 79) 111),Z3651,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5552,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1520,(R Z7666 u64 64),Z1520,Z1520⟩,Z2869,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R u1 Z398 1),(R (R Z5647 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1924,Z3092,Z4498⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6537,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2224,Z3384,(R Z4902 u78 78)⟩,⟨⟨(R (R Z1181 u85 85) u119 119),(R (R Z7106 u10 10) u64 64),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3719,(R Z5300 u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5597 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z7759 u46 46),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,(R u57 Z2920 57),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z5733,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,(R Z2003 u47 47),(R (R (R Z3179 u46 46) u54 54) u64 64),Z4642⟩,⟨⟨(R u91 Z954 91),(R Z6742 u10 10),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2274,Z3495,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u57 Z1245 57),(R (R Z7162 u10 10) u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2582 u54 54),Z3762,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1789,(R u57 Z2951 57),(R Z4382 u106 106)⟩,⟨⟨(R u68 Z592 68),(R Z5787 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2059,(R u111 Z3243 111),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6880 u46 46) u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u111 Z2325 111),Z3591,(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u91 Z1390 91),(R Z7361 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2677,Z3809,(R Z5395 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5402 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1429 91),Z7400,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2709,Z3833⟩,⟨⟨Z281,(R (R Z5618 u32 32) u96 96),Z281,Z281⟩,Z1814,(R u57 Z2956 57),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R u79 Z637 79),Z5798,(R u79 Z637 79),(R u79 Z637 79)⟩,Z2080,Z3293,(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1015 68),(R Z6978 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2388,Z3611,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5520 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z7511 u64 64),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u118 (R u117 Z2789 117) 118),Z3879⟩,⟨⟨(R u68 Z361 68),(R (R Z5634 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u68 Z1851 68),Z3052,(R (R Z4457 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5866,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,(R (R Z2162 u10 10) u46 46),Z3341,(R Z4850 u78 78)⟩,⟨⟨Z1119,(R Z7072 u10 10),Z1119,Z1119⟩,(R u111 Z2441 111),Z3677,Z5281⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5570,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z7684 u46 46) u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R (R Z2883 u54 54) u64 64),(R Z4038 u78 78)⟩,⟨⟨(R u65 Z430 65),Z5662,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1950 u46 46) u54 54),Z3098,(R Z4530 u114 114)⟩,⟨⟨Z882,Z6561,Z882,Z882⟩,Z2243,Z3427,(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R Z1207 u32 32),(R (R Z7124 u10 10) u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2494,Z3729,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u65 Z1689 65),(R (R Z7793 u46 46) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2928 57),Z4238⟩,⟨⟨(R u4 Z555 4),Z5751,(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R Z2026 u101 101) u119 119),(R (R (R Z3184 u46 46) u54 54) u64 64),(R Z4674 u114 114)⟩,⟨⟨(R u4 Z978 4),Z6781,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2290 u106 106),Z3530,Z5176⟩,⟨⟨(R u121 Z1280 121),(R (R Z7172 u10 10) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2635,Z3780,(R Z5362 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5416 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1469,Z7439,Z1469,Z1469⟩,(R u53 Z2726 53),Z3858⟩,⟨⟨Z330,(R (R Z5622 u32 32) u96 96),Z330,Z330⟩,Z1818,(R u57 Z3002 57),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z654,Z5815,Z654,Z654⟩,(R u57 Z2086 57),Z3301,(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R Z7018 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2399 u78 78) u106 106),Z3633,(R Z5258 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5533,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1507,(R Z7577 u64 64),Z1507,Z1507⟩,(R u53 Z2810 53),Z3883⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1859 68),(R Z3074 u64 64),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u79 Z752 79),Z6193,(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2210 u47 47),Z3355,(R Z4873 u78 78)⟩,⟨⟨Z1135,(R (R Z7081 u10 10) u64 64),Z1135,Z1135⟩,(R u111 (R u79 Z2445 79) 111),Z3696,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z7740 u64 64),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,Z2904,(R (R Z4137 u32 32) u96 96)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z5717,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R u118 Z1966 118),Z3103,(R Z4574 u106 106)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6721,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2247,Z3445,(R (R (R Z5117 u32 32) u96 96) u106 106)⟩,⟨⟨(R Z1230 u96 96),(R (R Z7136 u10 10) u64 64),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2506,Z3738,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R Z5606 u32 32) u96 96),Z228,Z228⟩,⟨(R Z1760 u106 106),Z7821,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z2938 121),(R Z4258 u90 90)⟩,⟨⟨(R u68 Z580 68),(R Z5766 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,Z2036,(R u118 Z3204 118),Z4702⟩,⟨⟨(R u4 Z986 4),Z6821,(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2294 u106 106),Z3548,(R Z5207 u90 90)⟩,⟨⟨(R Z1313 u10 10),(R Z7237 u64 64),(R Z1313 u10 10),(R Z1313 u10 10)⟩,(R (R Z2661 u113 113) u119 119),Z3789,(R Z5372 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5512 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1473,Z7462,Z1473,Z1473⟩,(R u53 Z2732 53),Z3866⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1828 4),(R u121 Z3026 121),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R (R Z675 u10 10) u46 46),Z5822,(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,(R u57 Z2095 57),(R Z3314 u96 96),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z1098 u54 54),(R (R Z7049 u10 10) u46 46),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u111 Z2433 111),Z3644,Z5264⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5544 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1517,(R Z7651 u64 64),Z1517,Z1517⟩,(R u53 Z2821 53),(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R u68 Z378 68),(R (R Z5644 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u53 Z1874 53),Z3088,Z4482⟩,⟨⟨(R Z780 u15 15),Z6409,(R Z780 u15 15),(R Z780 u15 15)⟩,(R u111 Z2220 111),Z3373,(R Z4885 u78 78)⟩,⟨⟨Z1161,(R Z7089 u10 10),Z1161,Z1161⟩,Z2454,Z3712,Z5294⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u79 Z1593 79),(R Z7753 u64 64),(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u57 Z2916 57),Z4178⟩,⟨⟨(R Z515 u15 15),(R Z5726 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,Z1984,(R u57 (R u53 Z3122 53) 57),Z4606⟩,⟨⟨Z940,(R Z6736 u10 10),Z940,Z940⟩,Z2264,Z3470,(R (R (R Z5121 u32 32) u96 96) u114 114)⟩,⟨⟨(R Z1234 u96 96),(R (R Z7151 u10 10) u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3758,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z249,(R (R (R Z5610 u32 32) u96 96) u106 106),Z249,Z249⟩,Z1782,(R u57 Z2948 57),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u68 Z587 68),(R Z5772 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2047,(R (R Z3234 u47 47) u64 64),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z6847 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2319 u46 46) u47 47),Z3585,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩,⟨⟨(R u91 Z1378 91),(R Z7306 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2668,Z3803,(R Z5387 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5516 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R Z7485 u46 46) u64 64),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R u118 (R u117 Z2782 117) 118),Z3875⟩,⟨⟨(R u4 Z347 4),(R (R Z5630 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1836 4),(R u121 Z3036 121),(R (R Z4449 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5846,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,Z2138,Z3319,(R Z4846 u78 78)⟩,⟨⟨Z1114,(R Z7062 u10 10),Z1114,Z1114⟩,(R u111 (R u79 Z2437 79) 111),Z3671,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5557,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1535,(R Z7672 u64 64),Z1535,Z1535⟩,Z2878,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z415 65),(R (R Z5648 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1937,Z3094,Z4502⟩,⟨⟨(R u1 Z814 1),Z6541,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u111 Z2226 111),Z3385,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z1182,(R (R Z7114 u10 10) u46 46),Z1182,Z1182⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3721,(R Z5302 u114 114)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1597 91),(R Z7762 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2921 57),Z4206⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5734,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,(R u111 Z2008 111),(R (R Z3180 u54 54) u64 64),Z4646⟩,⟨⟨(R u91 Z958 91),(R (R Z6744 u10 10) u46 46),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2276,Z3498,(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7163 u10 10) u46 46),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2583 u54 54),Z3763,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1790,(R u57 Z2952 57),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨Z599,Z5793,Z599,Z599⟩,Z2064,(R u111 Z3247 111),(R Z4819 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z6900 u10 10) u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u111 Z2334 111),Z3593,(R (R (R Z5241 u32 32) u96 96) u114 114)⟩,⟨⟨(R u91 Z1392 91),(R Z7384 u46 46),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2690,Z3823,(R Z5396 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5410 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z1430 91),Z7423,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2710,Z3837⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z302 u15 15),(R Z302 u15 15)⟩,Z1815,(R u121 Z2973 121),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u79 Z639 79),Z5800,(R u79 Z639 79),(R u79 Z639 79)⟩,Z2081,Z3295,(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R Z6981 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2396 u78 78) u106 106),Z3613,Z5249⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5521,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1500,(R Z7527 u46 46),Z1500,Z1500⟩,(R u53 Z2807 53),Z3880⟩,⟨⟨(R u68 Z365 68),(R (R Z5635 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u68 Z1853 68),Z3062,(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5989,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,Z2189,Z3351,(R Z4855 u78 78)⟩,⟨⟨(R Z1123 u85 85),(R Z7076 u10 10),(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R u111 (R u79 Z2442 79) 111),Z3680,Z5283⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5571,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z7687 u64 64),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u118 Z2899 118),(R Z4042 u78 78)⟩,⟨⟨(R u65 Z431 65),Z5691,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1961,Z3099,(R Z4554 u106 106)⟩,⟨⟨Z887,(R Z6565 u64 64),Z887,Z887⟩,Z2244,Z3428,Z5108⟩,⟨⟨(R Z1208 u32 32),(R (R Z7127 u10 10) u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2495,Z3733,(R Z5329 u90 90)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z5603 u32 32) u96 96),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1729,(R Z7804 u46 46),Z1729,Z1729⟩,(R u57 Z2929 57),Z4242⟩,⟨⟨(R u4 Z563 4),(R Z5753 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,Z2030,(R u118 Z3198 118),(R Z4690 u114 114)⟩,⟨⟨(R u4 Z980 4),Z6787,(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2291 u106 106),Z3531,Z5191⟩,⟨⟨Z1290,Z7195,Z1290,Z1290⟩,Z2639,Z3782,(R Z5364 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5509 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1470,(R Z7449 u46 46),Z1470,Z1470⟩,(R u53 Z2728 53),Z3859⟩,⟨⟨Z334,(R (R Z5623 u32 32) u96 96),Z334,Z334⟩,(R u4 Z1822 4),(R u57 Z3010 57),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z655,Z5816,Z655,Z655⟩,(R u57 Z2089 57),Z3302,(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨⟨(R u53 Z1043 53),(R Z7027 u46 46),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R (R Z2400 u78 78) u106 106),Z3639,Z5259⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5534,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1508,(R Z7596 u64 64),Z1508,Z1508⟩,(R u53 Z2817 53),Z3884⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1862 68),(R Z3075 u64 64),Z4470⟩,⟨⟨Z771,Z6253,Z771,Z771⟩,(R Z2212 u47 47),Z3357,(R Z4875 u78 78)⟩,⟨⟨Z1137,(R Z7083 u10 10),Z1137,Z1137⟩,(R u111 (R u79 Z2446 79) 111),Z3707,Z5289⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5589 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u91 Z1590 91),(R Z7744 u46 46),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2905,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5721,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,Z1968,Z3104,(R Z4578 u106 106)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z6732 u10 10),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z2248,Z3451,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z1231,(R (R Z7141 u10 10) u46 46),Z1231,Z1231⟩,(R u57 (R u53 Z2512 53) 57),Z3739,(R (R (R Z5341 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z237,(R (R Z5607 u32 32) u96 96),Z237,Z237⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z7836 u64 64),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u121 Z2944 121),(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z581 68),(R Z5767 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,Z2038,(R Z3207 u125 125),Z4718⟩,⟨⟨(R u4 Z987 4),Z6823,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2295,Z3550,Z5224⟩,⟨⟨(R Z1314 u10 10),(R Z7253 u46 46),(R Z1314 u10 10),(R Z1314 u10 10)⟩,(R (R Z2665 u113 113) u119 119),Z3795,(R (R Z5375 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5513 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1474,Z7468,Z1474,Z1474⟩,(R u53 Z2735 53),Z3868⟩,⟨⟨(R u4 Z341 4),(R (R Z5627 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1831 4),(R u121 Z3027 121),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R (R Z677 u10 10) u46 46),Z5834,(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,(R u121 Z2123 121),(R Z3315 u96 96),(R Z4838 u78 78)⟩,⟨⟨(R Z1100 u54 54),(R (R Z7052 u10 10) u64 64),(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u111 (R u79 Z2434 79) 111),Z3645,Z5266⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5550 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1518,(R Z7659 u64 64),Z1518,Z1518⟩,(R u53 Z2822 53),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨(R u68 Z379 68),(R (R Z5645 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u53 Z1879 53),Z3090,(R Z4490 u114 114)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6453,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u111 Z2221 111),Z3375,(R (R Z4893 u78 78) u114 114)⟩,⟨⟨(R (R Z1177 u85 85) u119 119),(R (R Z7091 u10 10) u46 46),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,Z2472,Z3713,Z5296⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5594 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1594,(R Z7755 u46 46),Z1594,Z1594⟩,(R u57 Z2917 57),Z4186⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5729,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,(R Z1998 u47 47),(R u57 (R u53 Z3123 53) 57),Z4630⟩,⟨⟨(R Z941 u27 27),(R Z6738 u10 10),(R Z941 u27 27),(R Z941 u27 27)⟩,Z2266,Z3471,(R (R Z5122 u32 32) u96 96)⟩,⟨⟨Z1235,(R (R Z7157 u10 10) u64 64),Z1235,Z1235⟩,Z2576,Z3759,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z250,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z250,Z250⟩,Z1787,(R u57 Z2949 57),(R Z4294 u90 90)⟩,⟨⟨(R u68 Z589 68),(R Z5773 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,Z2052,(R (R Z3235 u47 47) u64 64),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R Z6870 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2320 u46 46),Z3586,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u91 Z1388 91),(R Z7342 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2671,Z3806,(R Z5388 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5517 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1496 u125 125),Z7502,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u118 (R u117 Z2783 117) 118),Z3876⟩,⟨⟨(R u4 Z351 4),(R (R Z5631 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u4 Z1837 4),(R u121 (R u91 Z3038 91) 121),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z5848,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,(R Z2157 u46 46),Z3331,(R Z4847 u78 78)⟩,⟨⟨Z1116,(R (R Z7064 u10 10) u46 46),Z1116,Z1116⟩,(R u111 Z2438 111),Z3672,(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5558,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z7677 u64 64),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R (R Z2880 u54 54) u64 64),(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u65 Z418 65),(R (R Z5649 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1945 u46 46) u54 54),Z3095,Z4510⟩,⟨⟨(R u65 Z840 65),Z6545,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u111 Z2233 111),Z3422,(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨⟨Z1183,(R (R Z7117 u10 10) u64 64),Z1183,Z1183⟩,(R u111 Z2485 111),Z3722,Z5306⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5599 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z7764 u46 46),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,(R u57 Z2922 57),(R Z4214 u106 106)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5736,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,Z2010,(R (R Z3181 u46 46) u64 64),Z4658⟩,⟨⟨(R u91 Z961 91),(R (R Z6747 u10 10) u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2278,Z3501,(R Z5156 u106 106)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R Z7165 u10 10),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2585 u54 54),Z3775,(R (R (R Z5349 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z277,(R (R (R Z5615 u32 32) u96 96) u106 106),Z277,Z277⟩,Z1805,(R u57 Z2953 57),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z609,Z5794,Z609,Z609⟩,Z2077,(R (R Z3259 u119 119) u125 125),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z6902,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2346 u101 101) u125 125),Z3594,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u91 Z1393 91),(R Z7387 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2692,Z3827,(R (R Z5397 u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5411 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1446 u90 90) u96 96),Z7428,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,(R Z2715 u114 114),Z3840⟩,⟨⟨(R Z303 u15 15),(R (R Z5620 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,Z1816,Z2999,(R (R Z4433 u32 32) u96 96)⟩,⟨⟨(R u79 Z641 79),Z5801,(R u79 Z641 79),(R u79 Z641 79)⟩,Z2082,Z3296,(R (R (R Z4831 u32 32) u78 78) u96 96)⟩,⟨⟨(R u53 Z1027 53),(R Z6997 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2397 u78 78) u106 106),Z3620,Z5250⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5531,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1505,Z7540,Z1505,Z1505⟩,(R u53 Z2808 53),Z3881⟩,⟨⟨(R u68 Z366 68),(R (R Z5636 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u68 Z1854 68),Z3072,(R (R Z4461 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z6061,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,Z2197,Z3352,(R (R Z4859 u78 78) u106 106)⟩,⟨⟨Z1129,(R Z7077 u10 10),Z1129,Z1129⟩,(R u111 (R u79 Z2443 79) 111),Z3683,Z5284⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5576 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1553,(R Z7693 u46 46),Z1553,Z1553⟩,(R u118 Z2900 118),(R Z4046 u78 78)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5708 u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1963,Z3101,(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R Z911 u90 90),Z6716,(R Z911 u90 90),(R Z911 u90 90)⟩,Z2245,Z3430,(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z1212,(R Z7131 u10 10),Z1212,Z1212⟩,Z2497,Z3735,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5604 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1734,Z7806,Z1734,Z1734⟩,(R u121 Z2930 121),Z4249⟩,⟨⟨(R u4 Z564 4),(R Z5758 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,Z2032,(R u118 Z3199 118),(R Z4692 u114 114)⟩,⟨⟨(R u4 Z982 4),(R Z6789 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2292 u106 106),Z3545,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨⟨Z1299,(R Z7201 u64 64),Z1299,Z1299⟩,Z2649,Z3784,(R Z5369 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5510 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1471,(R Z7452 u64 64),Z1471,Z1471⟩,(R u53 Z2729 53),Z3860⟩,⟨⟨(R u4 Z335 4),(R (R Z5624 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1825 4),(R u57 Z3011 57),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z660,Z5819,Z660,Z660⟩,(R u57 Z2091 57),Z3304,(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨Z1076,(R Z7038 u10 10),Z1076,Z1076⟩,(R u111 Z2430 111),Z3641,Z5260⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5540,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1509,(R Z7642 u64 64),Z1509,Z1509⟩,(R u53 Z2818 53),Z3885⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1863 68),Z3084,(R Z4474 u106 106)⟩,⟨⟨Z773,Z6309,Z773,Z773⟩,(R Z2215 u47 47),Z3359,(R Z4879 u78 78)⟩,⟨⟨Z1141,(R Z7085 u10 10),Z1141,Z1141⟩,(R u111 (R u79 Z2447 79) 111),Z3708,Z5290⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5590 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z7747 u64 64),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,(R Z2910 u119 119),Z4162⟩,⟨⟨Z493,Z5722,Z493,Z493⟩,(R Z1972 u101 101),(R u57 (R u53 Z3110 53) 57),(R Z4586 u106 106)⟩,⟨⟨Z917,(R Z6733 u10 10),Z917,Z917⟩,Z2249,Z3456,(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R Z1232 u96 96),(R Z7147 u10 10),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3741,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106)⟩⟩,⟨⟨⟨Z243,(R (R (R Z5608 u32 32) u96 96) u106 106),Z243,Z243⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z7839 u46 46) u64 64),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z583 68),(R (R Z5768 u106 106) u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,Z2040,(R (R Z3232 u47 47) u64 64),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z6828 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z2316 u46 46) u47 47),Z3563,(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u91 Z1373 91),(R Z7256 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2666,Z3799,(R (R (R Z5376 u90 90) u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5514 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1476,(R Z7475 u46 46),Z1476,Z1476⟩,(R (R u53 Z2736 53) u54 54),Z3873⟩,⟨⟨(R u4 Z345 4),(R (R Z5628 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1833 4),(R u121 Z3028 121),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z5841 u114 114),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,(R u121 Z2125 121),(R Z3316 u96 96),(R Z4841 u78 78)⟩,⟨⟨(R Z1101 u54 54),(R Z7053 u10 10),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u111 Z2435 111),Z3647,Z5267⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5551,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1519,(R Z7663 u46 46),Z1519,Z1519⟩,Z2859,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩,⟨⟨Z387,(R (R Z5646 u32 32) u96 96),Z387,Z387⟩,(R u53 Z1885 53),Z3091,Z4494⟩,⟨⟨(R Z784 u32 32),Z6493,(R Z784 u32 32),(R Z784 u32 32)⟩,(R u111 Z2222 111),Z3382,(R Z4899 u78 78)⟩,⟨⟨(R (R Z1179 u85 85) u119 119),(R (R Z7094 u10 10) u64 64),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3718,Z5297⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5596 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u79 Z1595 79),(R Z7758 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u57 Z2918 57),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5731,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,(R Z2001 u47 47),Z3158,Z4634⟩,⟨⟨(R Z942 u27 27),(R Z6740 u10 10),(R Z942 u27 27),(R Z942 u27 27)⟩,Z2267,Z3472,(R (R Z5123 u32 32) u96 96)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7159 u10 10) u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2581 u54 54),Z3760,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114)⟩⟩,⟨⟨⟨Z251,(R (R (R Z5612 u32 32) u96 96) u106 106),Z251,Z251⟩,Z1788,(R u57 Z2950 57),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u68 Z590 68),(R Z5785 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2058,(R Z3237 u47 47),(R (R Z4792 u78 78) u90 90)⟩,⟨⟨(R u68 Z1004 68),(R Z6873 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2321 u47 47),Z3589,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R u91 Z1389 91),(R Z7358 u46 46),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2673,Z3808,(R Z5389 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5518 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1497 u85 85) u125 125),Z7506,(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R u118 (R u117 Z2787 117) 118),Z3877⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u4 Z1838 4),(R u121 (R u91 Z3040 91) 121),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5849,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,(R (R Z2159 u10 10) u46 46),Z3333,(R Z4848 u78 78)⟩,⟨⟨(R u118 Z1117 118),(R (R Z7067 u10 10) u64 64),(R u118 Z1117 118),(R u118 Z1117 118)⟩,(R u111 Z2439 111),Z3674,Z5277⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5565,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7681 u64 64),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R (R Z2881 u54 54) u64 64),(R (R Z4026 u78 78) u114 114)⟩,⟨⟨(R u65 Z421 65),(R (R Z5651 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1948 u46 46) u54 54),Z3096,(R Z4514 u106 106)⟩,⟨⟨(R u65 Z845 65),Z6549,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2239,Z3424,(R Z5079 u90 90)⟩,⟨⟨Z1186,(R Z7122 u10 10),Z1186,Z1186⟩,(R u111 Z2486 111),Z3725,Z5310⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5600 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u79 Z1599 79),(R (R Z7765 u46 46) u64 64),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u57 Z2926 57),Z4222⟩,⟨⟨(R u4 Z551 4),Z5737,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u111 Z2012 111),(R (R (R Z3182 u46 46) u54 54) u64 64),Z4665⟩,⟨⟨Z966,(R Z6775 u46 46),Z966,Z966⟩,Z2285,Z3505,Z5163⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7168 u10 10) u46 46),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2623,Z3776,(R (R (R Z5350 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,Z1808,(R u57 Z2954 57),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z619,Z5795,Z619,Z619⟩,Z2078,Z3291,(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1012 68),(R Z6916 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2376,Z3595,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z1394,(R (R Z7394 u46 46) u64 64),Z1394,Z1394⟩,Z2697,Z3829,(R Z5399 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16975 ok16975)
