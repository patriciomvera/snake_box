import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s14495 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 113258019946574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101716906541208) (lf 13577312605488510992432) (lf 125351036698652)) (node (node (lf 81605370651179753903570950) (lf 87970997321750) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 175926021685296) (lf 3211529) (lf 126450683084828)) (node (lf 10551960982613777399822) (lf 14027440328) (lf 3457393) (lf 126450683084830)) (node (lf 91277957943850287122169894) (lf 108203214782563847118798918) (lf 95666437718062) (lf 837768493180338228))) (node (node (node (lf 565253) (lf 139646433362016) (lf 565253) (lf 565253)) (lf 4094124061) (lf 8389566517) (lf 95662612267036)) (node (node (lf 14027071633) (lf 96767761432624) (lf 14027071633) (lf 14027071633)) (lf 8486466154191170060422) (lf 3227941) (lf 139646433361948)) (node (lf 125906229502117) (lf 103367511432038389123694614) (lf 3441021) (lf 139646433460254)) (node (lf 97318524526737) (lf 128108541313192) (lf 98964972994612) (lf 1035930175722324026))) (node (node (node (lf 1384583) (lf 846777891659677752) (lf 1384583) (lf 1384583)) (lf 1564735) (lf 17114783975) (lf 98964368424988)) (node (node (lf 83573018345606) (lf 118757993988184) (lf 83573018345606) (lf 83573018345606)) (lf 1695947) (lf 3375425) (lf 98964099989534)) (node (lf 11879653541) (lf 69825498701911) (lf 139646903238684) (lf 927836088755142700)) (node (lf 837768498751226002) (lf 1859787) (lf 1035941173053407310) (lf 102262098362426))) (node (node (node (lf 5033271307) (lf 10738581518) (lf 5033271307) (lf 5033271307)) (lf 69823216705567) (lf 14093884496544902529118) (lf 139646433067036)) (node (node (lf 1269787) (lf 114362363281476) (lf 1269787) (lf 1269787)) (lf 114912858300559) (lf 3375457) (lf 8053686302)) (node (lf 26941055082509) (lf 1876195) (lf 9060712478) (lf 837765196256067630)) (node (lf 4228325399) (lf 7584211023) (lf 125353252061284) (lf 1026938369496236108)))) (node (node (node (node (lf 1138823) (lf 117655261151318) (lf 1138823) (lf 1138823)) (lf 94905178124557991190806554) (lf 974899) (lf 8321744924)) (node (node (lf 927837190414786694) (lf 891795195900248086) (lf 927837190414786694) (lf 927837190414786694)) (lf 5570601027) (lf 3244301) (lf 139646433230876)) (node (lf 1319064) (lf 1777861) (lf 3252619) (lf 139646433230878)) (node (lf 105015240155279) (lf 9076870068535266394278) (lf 1026916381478387758) (lf 98963563315252))) (node (node (node (lf 1613957) (lf 1035953266943115364) (lf 1613957) (lf 1613957)) (lf 4094074925) (lf 2007221) (lf 1035923578652311580)) (node (node (lf 10134659219) (lf 101165807943736) (lf 10134659219) (lf 10134659219)) (lf 5973352521) (lf 3457327) (lf 810742494416699422)) (node (lf 6912598055) (lf 135254427492550) (lf 3359103) (lf 783720901215895596)) (node (lf 97318457409680) (lf 1007725) (lf 1026922978548154426) (lf 7896134307331279798330))) (node (node (node (lf 1384581) (lf 828750301762093068) (lf 1384581) (lf 1384581)) (lf 8523341883) (lf 13872496543863466164312) (lf 963872580610506780)) (node (node (lf 1677910037) (lf 114360215797796) (lf 1677910037) (lf 1677910037)) (lf 44535388872717) (lf 3522881) (lf 927843783054671902)) (node (lf 15637815465) (lf 69825498701855) (lf 113258757996574) (lf 1035922479141093420)) (node (lf 93091568025198314593337380) (lf 7584194661) (lf 113258758373454) (lf 8486529196882861523002))) (node (node (node (lf 13624254603) (lf 936826794127523854) (lf 13624254603) (lf 13624254603)) (lf 69823216607263) (lf 115457101795695841518534718) (lf 113257214492700)) (node (node (lf 102264984453258) (lf 972886377472131142) (lf 102264984453258) (lf 102264984453258)) (lf 1071971074416656526) (lf 3391845) (lf 1026933971449659422)) (node (lf 97318390292621) (lf 1876069) (lf 810742499852582956) (lf 963865983540887598)) (node (lf 11437512781245633052694) (lf 7449927727) (lf 139646903238768) (lf 117656066375756)))) (node (node (node (node (lf 1597579) (lf 117655798153302) (lf 1597579) (lf 1597579)) (lf 105015911211163) (lf 2007219) (lf 94563100622876)) (node (node (lf 9731956877) (lf 828750302701617178) (lf 9731956877) (lf 9731956877)) (lf 1026930679425286276) (lf 3277077) (lf 125352647884828)) (node (lf 2617548835) (lf 134154915709076) (lf 3449251) (lf 1144039658134208542)) (node (lf 62125695688749) (lf 66527500755045) (lf 95666438111278) (lf 98963563479092))) (node (node (node (lf 581639) (lf 126452159610982) (lf 581639) (lf 581639)) (lf 8389107757) (lf 8121147479) (lf 1144009971319816220)) (node (node (lf 12013756563) (lf 12617777212) (lf 12013756563) (lf 12013756563)) (lf 15638012103) (lf 3424567) (lf 837765192095219742)) (node (lf 1035923583015338118) (lf 1777753) (lf 3473791) (lf 837764095133827116)) (node (lf 434227) (lf 811051) (lf 8926265420) (lf 927843785873408058))) (node (node (node (lf 1646737) (lf 114358605185036) (lf 1646737) (lf 1646737)) (lf 4228243487) (lf 1024123) (lf 102262098051100)) (node (node (lf 10805780631) (lf 108863462883376) (lf 10805780631) (lf 10805780631)) (lf 1695823) (lf 3457357) (lf 102262634922014)) (node (lf 3959791659) (lf 69825364353055) (lf 125351036698629) (lf 1144008871808794668)) (node (lf 103915996995749) (lf 8389501029) (lf 117656804884566) (lf 102262903799866))) (node (node (node (lf 1155085) (lf 792721505279934484) (lf 1155085) (lf 1155085)) (lf 17047216302) (lf 17114710206) (lf 117654187327516)) (node (node (lf 1279055281468424204) (lf 127557308317776) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 53331750412365) (lf 3424615) (lf 113258019799070)) (node (lf 6936768500368374268044) (lf 128108474179749) (lf 94566926254124) (lf 963865985822670894)) (node (lf 466997) (lf 17114718439) (lf 94560953024540) (lf 8322285644)))) (node (node (node (node (lf 1089541) (lf 1035953265466703968) (lf 1089541) (lf 1089541)) (lf 855786745484361882) (lf 8389599349) (lf 1035922479140667420)) (node (node (lf 10805715085) (lf 828752502127525924) (lf 10805715085) (lf 10805715085)) (lf 118211393167559) (lf 3408159) (lf 126452159528988)) (node (lf 1351717) (lf 52232775720983) (lf 3219847) (lf 8322416670)) (node (lf 62125695672337) (lf 66528037642281) (lf 98964972765236) (lf 1144013269855305780))) (node (node (node (lf 1630343) (lf 139646433427568) (lf 1630343) (lf 1630343)) (lf 103916399665325) (lf 1040503) (lf 963869282075574300)) (node (node (lf 810731505810817156) (lf 108862389338182) (lf 810731505810817156) (lf 810731505810817156)) (lf 15638077641) (lf 3440955) (lf 95665028186142)) (node (lf 11342766245) (lf 14564384921) (lf 9059942428) (lf 94565516804140)) (node (lf 12148170915) (lf 1941707) (lf 8926494796) (lf 963872582355566650))) (node (node (node (lf 7379454317793767374980) (lf 828750301896310798) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 4228341791) (lf 14020088513050675347516) (lf 113254932774940)) (node (node (lf 12416393365) (lf 114361557975096) (lf 12416393365) (lf 12416393365)) (lf 52232104501263) (lf 3424599) (lf 117653516156958)) (node (lf 12550791339) (lf 193520556818512) (lf 9060614174) (lf 7600896323561772761134)) (node (lf 9002857885867424759956) (lf 15906676909) (lf 8926494816) (lf 113257214492748))) (node (node (node (lf 94567463469188) (lf 792721505414152214) (lf 94567463469188) (lf 94567463469188)) (lf 4228325425) (lf 3514795) (lf 117655797940252)) (node (lf 52231030431767) (lf 62128917192781) (lf 3285391) (lf 1035945568885194782)) (node (lf 8707709974640019669132) (lf 9003056068993060733092) (lf 94566926483500) (lf 95665833902126)) (node (lf 101716906541208) (lf 17114718383) (lf 5100519452) (lf 139646433460300))))) (node (node (node (node (node (lf 1138821) (lf 113257751642190) (lf 1138821) (lf 1138821)) (lf 1531963) (lf 13577312605488510795824) (lf 126450682544156)) (node (node (lf 783705509597364358) (lf 10738647062) (lf 783705509597364358) (lf 783705509597364358)) (lf 175926021652528) (lf 3260681) (lf 7516979228)) (node (lf 10551960982613777367054) (lf 14027440272) (lf 3482023) (lf 7516979230)) (node (lf 91277957943849737030778894) (lf 108203214782563847118798886) (lf 927837185984806917) (lf 8486340042399976734772))) (node (node (node (lf 1155205) (lf 8322482272) (lf 1155205) (lf 1155205)) (lf 8389107771) (lf 7852564533) (lf 927837185984806940)) (node (node (lf 14027202705) (lf 11812470832) (lf 14027202705) (lf 14027202705)) (lf 8486466157489772093574) (lf 3309861) (lf 8322482204)) (node (lf 6641602578041397330052) (lf 135804250415303) (lf 3473789) (lf 6641611587432091074604)) (node (lf 797232803100295312) (lf 128108407095464) (lf 1144013270325116980) (lf 102262098198586))) (node (node (node (lf 1646727) (lf 13959454800) (lf 1646727) (lf 1646727)) (lf 516155) (lf 17114783959) (lf 1144013269854748700)) (node (node (lf 963853893275631750) (lf 14496825432) (lf 963853893275631750) (lf 963853893275631750)) (lf 1663171) (lf 3408193) (lf 98964368424990)) (node (lf 12416524453) (lf 53332690001951) (lf 98964972404766) (lf 963864884700430380)) (node (lf 1482805) (lf 1663147) (lf 113258624057422) (lf 102262635233338))) (node (node (node (lf 9597722763) (lf 96766553096206) (lf 9597722763) (lf 9597722763)) (lf 4228243487) (lf 14093884496544902529086) (lf 113256140750876)) (node (node (lf 32437673631771) (lf 127556503011396) (lf 32437673631771) (lf 32437673631771)) (lf 114912858267791) (lf 3408225) (lf 139646433067038)) (node (lf 33538124849165) (lf 1892579) (lf 139646903238686) (lf 837765196524503086)) (node (lf 3825524759) (lf 7584210991) (lf 1144039658604183652) (lf 1035945568885194828)))) (node (node (node (node (lf 1204359) (lf 1026938371106963542) (lf 1204359) (lf 1204359)) (lf 105016045559963) (lf 679987) (lf 139646432690204)) (node (node (lf 927837190347636870) (lf 936831192174034966) (lf 927837190347636870) (lf 927837190347636870)) (lf 13356277955) (lf 3162383) (lf 1035953265466703900)) (node (lf 1319056) (lf 2007257) (lf 3375481) (lf 1035953265466703902)) (node (lf 8781442908838841073806) (lf 9076870067985174806694) (lf 1035923580733145134) (lf 927840486801653812))) (node (node (node (lf 122887) (lf 125352647983204) (lf 122887) (lf 122887)) (lf 4094074909) (lf 2023543) (lf 95665028186140)) (node (node (lf 10403094675) (lf 12349341752) (lf 10403094675) (lf 10403094675)) (lf 13490512069) (lf 3506479) (lf 94566053412894)) (node (lf 88859811084653856798556166) (lf 118761685827734) (lf 3383707) (lf 7600869300864496861228)) (node (lf 97318457376912) (lf 892971) (lf 102263507779642) (lf 927843784262795322))) (node (node (node (lf 1646725) (lf 846764700271607820) (lf 1646725) (lf 1646725)) (lf 516143) (lf 13872496543863466164280) (lf 102261024309276)) (node (node (lf 3825410069) (lf 103365233573926) (lf 3825410069) (lf 3825410069)) (lf 12249124497688531386436) (lf 3547567) (lf 963872580610506782)) (node (lf 15637881001) (lf 69825364418639) (lf 117656670355486) (lf 94566053838892)) (node (lf 93091568025198314593337364) (lf 8389533805) (lf 1144027564110495822) (lf 1035930176393625658))) (node (node (node (lf 10403045515) (lf 114358739402766) (lf 10403045515) (lf 10403045515)) (lf 140200551866543) (lf 17114775790) (lf 113257751363612)) (node (node (lf 15944730714125) (lf 13288325190) (lf 15944730714125) (lf 15944730714125)) (lf 1071971074416623758) (lf 3424613) (lf 1035941170838618142)) (node (lf 103915728511117) (lf 57731139018789) (lf 837764097616855084) (lf 95663954690094)) (node (lf 11437512784544570589206) (lf 8523735119) (lf 8926494840) (lf 1144031961552699468)))) (node (node (node (node (lf 1335443) (lf 117656066588758) (lf 1335443) (lf 1335443)) (lf 855787295844221098) (lf 2023603) (lf 927836086473162780)) (node (node (lf 10805715087) (lf 846764701211131930) (lf 10805715087) (lf 10805715087)) (lf 1630279) (lf 3211543) (lf 1144039658134208540)) (node (lf 2886000675) (lf 1761367) (lf 3473785) (lf 126451354222622)) (node (lf 7583703087) (lf 66528037642343) (lf 1144009971790233646) (lf 98964100350004))) (node (node (node (lf 1171591) (lf 1144040757645934694) (lf 1171591) (lf 1171591)) (lf 8389107741) (lf 991351) (lf 837768490630152220)) (node (node (lf 1220629) (lf 12751994942) (lf 1220629) (lf 1220629)) (lf 14027399365) (lf 3473719) (lf 95662612267038)) (node (lf 1384489) (lf 66526963769431) (lf 3506559) (lf 8486340038001930223660)) (node (lf 3959857203) (lf 614443) (lf 125353251864652) (lf 927843786141843514))) (node (node (node (lf 1384601) (lf 127552744914956) (lf 1384601) (lf 1384601)) (lf 8523341871) (lf 1040507) (lf 102262634922012)) (node (node (lf 12416393367) (lf 114361021104176) (lf 12416393367) (lf 12416393367)) (lf 52232238784583) (lf 3440975) (lf 102262903357470)) (node (lf 3959808043) (lf 53332690018385) (lf 125353251864606) (lf 1144008871808827436)) (node (lf 101716973625493) (lf 8389501005) (lf 1144031962157006934) (lf 1144016568390123578))) (node (node (node (lf 42334217805837) (lf 828750302298963988) (lf 42334217805837) (lf 42334217805837)) (lf 139650796044462) (lf 140204243271870) (lf 1026938369496236060)) (node (node (lf 52228882915351) (lf 14496284760) (lf 52228882915351) (lf 52228882915351)) (lf 62127843434573) (lf 3457383) (lf 1144027563506122782)) (node (lf 8707709976289488486564) (lf 9003074085041039229124) (lf 1026915281966759980) (lf 963865986091106350)) (node (lf 8120639541) (lf 16040911055) (lf 95660598870044) (lf 125351842578508)))) (node (node (node (node (lf 106501) (lf 126451354222688) (lf 106501) (lf 106501)) (lf 1548349) (lf 8121131109) (lf 94566053412892)) (node (node (lf 11879456909) (lf 11007164452) (lf 11879456909) (lf 11879456909)) (lf 118211393151171) (lf 3440927) (lf 1144040757645852700)) (node (lf 88253503491431971867082756) (lf 48934106488855) (lf 3375485) (lf 139646433361950)) (node (lf 7583703081) (lf 128108541542600) (lf 1026919680013271092) (lf 927843783054819386))) (node (node (node (lf 79791760605869320014184452) (lf 139646433460336) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12685099188) (lf 7986798679) (lf 98962489376796)) (node (node (lf 1237015) (lf 13288865862) (lf 1237015) (lf 1237015)) (lf 15638143177) (lf 3473723) (lf 837768490630152222)) (node (lf 11879653543) (lf 119311374549144) (lf 102263507337244) (lf 94566053675052)) (node (lf 12148170899) (lf 1941675) (lf 139646903238732) (lf 963872582892437562))) (node (node (node (lf 1138699) (lf 846764700405825550) (lf 1138699) (lf 1138699)) (lf 8523341883) (lf 1711436586065756220) (lf 117653516156956)) (node (node (lf 12416458905) (lf 118759604551736) (lf 12416458905) (lf 12416458905)) (lf 100949364644900102929465414) (lf 3473751) (lf 6443073566)) (node (lf 12550758539) (lf 193520556769360) (lf 8926461982) (lf 7896044228741662457902)) (node (lf 9002839869819446395028) (lf 1957999) (lf 139646903238752) (lf 113257751363660))) (node (node (node (lf 94567664820356) (lf 828750302433181718) (lf 94567664820356) (lf 94567664820356)) (lf 4094107697) (lf 3547567) (lf 117656066375708)) (node (lf 52231030431759) (lf 62127843418129) (lf 3375473) (lf 117655261069342)) (node (lf 8707709976289488437388) (lf 9003074083391570215076) (lf 1144008872278605868) (lf 95665565597742)) (node (lf 12416614568) (lf 16040714415) (lf 113254932398108) (lf 963883576398102606))))) (node (node (node (node (node (lf 1204357) (lf 113258020077646) (lf 1204357) (lf 1204357)) (lf 94905178124558541550665770) (lf 974965) (lf 7516438556)) (node (node (lf 927820697673220230) (lf 6936804516513626652694) (lf 927820697673220230) (lf 927820697673220230)) (lf 175925887434800) (lf 3178765) (lf 8053850140)) (node (lf 10805772432) (lf 114912791167120) (lf 3359091) (lf 8053850142)) (node (lf 97318524510351) (lf 108203214782563297027211302) (lf 927837185984806919) (lf 837768495059386420))) (node (node (node (lf 1220741) (lf 139646433427552) (lf 1220741) (lf 1220741)) (lf 68723570860085) (lf 2007269) (lf 963865983540641820)) (node (node (lf 1543675923) (lf 846777895753318456) (lf 1543675923) (lf 1543675923)) (lf 8486466157489704943750) (lf 3309863) (lf 139646433427484)) (node (lf 8412526037914533249156) (lf 119311441649815) (lf 3506557) (lf 7895990184446622285868)) (node (lf 97318457409704) (lf 909421) (lf 102263507484730) (lf 102262635069498))) (node (node (node (lf 1187973) (lf 15235416144) (lf 1187973) (lf 1187973)) (lf 4228341807) (lf 16577781975) (lf 102259682131996)) (node (node (lf 117657945956486) (lf 1310814) (lf 117657945956486) (lf 117657945956486)) (lf 1663115) (lf 3440961) (lf 1144013269854748702)) (node (lf 15637749925) (lf 69825498701903) (lf 98965106622494) (lf 963864886311043116)) (node (lf 31339638464533) (lf 1071986468854513834) (lf 113258758275150) (lf 102262903668794))) (node (node (node (lf 10403029131) (lf 101164599672846) (lf 10403029131) (lf 10403029131)) (lf 8523341871) (lf 14093884496544902398014) (lf 1026933971449659420)) (node (node (lf 12550627475) (lf 936857580453101638) (lf 12550627475) (lf 12550627475)) (lf 1071971074416656582) (lf 3490145) (lf 963883575726948382)) (node (lf 59926403915789) (lf 1859779) (lf 139647037456414) (lf 9371783754641110941742)) (node (lf 11437512784544570687526) (lf 8523735143) (lf 1144039658738401380) (lf 117655261069388)))) (node (node (node (node (lf 1335431) (lf 1035945570093285462) (lf 1335431) (lf 1335431)) (lf 103916399648923) (lf 111830139851395718072385586) (lf 810742494416699420)) (node (node (lf 1187857) (lf 972859989193064470) (lf 1187857) (lf 1187857)) (lf 13624729795) (lf 3211535) (lf 125351842578460)) (node (lf 10805772432) (lf 1777813) (lf 3408249) (lf 125352379449374)) (node (lf 1450033) (lf 1908841) (lf 95666438012974) (lf 927840487338524724))) (node (node (node (lf 188423) (lf 125352648048740) (lf 188423) (lf 188423)) (lf 8389107765) (lf 8523817079) (lf 95665565057052)) (node (node (lf 10403111059) (lf 855787294031331388) (lf 10403111059) (lf 10403111059)) (lf 14027399367) (lf 3424565) (lf 94566321848350)) (node (lf 783718705347707014) (lf 135254427492502) (lf 3408255) (lf 7896017206044386557996)) (node (lf 97318323159184) (lf 909387) (lf 102263507845178) (lf 8486430117691059191866))) (node (node (node (lf 1253521) (lf 10738565132) (lf 1253521) (lf 1253521)) (lf 516127) (lf 13872496543863466033208) (lf 1026922976333217820)) (node (node (lf 5973155865) (lf 108862791794726) (lf 5973155865) (lf 5973155865)) (lf 12249124497688531386380) (lf 3162439) (lf 1035930175722176542)) (node (lf 1400875) (lf 52232641437727) (lf 117656804573214) (lf 94566322274348)) (node (lf 93091568007182266614972436) (lf 7584194637) (lf 1035945571099918422) (lf 1035930177198932026))) (node (node (node (lf 11476787339) (lf 972855591146553358) (lf 11476787339) (lf 11476787339)) (lf 12819316910) (lf 140204243271870) (lf 113258019799068)) (node (node (lf 33537051025429) (lf 972891875030270032) (lf 33537051025429) (lf 33537051025429)) (lf 1071970524325265550) (lf 3457381) (lf 113257214492702)) (node (lf 130304007577741) (lf 107598678076773038304280612) (lf 94566926090284) (lf 927837187193028654)) (node (lf 11437512784544167936022) (lf 8523735087) (lf 139646903238776) (lf 7516979276)))) (node (node (node (node (lf 1597587) (lf 117656066654294) (lf 1597587) (lf 1597587)) (lf 855787295844155546) (lf 135256306630834) (lf 963864884028997660)) (node (node (lf 11879456911) (lf 10738679834) (lf 11879456911) (lf 11879456911)) (lf 56630687948871) (lf 3490077) (lf 126451354222620)) (node (lf 11208532131) (lf 48934106587159) (lf 3506553) (lf 126451891093534)) (node (lf 62125695672361) (lf 66528037642341) (lf 837768495663366196) (lf 98964368785460))) (node (node (node (lf 1237127) (lf 126452159676518) (lf 1237127) (lf 1237127)) (lf 68723570810909) (lf 8523800679) (lf 98961147199516)) (node (node (lf 10182728842672787832836) (lf 13154648132) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 15638012101) (lf 3359035) (lf 963865983540641822)) (node (lf 2751782949) (lf 12691792317210438467608) (lf 3539327) (lf 837764097012875308)) (node (lf 483379) (lf 109412288176133264657432618) (lf 8926396492) (lf 963872581281824826))) (node (node (node (lf 1646745) (lf 675618015739559950) (lf 1646745) (lf 1646745)) (lf 8523341855) (lf 1007675) (lf 102262903357468)) (node (node (lf 14563877015) (lf 103366441533496) (lf 14563877015) (lf 14563877015)) (lf 44535523106831) (lf 3457359) (lf 1144016568389681182)) (node (lf 11745468587) (lf 1585320401457315920) (lf 125351036698631) (lf 810743596881182766)) (node (lf 6936804533563976614036) (lf 8389500973) (lf 125353251864672) (lf 1144016568390221882))) (node (node (node (lf 81000834017446539126980612) (lf 10738630676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4228358201) (lf 3293443) (lf 1035945568885194780)) (node (node (lf 52228882915343) (lf 15570108510) (lf 52228882915343) (lf 52228882915343)) (lf 62128917192783) (lf 3359083) (lf 117654187327518)) (node (lf 8707655931444491223180) (lf 9003074085041039229092) (lf 94566926385196) (lf 95665028595758)) (node (lf 991289) (lf 16040911023) (lf 98959536406556) (lf 8053981260)))) (node (node (node (node (lf 172037) (lf 8053981280) (lf 172037) (lf 172037)) (lf 4094124085) (lf 8121131061) (lf 94566321848348)) (node (node (lf 14026940557) (lf 11141382182) (lf 14026940557) (lf 14026940557)) (lf 127008023109831) (lf 3490079) (lf 8053981212)) (node (lf 88255274378863047984037892) (lf 52232641470487) (lf 3391869) (lf 8322482206)) (node (lf 7583703057) (lf 128108541542568) (lf 98964972896308) (lf 963872580610654266))) (node (node (node (lf 1187975) (lf 1859744) (lf 1187975) (lf 1187975)) (lf 12685099180) (lf 974951) (lf 1035926877187244060)) (node (node (lf 5838725143) (lf 114359947477072) (lf 5838725143) (lf 5838725143)) (lf 5302231115) (lf 3506491) (lf 927840484519739422)) (node (lf 12416524455) (lf 1654938) (lf 6442680325) (lf 1144008871808434220)) (node (lf 12550824099) (lf 1958091) (lf 963883579015348302) (lf 963872583160873018))) (node (node (node (lf 1006739467) (lf 936836692953399310) (lf 1006739467) (lf 1006739467)) (lf 34638576082975) (lf 1711436586065690684) (lf 6443073564)) (node (node (lf 14563942553) (lf 12348801080) (lf 14563942553) (lf 14563942553)) (lf 100949364644900102929465358) (lf 3277145) (lf 126450682920990)) (node (lf 1417261) (lf 827491) (lf 8321744901) (lf 837765194645454894)) (node (lf 9002857884217955877012) (lf 7584211047) (lf 125353251962980) (lf 113258019799116))) (node (node (node (lf 1171471) (lf 846764700942696470) (lf 1171471) (lf 1171471)) (lf 1441185969646010416) (lf 3383707) (lf 1144031961552699420)) (node (lf 10551816850382935736334) (lf 62128917192777) (lf 3408241) (lf 117655797940254)) (node (lf 1433647) (lf 61029942616103) (lf 810743599364210734) (lf 95665834033198)) (node (lf 12416614552) (lf 62129454063665) (lf 117653515780124) (lf 963883577471844430))))) (node (node (node (node (node (lf 1335429) (lf 1144027563506401358) (lf 1335429) (lf 1335429)) (lf 94905178124558541550665754) (lf 958515) (lf 8053309468)) (node (node (lf 7600842263877932630150) (lf 101165136543766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4765294659) (lf 3195149) (lf 8322285596)) (node (lf 10805772432) (lf 14027391120) (lf 3424627) (lf 8322285598)) (node (lf 105015240155303) (lf 9076870068535266394310) (lf 95666437881902) (lf 963869282075770932))) (node (node (node (lf 1351813) (lf 139646433460320) (lf 1351813) (lf 1351813)) (lf 68723570860061) (lf 16443547829) (lf 95663954444316)) (node (node (lf 5570207763) (lf 855785095008075832) (lf 5570207763) (lf 5570207763)) (lf 1646665) (lf 3457325) (lf 139646433460252)) (node (lf 1368103) (lf 135804250415255) (lf 3539325) (lf 783720899605282860)) (node (lf 797232803100295312) (lf 893027) (lf 927843786880041018) (lf 102262903504954))) (node (node (node (lf 1253509) (lf 15571116136) (lf 1253509) (lf 1253509)) (lf 4228341791) (lf 66527500640313) (lf 927843783054671900)) (node (node (lf 117657878806662) (lf 15570567272) (lf 117657878806662) (lf 117657878806662)) (lf 42336231399437) (lf 3473729) (lf 102259682131998)) (node (lf 12416589993) (lf 53332689936415) (lf 102263507337246) (lf 963864886579478572)) (node (lf 33538661720085) (lf 1941613) (lf 113258758340686) (lf 1144016568389992506))) (node (node (node (lf 11476770955) (lf 108861181181966) (lf 11476770955) (lf 11476770955)) (lf 8523341855) (lf 14093884496544365527102) (lf 1035941170838618140)) (node (node (lf 12550627467) (lf 114362497499206) (lf 12550627467) (lf 12550627467)) (lf 936862535504150670) (lf 3514795) (lf 113256140750878)) (node (lf 90673421238059478307651596) (lf 1859747) (lf 783720902088310828) (lf 927837185985052718)) (node (lf 11437512784544570687510) (lf 7449927759) (lf 8926494832) (lf 117655797940300)))) (node (node (node (node (lf 1335435) (lf 1035945570361720918) (lf 1335435) (lf 1335435)) (lf 105015911276699) (lf 2023669) (lf 837764092583575580)) (node (node (lf 1140973581) (lf 10067099670) (lf 1140973581) (lf 1140973581)) (lf 1613893) (lf 3195157) (lf 125352379449372)) (node (lf 10805772432) (lf 1613973) (lf 3424633) (lf 125352647884830)) (node (lf 3288719405) (lf 62129454243941) (lf 95666438078510) (lf 963869284357554228))) (node (node (node (lf 319495) (lf 126451891175526) (lf 319495) (lf 319495)) (lf 4094009373) (lf 8121147495) (lf 95665833492508)) (node (node (lf 12013723795) (lf 103364831199292) (lf 12013723795) (lf 12013723795)) (lf 14564270279) (lf 3408183) (lf 1144008871808172062)) (node (lf 1035923583082487942) (lf 135254360244374) (lf 3441023) (lf 8486313016404165951532)) (node (lf 1466419) (lf 909355) (lf 102263507877946) (lf 927843785336537146))) (node (node (node (lf 1384593) (lf 101164465455116) (lf 1384593) (lf 1384593)) (lf 1040447) (lf 13872496543862660726840) (lf 1035930175722176540)) (node (node (lf 10268893333) (lf 101166881374256) (lf 10268893333) (lf 10268893333)) (lf 12249124496039062568972) (lf 3391821) (lf 102262098051102)) (node (lf 3154485291) (lf 69825364418591) (lf 8926265374) (lf 1144008871808598060)) (node (lf 103916265447603) (lf 7584194605) (lf 117656670568534) (lf 9371981919621785370682))) (node (node (node (lf 13624270987) (lf 9530228750) (lf 13624270987) (lf 13624270987)) (lf 17047216314) (lf 17114775742) (lf 1144027563506122780)) (node (node (lf 33537050976269) (lf 13959413840) (lf 33537050976269) (lf 33537050976269)) (lf 1712209) (lf 3359079) (lf 113257751363614)) (node (lf 103915460010125) (lf 107598678076771388835266596) (lf 927836090298646572) (lf 927837188266770478)) (node (lf 1515577) (lf 7449731119) (lf 139646903238780) (lf 8053850188)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144031961552978006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 846779546229620890) (lf 2007157) (lf 94564442800156)) (node (node (lf 14026940559) (lf 792723705108496420) (lf 14026940559) (lf 14026940559)) (lf 98530627489893313900199942) (lf 3359007) (lf 126451891093532)) (node (lf 12013838499) (lf 52232775721031) (lf 3187075) (lf 8053981214)) (node (lf 7583703085) (lf 66528037642313) (lf 98964972601396) (lf 98964368982068))) (node (node (node (lf 1368199) (lf 8322482288) (lf 1368199) (lf 1368199)) (lf 68723570745373) (lf 8523800663) (lf 927840484519739420)) (node (node (lf 12147925139) (lf 936857584882286662) (lf 12147925139) (lf 12147925139)) (lf 14564335817) (lf 3391803) (lf 1026916379263352862)) (node (lf 3288670247) (lf 14564384969) (lf 8926265351) (lf 963864884029259820)) (node (lf 12550840499) (lf 1958125) (lf 8926462028) (lf 8486466146488078221370))) (node (node (node (lf 1646761) (lf 792721504877281294) (lf 1646761) (lf 1646761)) (lf 4228341807) (lf 1711436586065756268) (lf 1144016568389681180)) (node (node (lf 10805780629) (lf 108863999754296) (lf 10805780629) (lf 10805780629)) (lf 52232238784527) (lf 3490127) (lf 113254932774942)) (node (lf 12550774955) (lf 193520556818520) (lf 8926396446) (lf 837765193303277614)) (node (lf 9002857885867424759972) (lf 7315497005) (lf 8926396512) (lf 1026933971449659468))) (node (node (node (lf 79174300680324) (lf 101165002326036) (lf 79174300680324) (lf 79174300680324)) (lf 4228358193) (lf 3416479) (lf 117655261069340)) (node (lf 52228882882575) (lf 62127843418185) (lf 3457387) (lf 1026938369496236062)) (node (lf 8707709976289488486540) (lf 8707908163813707907236) (lf 94566926450732) (lf 95665565466670)) (node (lf 8120639541) (lf 17114718415) (lf 102258473943068) (lf 8322416716)))) (node (node (node (node (lf 303109) (lf 8322416736) (lf 303109) (lf 303109)) (lf 4094124077) (lf 8389566565) (lf 1144008871808172060)) (node (node (lf 11879587985) (lf 828759099197292592) (lf 11879587985) (lf 11879587985)) (lf 7896134315035445444742) (lf 3195173) (lf 8322416668)) (node (lf 125906229436579) (lf 52232641372183) (lf 3416479) (lf 139646433427486)) (node (lf 97318524526761) (lf 1049465172316979368) (lf 98964972961844) (lf 102261024456762))) (node (node (node (lf 1253511) (lf 15235153968) (lf 1253511) (lf 1253511)) (lf 12685050028) (lf 974935) (lf 98963563118620)) (node (node (lf 84023517438318590189256710) (lf 13959954512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 13893198019) (lf 3522875) (lf 98963563118622)) (node (lf 15637749927) (lf 53332690001999) (lf 8926396444) (lf 927836087681400876)) (node (lf 12550824083) (lf 1958059) (lf 1026933973798649934) (lf 1035930175722487866))) (node (node (node (lf 2885787659) (lf 87970460450830) (lf 2885787659) (lf 2885787659)) (lf 69823216705583) (lf 2089087) (lf 8322121756)) (node (node (lf 14564139161) (lf 127555697705016) (lf 14564139161) (lf 14564139161)) (lf 100949364644899552838074382) (lf 3318163) (lf 7516815390)) (node (lf 24741897609229) (lf 843875) (lf 8926494750) (lf 837765195719196718)) (node (lf 9002857885867424645268) (lf 8523751535) (lf 125353252028516) (lf 117654187327564))) (node (node (node (lf 43433863667727) (lf 855771900197453846) (lf 43433863667727) (lf 43433863667727)) (lf 175926021685304) (lf 3178761) (lf 125351037239324)) (node (lf 10551960982613777399830) (lf 62128917192721) (lf 3441009) (lf 117656066375710)) (node (lf 34637904994347) (lf 57731273252903) (lf 837765197128482862) (lf 7600896326860307644468)) (node (lf 12416516248) (lf 13577312605488510992464) (lf 6442696732) (lf 113257214640206))))))
set_option maxRecDepth 524288 in
private def p14495 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25324cec0510219266e08488c09333063c13e499781b607fa4cac23308b9264e0608991809a0c1a0ecc1b703b1263e2218472931b0344060498b82420f641bd4405841609ba130c261080926260db8414930f0f4420f84f8930b055c48c497f885a25fa4c1c44107e211aa4c0c3d5046211624bfc25508c925f6199835692f7138c270847711ee13e41d2846092f3042445941238952116208bc117024525de09382930715144629582f10a2214924bac953040d25ce11a845892e3137c285496f83de075a4b6c06b010525ae23b850c92d3034c060496781820cb21cfc14b073d259620d83910895255e0ac8212928b01ac04548f5918e230c22388aa8a03140447a4923884a0dca490c06b128923fe035808491f70fe449948f387f211c2295c3d309f1147e1fb893281430284083451188f20d52287c0ad018114160a483a08a07025404442e7877a0b9a280c8dd088e23ca145c28b05410ea61fb846a8207093408143a787520e9a277c45311f510161138404817f00b405f44e988a2255a0fcc0d303f10e061f18922823b095c490411b86be0e02040c01f023901d600f811a8037006c03a402b80560202095c02f025502d600e80b488cb114c232438386be0e0a267c51f099d139e28f84e8881b14ac20644df8a5613ba24bc52b092d1276273849c892b139c24a43b58a060ed2256c5030a011296288850e89471444256448189be129223ac4df09451036282840c8077120401d400188ea0002102c4550409082622a8208840f1154103445d88a211721b6c45111fd0d761ae836c86df0d741b7491f806a247a4a2c033128924e61fc8938835300d40d440ab804a02aa096c037025904c601b8130854300e415042a580720a9214fc039053d0a8e01c82a2851b00e4146412f806e04ba03cc02300f101de01180768173009405c40878066021a045c03301150e2e1b1838a818700d406140c7806a031a062c035018902260198088810700cc04140858066021203dc02300f5030601a80c086eb0d841ba437986c20de21c4c36307110e1e1b183868247009c091429180520a421bbc36106ed0dee1b0837a92c7244c45142dd857a0bc416e496181ba043a4a5c35f07d210f44b0451d86b6252c28e496182520e0a4afc41f07a211662288458894f140c2534517849e145a22dc45108b5257643a80eb109924b643a884d01d6225226ac50309a91466293847b04f9145e228892d08b114260a8821f129d13c648884c089a713c428884d289db140c27644eb89d614442904507863616f2247c519091d02fe05280be8963144425844dd8a22141c206448b8a2e122a243c519090d077e01d81df09b9128628484a08bcb178c2f2805891f323e413e495b81be01624acc0a1021a0154182495787aa08c422e44f587f213d2236c44107e211b20f6c43f03d9136628884d889af23841b588c88997139c26b44bf899612fa4aac4b309e7140c279410b88aa096c085446388aa06d412c82048813114c23184090409254e488851a92a3038419e494f88aa090c08541ad80ae06b24a6c3650789252e28f84e29293099c4814947886a0f94230490388a6240a4a2c0950109250e0c6828083db02f40f64941821222c249fc3d700e6243a49ec1df007524ee0a283a0927309ac23844f787be11821dac4f7076924de05e888e820702f403f8102837f0f0c19e41bd837a06fc494c929067911de23b851c926b056413583f908e6104c10c492f82b209ac1fc8213082611ca233c45308cd056e0ad80e7042d1b063608799821223123c6c45107aa08c40c7845d0502139628e851f098511e623c84e4835302b406341a58352013c0d246c18f1a1e3c36083430f251e3649787990d8224d41fb878d068e1e4a49ac92f0f3224ce221846a92630fb4229843904ca118a497c6c106921e4a22bc45308ae24b6254892b88a610d41f28462870b0d7c1c244f584d611b223ec47d09ea0ed2494c2c50586005a1b3c19708010d961b28367002d134628184d0924f1004492c51d0a3e13f2294c45308c512a625485289247053c0c881809243054c0da8208923f0354060491d879613e6228845688c3114c23044a98a56146a241c5030951077e27c8482824b009c09c8115024907560ea841103bd246e04f810e923306dc109491788260ca2055c0ab0171245613683f904dd244e46383fd117d13361b184410829127e28c849e88ff036c086429780760a5c23f8517099912de25b851f093112d612e807f020111a6229843904ce11a21d8c51b08fa12d42828205076210321d3c3a70756103410285070a2212e2419c8330e25244629584b48607242c1aa430186020144181490f85e20af4166490d83e209fa1b9c36106e5132629a828108f711ec2644833906620ba485c8f709c1242605e80fe920710e423244058692114c071890308fa146c22d8405080e119410389078a5a241628f84b69207114c25a8529040e10242324833906620c2480c1f704fd20ce419842d0692114c480851b08fa14a4133846492031064419845308b608cc34a41fd85820cf20fdc1fd00a607ea47fc41907a6116247ec333086210740fb844c91f7063c1f6825304fa118c47cc4c111ef14ac29440f1845e01cc078410b836a0812084c109009a042a146c28d05490e76026805303590e6e1cd80570739) (q (ReplayFast.packedGroup 6 0x10e42944625836e0fca143c2870c55188e1b1844507e5188608488808be7260449283668a2713e44b58448850f0a1c219862c850f0a1c316437f817a2202143c6270c421894143863106fe0ccc431862307ee0b042f98343130618a41ee83930892144c28a84f308f2046c1aa829305de0b92431c6270c42189416882f50c5f0cfc3174833911e2374069c0d30189203626f851a8df3148c25683fe8c43189c37c82f90c411be6143863108861be41d486228df3189c2f982d1068e18be1808585821222f22c1c29d088a0ca2278c3d902ed0a1e143862686bb0e54224428788720f7c1ae84610a5a11dc143862e89db12fc29a852889cf093c29444c988960f3e25284fe86cf0f3c1b344a183ea112a206c1b1081912360fa82430a121226278827c890f065c13e437f86fe18ba223c38d031a10021bfc4190c590d761a485f285230b0c148431f84ce242218bc5310a5e13b4252835d089604644b742ff830e14c2175c255099214a2173c49d01fd0b861e58994854f04841ec8172850f0f2c4ca8286852f277c2974287879618b420c84f883c70e541ae844b09ce143206ec0dd0141066e113845c830f12b4200416d91ee11820b4c421044a11620a4c22308b904ee1ec89a8826720cc40d40f586020c1c04b82ec812302bc20a406380c6024403b405787b20dd201dc42706f500c617382ea8037042446281090076260c00d803100ae22fc4898353118601d603a83a080af00ec08480311306028c4618307009e013404b8057074203144308133118d028e4c8833a80af013c02681ff115500c600d8109006222fc48983530576230a018c2a700ae015400d819d0336042415b82ad0566028c0ff88ab118622ec45a80f5019a00c41438021052d03d646183171175028e1688300803700ec4c1801b067e0bd41a380a300aa015c37e81ff0df207d41c988d90572237a051c01b05a200ec4c182a301ea0c14051809711a20b6443140f580360bd4047c109117d006e084801b05f203d4047805100ae06ac45140f580360be4084803b01ea015402b81ff018a22fc15b82b9114616144618861118e22ac099c883088e03dc18c86fc81eb006c17c8109011f228c45f805d81460c1a02dc04d0675006e084803b0036228c04d805b117e0d4c461805d0356023602b807580a60cea02ec98307f216142388861030e227402e833b01be035445581e31105017602a82bb055e031446388bb11060dfc07b831f0df1016e04d883d1306016c430805d07f211c40c3889d060e015415c82ad056e031446388bb1186220c1bf831701ee1be202ec09b0356015c183405b8b0a06944f7816d02d201d200dc1090076260c00d808d05fe228c42688bf011e21842c281ab13de015c02981490276051c171833b118e227445588bb0b06230a00dc109007627c402d884d10c204cc45580f5003500ae02989c880370174015848d090e006c0ae81a5073a0fe406284711106061c0f1889c826701740a380f500561234243801b02ba0e740ff40f581ea03dc44a81a91105016e084805b109901d617083f70789016e04a85850356051c09d8141026606940ae81091136227445580750912006c02d808280eb128408880748b0b0fe40c484708b070c5c223837f1019121615882a285fb03744ce80dd067500ee084803a827f2444065c4c104fd00ee06588fb0a3e12144f98197033a066c0c988bf118a244c17a82fd06a6052c09f81450b06161446188ab113a226c088803a93e712140658983117e231448983531186256615d83a08917037c0ff44858a3e0c02065c8fb0a3e032c4f78958819723ec4f880cb05fe1212065c8fb13e2122c06582f90909122e17a8485820e22fa065c8fb13e2041c46288bf020e06940ae82fd06a6230c06581ab01360254426886100ba006c242848b005603d407b88951106127e056891e819704cc0a38141027622ac44d889d003e0444017803b819600ec24f807583e201d2065c0cb061a21d2083c09f020e06aa4f8c1091145249e1e5892692b3256445149ef81460c144f6c057035527ae48684e513d30f2c210822d08b1279e058841493cb029405a4139827204b21b8c3710745278e03280768813130c260890511ee1022483c529120e0812493c92709f127860d881f10391277e252844a93bb10a418849db874a14a20eec0d903b9276602a805703fd274e02789d293af034c0ff49d588260cb24e9c04d03fd0aae20c845685170aac145490b894a14ba233c46712160d624e8c3d508b9273e254845c81a30344062449381260222247c48f0925072e25181ca939b106422d49cb8366087410349c9809a06aa4e3c159043127161e9845c818702b4061478d84a21e324e1c1f1138306c40f349bf8f5e0bc43d143f3885210521c3c3f3088a0a741c349bd85760e8a4ddc26908c9137621784dc93730eac22c473987a61ce2486c22d121926de0fa844c936b083420a49b1936222ca4d9c233116126c61058894935f0d8c2228414935b0f4c3f64973884225ca4d5c0cf018126a60908374830304a40c0473987aa1ce24aac4450711252e21e8129129625540f249a7871a0e224d2c2350842116a4d1c1b503d90b7603f83ef05b9268620c852a87870f0c0bb499f836a081a09ec0d5018904be09e812e929b013c083c053020d084607380e50422) (ReplayFast.packedGroup 6 0x24140f3c15304090776261827e83ab088c4ba845a8197088411186a6810f07540fa808704b610cc29483af066a06d406582c1067a0384104891109820c3c34f40cb83aa096c21980870a520fac065866c810f021c0eac2230901021e0fa853508f6096c043887b04fd021e12d81f50a6a11ec517841b12ca14bc258825b036a10cc0fa863103ce02ec252847502760e34227833103aa0884043867b06661a1a0eac53508f614b4482825b021628ac13e408787b2048421481d5010e27540ee4a2f8a5e18c425284a1071a04ec29784a504b607d429a847b12ca24a434f80cb8442032a4b2c691061f088413f41d58242109c18781d48c6314d423d825b03ea09fc10ec221043a1902223c4250c610a9e09d8447054d1f5e20e896486bb106c1ae411185ea0be43eb4081822202021aac33306a928b60fa81e6890310cc20c886288eb086c065c25b03ea276c065412b83ea09fa040c48108ea04ac489808090c706d412d8862831705540c543f5888a0fd41c44a2b829a063415344f182ae13c24e0c1f3138113ee27d8932945302bc063495392a611624fec3f1088227f20e5c1cb0a41289e00980e893eb0a740fe44db93ea136a2c1c90508ee26e4102429d888a0a742c1849f065d241e1c9811a82cb057c0b283b4903310b427b43bf84be0fb40a9890682ef0efc0bb4801872a20623f8c7f110020bcc40f4a2588861052511ca1d122a24ca114c1f7085a08a20e8c1d1082906060a7818f030106ee0dd833c92df260428d89110a111fee05d832c8f2b094c3fd474d92de1d3411986168f031e543c0822d0f8925be118822f0d0d0e16094838490c723444b7413f8442090c071813e8ff70fb429446f58dea0d3c43146f58ff61bd2510c3df0796048a277c23308b508a611484ee8f2b088c10e8794943f08ec46a4a1d888611ba4f6c05113d9224e272827e8a17038c449440d93321034285495784d6255a206c4330819286e0c983e308052866014802706f5284e1268282936f093413f4999886626da26ec35f09b90ec6125899882cf0e345094079829e063c0b3406780ce01e21d3c22308a2090c0da843f074e0ec422c41bb8376285e1e08414837706e40dd4a1582721052509c13b0d2508660718a06842b086410a81b7047d28461fd82e8806f00dc01c838a938f0f744e34a0f849a2836119827e87070f741c9842f0705282e2218328890f26042728486875b0f641bb42cd875a0b32504c393085e112a243c231090d281e121899e940b0d7c1f383b4934f0f84345c2f307fd0e061ce868a86cf0f8c24184ad0702269c1b349f987ba0e4c4fc49a7824e269a244c153032612241024a0387e211041c4448d832e1232500c197050104fe09f899e93ff009c011817093fb049c1c4487b8442087c30e43d780220054074416780e60f5c0b34859915221ec07b885893f7055c0db8239042d261611c898492e304a44b849c7872610023cbc1f503e21e5a23fc47f009e265a41ac22f0d5906fe18c867a82e706fc0b9482b906e20ac1c8883083c70e5441a417984d6271a0b9c1bd042d026e1e481e280cb05cc032817880f7026c03d4375871a04641ba44fb877a0cf226fc4df09f5245e48b862b923e0cba1d0c62b07420dca4b8c42f07ba0e4c1c18971089527e61b383cf879e12824fbc1ff03b527d6279838493e7093c4ad49ef80ca01e223ec47d09f5279624184b293bf0e3420049dd83260bfa2b2c41f0aca0f3c4944565872a15924edc43911ee244429483af129d24a61ca84a0837706ec4944989836e056c07283651311272621684190986130423b88f713b611622b2c3e30ac9128621984a09357009c0248025008e07fc0ea49a983ba075a231c45912a6118a4cec395052f0a5c19a42ff87be0f2419a839505fd262e111815312be254c4a7496f8446116428d8911049210e44a783af02450a7e158829e8847108c1ca896489931324200490b84ca259448583348247048c294496583e610cc2254103869a040a276c43909d91a5e1e586968acb0f2c2b240a9815226aa4acc14b12b101d615d807492b70f7c313493d86922522489c42f12c90b761a382dc816f02dc4ee4185828a061239cc44309e911561e58738817f032405f411d88aa0472036c09500d9109e213898a89db096c276810a91ff08b40c9851913d104e60dd813891d312fc293845a91a30e941d589069177051c4ad48b5884a0de244dc09512d9027604e89e2827306e400b4115822a04e2436c22d03ee257c4b58964891b087c24642cb857a0b2a34bc19713021a5649284028acb064c200405b80a2016a18fc34f063d158e04988fe863f252418f849d0a65124643688ed05aa23a21ddc0c913c90ace207831082f70acc183417182e20eec0bd447388860dc2238c5650ac6016205ac3f708e1019e03380690789007600e80b486e30fdc23942b5883211620c2c2b506e1021e0a5814306e901b60368185010d05ce0b98179013601da05ac93d092202d2087c0d7021d07760fd81dd03fd1a2e0a381fe819f0e4c1ca868a8173033c05c468d8d2a0e44346468f8d1e1a741c7869690c70d2c37347fb86a21fea3b3c42306d6072219ac3df085a14a209dc4270275077e0ef83348c630f641b940b9815202e2316c2c105d118ae1bd814506e518a617c82f50ecd027e04f89608c4f))) (q (q (ReplayFast.packedGroup 6 0x14aa16ec86b05b2239a14ec41907050a5e47788eb05aa21ba13bc2c105d509d6221829c830f0fac3c1403787e2110401b412388320f2c1ef842d0246061c13a82770991061e091841907960f7c2168335052e14c413d818682470f2c20c84010569039e07381231076098638c8349103d048e13080e702460c7214ec03500720cba091c2dd02461c0c1a286ed03fa0f6c14e871287b70b74091825d08320e9429684770a561b7a1d2c24f1255048e16e834906a21ffc0fe8683074a1e4411a87ed07a6048c14e881a82471e4421083e5086a048a1d2c429036e26bc099825d04ce10644d68456863b039c13082dd063a1bec1a48808863b0d041a787028633104c48b42dd8e3620841a3880703fa0384350810904660a36458824d1361098607387d30f820d2436740e781ce1b3c3e08343068e1ee428f87ae81cf0984073828d05821c6419e820b037a1812146c2c1051a0d0c19e820b02120fdc4998813136619da146c2c1103e0cf41058683037b04244d940e784c20b740738719068e207a073c26105ba090424c85590aae039c0b981bd04360a341ed81bb074a1b7c35f841707a607c44498458851b09ac35c844308820cf437d871304ba0a34094829503ea233409788d681cf09ac35c85570ab21144105820f01ca039c3028233095606a437d825d083207d418c836508822354389812f0252232a18cc25d03ea1afc0fd8841110a0c6418e840c86cb0d941f944ab8ab2039c2ab80e506ca083c221841508521afc0f886050466082c0fd88d48933098416e8347093213ec16e834d068e202224cc26b041625143ba8683021201fc119885a85bb19a4376880505ba1e2c43184c308ee23fc3ec42dd900a1bb4135876f0ffe10a42e185c506861e343fe8741088606ec11c898884c3287413082dd09320d34404449984c20f6e38182dd868e0cfc37d426184c202d437683430ff9098605a87fe84bb1e6412d871706920d0c1a388391022147c40140ff81fe20e412d88370e2e098434e418383da27940c1411d86020bc42c240ff8e2e18ac12d8717023a1dec1fc893310220d0c05e825901fe1264482899f04421a7208ec71702a6097408e84bb09060b74499851f13060f6c401882f00fe04a40c142dd823a12e425884bb09aa1c5c12d881109560ea416e880289571104417812909d9047608e882f08820ea4401871704b612d434e411d87d21c5c12e815304b604a408e80e103fa200c03f81830956132c16ec2dd0fe918ae071869c89db09644d142eb87ee0bb212dc25b10450ab615682a084b71a1417587c3044e13b422e825b0e0913b61e987ee878310a41e082c514290e9650b833c837710a422181ba84b7146c488821882170bac3e1810b07560e94412822309d9042e17587c30c56042a0cdc7cb0a35042e41282eb0f86096c41282eb0f86066c1d7810b0c4f12fc293845c833720940cd851b11ee189a0cdc68505d6066c3e1474b8796116226dc1f111490bae40e879303e207ec175810912e6136c3a588a704d61ddc0c781a5113d20761758705109606dc0bc88230eee136c3c6874a85d71c1426d874b104a10e434282eb1039212e4bb820b0d0a136c3a587ef13de01cc3428109045e212a43fc10910fd25de4bc8973849a1c1226dc82309b61e4c382881d12d709344f548ff87a625ca431c24d121920b612588fe8247099c09142a7895a0a9a26dc82309b61eda3eac0cb0cae08cc3ea480d8852009c01281da8ff310a40248027004a011c4fb42b187160ac41c447cf844626e2095c247025513be11984ee8d170f84345464f8c9e149a3e6c2230492048a200c3df085a148c290851b095a129447b8401089609e419a47cb91ee24c2345c3950d151efe12789028f6f08e44a0462b844e1a1226dc2330d090ca6207862b06510c8626d83208e2b0e3c38a47ad92ee0c823d0c223133d1b3621c88628c9f11ec28942b1856205141d1451383ea283a272c4e51419138e0fa8497939209fa1c1c42f07960e4c289435b87960e0c40684f886070e4c1c7882c8597206417c830285330fdc17240fd8d9a1efc3e582cb0f5a0b043d082f909c6146c292849708f20d641ad834306920cc419e87b70f9e282c070844308e60fdc14c832d048202ec05680fd00fa264c31644e38f9a1f2c1e589950c9d0b2e3df86cd068e1e843df82f10f9a0f4c32783590596138a074c06b01d10bae1ef8197045e0baa3e4c341086e13da3c1c42d08c11cce21c84e6899f11dc22e42cb899e11dc165893f134a261c14787330f92109c3c142df89aa0b7a1bac41d094612944f083750fad02ae06b80aa89df224c4af42cd92d613ba0b3c2cd07fd029610181f5010e032c50f8a2b0486029413f84c3120a11dc503894f01c20eac0cd883b03fa1fe418082f911b211fc45f40a582ce029250fc1fb143d28ae04380cb104e077620c81f5048625d40ee4167810e1a84353841912ea1434250892902cd029604386a1091a187a00ec0a5003927761c687d692eb088c4ba49d5866626624dcc419133214344bac90508ee26e44a74079845e01e243dc22310f5094e12989dc862f106c18b4965809e0e8a4a9c953043112d60718347023a12dc25a4631817a223229ac46b122a11ba294c2f1059512061a3851088eb0f8417a83fe889f0f741ff40d581aa0c3e04880c08413) (ReplayFast.packedGroup 6 0x11c4b7802308320972023c0270052000c2148379071a063c011823107c6058c2f984fd080e0822022c16100050096002831d021615d2011c00302c216bc0128023004e011410d821f02e215e2022c5eb0b5e0114002859102a6253c48884c104ae059a022c0050b22064c2f34025804a00140d14025831a00142c880031356086c11c85af048a054c14084c3120a253a001c003009617a42f780050b2606544f48523095a0f2c50d85db009617a417c85ba8007001400180450b1d000e0018193004901160ca841d004a000c00280070092064c0fb859113d214842528a090b1604b44ee8a02804b06542f3825d004a08b40fb85b50a7e13941b64025800a092c2c64003832200142af8003008a020c02481ab032a011c0128027021a21c442b88a1112e03dc0e2887903f2227a0c8c195000a011402481ab008e08040cc819104b906660ca89e90a4e11ec116837f050906560028027005216842be859d07960f8c0c9824b0b3e06541bf84330aca121c264859b0ad20e341d6417f848211b20a8c04b000a164c1c683911406162a085c005063a064c2b34073800a054c0a885668097012c2f380730326012c2f5817f021615e4216804b0bce01cc1f6825304521e542f085a10a6210a425681628217012c2f58047009227fc08585af04721684100819183ee233a0bfc04b0bce01cc0bf85e104ca0bfa0bfc045000a01240d3804b0bce01cc013802907b2109c1bd83770b42105c1c6890a82c7009c0148a1906f20f1c4ef410b885a086c03983ed0096097c0a983bf081206bc0d985a1101a07bc13f4073800a1644025c005009601cc28d88f712621602039c04b00e6247420c85b6809701cc1e580450046009c014804b060e042c17c88c910a205fc29189a10a56006422e81950bbe058c213857682ff01140258073060e008c08582f910a200a447082c7004e232442183df03220f2c2298005095a0ed41ff8403071a0dac45a85df0b1205fc19a419185f20f2c0028027005214c429684ad08ee0ffc201801908ba0e340c6821b116a27fc2c481910ae5042e22f810b000a161c039841903362472039c0730b3a10842da852b0a3623dc00289310b1901ce12e8419085a10a4002858d07da16d422f80270052175c29584010a360e3447b88b508c204cc2ee834100e6170a0cac4190842167a095c4f701ff12a448e402d849e065c47c89f2803b00b400e4019883e14aa002c12b01fe006400280870b4a05842cb85b907a2106c27c8521094a108c2da412b832a006407f819902560b244d0851b11ee0e54002845f00e60d044a485568593006407f8195072a179a0ccc01901fe06541ca812b0bce0e5400289a10a3623dc09985c2832b00641b480450092012c1d18307004600a442988e3059223c20b0c1b70ff104ae00c80ff083600142168025005217642958521094a04ac2248331062210a43eb85988257006409580fe82bf10b427340ff8032096c2db8369008a009c0148049009609741d1830705f2135c47840198996001422980450046009c014804b0032096c2ef85b7084a0dec1e383d904ba0c1c0af85768033132c0028045004600640138029009610b407f85370baa16c4212837b0bb20f642eb8307083215c41ef8927130206340ca81990a42146c0b084a511ee0bdc224844b103203340ef834f0a9d03fe002842d0996011401180270052012c07f842506f60f1c1ec830708fa16e42b685b5083226041ef89270a42146c0c684a511ee05842248353103111f62298023004e00a427684010bce057e1ef82f910a22324470884307fe0b1c0af847c880310b401280290832268429084a508021122276c5790aea26841ef82f90df103fe26585b3008a012402583a301fe1772265c045004e00a4025838d116a16cc2ea85dd060e0be42ef8047009207fc0fa88d882cf07d413e4133868a061a095c3950bad01ce1c683950722173c1c38132800b00142dd80050bd20f342f684ed005217bc20c84cb0b4604ac48e84270a4615ec2ed854109a212b417c807302cd13b60238045004e00a4024804b071a0e5445a85e4899700142f485ed0bde10640138029123a1484252812b13ba22d2095c5ed0bd20114024804b0bc60e8c1ca85db01ff0c1c17c88f0800b03fc2ad80250052132c07f812b0a9e0c4420b8429084a150c2a9855f07a213e429084a5000a23f42a54005808e00144b344cb81fe011c025833106761ce42a387cf0abd04ae02380250052012c207812a897708f44d541c787961172095c44306760c4207fc047008a041407f84291272009401483110096011c511833a81ff24e407f81c70b2a16840da824d044610642c184c30255071e49c837f008e0124100823b004a009c4398899038e229207fc5ad0b3e17ac4b580fe86ff07d40f8859e843b088c10e413586860dfa040c13501010d2e2a6834b0a9112e632984b9084a193225cc651085218cc1ca83c90caa08b415a8521094a1f5a255c095095503260438648803b032400e4383908e0e0c42244b581fa1eec14a87b08143035c05044ab831225b224cc24d04861b5222bc42108b10d8e1b083630735036e06d891a881b10bc43641a3809201140d1440186620c421edc51912bd0e0e1fe883e82c3234c464816110a10c760c781970b19072e0e5845885d70f4c20c83930df2)) (q (ReplayFast.packedGroup 6 0xfec0aa405180a2259202fc06100be0ed2036c65500da1a8a04ac0950e3902fe179831a816b08cc111864a80bb01743e2409f8de624fc3574095810e1b4a044c25d014a1f4a03dc0a50f8d01b604386a680bb021c41340598d12021c325404f806600e4018404b848a079a007c00f144d001e003804b013e20f2025c00706720cdc0278265028200cc04a819b00f6226c02c830d0095013e044806d000e027c027805d000d022603680b503f9020e14d801680f707f4036c339066e001c03d803305a601b4490808880f7001c04f804f00f602d407d8082816b082c48a893304dd01ee003809f00f60ce419b830d061602d402d80be816b0c9c06a40898a060164181405d86120c2c4fa862d016a03ec1db8373022d013e00382b700b9001e003804f0706037441e404f86c6001e08480f5009e0c341858309011211144da89af0476260c0e7826f000d022615d89590736022416a804a81eb03d409781fd01e6020a097c1fd060103d619c830b034502fe44a88751106257405f404f825e037409782ef04360cc4180804f01e9045e17888c681eb0e1c16488c6809f0c2418582b7124622d402783b7077203d40e8404f86020e1c18b804f056e248c45a82d5076e0ee408b841501eb0c8c07a41a3864e0c3a034c9e300ee01a419e41a1835e0a440f68206825f04244b14115825e04520cfc3cb08e9000e13a8002831310840e5416f87ba0baa098c4290345020e04188be800f001c45140598342067c02c4115822a04c40dc816681e7225444180f31189044604b896c816b0aec2824075858e0b7414b406f847a08ec0b7804880b7220c46280f710c100ae4c1831d00b602d405182bf031206944f6802b00dd016e18480a313060c7417e807500b6111c088431d81460bf44c1807512c5028e15b80a284c70f2c34a874a8223231c08888be8307098c0c1431b90f6183c118865485a70624281416b85a6228a03dc16b00f50c5e15b83068607085411e42ff87ba0f8433342f3844208cc117873485bf082c11e408385be020c17986e685b3088411986d28593078c16483cb0a3a117216ac3d90741095e1dc83c282ef0edc0bb425384a6095c17a8658819f033c34742af855e0a8a150c19705a9015e2128056853322f442e82d9116d078e18181e3105106b6210874a81130aec49d408385be1b6a02dc39d00b501be04a8265033e020c044801100de0a8414c405b80b606b419d42bf80620abc15f42f783ea096a178c2f10e1a0e4c38542f1872a1c5215fc3f705d200c415f82a085c71bc437586ef0d7a1034374411182220b26164825a84cb00cc13242df85f20bd436b42c987262002088c2c9072a044216ac1930e510b4e458827b1155097e314825f0ed505ee04b817a817f0cec18980bf091e0eea164c25d05f20bd43ed42c7852e0b5c1698866852306dc1488654805b07d40164291836e192c0db82910cae0b1c29684770a5e129427489870c1e193409d838d0ca6106425042c7927a17da148c1b70c96006c328418382520d3414a818283db090c0db824d0bed05560aa836107b20f120e8c42903a1060e03f83ef03da060c25983b305bd09e605e874284cb025402c425f8eea0bcc3b6425785f20bc433442538d0619741798662845300144df87c0800b00143cf82f50f35089637a8349068a0d04372421f81160224007804f025908461a488c4834f0b0c0d3420d87d20e12104c1f308661132102c0ef109105461278439044606d40a888d103f3146c0a441db80aa26420ecc3cd05f2113a07fc0ff0f91050e0a3814302e1053e112814e83af05040b341c58232026a0ddc4070e9506ce1e589cf0f91047e08f829080cb0914244401f87a2007c4af402187b2055c11c89fb0242019200fc4eb003e008420f836e8007000c0dd41ab80060d920d3c003078105ce00181728347000c4c44139800604e20cdc003117506660018210802f000c00b4059800601620cac3c90d1506462198a2c831f093c24c418d88320d6a0b0c41b02c1011604b8044804706dc0114169885207620b3c42903ad058e21483168137106c04d4161885a26720a9c41b1251054612789da81f722cc46280fb10c1011e1198046829f11dc48281b302d20eac102411b844e0862086c31b0921042e44482d51115021601f803d021901ce01c8033117a217c16a88b8809708f411f820d009310a40ed4047845a08c4306404585c6021201dc1b70c4500a621883e1052a0e4c08d84d305b5009e218833306b9009625284b1086607cc3eb81e5071a27f2011c4290472075a003c8b304f222aa002c2f905e61eaa001c005008e001c2c480030b1d001e02380050b1e008c20f8005008e0124003812d008a15fc0a889750a1a1282001c0230216011400280470afe088c0018027005200ec21383c7004a01cc02582b4821701140028047048615fa023c24b021601140148003008e15ac21385a9004614ec2d681f509dd042e01180030446091408584190ff206bc47481e68217042c0148003084e177c4c580228217011425d8002808f092c023818f004608c4022810b0b520f6c0fa85ac8217011c0a7818f004608c41ea804b056a257c2ef404b8006146c293891108f6081413e81af03de2032023c04b048a011a025c0030852063c011823107aa01142d583e302c6133c27e40478046) (ReplayFast.packedGroup 6 0x180414386050aca181a039c6070c1217d42108075036201ca03ac6090e961812039c5f503ee18242108521094612940e481190c0a12841c6839500ae1802027c5f7009e181c30485f5084217dc03982430866073c3e789750bfa0cc4257832d01762702039c60908860c72027c5f9009e181a02fc42900bd013e214860906da146c488804f0bfa110c02fc003060a03840d0404f839e1822021c19313e100e600d82ec806b12342fb4001800200e4293847b05350006000822d0d660bb401c8521094a09943eb88fd06620e3436c80350dba0e4c36f403583e611141fa81270069002600481aa808300240d3403f801205ca01ec009026100de0048138803f00240cc40178012005a000c2ed1342148425282650666000400f803d0ded007e17689a10a4212943eb826506660e5437d40019342148425287d7071a07cc01e8001070e0bc400f89130e25007e4d08521094a1f5c1c68387045a0f4c20e870b003e110c28b8710803f268429084a50fae0e341c3870b045a099419881f30a3623dc258803506fa1ccc3888473065a090405d832280030bb40d881f307a600f411681890166268429084a3083a072400f84a504ca0cc43eb852309a211440e1803f05c60af44878529051e1d9c18885550e16103c1af84dd07ce281401b80a70512059402f81130102000201fc9a10a4212943eb838d03e6111401b812707ea1ae421186b6807b10944d08521038608b41ba83d9039500de01b833104ca143423b8039845a273201bc22d006b10740d8843308b6148425887fb03d100ce0fa8678801b06dc005c429062d002608282ed001600cc01c82bf00620024006802b006e17442e4833f006900de0198039057e00c400480370b7a0bd40428298806f00cc01c82bf0062002401b8275007a0cfc2e3403d801200ac0198039057e00c40428072806b0afc01c8033006a0bd4086810a801b002c0048105007e00f40208043001a15142a6856108e2108407f400d801a00cc01c82bf00620024082834b0ba60cfc2e5400d801600cc01c82bf006200241b2800d0b7a172c2e4843f025606cc20f8237044e16fc2b780210b4d003615f8039006601d2005c1050ab1002615f81050072002c004800d0066013c03a854880e700e401a88b911022304039850684eb106448e852508f209d42e680df0b7909d61998275053a1702086c10d11c90d9629c8105807a00fc0828033006a016a1b1c2310501067e0cf80f286c326643d086d0841b10f4106428b83ea07c4360417b851605ea041c08306690d761488308854b27a40128520852f0b0c152421d843a0a5a1adc34908cd0a5e1ad82970ca90d6e14b822d044618ca175c343126d088611080e3043212dc1754335834a27c2193c1f5106503464c680d108860242125c24b064e04f2176c7030bfe1c1c11983cb04b607d420c82b505da148438484a51306282438042ed8e0e1c0c2ff82e193e614b423b82e085cb09ec4f842838c760d2432140ad815a2632085c10b10a9092e048891e83db055406241cb821208fc45841bb8122031a0bdc2ed02f60b9209fc419085a288206ec0dd066901963f3865b00ca1f7c3f586d9069207b43f440658cb61b6408480650ed207d4126813f116609ac3ce40658fca064c3f386d904a207d40e5806514261f8c3c38025098901960dd879d06b601920ddc1cb0fc60fc422081f50496064c14184c7098a0d9c252873702a600843f0404b920a11dc0dd804a86b7088432d435587aa11621a9c4390cfa10c4352433b80c6016a18dc31b01e50ce61e983d10fe50cde21489a8864710cc4e043218442142a18ec607039e17f218dc96d00b50b26088805a80cf0b2403343178592289218ac2c90c490c3e16489e686130b241f9409185920242182c2c908290c0e113895285f704a444e41ed92fe12a40f642d387be0f9441842c385860cf20f5c26712b5063620582d2826f0f541e98610819b08cc41a402f8832247429084a50a4612b41e5829d031a05bc4e38a09005e04dc17d80cc83bf10c40fa80bd0f5a07aa0c8c24d032102e6208841301720c42066c0cd03bd0bce27a828685d7093448442dd87ba241a16cc2c114210b562fa822d0c110ade0f882b6835706dc0d542d388760c82164c10910790b1e16c8609044617da15fc043007a0c1a150c237095227420cfc0a91259037e20c819e811b037c04681fe81db22c40768874803f154400f855c8133026403440ed81da22520b1c1631161081610288a481070a8412e404f809e020c0184205840a21ca14bc22b052d02e605c82a9861a0cb20efc2a903bd0aee0fd84da856f07d43c7429b8496243214bc22104661e1213ec24b04fd09d619f82f506a908261998208833f0e4c48e8925033d099620e820883970e4c0fa824b0395081e0fa824b04f9080620c84210f1d07b611989cc8303092c1f4818083cf08cc4e241e393a227344e2873a83a7078c41541d183ea093c24b41cf883206d43e78243074e25d418a84af0321072e4a5840712e101960da81f500c906e6262827e804b06c401241a383e220b20cdc16f01f9021e043825a82c721d4077884c81d721cc42480eb1121055602a804d060905060a1817103a6080207ac0f51185045e1e589ac81eb23141a988be81bb0e540b1405980b2096a064c0c90cf10356160830080c3)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae0ab8029027e104c10b80ab02d504fe014817102ee13c409f8315024a0ac41cd813d128104fe0bb84f102e204fc1588315024904fe27880cf037a074a077c22d128103664a0884f01de21da067c0cf0d1a0972014c143132e050c06c8163091607fc0ed80f5005104e60848138827b27c413d88de8273055c09c8413042e110c0d4892f02d6050c4e9848b03fe076c07a831b05d904e60bb846a82630a4c106412793e612a40a44123805e1b0432084190246190c21681270c720ccc1a0897b06ad049e09389f50c7a190436081230c8618d44d0851b11ee251c1418034824f18fc00e8634824700bc00d863e8217197c00e869e820b0e2c14f838881d70f2c19c40d981b20502040c3150a6901a60ae808080bf24b4017404d88860414017805f02fa0424237804d00d209b418a81fb05ee0812034c04d005e110c2378109020a017c0be826d062a082c0fd82f701d50136221846f00be05f4136804d088611bc10584fa809b01a44e9804d00c604241768a23007e0bdc2878858820b02a415440b583261ffa02fc8fb0eea017c05a8779088613d43e240b580be02d449c80a70f3d02d6176805f0886023418a896b0ea9017e1018a22805f1a0c34383cb016a00bc28d845c805f01640828443005e244402f40b5805202d434341058ce200a432581270d0d01660148058805f00a43c0863b0c961a0c34382ed035a146c48882471396038432e81fd003900a6341868704b610640fa802f0c2e00a431d81a313d201cc14385210d1212941358a0908da1a02017c1f50d0e1064341812b13f2121c344817f0d0100a6014828704b607d4341898500420904135867f02c21a22014c25b0d061a1c0be85650052008433f40298d06020430b401d8052048c1f08253079a00bc35386a3085a04ac4f9861d0a6214bc25684a3096206541ff84030d220e341cc8397033a015c09d81190c821e5c20e81b1049e270c00e81cc805f041401781230872096c1f0834502da042a017c1050246106401781870a5a11dc295410580521a9420c812307c2094c1e68105079e269a082c6a508321a5c30f838d072a1a4c21283d90276190c4f4822d06ea1482017c351006900a64c1802904a6048c01780918036096a017c31301221a1c29e802f0d01024622183cd02620cc409c8393085e04144d3829309fe0cbc2528449082e0c5c048831882731a6420c8481006904c615e83e114160a4c08286991342148c26a82db068e00d2082c42f026100a61808123057a094c0158139130600a40828670805300a419f834d0bfd00a601488ed06661a0209cc12304a619e4317825a8267060c05e834d052a0632098c3cd07260b7426f89a6824719b41e6866b0832048c3378131075e0f8c17f8287088213d401a86470446118a098c66b02660e5409886648267094c3358419079a0f3c1ff413184a619ac20c86970c260f34091866f071a0e4c09d86670c6e11b412082a4824710641ef842d024604ac4f980730f9a0e5430985310c6e191c332823902ae0a9a039c9e900e6146a095c03504aa04ac26088f712b504ae098812b0d4504c612a819706c504ae0cb815d13e20e740fa8381123622aa093c1cf04b5044e33b80c90c9219ec08983cb03f1044e48885090c2a19e433d867d0832044c29084b1094a049c3248033094206d4121843314120e340f289fd0ce9049e33d81130a42129420c803302a6282433986750042110431c81a305e5044e1e589e9056a18e410d82230c920a4401089570ce61594143400982b6002206ec113004219cc1e48985048208e40db845f0cf20d4c06e41138cf619241248223027e19e2086c67d006a0d243cc410b85f213841ac41058cee0bd401a83470b0903fe1ae86328177093405e81910816077a053c0ff014e02ec08281f506261f144a682fd0666265c46d41058da602f43e283130666230c09e8882814f029c07fc0bb01fe1ec418983f908d61b4422080bd069a12d444788eb03520a5a07fc31303fa1b440d482eb04b5029e07f80bb0626029c3d582ed03fa02f40d481091105029e4798241083202ec19989a1014e148428d852503fa1294488847901c20d5c1a1836081ff02ec07f82d106260fe4235844101fa0a5447582a3055e12144ec850081ff02ec059834d05d902ce20c8333016502ee51187bd11f61eec20c852b11f61b2c3dd852708f6144c32440a79342149423c84190666029c059c33f0a21029e364834306ad02363ae86b101661d6c1a187610666266c3ae86b101661d6c1a182fd014e023445440b38ec61d5c3ae87610ebe268417c851b02de23dc07e89f50eb204cc4c18764814f07d43b04085845e2802040c197066901d60dd86308097088c12281930096130c140404b8446012a027c1a9026900d6304804f0a3623dc01a860b0f7e1824027851b11ee00d4305808100ea180c01a860b13ea17f41a082ec810317ec1f5815f0c0d01d6304804f0a3623dc01a83a50c1501ce47b89f2809f01d4039804e80eb17e41e985f505aa115a039c5f900e60b1c1b6860680e717e401080190c01013e2f88231009e0d5201ac0350c1208c416a82c700ea17c2027c4190c0d00d602785f10c0a181c01a8609009e17c41ea8605032e181c15a8523095a271c30184410a4e11ec10382f2809f1824027807300eb06dc11c802112ae) (ReplayFast.packedGroup 6 0xc062404b8d7a23f4286847706da1b5a001c6c90486012c37984430d921bc402c86bd061206bc00186ef01c210640ea40598de200640a784c312021bba025c6f102a21b2201ec6f10dca089421b84650dae14b41e984ce804f1bcc00ec24f0039009606c88b2804708cc1178752803f00644a0401b8212007c00d82110045006e00f801b0e7a00643a8836d0a4e11ec3a885130c3d008e00f801b00b21d3c12a801904b62724289401f80361abc12786ab003b0064271401b81320064084801b038608fc15d401b8066006c18a86a88037008c0848019003e007411f801b0e55007e0118109006600641fb82c106e224e40fe80e50416007c10788af078e0d0c01e87230e5a117418b89f50a460ca439784f30261008e0128019004608f413680268047009400c8033009a0bb4084827900960dc40fe820b0045012e1768727009a1d0c019873f0206037c1a6849b0e9212c426c83f10176096a013c72705da042412888ac804b00641768109009a24e43a180bd005e1cc411e8321004706a443e4019803208b41198123004a27ec0708223052200d4011831f004d008e10d89fb01ca0024019802108561a4c35280cb13e209ec350839501360464011806b08fe231a013c019004a08b4119812304460a44010802701ba19da013c429135e04241cd80cf118d00963a68231046600641168123003a187c18a842b004a08cc11886150682186c20c897b12f900961198231026e0064116812304460a4400e861f085226bc12786190556186a00ec03306290066119800f801e0064085401b868e22ba00cc0350032003c351802f0212147c08981f51156034c09a401980da003e017802500360f2c04c800f0446012c14381270cc200744e282c100c2148434984a500321a6c4fa8113004e1a92012c0cd001f00bc32880ab0cae02cc25c802500ea044c22181fd060a02fc0078291038101d605586570ca600d425c831306660d0c01580d100e9009605580250cad02ce32986470156195c25c8655083219141e989a10166148c290811309a212942218529051e266407f8331062e070c05c40ab8ca2194c053865501560be40cd40ab803a02ac4fa80c8815702ac017411580660ea2087c429049503de09480f71272205a07bc81504b6045409486fd08be043c07b82a10e8904560948815048209ac40b8233025a240c08a852c825b04a413588170dfa0d2412d410f902a261403286c104020f4c11a810f04b904a637e87bb00ca20541e982270c4e046a08ac477102a271403240f78dfa24f440b40c58dde1bc437281cf0d91013e027881281070b24079404f8e321df440280df106100ce027825b0066110c17680bd021207d445580d31105013e07b80330106013c06280fd859a2752041c083018a03dc11981090f6e07ec14588aa81ef00cc084803506862312027c0f7018a106421086c10066110c11c89fb037a013a07bc0c50832020e49c8082809f0424027803481a3103c01a8343017a223406888c0818b00cc08488c50686006c38c40338882110c0198815101e07d407b81091156276406287470042202c1cf8391118d03162218033102a1bfc12681f5088219ec40780c5098e120c0c0877304d625e207bc1fb088600cc40a81f500f100ce01981fb08860adc03cc109115500ce2208443082600cc4ab811500f20a1c33a810905f501e60de80338886086c11c893903c6149c23d803300f21d1439281f504f900ce143861500660ec203cc44309d2149424a8079126a0384078806480f313a4293847b0a46129c221806500f21dc428986b481971a9c11681230436032c14880a10faa08c430f80210d261a943508337086607d40e24019871e0764492801881bf04a41f48132814f19143d287a30d8e1e9c20c864f1239023610e823b1281009616083bd004a03dc046879b1266029a012c12d05820ef436486d30d8e029c4c784430482010404886bb1342037c01240f7825a0b0407b80fd0f3504b616087ab009a029a07ec0d5058208a407b80fd0f5200ac1a182c111da0ccc3d840fd85821ecc1de898f0886090402087b10efe26840b780258a42009407e40f785820b140be808b01aa08a403f834710d1029e06a82c104520b1407b87b500ca1b2c053808d00fe0d1c045886881ef00ac06a82c1045204b407b808d067e1e9419988ec825b03541608229025a024436986c701660bb2096c2c1058a05f4045834d00fe21a2004c1b700110496095861c821f116428d88f703d503e6048825c81ef02343cf40a5814a1c7a071c4bd017a0d0c07182e68087069402140ef851609fa063c1f5049e0582062c22f136d02fe187833c81231c74048871f002b0b8401a4013818a031c0298015002604b40824099817e026206cc8c501f2220a066c25d04460772046c0a7011902b631682ad04ed02ae1a08333059501ae0b3814b066d01160358045065502860a381d6813308f44a04093819a00d2028c099005300a41728940805300a4055816904ae05dc27880a913e2221c0b588dd021e0284049805105d2236443288df05ae03dc1fe86ec815705c4278813f015602b40a28185137a0aca056c0ab0272055c4f88941027e104c10b8213005205dc278817104f603644f8894104f623740b5813d024a02b413888870316024c4b08123019e236c0778955037d)) (q (ReplayFast.packedGroup 5 0x1b8401881e68083002400180190d9a029400180410886010c38681cf0ded010e001800912ea14340088153012101060018009036a090c020895103a9002600180090006106420f8021004e1c340018419006a010c0f386e08087109c147812107b2000c20c86e10063006428d8911129e0eac293847b0a36244429184d10486253c0a683b3059e01c44a18174805b2544078402182ba080c04c4003802200843878003018e1c72010c00300421ab4008871d012600b2010c03100420f6436181f1006a08ac021842506ea1c72021c003049e06e2019c23b003d002620c84210d810006004811504d60004008825f0602023a004c03308dd0006004811500ca05f422f8001002200ac021810901e607b407a4043835225140254009822a00240fd82f7009e22aa004c011008600cc21489fb061e0022023c0470395019628f817d0066117c27d8a1d01ca083c4a28109009a0c14000832900b60c94060815501e9013e176817d0926041c43289f100fe02d2000c01107c6000c07c800108320bd40c9804e808705f4021404f8032098a004c239001100c604a8002802700640e340118022097420c804f0062003c03580650062013c00780110026097420c806b09f2149423c851b1222046c073897d0f7101ae018800f0026004412e841905da0c0c3e0406581fa1bea009c01107a61b7c00883d3009e0194009806d00d6029a036c01107a6004c0278065068603ac22a825d083200843c4820900da1452035c25900d501b623c897c80d7003c071811a80c30c2c125404f8062288c0088019006209740e880888063080c07387988027045c008c01301ce080c0088031144620ea018c261002700c44028013103d012e084805a806300c43be804b107600444fa82d303fa038438c826708d2207c299849d020201f416c82ef06b500c600881fd01c21c64025883b13ea20c421a89bb0a66127429884f304d20b4c106881f0526040403e803105de119a025c81f0022004c28f880480271fdc168811c80231c64409881f06860184035883b102602f4008826b0026093443f4013945206a40bc40119026207c1a180bd0022004c0274011902602f4035883b0022207c1a1801380961882008c3f10efa00cc409881f06862014009807f10aa022c10f8011020901ae12e8813069e02f419340618fa2088434f405987ee02b2025c1a903f900f6459888303c222aa01cc50f093e076c07a400380061c82013c01b0d59000e01c8718800300f437780030d7a0004378400380061bc421481b7062e009a01ec003007a00cc37786f100321b9400182ed062a012a01ec6f100321bcc127803c8007) (ReplayFast.packedGroup 4 0x48c11c801a802f0cf408480170052009c087808c805303cc0014017800603cc06a80f5005e02a40768017004e02bc06a82c5015200a403b89d300dd00a607a805e804f018416083bd0772000c01f802904720424033819f005e0c0407a401785860b1400b80a912d2030448f8055004e0234014c03f001a08fa013c2c5085200dc024811f06210036006802183f60a2c03c400d8472003401080db1236035c0b4402184720144006c239004e27ec014800300c6016c0068020804f08e40db8157123227ec05084ab0043000c02d89d7015205a200ec001001d00564ec89d3060d0036029850e80130ae404b8306800700440018009001a000400a86c5084200644f485210946278408c84a50e3e108c2508711071a015c0234015802a000a006c003006600260018019001200b40068941047203e400e80030032009c4e8852309a200d417686e3013e0b04010402d801200b42218080805b09bc0c789788013002401686cb05da00d400186d1083203f2016c00300321edc0018019004e2744293847b021200d40088197010a01a414289f1048205640f7839d042a030c01e4021800600644e88525092a00d401686e28013000c00c80210012090c4ba84c301dd00860048021004e000c02083d9084e048409d8035051e0e344ba850d0942))) (q (q (ReplayFast.packedGroup 3 0x158c45f40198212005c02681a900b5002e00b804d07ae002c02c84410751004e0098005002e04240018021021e101401240138212003c18680030042058c087833a800b0bbc00283f70c5a002e16083f7002200040fe808d01d210a4058800b099a00ac0bd80b6800b004400982f905ea1f7400c801100260be417a87dd0796117428d8911001e004400982f905ea1f7400080050236000a009c011000200143f88003001e089c10c84bf0a4e004a007c0110036003c000802f021a00bc00183430f31006e00d801d0d4e0494006800e8037006c007800100421a94006803b0832187c4fc869a8037007c007812b00e6) (ReplayFast.packedGroup 2 0x23141a18013013a0064003801b00b60114004801511ea03da00dc0390009001e1868006802703d400988be8033000c088808301f6143c0d482730a3e0552003c01302c622fc00380a280170b7c1268978800b001412d805d00f6021c12d8419014e14ac28d88f713e60042002c2ed002e001400583010032)) (q (ReplayFast.packedGroup 1 0x5c001820b0e9a2502001c0170006001400680fb004a018c054800b02c500060028001001a000c00b821101c2008c1464005800a004c09780050006) (ReplayFast.packedGroup 0 0xf00220424002800d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14495 : (runProg 6 (evenMask 217) (s14495,get4 s14495 0) p14495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h32 h64 h78 h79 h91 h96 h106 h109 h110 h111 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s14495 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5736 u112 112) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1446 u96 96) u124 124),(R Z2881 u64 64),(R (R Z4745 u78 78) u79 79)⟩,⟨⟨Z303,(R (R Z7199 u16 16) u111 111),Z303,Z303⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3352,(R (R Z4884 u78 78) u112 112)⟩,⟨(R Z729 u16 16),(R (R (R Z2077 u102 102) u112 112) u120 120),Z3829,(R (R Z5037 u79 79) u112 112)⟩,⟨Z1151,Z2634,(R Z4206 u102 102),(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5849 u112 112) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u32 Z1503 32),(R u57 Z2953 57),(R (R Z4772 u78 78) u102 102)⟩,⟨⟨(R u68 Z378 68),(R (R Z7431 u16 16) u111 111),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1815,Z3491,(R (R Z4900 u78 78) u120 120)⟩,⟨Z908,Z2215,Z3876,(R (R Z5056 u79 79) u126 126)⟩,⟨Z1211,(R (R Z2717 u120 120) u124 124),(R Z4306 u126 126),(R Z5527 u102 102)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6493,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1553,(R u121 Z3036 121),(R (R Z4797 u78 78) u126 126)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z7480 u16 16) u111 111),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u117 (R u109 Z1911 109) 117),Z3614,(R (R Z4949 u79 79) u124 124)⟩,⟨(R u68 Z1008 68),Z2407,(R Z4046 u78 78),(R Z5144 u120 120)⟩,⟨(R Z1282 u91 91),(R u117 Z2747 117),Z4536,(R (R Z5568 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u1 Z182 1),(R u1 Z182 1)⟩,Z1569,(R Z3232 u64 64),(R (R Z4848 u78 78) u102 102)⟩,⟨⟨Z599,(R (R Z7807 u64 64) u128 128),Z599,Z599⟩,Z2007,Z3758,(R (R (R Z4999 u79 79) u102 102) u124 124)⟩,⟨Z1088,(R u121 (R u117 Z2538 117) 121),(R (R Z4116 u79 79) u126 126),(R Z5232 u124 124)⟩,⟨(R u27 Z1347 27),(R u53 Z2809 53),(R Z4686 u126 126),(R Z5674 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5798 u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1473,(R u57 Z2922 57),(R (R (R Z4749 u78 78) u79 79) u126 126)⟩,⟨⟨(R Z332 u79 79),(R Z7275 u111 111),(R Z332 u79 79),(R Z332 u79 79)⟩,(R u1 Z1668 1),Z3375,(R (R Z4888 u78 78) u112 112)⟩,⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R u110 (R u106 Z2173 106) 110),Z3854,(R (R Z5041 u79 79) u112 112)⟩,⟨Z1163,Z2661,Z4230,(R (R Z5359 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5855 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u32 Z1511 32),(R u121 (R u106 Z2982 106) 121),(R Z4779 u78 78)⟩,⟨⟨(R u65 Z415 65),(R (R Z7441 u16 16) u111 111),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u4 Z1836 4),Z3540,(R Z4905 u79 79)⟩,⟨(R u27 Z935 27),(R (R Z2236 u105 105) u111 111),Z3880,(R Z5070 u124 124)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u53 Z2723 53),Z4398,Z5533⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6782 u16 16),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1557 32),(R Z3073 u64 64),(R Z4817 u78 78)⟩,⟨⟨(R u4 Z548 4),(R (R Z7556 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1937,Z3619,(R Z4968 u79 79)⟩,⟨(R u68 Z1015 68),Z2411,(R Z4080 u79 79),(R Z5173 u112 112)⟩,⟨Z1310,(R u53 Z2754 53),(R Z4548 u126 126),Z5572⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7024 u111 111),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1573,Z3237,(R (R Z4855 u78 78) u120 120)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z7824 u111 111),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R Z2027 u111 111),Z3776,(R Z5006 u79 79)⟩,⟨Z1105,Z2560,Z4126,(R Z5249 u102 102)⟩,⟨(R u27 Z1365 27),(R u53 Z2819 53),(R Z4718 u120 120),(R (R Z5678 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5811 u120 120) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1487,(R u121 Z2934 121),(R (R Z4756 u78 78) u102 102)⟩,⟨⟨(R u68 Z361 68),(R Z7296 u16 16),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1761 u102 102),Z3417,(R (R Z4892 u78 78) u126 126)⟩,⟨(R u1 Z814 1),(R u106 (R Z2186 u105 105) 106),Z3861,(R Z5046 u79 79)⟩,⟨Z1186,Z2668,(R Z4246 u126 126),(R (R Z5399 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5864 u120 120) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u32 Z1515 32),(R u57 Z3002 57),(R Z4783 u78 78)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z7452 u16 16) u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u68 Z1854 68),Z3575,(R Z4923 u79 79)⟩,⟨(R Z969 u91 91),Z2242,Z3884,(R Z5108 u112 112)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u53 Z2732 53),(R (R Z4486 u102 102) u112 112),(R Z5539 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6873 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u32 Z1561 32),(R u57 (R u53 Z3110 53) 57),(R (R Z4822 u78 78) u120 120)⟩,⟨⟨(R u68 Z577 68),(R (R Z7672 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1977,Z3675,(R (R Z4976 u79 79) u124 124)⟩,⟨(R u53 Z1032 53),Z2421,(R Z4097 u79 79),(R Z5191 u124 124)⟩,⟨Z1319,(R u53 Z2758 53),(R Z4616 u126 126),(R (R Z5582 u120 120) u126 126)⟩⟩,⟨⟨⟨Z228,(R Z7070 u16 16),Z228,Z228⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z7842 u64 64) u128 128),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,Z2032,Z3787,(R (R Z5010 u79 79) u126 126)⟩,⟨Z1123,Z2602,(R Z4162 u112 112),(R Z5282 u124 124)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R u117 Z2843 117),(R (R Z4733 u78 78) u79 79),(R (R (R Z5691 u102 102) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5838 u112 112),Z35,Z35⟩,(R Z1499 u125 125),(R u57 Z2947 57),(R Z4763 u78 78)⟩,⟨⟨(R u68 Z371 68),(R Z7400 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1796,Z3462,(R (R Z4896 u78 78) u126 126)⟩,⟨Z864,Z2196,Z3868,(R (R (R Z5052 u79 79) u120 120) u126 126)⟩,⟨Z1198,Z2684,(R Z4286 u112 112),(R Z5416 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5870 u120 120) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1531,(R u57 (R u27 Z3012 27) 57),(R Z4790 u78 78)⟩,⟨⟨(R Z487 u78 78),(R (R Z7471 u16 16) u111 111),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u68 Z1863 68),Z3593,(R (R Z4933 u79 79) u120 120)⟩,⟨(R u68 Z999 68),(R u106 Z2272 106),(R (R Z3976 u78 78) u79 79),(R (R Z5134 u102 102) u120 120)⟩,⟨(R u121 Z1270 121),(R u117 Z2740 117),(R (R Z4506 u102 102) u126 126),(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6935 u16 16),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u27 Z1565 27),(R Z3180 u64 64),(R (R Z4838 u78 78) u102 102)⟩,⟨⟨(R u68 Z586 68),(R (R Z7722 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1995,Z3719,(R (R Z4993 u79 79) u102 102)⟩,⟨(R u117 Z1064 117),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z4108 u79 79) u120 120),Z5224⟩,⟨Z1337,(R u117 Z2786 117),(R (R Z4666 u112 112) u126 126),(R (R Z5659 u102 102) u120 120)⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u102 102),(R Z7190 u16 16),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,(R u32 Z1611 32),Z3337,(R (R Z4873 u78 78) u124 124)⟩,⟨Z724,Z2044,Z3823,(R Z5024 u79 79)⟩,⟨Z1127,Z2610,(R Z4182 u126 126),(R (R Z5296 u112 112) u126 126)⟩,⟨(R (R Z1441 u91 91) u96 96),(R u117 Z2847 117),(R (R (R Z4739 u78 78) u79 79) u102 102),(R (R Z5707 u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5747 u120 120) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1447,(R Z2883 u64 64),(R (R Z4746 u78 78) u79 79)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z7201 u16 16) u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R (R u32 (R Z1631 u16 16) 32) u64 64),Z3355,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩,⟨(R Z730 u16 16),(R (R (R Z2080 u102 102) u112 112) u120 120),Z3830,(R (R (R Z5038 u79 79) u112 112) u120 120)⟩,⟨Z1155,Z2635,Z4209,Z5335⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5850 u112 112) u124 124) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u32 Z1504 32),(R u57 Z2955 57),(R Z4773 u78 78)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z7433 u16 16) u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1816,Z3495,(R (R (R Z4901 u78 78) u124 124) u126 126)⟩,⟨Z911,Z2223,Z3877,Z5057⟩,⟨(R Z1229 u96 96),(R (R Z2718 u120 120) u124 124),Z4310,(R (R Z5528 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z6669 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u32 (R u27 Z1554 27) 32),(R u121 Z3037 121),(R Z4798 u78 78)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z7482 u16 16) u64 64) u128 128),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u117 (R u109 Z1914 109) 117),Z3615,(R (R Z4950 u79 79) u126 126)⟩,⟨(R u68 Z1010 68),Z2408,(R Z4058 u79 79),(R Z5158 u112 112)⟩,⟨Z1288,(R u117 Z2751 117),(R Z4538 u120 120),(R (R Z5569 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6981 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u27 Z1570 27),(R Z3233 u64 64),(R (R Z4852 u78 78) u112 112)⟩,⟨⟨Z602,(R (R Z7817 u64 64) u128 128),Z602,Z602⟩,Z2010,Z3759,(R (R Z5001 u79 79) u102 102)⟩,⟨Z1093,(R u121 (R u117 Z2544 117) 121),(R Z4118 u79 79),(R Z5233 u126 126)⟩,⟨(R u27 Z1349 27),(R u53 Z2810 53),Z4690,(R Z5675 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5805 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1476,(R u57 Z2928 57),(R (R Z4750 u78 78) u79 79)⟩,⟨⟨(R Z333 u79 79),(R Z7280 u111 111),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u65 Z1689 65),Z3382,(R Z4889 u78 78)⟩,⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R u110 (R u106 Z2174 106) 110),Z3858,(R Z5042 u79 79)⟩,⟨Z1178,Z2665,Z4234,(R Z5369 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5858 u120 120) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u32 Z1512 32),Z2999,(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u68 Z1848 68),Z3542,(R (R Z4918 u79 79) u124 124)⟩,⟨Z940,(R (R Z2237 u105 105) u111 111),Z3881,Z5077⟩,⟨(R (R Z1233 u96 96) u120 120),(R u53 Z2725 53),(R Z4406 u120 120),(R Z5535 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z6783 u16 16),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u32 (R u27 Z1558 27) 32),(R Z3074 u64 64),(R (R Z4819 u78 78) u112 112)⟩,⟨⟨(R u4 Z560 4),(R (R Z7596 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1945 u46 46),Z3620,(R Z4970 u79 79)⟩,⟨(R u68 Z1016 68),Z2418,(R Z4086 u79 79),(R (R Z5175 u112 112) u124 124)⟩,⟨Z1311,(R u53 Z2755 53),Z4552,(R Z5577 u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7026 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1594,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z4856 u78 78) u124 124)⟩,⟨⟨Z657,(R (R (R Z7831 u64 64) u111 111) u128 128),Z657,Z657⟩,(R Z2028 u111 111),Z3778,(R Z5007 u79 79)⟩,⟨Z1116,Z2576,Z4134,(R (R Z5251 u102 102) u112 112)⟩,⟨(R u27 Z1366 27),(R u53 Z2820 53),(R (R Z4722 u124 124) u126 126),(R Z5679 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5812 u120 120) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1495 u125 125),(R u121 Z2938 121),(R Z4757 u78 78)⟩,⟨⟨(R u68 Z365 68),(R Z7297 u16 16),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1765,Z3424,(R Z4893 u78 78)⟩,⟨(R u1 Z823 1),Z2189,Z3862,(R (R Z5047 u79 79) u120 120)⟩,⟨(R u32 Z1191 32),Z2671,Z4250,(R (R Z5400 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5865 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u32 Z1516 32),(R u57 (R u27 Z3003 27) 57),(R Z4785 u78 78)⟩,⟨⟨Z440,(R (R (R Z7460 u16 16) u64 64) u128 128),Z440,Z440⟩,(R u68 Z1857 68),Z3577,(R (R Z4925 u79 79) u102 102)⟩,⟨Z970,Z2248,Z3885,Z5110⟩,⟨(R u57 Z1242 57),(R u53 Z2735 53),(R Z4490 u102 102),(R Z5540 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6883 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1562 32),(R u57 (R u53 Z3116 53) 57),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u68 Z580 68),(R (R Z7677 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1982,Z3683,(R (R Z4977 u79 79) u126 126)⟩,⟨(R u53 Z1038 53),Z2459,(R Z4098 u79 79),(R Z5192 u126 126)⟩,⟨Z1328,(R u53 Z2761 53),Z4620,(R Z5583 u120 120)⟩⟩,⟨⟨⟨Z248,(R Z7071 u16 16),Z248,Z248⟩,(R (R Z1605 u79 79) u91 91),(R (R Z3263 u111 111) u125 125),(R Z4870 u78 78)⟩,⟨⟨Z718,(R (R (R Z7847 u64 64) u111 111) u128 128),Z718,Z718⟩,Z2033,Z3789,(R Z5011 u79 79)⟩,⟨Z1124,Z2607,Z4166,(R Z5283 u126 126)⟩,⟨(R u27 Z1398 27),(R u117 Z2844 117),(R (R Z4734 u78 78) u79 79),(R (R Z5694 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5843 u112 112) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1500,(R u57 Z2948 57),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z7410 u16 16) u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1802,Z3463,(R Z4897 u78 78)⟩,⟨Z885,Z2198,Z3873,(R (R Z5053 u79 79) u120 120)⟩,⟨(R u32 Z1200 32),(R (R Z2713 u120 120) u124 124),Z4290,(R Z5521 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5871 u120 120) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),(R u57 Z3013 57),(R (R Z4792 u78 78) u112 112)⟩,⟨⟨Z493,(R (R (R Z7473 u16 16) u64 64) u128 128),Z493,Z493⟩,(R u68 Z1864 68),Z3594,(R Z4938 u79 79)⟩,⟨(R u68 Z1002 68),(R (R Z2293 u112 112) u124 124),(R Z3994 u78 78),(R (R Z5135 u102 102) u124 124)⟩,⟨(R u121 Z1271 121),(R u117 Z2741 117),(R Z4510 u102 102),(R Z5556 u124 124)⟩⟩,⟨⟨⟨Z175,(R Z6936 u16 16),Z175,Z175⟩,(R u27 Z1566 27),(R (R Z3181 u46 46) u64 64),(R (R Z4840 u78 78) u102 102)⟩,⟨⟨(R u68 Z589 68),(R (R Z7726 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1998,Z3721,(R (R (R Z4995 u79 79) u102 102) u112 112)⟩,⟨(R u117 Z1069 117),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4110 u79 79) u124 124),Z5226⟩,⟨Z1338,Z2806,(R Z4670 u112 112),(R (R Z5660 u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z280 u78 78) u102 102),(R Z7191 u16 16),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,(R u32 Z1617 32),Z3339,(R (R Z4874 u78 78) u126 126)⟩,⟨Z725,Z2046,Z3826,(R (R Z5025 u79 79) u120 120)⟩,⟨Z1128,Z2611,Z4186,(R (R Z5307 u120 120) u124 124)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R u117 Z2848 117),(R (R Z4740 u78 78) u79 79),(R Z5718 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5748 u120 120) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1469,(R u57 Z2914 57),(R (R (R Z4747 u78 78) u79 79) u120 120)⟩,⟨⟨(R Z329 u79 79),Z7238,(R Z329 u79 79),(R Z329 u79 79)⟩,(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3372,(R (R (R Z4886 u78 78) u112 112) u124 124)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z2081 u112 112) u120 120),Z3833,(R (R (R Z5039 u79 79) u112 112) u124 124)⟩,⟨Z1158,Z2639,Z4211,(R Z5338 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5851 u112 112) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1507,(R u121 (R u106 Z2980 106) 121),(R Z4775 u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z7434 u16 16),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1817,Z3505,(R (R Z4902 u78 78) u124 124)⟩,⟨Z914,Z2224,Z3878,Z5064⟩,⟨(R (R Z1230 u96 96) u120 120),(R u53 Z2721 53),(R Z4374 u102 102),(R (R Z5529 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z6670 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u32 Z1555 32),(R u121 Z3039 121),(R (R Z4814 u78 78) u102 102)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R (R Z7487 u16 16) u64 64) u111 111) u128 128),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u117 (R u109 Z1917 109) 117),Z3616,(R Z4951 u79 79)⟩,⟨(R u68 Z1012 68),Z2409,(R Z4060 u79 79),(R Z5162 u124 124)⟩,⟨Z1302,(R (R u117 Z2752 117) u125 125),(R Z4540 u120 120),(R (R Z5570 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z6991 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u27 Z1571 27),(R Z3234 u64 64),(R Z4853 u78 78)⟩,⟨⟨(R u109 Z644 109),(R Z7820 u111 111),(R u109 Z644 109),(R u109 Z644 109)⟩,(R Z2024 u111 111),Z3762,(R Z5003 u79 79)⟩,⟨Z1095,(R u121 (R u117 Z2550 117) 121),(R Z4120 u79 79),Z5234⟩,⟨(R u27 Z1363 27),(R u53 Z2817 53),Z4692,(R (R Z5676 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5808 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1479,(R u57 Z2929 57),(R Z4752 u78 78)⟩,⟨⟨Z334,(R Z7284 u111 111),Z334,Z334⟩,(R u65 Z1698 65),Z3384,(R (R Z4890 u78 78) u120 120)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R u110 (R u106 Z2175 106) 110),Z3859,(R (R Z5044 u79 79) u124 124)⟩,⟨Z1182,Z2666,(R Z4238 u120 120),(R Z5370 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5860 u124 124) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u32 Z1513 32),(R u57 Z3000 57),(R (R Z4781 u78 78) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z7444 u16 16),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u68 Z1851 68),Z3566,(R (R Z4919 u79 79) u126 126)⟩,⟨(R Z964 u91 91),(R (R Z2238 u105 105) u111 111),Z3882,Z5079⟩,⟨(R (R Z1234 u96 96) u120 120),(R u53 Z2728 53),(R Z4410 u124 124),Z5537⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u32 (R u27 Z1559 27) 32),(R Z3075 u64 64),(R Z4820 u78 78)⟩,⟨⟨(R u4 Z566 4),(R (R Z7617 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1948 u46 46),Z3642,(R Z4974 u79 79)⟩,⟨Z1023,Z2419,(R Z4088 u79 79),(R (R Z5176 u112 112) u126 126)⟩,⟨Z1312,(R u53 Z2756 53),Z4604,(R Z5579 u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7028 u111 111),(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z3259 u125 125) u128 128),(R (R Z4857 u78 78) u126 126)⟩,⟨⟨Z658,(R Z7834 u111 111),Z658,Z658⟩,(R Z2029 u111 111),Z3780,(R (R Z5008 u79 79) u120 120)⟩,⟨Z1118,Z2582,(R Z4142 u102 102),(R Z5261 u112 112)⟩,⟨(R u27 Z1367 27),(R u53 Z2821 53),(R Z4726 u124 124),(R (R (R Z5689 u102 102) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5814 u124 124) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1497 u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4759 u78 78)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1782,Z3456,(R (R Z4894 u78 78) u120 120)⟩,⟨(R u65 Z840 65),Z2193,Z3863,(R (R Z5048 u79 79) u124 124)⟩,⟨Z1195,Z2677,Z4258,(R (R Z5401 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5866 u124 124) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1519,(R u57 Z3010 57),(R (R Z4787 u78 78) u102 102)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z7467 u16 16) u64 64) u128 128),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u68 Z1860 68),Z3589,(R Z4928 u79 79)⟩,⟨(R u4 Z973 4),(R Z2264 u42 42),Z3886,(R Z5113 u126 126)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u53 Z2736 53),(R (R Z4498 u102 102) u120 120),(R Z5552 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6914 u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1563 32),(R u57 (R u53 Z3123 53) 57),(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R u68 Z581 68),(R (R Z7696 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1984,Z3684,(R Z4978 u79 79)⟩,⟨(R u117 Z1053 117),(R (R Z2475 u46 46) u64 64),(R Z4099 u79 79),(R Z5201 u112 112)⟩,⟨Z1335,(R u53 Z2762 53),(R Z4650 u112 112),(R Z5586 u126 126)⟩⟩,⟨⟨⟨Z251,(R (R (R Z7081 u16 16) u64 64) u128 128),Z251,Z251⟩,(R u32 Z1607 32),Z3325,(R Z4871 u78 78)⟩,⟨⟨Z720,(R (R (R Z7852 u64 64) u111 111) u128 128),Z720,Z720⟩,Z2038,Z3801,(R (R Z5022 u79 79) u112 112)⟩,⟨Z1125,Z2608,(R Z4174 u120 120),(R (R Z5294 u112 112) u120 120)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R u117 Z2845 117),(R (R Z4735 u78 78) u79 79),(R (R (R Z5702 u102 102) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u32 Z1501 32),(R u57 Z2950 57),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z7422 u16 16) u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1808,Z3465,(R (R (R Z4898 u78 78) u120 120) u124 124)⟩,⟨Z887,Z2202,Z3874,(R (R (R Z5054 u79 79) u124 124) u126 126)⟩,⟨(R u32 Z1202 32),(R (R Z2714 u120 120) u124 124),(R Z4298 u120 120),(R Z5523 u102 102)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z6346 u16 16) u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),(R u57 (R u27 Z3014 27) 57),(R Z4794 u78 78)⟩,⟨⟨(R u27 Z512 27),(R (R Z7476 u16 16) u111 111),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u53 Z1874 53),Z3595,(R Z4941 u79 79)⟩,⟨(R u68 Z1004 68),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R Z4021 u78 78) u112 112),(R Z5137 u102 102)⟩,⟨(R u121 Z1279 121),(R u117 Z2744 117),Z4520,(R Z5557 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6940 u16 16),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1567,(R (R Z3182 u46 46) u64 64),(R (R (R Z4842 u78 78) u102 102) u112 112)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2001,Z3729,(R (R Z4997 u79 79) u102 102)⟩,⟨Z1076,(R u57 (R u53 Z2512 53) 57),(R (R Z4113 u79 79) u126 126),(R Z5228 u112 112)⟩,⟨Z1339,(R u53 Z2807 53),(R Z4678 u120 120),(R (R Z5661 u102 102) u126 126)⟩⟩,⟨⟨⟨Z281,(R Z7192 u16 16),Z281,Z281⟩,(R (R u32 Z1628 32) u64 64),Z3341,(R Z4875 u78 78)⟩,⟨(R Z726 u16 16),Z2047,Z3827,(R (R Z5026 u79 79) u124 124)⟩,⟨Z1129,Z2620,Z4190,(R (R Z5308 u120 120) u126 126)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z2878,(R (R Z4742 u78 78) u79 79),(R Z5721 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5749 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1470,(R u57 Z2918 57),(R (R (R Z4748 u78 78) u79 79) u124 124)⟩,⟨⟨Z330,(R (R Z7247 u64 64) u128 128),Z330,Z330⟩,(R u1 Z1663 1),Z3373,(R (R (R Z4887 u78 78) u112 112) u126 126)⟩,⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),Z3837,(R (R (R Z5040 u79 79) u112 112) u126 126)⟩,⟨Z1160,Z2660,(R Z4226 u112 112),(R Z5354 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5852 u112 112) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1510,(R u121 Z2981 121),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u1 Z396 1),(R Z7435 u16 16),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1818,Z3531,(R (R Z4903 u78 78) u126 126)⟩,⟨Z917,Z2225,Z3879,(R Z5066 u112 112)⟩,⟨(R Z1231 u120 120),(R u53 Z2722 53),Z4380,(R (R Z5530 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z6710 u64 64) u128 128),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 Z1556 32),Z3072,(R Z4815 u78 78)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z7488 u16 16) u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,Z1931,Z3617,(R (R Z4967 u79 79) u102 102)⟩,⟨(R u68 Z1013 68),Z2410,(R Z4066 u79 79),(R Z5163 u126 126)⟩,⟨Z1305,Z2753,(R Z4544 u124 124),(R Z5571 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7021 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u27 Z1572 27),(R Z3235 u64 64),(R Z4854 u78 78)⟩,⟨⟨(R u109 Z645 109),(R (R Z7822 u64 64) u128 128),(R u109 Z645 109),(R u109 Z645 109)⟩,(R Z2025 u111 111),Z3763,(R (R Z5005 u79 79) u112 112)⟩,⟨Z1100,(R u121 (R u117 Z2551 117) 121),Z4122,(R Z5247 u102 102)⟩,⟨(R u27 Z1364 27),(R u53 Z2818 53),(R (R Z4714 u120 120) u126 126),(R (R Z5677 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5809 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1485,(R u121 Z2930 121),(R Z4754 u78 78)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1712,Z3413,(R (R Z4891 u78 78) u124 124)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u110 (R u106 Z2180 106) 110),Z3860,(R (R Z5045 u79 79) u126 126)⟩,⟨(R u32 Z1184 32),Z2667,(R Z4242 u124 124),(R Z5387 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5863 u120 120) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u32 Z1514 32),(R u57 Z3001 57),(R (R Z4782 u78 78) u126 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z7450 u16 16) u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u68 Z1853 68),Z3574,(R Z4920 u79 79)⟩,⟨(R Z968 u91 91),(R (R Z2241 u105 105) u111 111),Z3883,Z5083⟩,⟨Z1235,(R u53 Z2729 53),(R Z4414 u126 126),(R Z5538 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z6838 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u32 (R u27 Z1560 27) 32),(R Z3077 u64 64),(R Z4821 u78 78)⟩,⟨⟨(R u68 Z574 68),(R (R Z7642 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1949 u46 46),Z3672,(R (R Z4975 u79 79) u120 120)⟩,⟨(R u53 Z1027 53),Z2420,(R (R Z4094 u79 79) u112 112),(R Z5177 u112 112)⟩,⟨Z1315,(R u53 Z2757 53),(R Z4606 u120 120),Z5580⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z4858 u78 78)⟩,⟨⟨Z669,(R (R (R Z7841 u64 64) u111 111) u128 128),Z669,Z669⟩,Z2030,Z3784,(R (R Z5009 u79 79) u124 124)⟩,⟨Z1119,Z2585,Z4148,(R Z5264 u120 120)⟩,⟨Z1394,(R u53 Z2822 53),(R Z4730 u126 126),(R (R (R Z5690 u102 102) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5815 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1498 u125 125),Z2946,(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R u68 Z367 68),(R Z7399 u16 16),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1787,Z3460,(R (R Z4895 u78 78) u124 124)⟩,⟨(R u65 Z845 65),Z2194,Z3866,(R (R (R Z5051 u79 79) u120 120) u124 124)⟩,⟨(R u32 Z1197 32),Z2683,(R Z4266 u102 102),(R (R Z5415 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1520,(R u57 Z3011 57),(R Z4788 u78 78)⟩,⟨⟨(R u106 Z476 106),(R Z7468 u16 16),(R u106 Z476 106),(R u106 Z476 106)⟩,(R u68 Z1862 68),Z3591,(R Z4931 u79 79)⟩,⟨(R u4 Z976 4),(R u106 Z2270 106),(R Z3947 u112 112),(R Z5129 u102 102)⟩,⟨(R u121 Z1268 121),(R u117 Z2737 117),(R (R Z4502 u102 102) u124 124),Z5554⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6934 u16 16),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u27 Z1564 27),(R (R Z3179 u46 46) u64 64),(R Z4825 u78 78)⟩,⟨⟨(R u68 Z583 68),(R (R Z7717 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1986,Z3686,(R (R Z4991 u79 79) u102 102)⟩,⟨(R u117 Z1058 117),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z4106 u79 79) u120 120),(R Z5223 u102 102)⟩,⟨Z1336,(R u53 Z2763 53),(R (R Z4658 u112 112) u120 120),(R Z5657 u102 102)⟩⟩,⟨⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z7127 u64 64) u128 128),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,(R u32 Z1608 32),Z3331,(R (R Z4872 u78 78) u120 120)⟩,⟨Z723,Z2042,Z3806,(R Z5023 u79 79)⟩,⟨Z1126,Z2609,(R Z4178 u124 124),(R (R Z5295 u112 112) u124 124)⟩,⟨(R u32 Z1407 32),(R u117 Z2846 117),(R (R Z4737 u78 78) u79 79),(R (R (R Z5703 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u32 Z1502 32),(R u57 Z2951 57),(R Z4767 u78 78)⟩,⟨⟨(R u68 Z377 68),(R Z7423 u16 16),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1813,Z3489,(R (R (R Z4899 u78 78) u120 120) u126 126)⟩,⟨Z899,Z2207,Z3875,(R (R Z5055 u79 79) u124 124)⟩,⟨Z1209,(R Z2715 u120 120),(R Z4302 u124 124),(R (R Z5525 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z6490 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R (R Z1552 u78 78) u96 96) u126 126),(R u57 (R u27 Z3015 27) 57),(R (R Z4795 u78 78) u120 120)⟩,⟨⟨Z515,(R (R (R Z7478 u16 16) u64 64) u128 128),Z515,Z515⟩,(R u117 Z1909 117),Z3596,(R (R Z4948 u79 79) u120 120)⟩,⟨(R u68 Z1006 68),Z2406,(R (R Z4034 u78 78) u120 120),(R Z5141 u112 112)⟩,⟨(R u121 Z1280 121),(R u117 Z2745 117),Z4532,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z6943 u16 16) u111 111),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1568,Z3211,(R (R (R Z4847 u78 78) u102 102) u126 126)⟩,⟨⟨(R u68 Z592 68),(R (R Z7732 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2003,Z3756,(R (R (R Z4998 u79 79) u102 102) u120 120)⟩,⟨Z1082,(R u57 (R u53 Z2518 53) 57),(R (R Z4114 u79 79) u126 126),(R Z5231 u120 120)⟩,⟨Z1340,(R u53 Z2808 53),(R Z4682 u124 124),(R (R Z5673 u102 102) u112 112)⟩⟩,⟨⟨⟨Z301,(R Z7193 u16 16),Z301,Z301⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),Z3351,(R (R Z4883 u78 78) u112 112)⟩,⟨(R Z728 u16 16),Z2050,Z3828,(R (R Z5027 u79 79) u126 126)⟩,⟨Z1131,Z2623,Z4198,Z5329⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z2880 u64 64),(R (R (R Z4744 u78 78) u79 79) u112 112),(R (R Z5734 u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14495 ok14495)
