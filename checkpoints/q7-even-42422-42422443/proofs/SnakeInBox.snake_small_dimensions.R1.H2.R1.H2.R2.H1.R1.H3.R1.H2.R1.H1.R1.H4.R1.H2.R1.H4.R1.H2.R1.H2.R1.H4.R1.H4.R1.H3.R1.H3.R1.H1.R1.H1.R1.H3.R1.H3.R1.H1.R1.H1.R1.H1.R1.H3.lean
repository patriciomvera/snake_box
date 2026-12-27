import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30127 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102258473926663) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 126450683035676) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386436) (lf 116554273030198) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 140752253452300) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885787659) (lf 8926216238) (lf 2885787659) (lf 2885787659)) (node (lf 3288719401) (lf 1135019264605519902) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192721) (lf 1026932871938179148) (lf 62128917192721) (lf 62128917192721)) (node (lf 17181769944) (lf 882793497961725974) (lf 17181769944) (lf 17181769944))) (node (node (lf 10403111059) (lf 9060614234) (lf 10403111059) (lf 10403111059)) (node (lf 483373) (lf 963864884297777196) (lf 483373) (lf 483373)) (node (lf 999917328870719638) (lf 1022425976460066828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293461) (lf 936849888300892216) (lf 3293461) (lf 3293461))) (node (node (lf 102264984453258) (lf 98962086723612) (lf 102264984453258) (lf 102264984453258)) (node (lf 117111747289283) (lf 126450683035694) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 140752253747248) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 7516422149) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 139646433361948) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 126451354222646) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 140748226936846) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 98964972896308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 139646433181726) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 113257214591054) (lf 14430150867) (lf 14430150867)) (node (lf 140754468946156) (lf 8191246163922941165590) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 7822230218758660702340) (lf 98959536406556) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8388976669) (lf 1035922479812231212) (lf 8388976669) (lf 8388976669)) (node (lf 12765696388194831515674) (lf 1022413882503069718) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211559) (lf 999907979665588294) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613777399830) (lf 7516635164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217785703672605851654) (lf 1144013269854765108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 1022439174492110918) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408231) (lf 8560181070686570725444) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 9060483102) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 7516569630) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 9298086856935755857978) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 140752253468686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81605370651179753903570950) (lf 963872583899070522) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101167217918116) (lf 1026915279751725100) (lf 101167217918116) (lf 101167217918116)) (node (lf 121510599237829) (lf 1035944470044786772) (lf 121510599237829) (lf 121510599237829)) (node (lf 1148555359906676926) (lf 990888685379911706) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117657878806662) (lf 94561624227868) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216705583) (lf 125351036895278) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690001951) (lf 124805711134758) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506491) (lf 6789194542823244169252) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 112156226453532) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 954862084565925940) (lf 5973286983) (lf 5973286983)) (node (lf 1049465172316979368) (lf 17181925596) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539313) (lf 1153049061915164752) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1384583) (lf 94566926385196) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 125351036895262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606491791) (lf 1135009369001033786) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389566565) (lf 140748226986004) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 1035941173053407310) (lf 14026940559) (lf 14026940559)) (node (lf 3825639465) (lf 9297996777246626889772) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 138546787516506) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 882796797167697958) (lf 3227913) (lf 3227913))) (node (node (lf 14564139161) (lf 112155286683676) (lf 14564139161) (lf 14564139161)) (node (lf 175926021652528) (lf 112156629106734) (lf 175926021652528) (lf 175926021652528)) (node (lf 17047478486) (lf 1022413883442593828) (lf 17047478486) (lf 17047478486)) (node (lf 3457357) (lf 7674701309857208188966) (lf 3457357) (lf 3457357))) (node (node (lf 8412526040113757855876) (lf 963886874261880860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638077641) (lf 1026919678603984948) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 882793497290637324) (lf 1958115) (lf 1958115)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 116553869918213) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 125351037239324) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 1035945568885194806) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 8191029986742780477454) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 126452897726510) (lf 10403029131) (lf 10403029131)) (node (lf 7583703057) (lf 113257214492702) (lf 7583703057) (lf 7583703057)) (node (lf 114912791199944) (lf 9298185946023162839116) (lf 114912791199944) (lf 114912791199944)) (node (lf 140753059381432) (lf 1044923084547358742) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14161240211) (lf 138547525812320) (lf 14161240211) (lf 14161240211)) (node (lf 8389091381) (lf 9371909854331165917228) (lf 8389091381) (lf 8389091381)) (node (lf 53332287348761) (lf 1022408384407977998) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 1044936279357980728) (lf 3293463) (lf 3293463))) (node (node (lf 1946329101) (lf 98963563118620) (lf 1946329101) (lf 1946329101)) (node (lf 125907840344261) (lf 126450683084846) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 140752723509296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490139) (lf 990906279579484216) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 138547525812252) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 837764092583575582) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 139646433361974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 7674638246268285353998) (lf 8523735087) (lf 8523735087))) (node (node (lf 112709673787531) (lf 117656670355510) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 1135032458745249822) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1144027563506270286) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529118) (lf 1153043560464629782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30238650343447) (lf 113254932398108) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 837768490630152238) (lf 4228341791) (lf 4228341791)) (node (lf 14832795852) (lf 1022435872735952918) (lf 14832795852) (lf 14832795852)) (node (lf 3326247) (lf 999913477223727184) (lf 3326247) (lf 3326247))) (node (node (lf 1319064) (lf 927843783054671900) (lf 1319064) (lf 1319064)) (node (lf 118211393151171) (lf 837768493180338228) (lf 118211393151171) (lf 118211393151171)) (node (lf 8781695141208057757862) (lf 1022435876628267088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309929) (lf 8191291226307494019142) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1237127) (lf 138547525812254) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 837768490630152222) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 963872580879171642) (lf 122609573945543) (lf 122609573945543)) (node (lf 974931) (lf 7674539170375017906196) (lf 974931) (lf 974931))) (node (node (lf 113259362508934) (lf 1026922978682372154) (lf 113259362508934) (lf 113259362508934)) (node (lf 101167217803412) (lf 810742496966901804) (lf 101167217803412) (lf 101167217803412)) (node (lf 990910679573217476) (lf 117655261102166) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195139) (lf 1044956070164627482) (lf 3195139) (lf 3195139))) (node (node (lf 3825410069) (lf 954857684640038940) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672799) (lf 918836583665713198) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909938767) (lf 124807724400708) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473729) (lf 7010591500505180471332) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414891845003001860) (lf 112157702848540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 963869283820683316) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 720654015100207116) (lf 909411) (lf 909411)) (node (lf 3506547) (lf 140753059414120) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384581) (lf 98964972404782) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 918836583665713182) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 9298194943326812946490) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852564533) (lf 1153018271562596372) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 1144027564110495822) (lf 11879587985) (lf 11879587985)) (node (lf 101716906541208) (lf 8412634126500250615852) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110882003) (lf 1135033558256894048) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178765) (lf 140748629737510) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 6040174620) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 113255738097710) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 140752723410980) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440975) (lf 1153030367398641702) (lf 3440975) (lf 3440975))) (node (node (lf 56628003266595) (lf 1035944469373550620) (lf 56628003266595) (lf 56628003266595)) (node (lf 6107537483) (lf 918836583665713206) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 120957017620492) (lf 1859787) (lf 1859787)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 9060433948) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 139646433230876) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 139646433181750) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 738678309348737038) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 98964972421172) (lf 11476787339) (lf 11476787339)) (node (lf 11879678096) (lf 116555749425182) (lf 11879678096) (lf 11879678096)) (node (lf 114912791167120) (lf 954876376740692046) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007675) (lf 990883187553255446) (lf 1007675) (lf 1007675))) (node (node (lf 83417800140907063963435012) (lf 138547391594608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434221) (lf 1144008871808548908) (lf 434221) (lf 434221)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 3490079) (lf 120959031050302) (lf 3490079) (lf 3490079))) (node (node (lf 52228882915351) (lf 112155286749212) (lf 52228882915351) (lf 52228882915351)) (node (lf 8412670170696942895236) (lf 126451354222638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070778040484) (lf 1022431476971077688) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408225) (lf 8191246185913173721150) (lf 3408225) (lf 3408225)))) (node (node (node (lf 303109) (lf 9060073502) (lf 303109) (lf 303109)) (node (lf 3154468875) (lf 94564442800158) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898083468) (lf 918836584605384762) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 990896381156114446) (lf 17114718415) (lf 17114718415))) (node (node (lf 918813498284261508) (lf 8926396470) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 1144052852273938462) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1026937269984641108) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457101795695841518534718) (lf 882793498230161434) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47832446984211) (lf 6442696732) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341879) (lf 98962489376814) (lf 8523341879) (lf 8523341879)) (node (lf 138553297895628) (lf 140754333909014) (lf 138553297895628) (lf 138553297895628)) (node (lf 3424565) (lf 999917875270238296) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 102261024309276) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 7896125296833490157620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506539) (lf 140752253927494) (lf 3506539) (lf 3506539)))) (node (node (node (lf 204817) (lf 94567060062252) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 98962086723614) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945487) (lf 9298122885732774887482) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 855771900063236116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 1135009369739460666) (lf 3288473615) (lf 3288473615)) (node (lf 34638307581975) (lf 9371756731943835041836) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573102740) (lf 1144031961552781398) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3326211) (lf 936838893184614436) (lf 3326211) (lf 3326211))) (node (node (lf 10805780631) (lf 1026915279751708700) (lf 10805780631) (lf 10805780631)) (node (lf 17047216314) (lf 102260621656110) (lf 17047216314) (lf 17047216314)) (node (lf 52232909873183) (lf 15235514528) (lf 52232909873183) (lf 52232909873183)) (node (lf 3227973) (lf 999920074561929252) (lf 3227973) (lf 3227973))) (node (node (lf 125906229436579) (lf 963883575726948380) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 1035926877187555380) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 7674512144379207122956) (lf 811083) (lf 811083)) (lf 3219847))) (node (node (node (lf 1646737) (lf 102263641554990) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 102261024309278) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 9372080998813587701818) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 8191210134026410508308) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 117656670388310) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 8412643133699505373228) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881943) (lf 1144039658134306916) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 936845490254381104) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 138546786975772) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 116554273030190) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 1022424878693253158) (lf 827491) (lf 827491)) (node (lf 3424597) (lf 1153043561538371622) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120682653817520134) (lf 117654187327516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 1035930175722176566) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 7231862344203410636812) (lf 1663147) (lf 1663147)) (lf 94566925828124)))) (node (node (node (node (lf 1204359) (lf 125351036682245) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 126451354222620) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 139646433230902) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 936836692953399310) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 1026919680013271092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1144031961552699422) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 8486466157483194499150) (lf 6107603027) (lf 6107603027)) (node (lf 2072701) (lf 7674701301061115166742) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283283) (lf 139647037456496) (lf 117110136283283) (lf 117110136283283)) (node (lf 1024045) (lf 1144008871808598060) (lf 1024045) (lf 1024045)) (node (lf 977398781112287384) (lf 1044959918052671508) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227941) (lf 120959433703492) (lf 3227941) (lf 3227941))) (node (node (lf 34636696838159) (lf 6040240156) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687899719) (lf 954862082686631988) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 140752723673156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 1153043563148984382) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1351813) (lf 113258757996574) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 1135001672419213342) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 9298077849736501100602) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 990906276760911886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 918836587625283642) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 954857684640055340) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 1144030862041104468) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773386943) (lf 120957017735194) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118207768879251) (lf 138546786844700) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576148527) (lf 1135006070465789998) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 1130525562596212762) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309881) (lf 17181671584) (lf 3309881) (lf 3309881))) (node (node (lf 11476983971) (lf 1135009369000722460) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 9371873829932193398836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 1044959922616074328) (lf 15638257865) (lf 15638257865)) (node (lf 3441009) (lf 999920077514719312) (lf 3441009) (lf 3441009)))) (node (node (node (lf 598057) (lf 918828890909671468) (lf 598057) (lf 598057)) (node (lf 130304007577741) (lf 1144013269854748702) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439694991) (lf 1135009369000984634) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859795) (lf 972865490375082004) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1026932874152804428) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 1135001672419295276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 7516979290) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 140748495519780) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 1144008871808172060) (lf 12416393365) (lf 12416393365)) (node (lf 516153) (lf 1135009369000722478) (lf 516153) (lf 516153)) (node (lf 69825364418591) (lf 127558583844968) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227975) (lf 1153018272770555942) (lf 3227975) (lf 3227975))) (node (node (lf 6641602578041397330052) (lf 1035941170838618140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 1026919677798645812) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 747685508469276684) (lf 1941731) (lf 1941731)) (lf 3441021))) (node (node (node (lf 7379454317793767374980) (lf 113254932529159) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1144016568389681182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 963882477960216652) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248887001) (lf 747685509140365334) (lf 17248887001) (lf 17248887001))) (node (node (lf 10134659219) (lf 1144031962157006934) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998013082) (lf 954857685445673004) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 999917878962176198) (lf 1144052852273938544) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244303) (lf 1044931881311469616) (lf 3244303) (lf 3244303))) (node (node (lf 10403070090) (lf 918833285130780700) (lf 10403070090) (lf 10403070090)) (node (lf 97926090784102505085681668) (lf 117654187327534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 140752723427366) (lf 1859779) (lf 1859779)) (node (lf 3490135) (lf 990900781484392496) (lf 3490135) (lf 3490135))) (node (node (lf 126455112851590) (lf 1135024762163740700) (lf 126455112851590) (lf 126455112851590)) (node (lf 13893197963) (lf 112157702848566) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 990896381021896716) (lf 8389533805) (lf 8389533805)) (lf 98964972404764))))) (node (node (node (node (node (lf 548871) (lf 102263641554972) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 7516930076) (lf 3825541159) (lf 3825541159)) (node (lf 100344827885064449117683724) (lf 1026937269984591926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 720657313769357326) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033271307) (lf 8926265390) (lf 5033271307) (lf 5033271307)) (node (lf 7583703087) (lf 963883575726948382) (lf 7583703087) (lf 7583703087)) (node (lf 101553310987325458780586000) (lf 112157703012428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181769912) (lf 936836693490270230) (lf 17181769912) (lf 17181769912))) (node (node (lf 12013723795) (lf 139647037456474) (lf 12013723795) (lf 12013723795)) (node (lf 483357) (lf 963864884700430380) (lf 483357) (lf 483357)) (node (lf 1777753) (lf 1044959917515800588) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 972878685319921720) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 98962489376796) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 7516930094) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 1022435874480783408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391835) (lf 1153043562209460272) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 8926396444) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1144052852273938460) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 1135033558256894006) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 7305658328797149446158) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 1135006071070359604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 7516979230) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1144027563506221134) (lf 14295916739) (lf 14295916739)) (node (lf 140754468946140) (lf 990906277297782806) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 954862087049461892) (lf 3624124444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 9371981911925203976236) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 1022421579084578838) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227943) (lf 1044943975939375174) (lf 3227943) (lf 3227943))) (node (node (lf 10551960982613777399822) (lf 138546787041308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821735768226848774) (lf 7600896326860307644468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 1044959921408114758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 999920076709412932) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 126452897726494) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 138546786975774) (lf 3020251173) (lf 3020251173)) (node (lf 114912858300615) (lf 954865381624414266) (lf 114912858300615) (lf 114912858300615)) (node (lf 974965) (lf 1153043559927758862) (lf 974965) (lf 974965))) (node (node (lf 81605370723237347941498886) (lf 102263641817146) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101167217918100) (lf 1135001672419229740) (lf 101167217918100) (lf 101167217918100)) (node (lf 121510599237781) (lf 1144030862041284692) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249067261) (lf 1153025968546758682) (lf 17249067261) (lf 17249067261))) (node (node (lf 1677910037) (lf 837764092583575580) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705567) (lf 7516635182) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701903) (lf 124806382223408) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522875) (lf 7010555471708161441828) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 112156629106716) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 9298113875234985246772) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 140752723886174) (lf 909421) (lf 909421)) (node (lf 3359091) (lf 140752254074968) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1646727) (lf 94565516541959) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907596) (lf 7516635166) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 1144016568389992506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566549) (lf 7010501419716539875348) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715085) (lf 113258624057422) (lf 10805715085) (lf 10805715085)) (node (lf 11511025036863824265240) (lf 7600977387255553949740) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215151174) (lf 139646433362010) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 936839992696242214) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 113254932529180) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 112157702848558) (lf 1597507) (lf 1597507)) (node (lf 17047478478) (lf 1022418281489170468) (lf 17047478478) (lf 17047478478)) (node (lf 3490125) (lf 990896382766727206) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 116554273030172) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1035926877858742324) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 891800696545394700) (lf 2056431) (lf 2056431)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 116557158711324) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 126450683084828) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 117655261069366) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1153003977508569102) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 8926396462) (lf 11476770955) (lf 11476770955)) (node (lf 97318323159184) (lf 1135020364117164062) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 1035940071998275660) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024123) (lf 140748227002390) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 139647037456480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959791645) (lf 94564443177004) (lf 3959791645) (lf 3959791645)) (node (lf 53332287332377) (lf 1022413881966198798) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277083) (lf 140749837697080) (lf 3277083) (lf 3277083))) (node (node (lf 1279038238836817932) (lf 1135006070465789980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 7516979246) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132901) (lf 855785090914435128) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539291) (lf 8191291218610912624696) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 139646903238684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 927836086473162782) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1144052852273938486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 990888684574605326) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 8926265398) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187605) (lf 1135033558256893982) (lf 3557187605) (lf 3557187605)) (node (lf 963886882651390098) (lf 1135020364117442638) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 14093884496544902529086) (lf 792721505682587674) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47830836387863) (lf 116553869934620) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 918833285130780718) (lf 8523341883) (lf 8523341883)) (node (lf 16913244372) (lf 1022439171270885398) (lf 16913244372) (lf 16913244372)) (node (lf 3359023) (lf 1044949473497514064) (lf 3359023) (lf 3359023))) (node (node (lf 1319056) (lf 954865381221548060) (lf 1319056) (lf 1319056)) (node (lf 127007486173379) (lf 8412553066105004310580) (lf 127007486173379) (lf 127007486173379)) (node (lf 1044962122311188646) (lf 120960238510160) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3359083) (lf 1153035867104346182) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 139646903238686) (lf 1368199) (lf 1368199)) (node (lf 3288702989) (lf 918833285130780702) (lf 3288702989) (lf 3288702989)) (node (lf 131405666967751) (lf 963872581281824826) (lf 131405666967751) (lf 131405666967751)) (node (lf 974899) (lf 738678309751390228) (lf 974899) (lf 974899))) (node (node (lf 113259295359110) (lf 102263507779642) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638441930791) (lf 810742497369554988) (lf 34638441930791) (lf 34638441930791)) (node (lf 990910679573217428) (lf 1144031961552732246) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3227907) (lf 828752502127525924) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 963864884028997660) (lf 5972893717) (lf 5972893717)) (node (lf 69823216607263) (lf 927843783054671918) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364451415) (lf 124807858618438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522881) (lf 7674674287159932289060) (lf 3522881) (lf 3522881))) (node (node (lf 88255274414894044227608580) (lf 1135019264605519900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352521) (lf 9298122882434240004148) (lf 5973352521) (lf 5973352521)) (node (lf 1007727) (lf 990869992742436876) (lf 1007727) (lf 1007727)) (node (lf 3252619) (lf 1153049062854688862) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646725) (lf 98965106622510) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 927843783054671902) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 9371981919621785370682) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852433461) (lf 7010591491709087449108) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027071633) (lf 116557293027412) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 918828889500385324) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 138546787516512) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 828759099197292592) (lf 3195149) (lf 3195149))) (node (node (lf 50029859659795) (lf 6442827804) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161584323) (lf 113256140750894) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818520) (lf 1022413883576811558) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457359) (lf 8191291208715307974694) (lf 3457359) (lf 3457359))) (node (node (lf 56628540203047) (lf 116555749425180) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 927843783054671926) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 999887087602483212) (lf 1859755) (lf 1859755)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 6442680325) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 125351842578460) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 125351037239350) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 792721504877281294) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 98965106638900) (lf 13624270987) (lf 13624270987)) (node (lf 11879645328) (lf 117653784674334) (lf 11879645328) (lf 11879645328)) (node (lf 114912656949392) (lf 954876378217087054) (lf 114912656949392) (lf 114912656949392)) (node (lf 2072827) (lf 1153012774138593302) (lf 2072827) (lf 2072827))) (node (node (lf 83418980732527781374738436) (lf 139646433361925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434205) (lf 1026915279752134700) (lf 434205) (lf 434205)) (node (lf 14564384921) (lf 1022413882368851988) (lf 14564384921) (lf 14564384921)) (node (lf 3522847) (lf 999903581619077182) (lf 3522847) (lf 3522847))) (node (node (lf 34636696870927) (lf 113254932594716) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412670172895966150788) (lf 1135033558256893998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1044961022799544484) (lf 1044959920468590648) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473761) (lf 1153030369009254462) (lf 3473761) (lf 3473761)))) (node (node (node (lf 565253) (lf 98965106622494) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 1026915279751708702) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 918836585008037946) (lf 1695823) (lf 1695823)) (node (lf 139654017630414) (lf 1153025967741452302) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7527046280383705464964) (lf 7516635143) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557072917) (lf 810742494416715820) (lf 3557072917) (lf 3557072917)) (node (lf 12544308436063486623812) (lf 1035944469373599828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304358887647) (lf 891800697484918810) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 47832447049751) (lf 125351036698652) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 1026919677798285358) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 124805308432410) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 140751985180760) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 1026922976333217820) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 927840485325258804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 140752723771472) (lf 62129454227529) (lf 62129454227529)) (node (lf 3285391) (lf 1153043563685855302) (lf 3285391) (lf 3285391)))) (node (node (node (lf 335889) (lf 810742499852582956) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 98962489376798) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 102261024571450) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 882793497827508244) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 954857684640120876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 8486529212276024311894) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 120957286219812) (lf 3416479) (lf 3416479))) (node (node (lf 12416393367) (lf 1035922479140667420) (lf 12416393367) (lf 12416393367)) (node (lf 17047216314) (lf 102261024309294) (lf 17047216314) (lf 17047216314)) (node (lf 69825364451359) (lf 16846127264) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293509) (lf 6789194543922755797030) (lf 3293509) (lf 3293509))) (node (node (lf 99517413531813) (lf 113255738097692) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 98963563429940) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 720658413146783756) (lf 614443) (lf 614443)) (lf 3375485))) (node (node (node (lf 1384601) (lf 112159112134702) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1035930175722176542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 927853680941187148) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798679) (lf 140752253517844) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 117656670437462) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 927836088755142700) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441649815) (lf 1135033558256975974) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326221) (lf 972874287273410608) (lf 3326221) (lf 3326221))) (node (node (lf 50031738707979) (lf 139646432821276) (lf 50031738707979) (lf 50031738707979)) (node (lf 8338874188302428700867) (lf 116554675683374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 3359063) (lf 8560118009296671146032) (lf 3359063) (lf 3359063))) (node (node (lf 92370185240710) (lf 1026938369496236060) (lf 92370185240710) (lf 92370185240710)) (node (lf 13758980291) (lf 102262098051126) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 990888684440387596) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 94567060045852)))) (node (node (node (node (lf 1335431) (lf 125353251864604) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 1135033558256893980) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 125351842578486) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 120957017636878) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 1026919677798285319) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 6443188254) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 963883577471844430) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065756268) (lf 990896381692985366) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117110136316053) (lf 1144052852743716988) (lf 117110136316053) (lf 117110136316053)) (node (lf 1024029) (lf 1026915280557473836) (lf 1024029) (lf 1024029)) (node (lf 12765696389844703002698) (lf 124805308399638) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260709) (lf 999906880153960516) (lf 3260709) (lf 3260709))) (node (node (lf 52228882882575) (lf 6442893340) (lf 52228882882575) (lf 52228882882575)) (node (lf 56630687883331) (lf 98962086740020) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 140754334285892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424613) (lf 1153049060707205182) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1613957) (lf 116557292929054) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 3624255518) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 927843784262795322) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 1153035863346249742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43433863553039) (lf 927843786880041018) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740181) (lf 963864884029014060) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330785989) (lf 116555749523540) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153061709118554334) (lf 999887088542007322) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 83573018345606) (lf 139646432690204) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638576148511) (lf 102258474139694) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034719) (lf 1044959918455324698) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 1044957170078908510) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 1144016568389681180) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 954862083089530932) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 140754334449752) (lf 15638257833) (lf 15638257833)) (node (lf 3457393) (lf 1044956073788506192) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605869320014184452) (lf 927836090298646572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 102258474139678) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491847) (lf 1144016568389943354) (lf 131406606491847) (lf 131406606491847)) (node (lf 1859763) (lf 120957017686036) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 963883579015348302) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 1144008871808253996) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 138546787385434) (lf 65426915254343) (lf 65426915254343)) (node (lf 3383707) (lf 792724804620124198) (lf 3383707) (lf 3383707))) (node (node (lf 14563877013) (lf 98959536537628) (lf 14563877013) (lf 14563877013)) (node (lf 516145) (lf 1144016568389681198) (lf 516145) (lf 516145)) (node (lf 69825364353055) (lf 17181728928) (lf 69825364353055) (lf 69825364353055)) (node (lf 3342663) (lf 7674674288259443916838) (lf 3342663) (lf 3342663))) (node (node (lf 8412490009117514285188) (lf 113257214492700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 98963563479092) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 792721504743063564) (lf 2056429) (lf 2056429)) (lf 3473789))) (node (node (node (lf 1138699) (lf 113258757996590) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 927853678659469342) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 9298122895628379537484) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248886969) (lf 792721505414152214) (lf 17248886969) (lf 17248886969))) (node (node (lf 10403094675) (lf 8926265434) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 8412670155297269645356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 999917878962176150) (lf 127558583541864) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195157) (lf 140749300826160) (lf 3195157) (lf 3195157))) (node (node (lf 12483518610) (lf 927840484519739420) (lf 12483518610) (lf 12483518610)) (node (lf 97926681079912863791333380) (lf 117655261069358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 1022421580829409328) (lf 1859747) (lf 1859747)) (node (lf 3211609) (lf 1153030368069730352) (lf 3211609) (lf 3211609))) (node (node (lf 126455045701766) (lf 1144031961552699420) (lf 126455045701766) (lf 126455045701766)) (node (lf 927853687049044106) (lf 1135019264605519926) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194637) (lf 990906276626694156) (lf 7584194637) (lf 7584194637)) (lf 98965106622492))))) (node (node (node (node (node (lf 155659) (lf 112159246352412) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 138546787336220) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 116555749425206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 7674512145478718750734) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812062219) (lf 9060483118) (lf 1812062219) (lf 1812062219)) (node (lf 7583703085) (lf 113255738097694) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 1144026463994642508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17181638840) (lf 120957017702422) (lf 17181638840) (lf 17181638840))) (node (node (lf 14161207443) (lf 126452897726560) (lf 14161207443) (lf 14161207443)) (node (lf 1024059) (lf 8412679162496524402732) (lf 1024059) (lf 1024059)) (node (lf 53332287348821) (lf 124805308334094) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 120958628397112) (lf 3227927) (lf 3227927))) (node (node (lf 1946378261) (lf 1026919677798285340) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182403) (lf 138546787336238) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 124809335144496) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440987) (lf 7674701319752812838968) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 7516422151) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 94561087356958) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 1144040757645852726) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 990883187016384526) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136196747268) (lf 102263507337270) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550824083) (lf 138546787385374) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 113257214640206) (lf 14295916691) (lf 14295916691)) (node (lf 139105000063196) (lf 8191291199919214952470) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 954862087250813060) (lf 102258473943068) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341815) (lf 1135001672419770412) (lf 4228341815) (lf 4228341815)) (node (lf 139103053717709) (lf 1022425977131155478) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260711) (lf 140750777221190) (lf 3260711) (lf 3260711))) (node (node (lf 10805772432) (lf 139646432886812) (lf 10805772432) (lf 10805772432)) (node (lf 118211393167559) (lf 7822257255745224917044) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071984270166999238) (lf 140752723689542) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3457383) (lf 140752253911108) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 9060614174) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 139646432821278) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945547) (lf 954865382027067450) (lf 122609573945547) (lf 122609573945547)) (node (lf 958563) (lf 720658413683654676) (lf 958563) (lf 958563))) (node (node (lf 79174434898054) (lf 102263641866298) (lf 79174434898054) (lf 79174434898054)) (node (lf 828761849185206420) (lf 1144008871808188460) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307415701) (lf 9372081013107238862932) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249059068) (lf 990906277566218266) (lf 17249059068) (lf 17249059068))) (node (node (lf 3825410071) (lf 918828887084204060) (lf 3825410071) (lf 3825410071)) (node (lf 34638307647519) (lf 138546787041326) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332689936415) (lf 124806919094328) (lf 53332689936415) (lf 53332689936415)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 1026932871938015260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 9371900851529957670964) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 140754334498910) (lf 893003) (lf 893003)) (node (lf 3391859) (lf 1153043564893814872) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1187973) (lf 1135001673023848492) (lf 1187973) (lf 1187973)) (node (lf 1062944631225090188) (lf 138546787041310) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 9298185936127558189114) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566517) (lf 7231862348601457147924) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 113258758275150) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 7896125292435443646508) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 1144039658134208608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 120957420437542) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 116553870065692) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 1135019264605519918) (lf 4765294659) (lf 4765294659)) (node (lf 139652943757518) (lf 1022431475628900388) (lf 139652943757518) (lf 139652943757518)) (node (lf 3359055) (lf 8191210143922015158310) (lf 3359055) (lf 3359055))) (node (node (lf 56628003282983) (lf 116554675683356) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 9298194940028278063156) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 936836692819181580) (lf 1958091) (lf 1958091)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 116553869918215) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 7516979228) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 125351037190198) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 720660612304289806) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 9060614190) (lf 13624254603) (lf 13624254603)) (node (lf 11879678120) (lf 1144027563506122782) (lf 11879678120) (lf 11879678120)) (node (lf 941365585509941392) (lf 1135019264605814860) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 7305658333195195957270) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 1135032459349426276) (lf 1220629) (lf 1220629)) (node (lf 8389091373) (lf 1026915279752085548) (lf 8389091373) (lf 8389091373)) (node (lf 12691760790363645214744) (lf 1022421578547707918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490077) (lf 936853186835775550) (lf 3490077) (lf 3490077))) (node (node (lf 17044242358287) (lf 1144013269854748700) (lf 17044242358287) (lf 17044242358287)) (node (lf 7822338331541218279556) (lf 138546787385390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3318163) (lf 140752253812792) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 139647037456412) (lf 106501) (lf 106501)) (node (lf 3154468899) (lf 954857684640038942) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898132620) (lf 7600977394952135344186) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 1153018271159943182) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 126452897726518) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639461) (lf 138546787516446) (lf 3825639461) (lf 3825639461)) (node (lf 1744981) (lf 963886876006727764) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 828750302701617178) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47832447000599) (lf 117653515780124) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 927840484519739438) (lf 4228309039) (lf 4228309039)) (node (lf 16913244364) (lf 1044959918186889238) (lf 16913244364) (lf 16913244364)) (node (lf 3440943) (lf 140751448309840) (lf 3440943) (lf 3440943))) (node (node (lf 10805772432) (lf 963872580610506780) (lf 10805772432) (lf 10805772432)) (node (lf 127008023044291) (lf 9297996781644673400884) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 124809335406672) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391851) (lf 8191327255104513048646) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 139647037456414) (lf 1630343) (lf 1630343)) (node (lf 3020201997) (lf 954862082686615582) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 8486466146488078221370) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 792721505279934484) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 102263641997370) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 810742498443296812) (lf 34638441930775) (lf 34638441930775)) (node (lf 972894631594852500) (lf 117655261151318) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260675) (lf 855774099891798052) (lf 3260675) (lf 3260675))) (node (node (lf 5973155865) (lf 94564040146972) (lf 5973155865) (lf 5973155865)) (node (lf 1564858) (lf 954865381221548078) (lf 1564858) (lf 1564858)) (node (lf 52232909938719) (lf 124808529707088) (lf 52232909938719) (lf 52232909938719)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499043) (lf 1144026463994478620) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094345) (lf 9371909858729212428340) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 720657313635139596) (lf 909387) (lf 909387)) (lf 3449251))) (node (node (node (lf 1253521) (lf 8925921326) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 954865381221548062) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 1135009369001164858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 7674674278363839266836) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 1026937272199315540) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 9371864818334892130348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 139646433362016) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 855780696961564720) (lf 3244301) (lf 3244301))) (node (node (lf 50029859659787) (lf 125351036829724) (lf 50029859659787) (lf 50029859659787)) (node (lf 13624729795) (lf 113257214492718) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 1022418281623388198) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490127) (lf 1153040263003439142) (lf 3490127) (lf 3490127))) (node (node (lf 88858040197222780681601030) (lf 1144030862041055260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107521091) (lf 102261024309302) (lf 6107521091) (lf 6107521091)) (node (lf 2056395) (lf 1044923083876270092) (lf 2056395) (lf 2056395)) (lf 9059942428)))) (node (node (node (node (lf 1335429) (lf 6442680327) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 1135032458745249820) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 7516979254) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 828750301896310798) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476885643) (lf 918833288956182580) (lf 11476885643) (lf 11476885643)) (node (lf 97318323159184) (lf 117654187327518) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 963883575995449422) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 7674674279463350894614) (lf 2089211) (lf 2089211))) (node (node (lf 83418980840614172431630340) (lf 139646903238768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1024053) (lf 94565516967980) (lf 1024053) (lf 1024053)) (node (lf 14564368585) (lf 1022418280415428628) (lf 14564368585) (lf 14564368585)) (node (lf 3178789) (lf 140750240350270) (lf 3178789) (lf 3178789))) (node (node (lf 52228882915343) (lf 116553870131228) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 138546787516462) (lf 1630279) (lf 1630279)) (node (lf 1062975421309026468) (lf 972881979761164350) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490145) (lf 8191327250706466537534) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155205) (lf 102263641554974) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 1035922479140667422) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 8486421110491804434490) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856913489) (lf 990900779202691086) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891447050372) (lf 9060614198) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852171285) (lf 837764092583591980) (lf 7852171285) (lf 7852171285)) (node (lf 121510599237843) (lf 116555749474388) (lf 121510599237843) (lf 121510599237843)) (node (lf 141304358887615) (lf 936836693758705690) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84022336846697872777953286) (lf 126450682544156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8523341871) (lf 1035926877187244078) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034775) (lf 137999447965722) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473719) (lf 122060555944030) (lf 3473719) (lf 3473719))) (node (node (lf 11476967587) (lf 1035930175722176540) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 927840486801653812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960348811304) (lf 140754334384208) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3375473) (lf 990910679236673616) (lf 3375473) (lf 3375473)))) (node (node (node (lf 598033) (lf 94566925910060) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 98963563118622) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 1035930175722438714) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056403) (lf 891800697082265620) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 927853682484691020) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 1026915279751790636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 1135024762163953750) (lf 48934106587207) (lf 48934106587207)) (node (lf 3449251) (lf 999889287967916068) (lf 3449251) (lf 3449251))) (node (node (lf 14563877015) (lf 94565516541980) (lf 14563877015) (lf 14563877015)) (node (lf 2080959) (lf 1026922976333217838) (lf 2080959) (lf 2080959)) (node (lf 69825364418639) (lf 124809469231198) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342661) (lf 990888686185218086) (lf 3342661) (lf 3342661))) (node (node (lf 125905692598437) (lf 113256140750876) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 1135006070466101300) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 720660612170072076) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391869))) (node (node (node (lf 1646745) (lf 113254932529157) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 102262098051102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 8412679180088710447180) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 720660612841160726) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 117656804655190) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 7896161321232462676012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 118211661586583) (lf 1144040757645934694) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 120958091526192) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 98959670804508) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1135023662652096558) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1022431475763118118) (lf 1876195) (lf 1876195)) (node (lf 3424599) (lf 7231979457584931782704) (lf 3424599) (lf 3424599))) (node (node (lf 1035920284480454790) (lf 1035945568885194780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 1135009369000722486) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1153018271025725452) (lf 1941613) (lf 1941613)) (lf 8925855772)))) (node (node (node (node (lf 1597575) (lf 125353386082332) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 1144040757645852700) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1135032458745249846) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 999887087736700942) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 1026919680147488820) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550840499) (lf 7516930078) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 9371909873022863589454) (lf 6107586627) (lf 6107586627)) (node (lf 141304224653533) (lf 1153025968278323222) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 810731505810817156) (lf 94560953024540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389042221) (lf 9298185928430976794668) (lf 8389042221) (lf 8389042221)) (node (lf 12765696389844703002650) (lf 1022407285433204758) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309861) (lf 1044942876427747396) (lf 3309861) (lf 3309861))) (node (node (lf 52231030431767) (lf 125351036895260) (lf 52231030431767) (lf 52231030431767)) (node (lf 56630687948871) (lf 1035926877187260468) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 1022431477910601798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457381) (lf 7674737355146901635140) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 117656804573214) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 102258474074142) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 8486430117691059191866) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 8191327224318187470862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863667727) (lf 954865384510095418) (lf 43433863667727) (lf 43433863667727)) (node (lf 99517816152213) (lf 94564040163372) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330785941) (lf 1135023662652194900) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153061709118554302) (lf 1044923084815794202) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 963853893275631750) (lf 94561087356956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 113254932594734) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 140754333941786) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391803) (lf 140752387833950) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 927853678659469340) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 954862083492184116) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 127558584336488) (lf 15638241481) (lf 15638241481)) (node (lf 3482023) (lf 140752254009424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 94567060471852) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 116553870131230) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609439662223) (lf 1035930175722487866) (lf 122609439662223) (lf 122609439662223)) (node (lf 1728691) (lf 999887088139354132) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 113258758094926) (lf 10805715087) (lf 10805715087)) (node (lf 3825655861) (lf 837764095133827116) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 139646433230938) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 828753601639153702) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 3624255516) (lf 12416458905) (lf 12416458905)) (node (lf 4228325425) (lf 927853678659469358) (lf 4228325425) (lf 4228325425)) (node (lf 140202699579599) (lf 17181925536) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375437) (lf 990893084231794726) (lf 3375437) (lf 3375437))) (node (node (lf 8412526037914533249156) (lf 1135020364117164060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 1135006070466150452) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 828750301762093068) (lf 1941707) (lf 1941707)) (lf 3506557))) (node (node (node (lf 1006739467) (lf 116557158711342) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 112156629106718) (lf 3288719405) (lf 3288719405)) (node (lf 62127843418129) (lf 9371909871923351961676) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248755897) (lf 828750302433181718) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013707411) (lf 9060483162) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 8486457131592242069548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 972895731106496662) (lf 124805308317708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227925) (lf 855785095008075832) (lf 3227925) (lf 3227925))) (node (node (lf 12483518602) (lf 954862082686615580) (lf 12483518602) (lf 12483518602)) (node (lf 97926681115941660810297348) (lf 1135024762163740718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 990906279042613296) (lf 3227993) (lf 3227993))) (node (node (lf 1384489) (lf 6443188252) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1026933971449659446) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 999920072951316492) (lf 7584194605) (lf 7584194605)) (lf 8925921308))))) (node (node (node (node (node (lf 286731) (lf 113258757996572) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 139646433181724) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 1026938369496236086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 720658413281001486) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 125353251864622) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 113256140750878) (lf 7583703081) (lf 7583703081)) (node (lf 114912858316945) (lf 8486529206778466173004) (lf 114912858316945) (lf 114912858316945)) (node (lf 15571026104) (lf 999887088273571862) (lf 15571026104) (lf 15571026104))) (node (node (lf 12013756563) (lf 9060614240) (lf 12013756563) (lf 12013756563)) (node (lf 3959857197) (lf 963864885774172204) (lf 3959857197) (lf 3959857197)) (node (lf 53332287348809) (lf 137999447867406) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 999900283084193848) (lf 3277079) (lf 3277079))) (node (node (lf 1946378253) (lf 1035926877187244060) (lf 1946378253) (lf 1946378253)) (node (lf 117111747322053) (lf 139646433181742) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598382910851810972958756) (lf 1044959919931719728) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473755) (lf 990896383974686776) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 9060614172) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 810742494416699422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132676) (lf 138546787516470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 1153012773601722382) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136398098436) (lf 113258757996598) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 837768498751226002) (lf 139646433230878) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134467) (lf 1135020364117311566) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 140752253534230) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 112155286552604) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 1144008871808729132) (lf 4228341807) (lf 4228341807)) (node (lf 138553297895628) (lf 1022431474689376278) (lf 138553297895628) (lf 138553297895628)) (node (lf 3309863) (lf 120960239009872) (lf 3309863) (lf 3309863))) (node (node (lf 10805772432) (lf 918836583665713180) (lf 10805772432) (lf 10805772432)) (node (lf 127008023060679) (lf 837768492777685044) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071984270166999206) (lf 140754334302278) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506535) (lf 990906280519008326) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1171591) (lf 138547391594526) (lf 1171591) (lf 1171591)) (node (lf 3288703013) (lf 98959670804510) (lf 3288703013) (lf 3288703013)) (node (lf 114912858300559) (lf 8486457139288823463994) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 720660612706942996) (lf 958547) (lf 958547))) (node (node (lf 927820697673220230) (lf 1026922978548154426) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 99517749035156) (lf 6862999537914772619308) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510330671253) (lf 117654187360342) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 1153035864151556122) (lf 3162371) (lf 3162371))) (node (node (lf 5972893719) (lf 927836086473162780) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 139646432886830) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701855) (lf 124807321747518) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375425) (lf 1153018272636338212) (lf 3375425) (lf 3375425))) (node (node (lf 88255274378863047984037892) (lf 1035940071326973980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 963869282746941492) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 140753059471464) (lf 892971) (lf 892971)) (node (lf 3424627) (lf 1044957174105440350) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1253509) (lf 1144008872278605868) (lf 1253509) (lf 1253509)) (node (lf 1062946280693858444) (lf 139646432886814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781587041621250719886) (lf 1035930176393625658) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564565) (lf 7674584206371291693076) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940557) (lf 1135020364855738446) (lf 14026940557) (lf 14026940557)) (node (lf 12416622745) (lf 918828888426643500) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 126451354222688) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 999890387479543846) (lf 3326217) (lf 3326217))) (node (node (lf 50029859676187) (lf 117653515911196) (lf 50029859676187) (lf 50029859676187)) (node (lf 13356277955) (lf 963883575726948398) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1044959919126413348) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408207) (lf 1153025969352065062) (lf 3408207) (lf 3408207))) (node (node (lf 30239724199971) (lf 1026937269984591900) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302231115) (lf 9372080995515052818484) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 972865489838211084) (lf 1958059) (lf 1958059)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 138546787385372) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 7516930102) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1153006176531857422) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 138547391594542) (lf 10403045515) (lf 10403045515)) (node (lf 97318323159184) (lf 116554675683358) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912791199888) (lf 1144026463994773580) (lf 114912791199888) (lf 114912791199888)) (node (lf 1007707) (lf 7674593214670058078230) (lf 1007707) (lf 1007707))) (node (node (lf 46732801187861) (lf 1135033558861054054) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389091357) (lf 94565516918828) (lf 8389091357) (lf 8389091357)) (node (lf 14564384981) (lf 124805308383252) (lf 14564384981) (lf 14564384981)) (node (lf 3408159) (lf 972881983854805054) (lf 3408159) (lf 3408159))) (node (node (lf 34636696870935) (lf 102258474139676) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412634141899923931268) (lf 1144039658134208558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070778040516) (lf 1022424879901212728) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375457) (lf 1153043562746331192) (lf 3375457) (lf 3375457)))) (node (node (node (lf 172037) (lf 94567060045854) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 963864884028997662) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 7896125300132025040954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 7674674275065304383502) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 7516635141) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825639445) (lf 139646433361950) (lf 3825639445) (lf 3825639445)) (node (lf 46734814781461) (lf 116554675732564) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544365527102) (lf 855771900465889306) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47830836371475) (lf 6040043548) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309023) (lf 98962086723630) (lf 4228309023) (lf 4228309023)) (node (lf 138553297895628) (lf 140752723296278) (lf 138553297895628) (lf 138553297895628)) (node (lf 3457327) (lf 120960775880792) (lf 3457327) (lf 3457327))) (node (node (lf 10805772432) (lf 102260621656092) (lf 10805772432) (lf 10805772432)) (node (lf 127008023109831) (lf 9371783757939645825076) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1022439175163199568) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 999920076843630662) (lf 3457387) (lf 3457387)))) (node (node (node (lf 139271) (lf 94566925844524) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 963869282075574302) (lf 97318390292645) (lf 97318390292645)) (node (lf 131406606508239) (lf 963872582355566650) (lf 131406606508239) (lf 131406606508239)) (node (lf 679987) (lf 828750302298963988) (lf 679987) (lf 679987))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 9297969755648862617644) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 1135024762163822678) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293443) (lf 882795697656070180) (lf 3293443) (lf 3293443))) (node (node (lf 10268893333) (lf 94564442800156) (lf 10268893333) (lf 10268893333)) (node (lf 17047216314) (lf 963872580610506798) (lf 17047216314) (lf 17047216314)) (node (lf 69825364451407) (lf 124809066578008) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195205) (lf 1153035864822644772) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565667) (lf 954876376337989660) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 98962489688116) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 7231790286609372577804) (lf 909355) (lf 909355)) (lf 3187075))) (node (node (node (lf 1384593) (lf 102263507337262) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 102260621656094) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1144016568390123578) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 990896381558767636) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252850316) (lf 116557293158484) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015911276715) (lf 927836087681400876) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881991) (lf 9371981942711529554020) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 882802294725836848) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 7516569628) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 1135020364117164078) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 1022421580158320678) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 140752253665318) (lf 3244369) (lf 3244369))) (node (node (lf 88859811084653856798556166) (lf 117653784674332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521035) (lf 1026922976333217846) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 140748226920460) (lf 2056363) (lf 2056363)) (lf 94560953008133)))) (node (node (node (node (lf 1138823) (lf 9060483100) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1144039658134208540) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 138546787385398) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 855771899660582926) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 954862085975212084) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1135024762163740702) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 963883576398102606) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 990893083158052886) (lf 2056379) (lf 2056379))) (node (node (lf 83418980840616371656237060) (lf 139646433361927) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 368669) (lf 1135001672419639340) (lf 368669) (lf 368669)) (node (lf 14564368537) (lf 1022431474555158548) (lf 14564368537) (lf 14564368537)) (node (lf 3195173) (lf 936856485370658884) (lf 3195173) (lf 3195173))) (node (node (lf 52231030431771) (lf 117653515976732) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 139646433361966) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1044959921273897028) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 1153040264614051902) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 112159246352414) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 94565516541982) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 918836586081779770) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 1153030365788028942) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891648401540) (lf 138547391594550) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568007182266614972436) (lf 927836086473179180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530437) (lf 1135023662652145748) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304358756543) (lf 972865490777735194) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 84023517438318590189256710) (lf 7516438556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341855) (lf 98963563118638) (lf 8523341855) (lf 8523341855)) (node (lf 53332690034767) (lf 1022413882771505178) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277113) (lf 127558114082920) (lf 3277113) (lf 3277113))) (node (node (lf 12013838499) (lf 102262098051100) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 9298086853637220974644) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 1022439175700070488) (lf 15638257893) (lf 15638257893)) (node (lf 3408241) (lf 8191327260602071187536) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598041) (lf 837764097616855084) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 1135006070465789982) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 102262098313274) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 936836693356052500) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 112159246516300) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 94565516623916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 1144031961552912470) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 1044925284241702948) (lf 3514795) (lf 3514795))) (node (node (lf 10805780629) (lf 1135001672419213340) (lf 10805780629) (lf 10805780629)) (node (lf 17047216314) (lf 102262098051118) (lf 17047216314) (lf 17047216314)) (node (lf 52232641437727) (lf 138003608764510) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211591) (lf 8560081975002093977638) (lf 3211591) (lf 3211591))) (node (node (lf 125906229502117) (lf 1026933971449659420) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 1144013269855060020) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 738678309214519308) (lf 1958125) (lf 1958125)) (lf 3416479))) (node (node (node (lf 1646761) (lf 113258623778862) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 1135009369000722462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395977) (lf 8486466156383682871372) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 1153006177068728342) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1035945570965700694) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078618) (lf 954857685043019820) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122609976533143) (lf 9372081023002843512934) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 999895885037682736) (lf 3211535) (lf 3211535))) (node (node (lf 102264984453258) (lf 837768490630152220) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042086981) (lf 117653784674350) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 1044959919260631078) (lf 1892579) (lf 1892579)) (node (lf 3473751) (lf 1153025970023153712) (lf 3473751) (lf 3473751))) (node (node (lf 1035920284480454790) (lf 117655261069340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198019) (lf 1026932871938015286) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 7674674273965792755724) (lf 7584194661) (lf 7584194661)) (lf 9060073500)))) (node (node (node (node (lf 1204363) (lf 126452897726492) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 138546787516444) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 1144039658134208566) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 1044923084010487822) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 1035926879402246196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 138546787336222) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 113256140849230) (lf 6107586579) (lf 6107586579)) (node (lf 1153060609606910172) (lf 990900779739562006) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 954846693886673028) (lf 3087253532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389042205) (lf 9371972904725949218860) (lf 8389042205) (lf 8389042205)) (node (lf 12765696389844702937114) (lf 1022408384944848918) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162407) (lf 936857584882286662) (lf 3162407) (lf 3162407))) (node (node (lf 52231030431759) (lf 126450682740764) (lf 52231030431759) (lf 52231030431759)) (node (lf 98530627489893313900199942) (lf 98963563135028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359079) (lf 990900782826569796) (lf 3359079) (lf 3359079)))) (node (node (node (lf 122887) (lf 9060433950) (lf 122887) (lf 122887)) (node (lf 3288703019) (lf 113254932529182) (lf 3288703019) (lf 3288703019)) (node (lf 100949364644900102929465358) (lf 927843785336537146) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 999920073085534222) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81604190059559036492267526) (lf 954865384644313146) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973625493) (lf 94564442816556) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1144030862041153620) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061709118423230) (lf 140748227035162) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 117657945956486) (lf 810742494416699420) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638576082975) (lf 116553870131246) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701911) (lf 124805576917028) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473723) (lf 140753058922600) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 963882476215304220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 8412670159695316156468) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 17181728988) (lf 15638241449) (lf 15638241449)) (node (lf 3506545) (lf 1153043564356943952) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1253511) (lf 1026915281966759980) (lf 1253511) (lf 1253511)) (node (lf 1062946280693907620) (lf 6040240158) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532684431) (lf 102262098362426) (lf 131405532684431) (lf 131405532684431)) (node (lf 137454121795762) (lf 1044923084413141012) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 11879456911) (lf 1026933973798649934) (lf 11879456911) (lf 11879456911)) (node (lf 3825655849) (lf 837764096207568940) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 126451354222682) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 855775199403425830) (lf 3211529) (lf 3211529))) (node (node (lf 14563942553) (lf 102258474074140) (lf 14563942553) (lf 14563942553)) (node (lf 466993) (lf 963882476215304238) (lf 466993) (lf 466993)) (node (lf 14967029966) (lf 1022408385884373028) (lf 14967029966) (lf 14967029966)) (node (lf 3391821) (lf 8560118003799113007142) (lf 3391821) (lf 3391821))) (node (node (lf 8412526040113556504708) (lf 1144027563506122780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335817) (lf 1144013269855109172) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 855771899526365196) (lf 1941675) (lf 1941675)) (lf 3359103))) (node (node (node (lf 1812045835) (lf 117656670355502) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 112157702848542) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 112157702963276) (lf 62128917192777) (lf 62128917192777)) (node (lf 15638143161) (lf 855771900197453846) (lf 15638143161) (lf 15638143161))) (node (node (lf 14161191059) (lf 8926396506) (lf 14161191059) (lf 14161191059)) (node (lf 483381) (lf 9371900847131911159852) (lf 483381) (lf 483381)) (node (lf 999917878962077846) (lf 1022413881831981068) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277077) (lf 882806692772347960) (lf 3277077) (lf 3277077))) (node (node (lf 102264984453258) (lf 963869282075574300) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681115943860034904068) (lf 6443188270) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 64328477483045) (lf 1022425978875985968) (lf 64328477483045) (lf 64328477483045)) (node (lf 3277145) (lf 1153035865627951152) (lf 3277145) (lf 3277145))) (node (node (lf 2751782949) (lf 125351037190172) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 113257214492726) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 1044956069225103372) (lf 8389501029) (lf 8389501029)) (lf 9060139036))))))
set_option maxRecDepth 524288 in
private def p30127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ae4742818d1c35445e00b801902f1445628a8680a22715cc312867503d61672396c72d04e544461f58fd0a21f060c699510d806e00e47f8510b9d5639340c18ddaa21339846f781831d7d441e24d854b0a391dae3de876aa20b152c354510380ca06ba880c2a70cbd43fe14c82dd05a51cae3f0872aa1fb07fc6bb50f1a1e2016a87dc05b21e2029a3c0c7810fc21e3c2b447a38f461f343b450f98a1e13e23cec7bd0f394386310859a8dc31f2c370805aa1b7016c86d81c48f371e6c3e687d8a1bf438486f8684a1ef43043c350df82ba437a3e2c7d70f8a194287ac43721e7137446d46fb8fa21bea878c6eb0dbd04de0798136993b43c429a85370a723272878d0f11952152466850f18a96153c64b50ef993e155466350ed999614f46514c958a7e150c64a50eb82aa04ea874c3b508d9439e16a87e50e671f3439950e586260c5c56747c78f9a1f1c328477d8f961df237ac7cf0de9438e336862109fa13ec29983950d6241c42cd504d8ce6138c826859a8dd71f4437550e182be437e0748078a1bb0f7c34050db8e2e1b7a86cc15d21af03ac0d750d58efa1f2c3b747198f961c62869c0e100f1434683f90bc82fb058403c417b82fa007c0bd50cf9fa2198c2e2869aa19b03ac0d6807509211d0e347829b02de3f9c28e87430e9a1e2a865c6950c5a1af2864c691067a1f7a859c6772165431e3e687748edb1e5c3b650c581da01e2861c74d0e8543063de87a4a17f1e442b550bd893614d428d50bb8d2205bc29d851ea1731a5c35050b78352356a82bc5fd20ad1d963f08764a16b19b431086a8a16704cc16c50b1873a166a837c79520dd42be2d8863aa15b0fc421346e38dc6016a39cc78d0e7142ae24d84e4a153186c35447af8f5e1752369c6d30fa9417634783e90c064172853c38b084d1b6e347879520de1e0435486db0c861f4c34d50a58fc21e02837c68f0a3e14742e6906ea13b1a3c3c187d521391abe34686aea14701c403a81a6a143189c3574fed8d2e3fb284fc1a91e791f7e33886ac8f2b1a2c3ef87e30db61b4c3e9878321391b5e36b8794a13b147c28e85c50c8e1a6a84dc1010281426630d86710d51425e3c086db09471e3c2b6429189461294015428d852201bc1465095817211a2355c6290d1a19c41a386aaa1270fe41fb802aa1231a3434d903d211f1a3433686210d55167e2b9859ea11b15dc31783af0b59422e1f89060a1130864109859083eb15dc2bd81f4a10f421c2ea47ab8db61eac2ea50878f62146c3c4c6d70f11421630190838a9e1a34840869b0fa61b6c3c087df0e9542062a783eb0c4e1a3432186470d52123c28d507f8fae1e0a83ec3f507e600aa83dc6a9091f123c3c15079804e05e283bc65f06e3025c1b88109005541d6308825ea0e70a1431d5071a0a21f92837c6490d5141b62bc857b005541ae33785550d5141a63ed87618f7a1d82833c63b20cb1f543eb87b6a0c73f3c3da50618c26405a82fc3e90d1a41763f186d30f061f7c36d87d30d36191c28d505b8c36416634686aaa0af0a1431e50558c1617ca829c5750c12164281fc5750c1a405a81ed03f0fbd1b5634686b10fca1b54399822f053640f41af82d28e5b1cb4828c7cd0f45413e115827f04e51eb63d685d4a09b1e943de8776a0970394149503d8d6240f413950498b8e174c31e8269087d411e2e9843ea08b08bc14d82ec8d531a343545043845e0a0c13950418f0240fe3f087d28e5f1ef4397503d8e5e1ef43f341f3809607ca371c7b30dc540ee1b383b2a07300e410981b303b940de07481aea06b012c10a81f2a06703fc07e865ea0630a7417a502f87a6112c246502d8cba13e2815c4e90cbd40a68148eeb04223be2814c20d041e3c22813c109096e12aa812c03702b201e22d1c5770b4617ca811c1b303b540862ba8579071d407e10a821304bd406680c8f1d078a3caa80ec60b0b81406e6a583bf1a9940661e683c91e2d405e34b82350be54056317901387e217ca808c0fb0239403e07d8159023940361e984490921402e02683d700f1402679f86371e59401e77b86b71df540162bb90038d2a197a800c2c705d13ffe07d82bf02393ff605780b10c26097a7fdc0e3034902be01a80ae8e2f1f4438b4ff784263fda7fcc15d03593fde02581b303ed3fd6795867b1e593fce025821503f13f6e11a826504be0bec04480e501613f5e34986090d41337e346867106921ac2660c3e100f1322e0368518835706ac66f473b8fc21cea5f1cfe50ad1123e36987e289131224038848e964311c42b641ab943206ac0b1816918ce1a5c5f18317164208d417d41ab943206ac1818c66835706ac7eb8cf2835733d450c8be30d2e14e434681ab06463f6c3f186d30f06147428f849907d2330464585250c1e1a925f1c29d06262f8a7f8c29d058d3fbe2ba858e9fdb0be42ef86a49fd71c143e586f88e971a3431383eb0d52192428d46d98db21d2a7f4c3db0d013f9e0b782ec9fcb3f3c3c74fe3826606827f0c38300553f7e0eb8fdd8aea0e2c2ca4fdb8d1a1ab43388c208e7b1f5c39e4fd988e215a27ebc31b14313f5634687810f061b6c36987d30fc61a6c2e186a89fa705bc117851d0c9e0bb20d5c69703560bd23d6c7d70f593f4634784990a353f3e3f087de835708d45908317143106a60d4806d03553f3603680730529) (ReplayFast.packedGroup 6 0x3084605839d0ae61f3c3d3876d213904be6058a63025e14cc2ab86c78d7618c45ff412f981630845a186250ae61a842fa860f0c222fe456b822b181e1a3c24d83e9210d04ae095812f0d8e1b42824cb4314c630a41a58c0b0ab215847ccc3551f3141161f48fd0a04f1a348714fff805a43ea7edc62b20911b561a086d49fa71a5c7ed433f867e3f4a7fec04722953f9e2ba91348fc3005c87447df8ae641323a1c33b0e851f5e34590ce8fa300d47fe458f8aea163a3e7c67321611f362fc905e8e97153c3a547cb8d223f9a3e4c40922791f0e3469136826f010409b47bd8ae643823ddc68d220d1ece34790bc8f63187c82747af867241123d4c68d0fbd1e7e27490268f3305647ff45838ae2160a088c02f0221166e2b9859a838f00c40e341c9806207220e2c03103890dee019837a86f300cc1bc437d80660df2051c02d0145029601680a4813f00b404f40a1805a0282053c02d014d04d60208134822b00bc08a40bf807e02fa061c03f0185030601f80c083df010c0f741f1808607c20f6c04303d9045e017811686ff00cc1bf41cb8062072a089c02f02250e8602283a0873f01141cf43a3808a0e8a356c68d0d5916762b9859c8ebf1f5c3af47978fae1e62372c7e10dc91dce3f0879e8eb31f843b946cd8f661b32392c7b30e491c6e3d9871a8ddf1ecc37746cb8f961b2a3a8c7cb0ea11c8e3e587228e0b1f2c38246fd8f961bf23a6c7cb0eb11c4e3a687128ef31e5c3bc47638f2e1d8a388c7970e211c363cb870c8f1b1ef43d747718f7a1eea398c7cd0e611d563e687708e8b1d143aa475b8e8a1d6a3a7c78d0f511c9e3c687268e3b1e3438e46c98fa21b2238fc7d10e9d1b1e3e786c68dcf1f3c38f46518f921942372c7c30ca117563d885d480b71b9c02d46df8dca016a36ec6df00b51b4636e805a801f1b4400746cd8d9a003a367c6cf001d1b2e365800e8d931b2400747838fc61f5c3c18522a1431a3485042ed8d220bb234dc68b0d351ac634686b08a3f1a3c28f45238d1e148a28dc68f0a351476347851c8a431a3c29045858ae216122c3c5710b0d16262b88588a13701248755089842607ca83ac575211140ee026903aa0d708d483a50318092426a811c62720d5408634b9030a023084c811500f806e403a7cdc037202107de02581f683f7012c0fd43b5809a0ed21dcc04d07710ece02683b2876301341d843b7809a0eda35fc6950d7d1af634a86bc8d771a5435d46c18d2a1b020fcc04b03f1076e01c81da85fb1a5c17e46a38d261a8a05ac035016902c601a80b0837f15ec0df43738af20dca091c0370245047e01b811e823b00dc08e40cb808e032a2d6c5770b5904f6024813c828301240a0413f809204fa064c0470191031602380c4818f011c06340b3806a02ca05bc035016d048601b81208277012409d4125806e04922c8c5750b21164e2ba85928b5715dc2d545a98aee16a22d3c5770b4d16962bb85a483b300e40ec41e1807207820eec03903b9077e01c81de871f00ec1c7438d80760e321c9c03b07250e4601d839085eb1a5c17a42f78d2e0bda17cc69705f10bee34b82fa8b2b15d42ca46a58d261a92350c6930d411a7e349869e9a6300e488e41f5809607d2697c03b20411dd6613877518161e9660a8c0f0f4a0c6456b47a58bea1a2c306861318362fe433083e90d36410485e47759842302c3398b43184e298c6978d3118520d2c2ac908f0fca1f343ba87a50b5e1a24281914d1842302c69887a50b322d0c5318c29069643440378f9aa1a334c45a18a6318520d2c1aa81ad1e291e965a18a6318520d2c8a887a514c5427622083eb181d3e6e0fc91549a632d0c6058c2114c618c41db8bff22a6155c1ce806f1ef63ecc0fc86b91ed209ac7c94d2f98422d0c5318c27229e06e4614834b22a2298c60587a5968630a41a585730ce6423c3f387bd0f4a44ec69781e3116234c460d85bf00f20d547e380dd1e2934c62ff8661212134be1aa8f9a8373302c09f868303721f560d48efa83731a5435d8533184219cc5a186250ae61a2c5318c0f09361f54136859d0f421f5c3c1909d0a3606341f28e931a5e17cc0dc81fa8fab1a5435d8c15181e14cc35e868b168630843ea806f0b8215d43428503069a09f456b856b202e1e441f290d08fab19cc5a186250ae61a2c45880791a6216fc60d85ff0cc21a6c3ed87d50f7a1f5c3d287910b3613742b5515586aa3d9a8a9cb431816308453183b717fe032405e839d1c6d1b1e363800ea2a30d547bb514f8b5e1a0a8a6c4e30936303a698ce0b1a5e34c48a5c0c50122024c2f94b25964a0a0c1428ac2964b2e5413e8b24a2930ed42bc836f0cbd451e6e98e45030639d28a0c65f021645028a2c5eb047608e432f9143894e12a401551418bd617a404c906ca27f009c00f83faa27b1114245513b8c42167289cc65b0cba0a9415185f309fa424c1b683b2a26f189433686b0a26b15ec2f581dd04c144ce1f38471087d3fa628b86849ee33dc41368e429f8f38cc1368f669ea33f1c7a885811f45163e7f4858ea263143c3424ed39e32160476950e980460fe4874512f89421332896c15f035d44ae0aa81530d0944a628984fca24f1a04341816105d1449625d865ea2470fc423451218a2613fa88fced51cba0ac4783511d80c2006c0ee511b9c1a37240c18e02a233)) (q (ReplayFast.packedGroup 6 0x8cc86182910f960a5c802518585de08e411d82912009441e8838c04a3071d343b751819f9e146c8a9c5cd0d51441e09583a70c5e298c60a8c0f22a615841d785a50b5e14cc2db8c1b0cce441c61381b917f241141bb86010f0e1e742c1517f83523c52883c667093217fc34d87d3214a441a8a9c4990a6615748a98c0a873716bc2db839b183545f62d78680a2f715dc1d784a12262143c88e517993420c5c56b91778c221a828b8c5b722e145d63c4851ca2e316942d585d720ea45c40f95173836e07628b8c1b30b2145ae1b383b0a1bf42f423890df0fb9457e31683d507c616922fac4a1099116e609d801f01950e9e09585630abe18b42fa83a70b7216922fac5630bea157a870c21903e517d609586950aee45ac8b38c270d021a142d785b7183617d460284a10cbe44741d6915e8beb14cc87087870f3a17d4350516f8fba1a6a8b6c15905d145ae095862d0d2a15dc27785a50b5a16ec81581bb03e5457e097838f099a05648a8d033057604722fac6670be9447632f84fd020608fa610d07f0a35163e33190bc8257298c60a822d0b1e04ac03a8071034e3cf2457c3790e8a016a2c7cc210b1e309c0958c1500ea04fc605853300ee01c44588c0f115e301428a915e984314cc0958c2122a215746148c0f216a1f8c83f88b114c622cc88e51518256163c61388b11166301428886810b7a306c33385af0a66158c87087870f3a1a842fac5f50c1e160c1bb8bf88b1f04ac03a858f181604fc8a88c050a2a01dc03a80711162457e88a900b035a3c967998f2509ba3a2a8a8cc150b1e4544605458f8a6604ac61088b111663014331858f0d361f4c8528fcf21c242d4614458f8bea17fc60d85bd0b1d22ce288807700ea01c4250911520160f7445943898c160e247f7515d8f8a1f8a328c7890ca145663048fee915f126c2828fd70d42306c307866717f20ddc4574ff5811e0312459c4cd09fa03e409d4621820208fe0a9813a8257298c60a822d0c4204ac459823f18511eb611285c08c4304ac5318ff5185214cc11fcc0f184242d43f586d90fc6188434682db0ae60cdc1b09167184e1a842fa860f0c222fe456b83e9047e1eb27facc0f1fea302c60a812b0abe45ac613915900e60b9c8ae9126a2b330547fa8c0b0abe45ac613812b22be456428c516b8c621af4191849b0a6604ac53187a5069a0c6456b8235220e0b6c3c590a50db21e3c1b0856b04f60c54281825f173e1a0410e81d70b8142fe28290be9feb04ac60a9167184e15745ff916b180a143c097868109122fe42d7847103523fd28b5cc150a6615745ff9167184e4384852878f0ada11c40dc8bf8a2d3179c17c5167863626828b2c22105d1458e27190c70f0945860ac811ca2bf04ac340822522bb3f5c2e0515b854e00840bb51598c621af433f834d22b22e7c893821d044241ac1888ad6a2b31a4c14e86a30d4212d48abc5d90cbd455604780caa29b40cc08e43998c020e62457c8af20893fa60eb82c09f2f3a7426e8f96825745346058a63182a08b40958fe9181e301424d91538a0a268489bc167226d4546607850514c608b485fd0bf0faf41fc36987d6a29f1b2437b514d8256452e2898684a14f182c853513d811e031a89dc3e90f6544de84e851ca26b14142b5511d980a1264883d0490a3942f6301869a8fbf182c1c58fee8257298c09590bd17fe441c3ef8c28a20f14cc0f250bda17a298a116c5330a8e151411650fb8c06433c868d0410d353e6607080c88373183c350412f8c1e149434f412b82562d0c53190d1025e07947cc412f94c604ac8688c1508de2d0c61081b9184e04bc2ae86851852140c1a58be30f85437e36b85688373298c09590d1182a11bc5a18c2121be06e4614834b0f8643ae3f490e98dae15b20dccc0b0256113c45a88b10d0616bc3d281b901da088c03c50dfa26215746028c29181e198c1a5866d1faa42442e28fd0a1a32d0c2488bff01d6038487150cf893616761f4851a8257298c2ce812b0a661aec3188bff217b15446074f718a4a0e42459cb4314c61aec3188bff017a390c85e80c8825704ac2ce8b4314c644c46028683219e1704843806f043222cc35d8f830c6203247b848b3968622cc53150cf8d0644c46028b43116a22c42df807903f2433c86f80df21a215745ff90e3817a3882867d0cf116715748708bff017a0ccc45950e18aba2ffc8888c0ea1a31aec7218631017a2ffa867cf831ee242f606e8f3ca163444484ed0a50f1e15aa843c2230b81413e1f5851a91671e2c3898c0f1342059c0d148af89661d543c2459d94c630a42ce87df8aa6303a3d3c10102751dd60b386c787d2147a2eac4ff09f212a409d459d98422d0c5318c2906961f0c3f486d70d0a140c2b58c148737199c1ccc3770b0504ae095812f184d08c611782ec8257302c531812b0a6615642ab822d8d8e30a20f2c6310d7504ae34587751842302c3398b430c4a15cc45a88af116622c4531904f0f4e2ffc31886830b5e088c6078c1500f2126c06680df0d0a140c3ef839507320e6c23383e507e21ecc5fc87870f0a1e2430190c1218e17542ce90ab046208b40f2812a8f4f308431280bd229e1e9a3b4c769218e138a82fc0df0191413e2b08b4314c63e66614834b1f3141260b389a088cb17942324775916a1dd4097c12f209141361b383b48f4f) (ReplayFast.packedGroup 6 0x222c6278525116612245b184711d6a0bc47864c4f837214a2605c66f0d5909de0f1827697e7040409e42ed99262fcc6758c0b18da05bc19490bb0a3a174c2e683eb0c92193c24d82ed19563354861855d0fd61ac467c4c0b97e6302c67c83370d8a158c2b08697204e14aa605cbf3192614ac8e98c0a8eb314140998677215615ac3ac878e9817147460591ee97e7324c5f991d117e6324c8e091d50a3e126c1f58305189d46ce2e6851a97e704ac8f28bf30ce20d242b186c5237e058c0b391b30bce0d5417c51b3863206a429689551ab6422a649c78923fe324c90591b318da0ca436286b7241d484e16e829905a946ce095832f0f1247fc649920b0d8a1e2c3898a1f02ce068409991b319a94846199822b235d482e3c491ff19261b1435b920b02560cbc907c1a9238248360bd8eaea4171e248ff91e4a40f1fa43ee86af0d5a170c321869a9927481c67c8c9323ca33e2903d207187f47049044c37987e11c461b5209835205ec75f52078f0a431c39987872182481c2af8631025647941978cd5093604cc33b84e709ca0e542818b950d0a1a0416d85af05ae444c0f185ad19e5481e8d9816723ca287a8d9c55d236548161a686bca36704ac8f28cab23662e52901c50322f9173e3c5878921861fa42e7520180da047a8ffc7e923fb47d409551c78d1e27ac8e38988a3f7147428d816707d227228fccc8f0eea28828ecccc3093247628bdc62f075e169288ec4a122f6143c8988681223a47de1eb87aca3eb0d243d451d1a38241bc649ca21061e31ba325cc9323a2059c24c89ea8b9f0d0c35786ad0b9e192c17651f3869647c631486ae845b08b435051efa36e147c29283eb195532b66498cad0a3918162ff8605163547b60b391eb893214728f4c3770b11479e0eb82c6a3cb2fcc18d8a20a36f46dc28f855d236946a610d82929927147428f849907d6324a871cca523662e2a5f9c12b21c61acc35b852b0a5a0cbc0d486972352058c0b38823104e351c8f28bf305f9479614e8315131146a68f281a90f161c4c8f3855f07e20c646a381a120c246a28f3c55d23d20c6c8d989daa1c704ac296832f0352479c0b38f151ab61ae44b7831912aa41841f883f513b6032c87151e7a3ce479628f83eb0a3a126c8f251e7a3ce47a618d896ea3cf1e2c38981a1026646cc8f2d1e50aba0c6c4ed51e5863627da459c4a1116644c4287865f200a1a042ba87aca3c71a6c81e86aca3c309942108594a3bf451417d51dd8c163fba8edc5d10a35476628e81671441475e043802aa3ab470428e51d382ce287a8e8c51b0a3a0fac0b389daa39f053c09d51c9853a0bea813c50f0942244489888b30d0245ec2d7902719e5471e24c8671053219ac8e391c90a3547360eb8590a39707ac13950278f5a15cc813857509ee44728e4c5cd0ba2457466f51c78ce21e143c487c70fd2172466f51c5a0e2444a86ac48521aa14328e1c29d05ed47060b78167136d46fe3ca86aca37b01ac45951bb84760be28dcc5af0b4d46de28f851d07d2126c63c51b587d60fa463951b3868a3012627cc4f187d0cee19d829b02de0bb42e990baa363075c2ca51af817a18ac13a51ad828240c408182f6a3571b943e951a982662c1a8cdc1eb1ecd464e05e862b226532b62ae8caca30f17c41314cad89361264656518587d602f4315843e989f1574627516782aa04fa60ac34506762d5a605c49b0aba3352602c3eb017a147c0d18bf98e261e2a5cfc0e308552b5e1f8855e94c7085c0fc48b580de22c603981a6845b175c35e412b94c604ac60a853b181d04ae095919303523cd2095cc0f22ce30143499193025622d44588a630d3a149460a8bf9134206a41f481671aaa3aec28f817b062e0c4c3c490a515ae2e7c3f4878f046a408414e856d06463f4c23881cd17fe41dc614822d0d5a19bc60550778d6a41dc80b504980e206b2602cc05230a30a460a8a63181e126419b919b2092302c28e91870f122ffc3f490a0a34f128426551a580da124a8d1c29d0585459e8b38c26a343054409d519f8df61b728cec1d70c1a16528cdc66f0a0a3f963568fe50ad5466611a82f4a32f0a7432f51958f121fa435651938a6646142b08563230f303c8c3822d982a2fe4531822d180a12841f48c290a1e0cdc824851f0f161e2438987e9034242d409381ab23170ebc27e422d985241143c387890f3a1fa485a81ab075e18bc11685a4a30f303c5319187180a462c61391918c1e463e29286a4a3173054824918aa31b1f8c369869aa31730a483787950f1242d43ee81ab0f96306c8c4c5ff0cc21a6a8c3c3f11852305424c9049066e14743c58789214a1c4c3f4878f034642d4357856d017206ac30b846f075e119a8c2c12b22ce1b0c61351798122032a8a9c2352041441e17e909f84723f5611d82909a7b022c0574bf3847208ec148865e874f073412f439b89320e9a116c5b70736180460d412b94c63054116812b213d1f2e2db87de8f4b18b435d43a78cc61f5c7ea851b0fc6454a095d10702560e9c5318c0f0f4a1584250812b075e298c8bd850f22621a5c27e8bf302a605bc09d81011a791e963d29179184d1e962ae8c0b0936432c29987cb0aba302c34a862f0a6615dc3d285f308aa0fc42d28bf90b6e43ec3308c1a8f970c8c45a88b1045246145f9816f061a147456b878b046e))) (q (q (ReplayFast.packedGroup 6 0x122279fc07100ee0a4c77d4ed981da124a0f8c1a91db207c2774c0e709213b6677d80e50526088c11086828def488c24941f1835207c42408efb1e5a079491441f183521b9c3ea81f11bde1bdc710428180e60a02005c135001607b237bc07d1db2030437b86eb014608f41464ed9832a066c75f90311d1507c60d48def01be0a4c11082150436088c0fe828d047a06a479f8ed91dd23c2c0f886ed014601ec06241f18e321c8c0d881f09f970a4c11082230d112da61108292956f0f5c1db487b8c62448a43cc5d70bca10b243bc8770a6a14f45b4487796ee14dc5b346e7835243340f290dd0dce21da43ac6371f951b9e039828505120a1c1418f2d1e7a3ce4804847508fe159c1128219043e21d443c8f331e163ba476c81b124621b7436887170dce071416e81ec90ef4374866828303ca2adc7968f3d201211d42b3887710f63ccc1f1867f229601e255bd0dd219a0a1414186bb0bca179c2eb81e50f4a01c413d8f2d201211d423c85c1156e2d74056842b0b1a098286ed0cd050a0a2414181e509120ff479e90dd092203840738e211bde01f405186e90dea02fc2a291b6a46701dc0378490a1bb0f8486e50cd83ca48cc91490cca4671f549198481246d48ce3ea9239246611e491b523988ea48de4588f2ca4671f5491988b11e7148ce4588f3d1e5a22c4146823d08fe159c79992330526039406f8def1c4201f405186e90dea03040ca819b1d7e3a2c91ac101213548ce03981fd0442088c10d82151e163cfc76c8ee9006206c402192310dba1b4438b86e703e3071c0e285b105ba07c2918c149028a398474580f9232522c607488b1052548be071912ca45b130c915d033023d419e2fc9066a19b433477d522981da124403b8292a44f17742f8825ea44b18443525223881610742f95221841200c402081450dc5487e25b865ea43b1134063521b8b1a0e4290cc1070cbd485e0798112a42b06dc0ee5213857a0472378c6ed0145015e02b805500b2071438e87010de2483e0888005013d47ee02b8055000e002c8fd520b8c1616428ffc4d30a3147f607d811ea3f7027c16a8112a3f3038424651ef81ea060c08951e9811202c28f2c09502f147660f887158dce1c528eac71d0e01474e16781b103e1474603e80c10142471e37586f6a38318342f982530b2146de03e80c2a327130c08f5157810e036c063513984360772833d0670d3511ee849847aa23b08740ed50e38a7246fa567c301159d4356255865ea187034477850ab810a0302838c0d31c253996017803300623992826d14309f51ef6336908f20e21ef2813c65d09f534be1e8904c997706c40e24cad84aa076a637c2ff06220c4c4a14c3f86320c1418a8ac6980b43ac3574bd3853a2c3e1aa82f6922f1a5c14e82fb0bd6197a48ac15b0249244e11a82f891ff0a9417d48b381c602da412c151027d1c0e06e80c88ddf1bec381447b8c5e17ca094c129140611ec2b0890111fe1a5c1aa86ee90470dcc0154821811205e23bfc08f02f11d660c68e168c970a7435085df05f511ee094847b035204ac197864b199204cc3ac86b7235a39fa3acca03062e1a843088b0e8c97280c48088ff0d2e192c35b86ef96c60a741898bd28c97157465081a919b2313c292875918fd142e19788b2890b04cc73f447b8252338418d8a0288ef0be42f386bc85db18048f442df813e0b5637786fe825304a416a82df066e0ca463742df86a2483a16ac2d505d90b5e181831715bd0b563618129187d0a06036829282530b5c2b184330ac2134c1768693050212b4292812923f647e4324864f066e1ab43f287e90fd61ccc38886d70db20b7c0b18167141a209c4118821104a27242b6856b23be11dc23d829d0256262416e90ff06c20b541008147074b1b8c32542df8a3e068c0d083e9190615b42b583cb01a6051c86a412985ae1e243f4812902ce47f45104129825642943c787890fd21e2c38982d70ac2301417685630d3a0a0428784a10a4a12b40d484d30d260cbc8fa81a1122a2464489891719da28846478127025215b42b5831709fa11dc23d850d164e115422d83af074a1dfc11a85f31a5e44e437182fb099a3f4c16f87991a890a0621986930a520ff414091d9066e04ac26991f50fd21c4436b848502c6059c8e3882710460a748ef44858a3a068c0d08499025232ec2b6856b0796034c86a4281a14a1e3c3c487e90f161b64389843302560cbc8fa8913122e33b45108cc30ada15ac0b383cb0a16068c06984850ede1b8416f836105022e5a649d1570d41301616b85630ac20bb43498fd7189e1a842ec911c979304245dac4ab004605e2459c1330cee484a325c77f0a190b5e17686c305da0b5c4598167141a06a43258525139244ec4fb855d13b61d6624484711e59192e17682d71166059c506812b0c9627ac2ae875913ed22ce8db852519590b5e459816702560bb43618785218e1ccc3c390c1065e2ed42ae863113ee126c099867709ce13941ca85030d0a1a044b782db0b5e0b5c88981e30b5a28625daca0d0f0e1dac17689db12de464c0dc89c8916722cc3c54b63a28a0bd2459c71302560cbc17681a1026622cc2ae89f716c61adc18983171792454c5834b6393ee0c5c8bb8b0691670bb42af86c3025606a4197869316c6238c4ed8c4f11660a741898bb496c704ac8718693180a) (ReplayFast.packedGroup 6 0x440e94d815d22054a9e073848aa54b08740ee52a388364a860738492a1df1a9c64e90eea53f15d42bb87aca53b351469f82b11a1d36de2ba85770b8134ae6d08db709ba34aa94dcfe71ff14a660b38c52a52f0894174529581f64a4e044906ca52315d42bb928f80ea01cc2e04fe780de03a40718fe6a51b130c48a528b87d6147a944c0ed09214a1e2a5853918953126624853f18a5460e1e58567086a0e7c8c18482a50b40e493c92838c1a3fba940c0f9023949fe1b3839089eb13d432f527d842e07da93dc0f9029e04f293cc1b303b149de0ee9039043e169a93ac2a304720bd2870c5ad21c21692938c595043e3fba5aec47908ea2d72937c61304c9493e0ad8f9aa20f0394076842a973f03ac5cf50bf81ba3fd285cc0e92259410624d852292e319c482c4967843a07824b0c4cd0842132a3fac4a10cbd1b6e36d896e8f9f126c4ae46e58ae61f3a36dc9690db6247c29d896a8db725ac37284950db625cc8d887f512c6187423a896112e21b0c8bb893d0bfa0a1431e87b720fe413a4b0c5f912bb1a6c820904e8feb25ac37286db12e625744b881a90fea259c250855d0a563cd23fac6e5092a46c42fc869b0fa6429428e81630db625cc31886590cba1fd43fb90fb12c20fc4830893d051a0a1485f9007220e25924aec6db12e61b0c8bb893d051a06a4927495b8ee241ca372d26f12e217e485c896712d249c42e8896b09361a3c8d885350d361f4c852851d02c6245c4ad895d053219dc3725271a4de25c42fc89692172259c24d91b112d614d434d90410a3549be34b926f22ee24f414682851b12197c14e831112b549be36d86c312e542e636d8973236249bc299855d12d6258c938927312e21b0c36d89730d7a175c85c527388ea43a62fc869b21d21f72938c96b12c611d436d89730d6e1ae40d48d5b1e5a12249148efb050a24f483084091e7149be36d897324de07c44b5526f923e25a436d89730d2e1b0c4b581a912e214ec6aa8315232e256a1aecef11e1a0d74780526d872a11bc231526b82a604fa930c1a91e5149361d784f8a20b19bc88246db8db625aa925c60d04c5492623785af0c711b6e926861b24921aa43f186d30db625c43f387710ec249844b084790bf618f413d8285127a184411a82630136492c20252618c36492435487e320fe1b4c36d89710fca1a348d887f50fee1a5c307918f12ca25a424c851b0a3a17440b187c7052e498428291df12cd40562bb9014a4d306a474552679f9e42d2932c29d0581498e1989058a4c31fa436b896b0ad649244b5525f8a7615aa839c5fd20e549763ce8786a4b7087c0f05259a2c21a128d8d1b112d5495e1ee838ea4ab16dc34352518ed610f28d8d1b112e2198c330866512ca25b44ad896924aa2584928853b123d49567ef8319127949468d889710cc219944ad896912de17e44b686470b3a0fa423c87870ec2100418c8375233a24f2927c2851df546c68d88973249e175c308893d12de1b0c35e86bb0a660a3414281a9200d493e8d889730d861a823b1c7630f7d46c68d886430c8e25a429c859d0f121fa4854896ea4970fa44b452438c3617ec23c8638a36346c43f1864312de186c92551b192c241fc8d88965249e25a28d8d07f12c2190c32386630cce19ac4b8896d12b6183c4b4853924a2146c8d88fef0b8a173449e896f0b5e490c354525192c2198c4b8860f20fe191c29c851b0a3a17142e686a50842058c4b0866312e2183c335895b0cce25b435386430d5225bc3f3877124a224f41808bd312bd49460eb859104ce16bc13d863aa49f1b4c29c864724a225c492792538c1e1a92928c6db12dd493e28d852507d22582925c6a9249314e44b44fd58cba448c7ea82fa9fbf184c7ef524586923f8a921c285248349443f34b35853a3fc41608159023d2cce3cb87b69657057c86b46db8db642f4332831b2486492c4ad4ab58c3614e43e686a89047131c16446db904617e4673924110461b6c4b4830f16a121ae1338263039a08dc01546db904617e430d85390db61a6c330866510d62d240b4896090d721ac595838b248a0c3c1908ab496572d541868ac090d721ac599838b16552cce30991b116572d540b4896c90d72ca40b4895a904717e430d9249249e1a6c32186610cca2ccc595886b10d21f2c1c587df0c1616fc59a8595165e16bc29c90830db61aa459681630fce0fc489190c10ee207642cd8639046a40fc1ca846f05f648c432e82a50156208a928c7710c75493e18d924aa49b19c44ae524b853a0c644ae893d0ce20cc411a82fb02c6438c4b452498bf2339c18d8964a48f418c354524592b625b4922860b236149164af830d1279490e182895ea4830c145a651cd8c1a4732673c6630d3506ae0d58ce6a09b122424980e108d904e6012801f0272413291fc2b1038948f60a9923b827a48e608281030cbd48de04380db018948c62eb85e5085510c62d685c0885310c42ee8428a297109420885f2a2470a8c11c82faa1bb1c743a950cd8b3207ba809c60d0b213dee1c8838d0c16404a79fc5df0be210b2235c3e109251196232846a90ef18b436041f1835207c479e474586f21b9e3a286f283e31b9c0f8828303ca21da0f8c1a91e7e07c421986e70f4a0edc866849101da03847bd843b1c5943360f8847503523cb20f8c1a903e20ff423c8f2d03ca)) (q (ReplayFast.packedGroup 6 0x39c20d91e8a6c3175c2f3825e9983088c6604095812e02542f9535f81d6124a9aec5a108960eca96dc0e725b54d6e14f802aa11306cc84451f988a247e29acc60307d210028cbc697232d4d5e14f82a121254d5606f8ffca6a70f9c2005351850618ea998c3d3076542ae85580f726614d3e30f8274a69b182435252458bbe1a9266fd2450e261fac66f5345a68a109a9a5c7db0f3a16229a4c5790aea0e429a3c0e31f6f02240574fad815608dc04c4e3d9c7a3edc21b8faca68b184c0578428822703cc08952178286485a384c2e30e1204d29a1c3b1260e0ed29a0c07d26813f763058fdca683033c050533f84a617ca006c00d038d4cf60d881eca677488c058533980660f14371533787aa01e299ac0dd00254b6e20b80b0a433039c96d42678212486212ec25d0bbe099a999c44d09214cc67f58134a65f007c057532383064c8a996c3dd07214cae1eb83b4a653076494181dc8917105c245532787b61462992c0d707fe0282991c07f01414c862ae929aa63f0efc1cf531d844a01e2979c15f01ba06b2384c7390e11044e0a1811325e54c6e2ee846ca63301f406780c0a62f0f541d85315810e036c0585313843e402a988c0f90279212e426884b00f13f9e07d8fe68027004c00c80788023004400b8078a61f0ae432f520f8dd6483a986d23923050da61b4838ea61701141b288aea6130ae40ee53078c5e169a046c08b011a17ca982c4f125d14c0e1ef815509e21462980c58d071d4bfe0698e14a4370f7490d5279842649e2855c18d21554bc601792f0861326cc4c2830914294bf61b2859907414be620c92b2a5df01f41ff80a2a5d305545f952e381b602ba96bc44708a617ca959c3df09254ac61de8365073e0de438f8756a53718c436052938aba079222bc45708be17ca920c0f5056204428c9c2490145460e0aa84f1027907160d887270e3a0712878c1b100861b7436f87170e4e07160e2827d03d93fde1db83b900e2008c0634fe782b6464a645c07119153f4e01080c4839307fc0d881c89ac7128428784cc82271bbc0894cc181da330268ac9250682247a688c25f04ca03940584c75811e41b25f0d29b14112f6696892928de317ac3784bab80ba0a4a44dcd111ac60acc68a407b8c2217ac32d807b11364b5c97182c2913717ac9778fe68de30994975826280f718442f586a50cb615d42bc807b04be099469f80e5077635643788d4908424b548f48d0f058e34cc159818525611bc603d86110bd6097c13280e507761a945b48d59079234fc2c0820b006217ac13292ef0cb615d411e8d4505821a1c156928d130a2f8444d8bd90396343c181871702922eac36e8fd309021bc21ddc223052501ee30886a100f609546a183bb1ab219ec7fb43bb8776352403d82551a86184435085eb25de1a9463a8ff786be351263bc6371a9931d61e4820f006615dc952867d25fe0aa415f8d4f1fee343c25880a51a8206140218d3301124be408a86ff0dc6033406c80b10de3106c6a643bb80f609546a186110d421b0c35285750aee15e47b883dd07b20f446ac8d4d1a963fdc31b8d410b3206aa03dc6110d421a942f585750aee15e411e826319fa4bac10d930100f60afc33d867d1a1e35646a78ff703120f3c6a080a51a923dc41ec83d11a9a43c46a58599141611e450c40a58cb20dd425884cd256501ee30885eb04c609ec67e86a10d864bbc35285e90cb2196c2ba8577047a0b0c6a280a51a9e1a1c2d7908722060f5c1ee83e10776352c6a48d4d08560d941ff80d7230631d468d92e501f212b4836837900f61d443784c75824e137427e8c7718fa31d463c8619248242d2052c5750af219e497484c302b635646a492e5023e0f241088d1b01f60104699818700fe4bf437692fb014a35341fe92d8a5fb00b497e86e0a603196c97f82c31a8a05140a68d1b1a9e130c97252ff857e19f4687814b1a9d4bf60668292a5f70ffc06b80a6a5f303c4079906d0092346a97bc2af0292044297ac14325e703cc09a52d987be3b6287ed2d921fa359a978c6e30dfe044a977c039006a0992973c5eb0cb615d42bd826304be4a5497352ed80fe027a975c5750af644e2974c3db1ee33dc41c752e785860772972c14f01f2047a971d2df02ae40dc13152e182ae06ba688c2af055a344296fc1571ff54b766a2835f1a854b6e20d80b0a5b3082c1028d5ea1b706c486d50f19ab233f46878d4d1a82353c016818901ae029c0218205029643c2907c6fb241d4b5e0ae81af01d2038c13152d5898e10841c952d381be0a4a968c01700ba02c2967c2bf25493426021803f1a1113be1ea84ee9b5b353c6aa85671a9936166d686371b09460e26b9182a59b03ec0915281829e4a02920c5f724814a962ba857b25494b2e2c08d48a59301140208d24a58f007c08e52c58cb215dc2bc84fd09f611241d952c38aea15ec10f81dca583087c13052bf9a9212c46a752bd8a6a126c28e52bb8aea15e426083908e9f1d3c36f44ef8aee15e427783b48ff31fe43fd8078a573104c1ec838ea56f0b3c68d5295806e4a5295ac15902494ace2ba857713d627a42d889e6a56315d42bb8989130e16c44c252afa53a25f2954c3d901ce105c24951038aea15dc03180610b813f9e8818fe725524ab60d792aba5221a1a6c7cd630b02363a954cfe722594a6e50585b11419) (ReplayFast.packedGroup 6 0x123c882544d8c3644128edc68f0d521f948ed87e2a89709fc31d47858f8e1e1428d4c0f87d6303aa24c6bd0d7e18c42af54478bce098a54ac54b152951168689110a88717dc3c65433836e197aa18d4332862318a8e5c22b04fa472aa1ec285287951061d7862f21c150ee19a9438962f50ec58b521184fa484258bcb170636253a83dd07b2089173e0b785530b9e1472663c559198d50fea148b15287b09f45c5543b86320c5c50751db8f8e41fc8ed51958a9646543dd54398c524162a1bd189141150c6a19833714e132a6a188ca90ab6154c64f4ca999ba15446545435a86a2f741888b16a86b0c5418c8acaa8670cac1948aa6a8632a9c54d854f150d028e03e80cf014550be1eb84fea85b0c544c1542b87e210aaa14c28505062afa9f3c09527cd37560c48dd4a7734ee487054278a7644da84ed09d23d54e969a693a4a84b0c0ca11c301129d4e96912829d0d4a177c9d245a58c5a16929e0c283278150862378464a83f1dc43c9541d8506187c31e541b807600e42ca5419865e0d82a0bc5372221505618a831b1319504e04680b4a82305bc0b28a069823182c215437b8b020dea5c3cc11065a2e1aa07c1831bd1162e2c58614a81b0d548a94483879a120aa05cb1f0b622c8a607c62b0f191c96025804d0b5907b60f687250e0d2cde1968c0e946f28dc13e8a40959b2cdc13e8acca8130fa420251af866646ba13bc62d10ee169c1918276a80f0c6c4da5405a066048a880c02700524402599c47326a51d8e3b184008733199c2fd8b33073118d61bb86670ae20fa42fd879d0ec21e341cc86350801500e2588f2ea80315cc311878c870700a41c193aca7f718749fd53ff811205fa9fec01f023d4fee2398638a7f305a455051b98e5e1dc4139863b03c646e2367c71d0d9d4e4e14f9392a7ef18b42d353f59e76387c0cd8e88a72708cc9c953f388d24fc62ee85f104c94fbe01c803504b94fb60b2816f14094fae181830112ad32262fd85f719114fa61f8842ca7c74f8c53b832714854f9e1338180a7cb29dc1808a38a7c70ca41998b58a7c302f42a881a2a7bf3bdc75581911cf54f76110828aa7b72ab41418a42a7b3386c742819b1e694f5e7838e7d033638529eacead1e0e064473e53d1a7a206249e9ce451cba066c70153d19bd637240cd8dd2a79f05648fe53cd8626295a9e5c1851d59472611a91c8a7930c5c51c4423881e108c2f9525d8cce0ddc92e852189320fa429053c7811a02c29e2cd1101120992599cb330c75497692e8588a787039405b53a5a74a0bea9ddc3db0721491692282fa95a34eec18b831315a14f0630f863aa77f16dc2d35079804641e29deceab030e376a9ddc98d062225629d8c1671d712e5e5cb93b1164d04860ad8120a77301341d6802a8ee71dcc3da53b7821e39329dac22305292e5e142827d172d4ece0768294a7630a0c562502da05a426c2804a45948a0cb45334b45968a0cb41978a42968b29941998b44a75f1a3c24c87c49fc3182c7f7859103a23f829d6c59524e207622cfd0c10b3d4eae1988970a7530cdc2a986aca74f0cdc2a986ae9843441424d854b18421f8a9d2d38922394e8e04480b4a74341cc3d5c7ab0f69447614e93a101f63fc488e82c2a7430a7459a81db00e6087408f82c2a73f025c0bc539d8e5e1cd21d3c233074d1cb631282830e59053e935813f029e0b0a9cdc5ff0cc21612943c61f250d4e66309842ea72f00ac0269384a72b00a41b79384a72707340df53918aa6059c837538fa712448a396c1eb0e5a4d429c6c31306222522857c283215d4e2e31285b1250d4e26010802502f14e1e01082331a214d462d89112814b140c05246f781ce1bda985c5770cbd11ee2bb847aa3bf1a5c8ef4b638d2e2d8a8c6c5f92319478630591e0838b08240e252e7877a4c2a384c1450e112eae0308baaa383176497351498aea47028a2c69722891d4602691488dab18a436a433f8d220cfa053c3c5014d0f3e1e78750a50f17e49a850ab831a42aa66fc55919bd31269438c488273019c09c51cf81f2473a939c54524e54e1631690e092e3186c4b841178292045a920c1492481464e06a9192a5fb0f2497e52ef81a64bba5ecc03517b1474606791d0a19b0814866523f841248fa094c53302514e0e0729378a6bb0f5c9ae4fad87ea3eb2984c21d26114c061ee9300997707fc65d46f18bb21bc2372c6230dc946de06791b6995b086c65650c381a6430a838c0d920e118162fc8604826f050c09b5381842a07da3d7c6910f5d1e7e1b5879e8f3300dc3cc495f8db6257a971c08725c549fe1e8927ea5770f6c95d516b87a245aa81dc3d12075404601c9010a31b46344b8535b85424d6a9bfc30313c946162a89184a6fb153c28f537b891e1ac20bec22102f94de610d82550529482e0ac922a871b0e349058390a1bb039c05b437f8792160405880af07fa08f41bf90dd26e11b9e1e98449076d029e06b83ff06fe1b9c05344bf897e197a9bbc041028e1b829bacfef03b54dce03b807105294dc61028581038f06c40e3536f80ee01c4149405980b2014c05386e706f54db600480c2a6d70384228913c8ea308440a686e086f3047c092801f0026074c057400380661d44370800306f14da60728fb6a6cf037c7fa51fb8bce17c42364057a3f6015a08bc2b1022d4d960368490a6c7)))) (q (q (q (ReplayFast.packedGroup 6 0x15a28d9c3eb009a01243c8907f209e1ecc24a8501118142c62d4804d008e140c8588465117614dc2388870a1630ff462ac05d00c6124a438c8bf292116a628188c5216222ec43888d1118616a445c8533117e1e442b48479119922fe83f86d30b3a191c85e45a98a66013402383f1119a17e462a846708de15a43c987910ee241fc36987d70d3622fc32391b30b51315629986310c5e31522d4c8cd009a012c023846708de18e42d787df0b52536c4645267a4ce26d2438c8c3119a2314299850329ca2304a73806300be146446094e1119223342fb88c5009a012c09786c30cf2234c2d594b9136a1f9c2d88771278221c2a72c8c529c7140c41a850f29c622faa70c8cd118a14cc28194e129ca143c29288c11186539e45c84790f0244eaa72c8c50a0622fc461883529c71264a138802a9c318244628533009a012c281869f0cf21b0c2d58c5591a626d43368c55106942c646285330a0642c428788c129be15a43c8907f2736230aa6fc4751199537636991888e772314026804b1182408c33c87e70b5623343b889b50bee1cea858c8c50a66140c45f90b11185536e2d889b4a9b318b439254d787aa0f7c23153879e761664790531380724c4a8a7d14f0a7e152c66c514f999a14e466450ff8ce20cc487f41cf8c1a073c9c348e58092013428048e391ca238c01540c1a29e0302a6ac5671e194e760d48e7e891b135c26e8ea888870f4c817848d088617ca99bc04d266d40361b9900d084d39be1f8838128a537e66fc81891cdd09e6859939d04f14db602d86e10eb61be49b683a0a37703147fa91baa9a70f4c1da54d186be09caa67c5510a3d510e2b89442a99b039c23554098c0650224b8c33d12e1532e84481f3042e0b02a64c21f03b54df61f5937c91ff048c96688fea3cf19c42a991be9fd3472414e91e71fd23f7c9e754c7811200aa638d48b13760c6c63850ed993a43b2a61c2c124160b1a512c2851449407e80f81f8a3b306c48ec8cbaa98314eca55cf11280f3ce435b8f34a7c33ce435b853b1e692b165628adb22262c8a9bdc3d70765481e312859aa3e717c42134ca38a8a328a8f8c34721912cfe1988335167d460618d89e2a26f42948c047bba82e123c3dd506f866e0cc44914a5f866e0cc452f506986960d1c491495b92b61f9a7f2c3310f513f4619a91f0848b174c1224ce79fa21e249034c6b8a763aea259c497096531a63f391f298cf153c85044b38a0a12ca39bc71b0e6d167e2cf84e6987b17dc1bb8c3d0b1d1f1e33887c698bb186c3574c47a0de42f261ed069166530d623a941c8e7716c4a47433fa14a1cec19f4bf18bf2339a539c54718a91eee313854f0d511d3e2a5937b0f75101e19993e0848b091420345b58e9e16d24dacc5d187a31aca618a7317e229cc4da8c35188e1f8c83f94c098ab0cdc7f24c3d987a3152626c4891e5930f661e8c4d186a311c62e8505092e530c89b8a72987b317462a8c69187a530c61a8c47282e42943c7940718ce15b2a03d407295531a6a038c69298b1b0c9495137a26e26d2a61ca7318ba14ec62a4c67a52630f423a8c66a98331548f6c53b23d947d6318846297e347d45f854bf88c652f61ea83b4a8e7150489a4c35986a3152871d4730ad1436e1ba84c8a1a3180c324864321a21672356c7910f1e41fc7e794690c921ab261acc6721c630d462e847907d229cc29d856d0f2241fc86d851ea2df143c2af50e394e626d40b3817b03523ae4292831b18d10b5616a9216a0df4194a0e47958f2a41bc87186af0f12190c2e1916e8303023c0c054bb82ce3aea98ec3e1263952e629f866f215152de2a490faa96b11d42b6439b8a720e6aa59c2990cd61f12931c67124c552c62609230a95f128428784faa95b191c34d54ab8d8631a2a54c5390a3e123c3d450db82ce26d2220c76b08811c8e19b89ba8e0b07fc86d400b8e0a1c8c00554a780fa02faa52d2390275528e1ed803b008e037c0be42fd854a0bf2a50c0e50529527e1898a22a93b02d49d1823b05f51c2e00f806d02391b36347913b093619420bac6cd0e1605d29cdc49b0a92413a3cdd39b0f364622a4dc30329330c044ac549781e64bc21bdc3c906f50e0e3058382a7d70c149f5413980be04e2176c66705d932262fc8c88a61306dc98450778d2e41da878c03121e152562eb86ba94830d3435f433986722902a49c609283552463c88568a91f187423a8638a91b186431c515986ea16bc8ac548b86060c1451154898f361a6a840d081139d521e11981f2a90b0c0c17f898aa9070d9c1c754818dfa485aa3fc4750c7951f623c85fb0c7951ee30d8638991b11d46464b218a862c82a3cc53923c51b3e01886cf03910b66021804105b151c626484cb070e51c22c4c3750b1151de2f2842e9047075c411919c8f8f0a6c348853909321f1aa3ac165153951ce28184c8a8e3046c03c546f86ea133aa36d03b099951ae8cf8114a8d314e42ce4fd98a863f62a33c3af0a0151962a184750ad1093e12782570be5518e1ca843ca49708d492554618a524e92a2fc37526a551760b48a9aa8b70a748ef545982060502a2ac5d728a9515e2fc869aa8ab21e421783d909212cd614e82c701f62cd28d5c57123564622a29c3a906e51dde91c81408b3f167c3bb50c98c3646323e3d0c923b61f942e487c6a8a308640fc544f8f76) (ReplayFast.packedGroup 6 0x4d242658b2b1aa132660d48c98a09315d42bb908699332cec64c92bb1aa132667fd8d0f01722cec2f085e90cb215d42bc8c9908ce0f4493f838f12c243d264ccd4d1a9e3fec8248b3b0cb215dc81d8d4b086e475c686810109fa346c26e8c9925722e3c5768686a57319642ba857907ba53bc99651d79ff6471e68790f5831233f2869c4d30abd3fee59d80fb238e131c8eb8ffb1aa141266a68d4f017217842f48049009a434c68d846721ea352a7fdc0fb238e131c2f485750bb215e40ab9049071e3fec216504982ae412295bd1cf09f9475e07d91c7098e35a46a851c7a69201d408f4d9d887210ec6ce51b3a38e027a869c6590092013427e50bf808e475a85bc41b0a6136e69fe80ae9b4b130c2954d9985524a026b5c41b21b935a60ab90d69a93011c6b54d2d8aee15e4a694d0d8af615e401a94c698570f842e04c29810e0312612c043040a1b725a3c65b05864baa59dc1a91a912c8e1988b3a95a3434c34141c395a2070c1968d0c95b70cbc1928a7895a32d1c0e1833314cd070e0e18ad11ab62b6c34294db22592b6e6968ad19ad22c8c2ba81c30cb615ec56d8c2b00f653241608ad095b716bc2bb8c250aea307c330879b03822b6c13d8c290c32419a6b4c577164630942ba8c1f1ad216c46144d6996463664615807b0386364c32d8ad106be35a41604d998d321b1256dc1c30bd6196c2ec825f05822b6c18e8ba09b2f15d42bb91b30d0536362bb857b270135ee2958d509af3538c3434d6f9a3606346824d6b806e15ec2bc808f01f600aa6b3d41127f224ea696c1c30d052f9ea6d93b495a32f9c03d8ad097cf5054a4f8be69a3f347c69685991a492c8e5918d0c9a4736346b782cf1a453436686949b00f6522a686c65b0bd62d6c1aa82f499ef351495b8d40964715dc2bd81fb1a1a0d3c6b781eb1ace33dc03d8b2304fa0a346bd4d678aee15ec0fd8d0d069e35bc1828d669a1b15dc2bd81fb1a1a0d546b74d0d9a1a070c1aa8d8d059e351c6918151206d34366b58d7906aa351c6bd90bf04da34326bcc65b0bd60bea6b5c5770af607ec6b581c306be35b26b4cdbd1b0d359e4da81eb16b533ee03a807705d133d633094b68387070c2ba857919f633d41e88d3b24fd33d667d81c30aea15e467a93491a7746441c74cf599f601ec0e18aed29e215dc038807707b20a547fc8b8f18ee33d25c7cb8f1a9533ee0e18cfb2576340e3628dbe99f753c4678c6c50d0133162ba857925712e3e6a085991ab1230e4618dc6964f17fc330934b23112bb62bb857b24f9230e6bc85991b49070e2bd8575038608740ed807b0d8a42da2b7c2212765070e5c78b2703865224362807b062e502a121d2bf1a1d070e5c794f11b2e070c121856f062e0c6c6628afe8adf090c2b79191062e01ec2ba8577163e2c6459188c315d915be3628b8e84872e3ca788d97038627b46b38cfb164e1b142ba8a170bee15dc50e86190ade01ec8c88959139a281c12183e92741070ea788d670bd6196c2ba857b095a33c4362807b0386526c4c689bb223a0bea678d4f1095a19f46dc84b11a324f3c69d8d59030e4b7c6814b27971e1b1403d8b27062e2882677cdc71b3216046b44b8f99e215dc2bd822103ee53c42ba8dc71b3235a46bc858119de307c0f58b8e9b134b2c6ac4cf1a9e215d46e38d991ad236242c08cf105062e3a662c07b198935f66be8d82a9e7054c009823ea9e319ec6ad929f00e23fe2008c011015d36f62ba857b1b7953be4b0838ea9db33f46a182491a7d53ae10c81f6a21f443c68754e980d2019414554e786ea1332a67c3eb299d539620b838e9ae315dc2bc84f30769357e6af85811ae1538e262931aa5974b2c69f41c392b2070c50b5313843e4c4c218c3e3086152262ba8577143a16c450b4583a912160aa6ed4dd0f6d538606d80789afb344c2588d7ca9bf08640fa54db8aea15dc7ecc0711fb11cde1718737197550862bb857926f5502e2ba857728154c6e1ed9348a4cf18dc6c44dbd8436076a6c2cd851b7931de6ac8c771a8546ce34283e3210d31d60808c74a1a715d42bb821921631a141f185c09fb301bc2e04faf87be1242754c52b1e71390e1ef90d29c7f17e48414ac5866a0a0c7bb48d385063e02468c2851de9233630685b70b21222e13e8285111523262878680918b143c250815902a6358c27e8f71075240ea461cb2708f218042cb85b10c3218e43dc9051158923069c38ee69173175c98d44df89be231239dcfb91c7e10dc7d745a99c7610ec7d5459d9f7e3ecc21b8e4289bf16a402e804d008e018c28190b111a2137c46988cd11861674a4888bb092211d429b86c31f7d1676466805d009a011c03188b9092611e423288bb0a6e46cc2b444df8b52140c93388c10a7e1cec45c88c90a7e01340248ea91f66137c461859d214a1e3c7ec48c9917216a402e804d0096011c0318679119a124c2d5847908ca26d47d4839d11751cee031805f24ce146446090b111a216a4026804b008e04bc33c88cd0fbe16ac30d94b9119226d43f385b10bee1cec3b888bb284218e2933d4e311853f6602680470ad23f642378465117542c646185a9009a011c85888b924ce14e429b88d31176524631883f108d9499e85888b90b5201340238503292222ec23283f108de11b42b486310c5e1e3c93388d2a92316a428191b329be)) (q (ReplayFast.packedGroup 6 0x3c68d80cd225a003c68d80cd1a51003e00780cd225a033402792ad001d02ee00c811c813b01ec295404f801e03347fc400f813a03340d283871a6603dc0e28d33013a00d4066809b06ea15d42bd81571a0a35bc06880851a8632b40a58d3f1b123634007804d1a5a0f4c0f6817d19ee2982007c09b1a960d946ac804f00a600cc6a08b8f0362003c364875b0e424bf405d81ee870f02741c3828b1a990e1e04e80d3246e3412145d3631aa1071604e801f243235420d2cd4d01a630a46824157806a15ec2bc90be813b071406a81a502ae07b4696828b1afe348406a8d8309ba350c06692e101aa033c68580cd01360dd432c84cd1a2635f44f08183013a34dc958843322790a2e14580cd16d10a2e0ab814b034a1a1a0f6c65903da13f20abc1a5038a035406b80cd01360dd432c865b1a9a349c6c08da91b1a35d47fc8d91059e06b40ab84cd1a2e2d1c16284b11aca0ac45cc41a5838a069406b8d4d01aa42e46c041a5819a44b40d2422781360dd42c08d5f1b1e0b3c68e41a587be071406a80cf019a34146a181a508a212420d2c1a5029636345c78d591a96011c68d83df019a026c1ba86590aea15dc6aa850109c2334c47b92cb02fa086c5a3815b1c8507b61e992c4838b06a467e41a5889a15dc2bc933082970f84824413586ca0e7a07cc1ed026903c602280431ae5030e0fd8226813706a40d280c31676341404d83dd209219ec7fd8b3b0186341407c857501360f742bb85c11a8a350c1068d4d01b2343c0a4802f0af215d499684ad07ba0e3c023803b0bd217642bd8219043e350469f929d0086052c6a792bb085a021c01580f1022a1bfc38086e3038a406c1678d711a35052e0218d4301b2343c017850307964ae437e870481f315e42ba809b0efa4cb204dcffb1ab216d469f820b0062011c01d85770af635341e6814b29c6353c04d8d43184a0364145871926ee346c07c906d010e53b493e8d411b3232ea145cd491a661bb46a885750af2131c96a839319fa0ff403f91928137052c2bc8d4d0136035c67e857525aa354204dc5b51b1a037c0a58047013630a467e409b9a82010c6ac8d4d079a34fc10580310aea15e41c386df0e4e0a2c6a28863013635046ac820b0bd215d42ec842d098e49fc9728b8f23a6346a145c09b0bd608844b1926f05150e1ea718d4f029a051c6a28d1b044240944b1838725c9258e2ba857910c70e4c3bec4c71aa1052e6ac8d4d079a343c3be8cfd01ae218c4b1814902963514a518d4e92c716d469f8d8d1a82010c6ac820b006215d42bc86dd0dd61bec9b38d332646275c8f748639a9a1df467e80d71a1e35641e685b51a7e082c023803b0bd6176463b94ed04c2218c4b18c751a3606240a185750af21ba47ff89d7895a0ff41c9496399fa443c4aa477d92c64c522dacd59008e17a42ec8ffb0efa351410889d713b2343c5a38daf005e052421680db184a353c98d83db1a9a350c06c8c771ab20f3401d85770a1e145c69780791a96084c0228b8f0b693096281868693b31df46bc49d78efa4aec343477d9ab23fec6a685750af6087495292cf03b60aa4687877d1a9e052c6a889d708424c524ebc02f047a0f3467e80d70312483c61281f51a811df6023803b0bd215d42ec857907b64aec0b0838f29c210b20d2c1a51ab51bf62ba857b047a5324a7641a596761bf43be83dd03491df634086fd82be435c95d94e31b5e17a42ec922f085913de0be8682834b4a7c34240c39676326406181a903490f3e1678112878310cc2a18ca8834b15dc219903b0aea15e46a58437087635346aa83d9198a34949a4838f19fa12b41fe93410dda1bf43be81a529c6353c1e091cf1a3613740a3850c834b12b432c8d0f0996485c68d84f10abd030e64c8b3b018606a46a581a50aea15e41e8838f24fe15dc697903b017217842f4846909ee346c1e78963884235421e7c3fd095a17a42ec8cfd085a4d0426386ed2902343a0d2c5750af2352c1e8838f07fa49fc2bb903b0cb23314692844919fa35548e8819b1a3635c48e784ca8187326405c8b3b0bc217a42ba8577072a3dc406183cf034a119c6d889d91b8e275a374c143292d0f3e1ca80b9079e1ba40d2ccc501d60692374c5e10bd2119c4b143cf87ba537c1e78d7504da41246c043cf81d60e8e94881ac818715d42bb85791a9a0f646628d2526920e3c67e83fd005a01f406780a10dda1ba437a80c30746537c6a0826d210e350a1d1c6fd0e9a12b401f8d5907860f3c6a794e31a1e485c68d83a31a8a052410886e087472bb46ac83c3072a2e3c1d184d324d50f3e1e1803f0cb2140c1e784cb1a8a4b3c69f820b26ee473c68d4f71872a326405c85e10bd211bc23381a9167635442ba857913ae475c2d783dd1ee213644ee51d78aee27642ba89d71ab2371e2d889da9b5f19642ba857907260e3c1ed84ca9a571adc2b141a59a56069264ccb3b193206a46998d9f1aa215d42bc92d51b4306146874d9f9a66061c67e4d9d9b8e499c6d94d2b807619642ba857900ea01cc02f806d02be4d241c794710cb20e1c265815700260472694cff90d0d34962ba857907b2539264acc9521dd160e6ce8daf086e368226cc6610bfe160a26bcd2b1a52135c26c8d249a53367c2708d28a1eb05445f94d0d809204046864ffb998a354264ccffb1676196464c83d9198a) (ReplayFast.packedGroup 6 0x17ec30d83e90d1a15cc3e187e70f9a1e34484822b244a21720d5c87d0d92013402383f108ce18bc30b884d08ca14cc447883b1202211444681ab11de0d2c3e187e320fe47b4413483b90761f9c85a86af10860d2c444483b80ba013402580610ee2221c41f8831108620ec24c90b50fc641fc28d85c505260a0c9e08f790b323d52447c84111fa221448288eb069612643e187e320fe14740b3881690fb128443e488b8942143c265484d909a221e02f805d008e01240d391172231220e2eb85dd08cd2206178817690ff0664741487d809a012428784fc90d3137471e46c98ac61b2443448739d4210dc752486f80be01740d646c980be01740d686c91e6921b602680471e52387421b8f2090d3158c485890311d214dc02680470e75219e51a8a2b073a28ba432d23708cd21860ad922c89c306c4270446188c211642f9485f830a4bda3dfd05f08c24d523b6c76d0f7d2166217842d07b20384248485788660f0465485371541215600a931c870f056c1c3922a90a70c5418c893e86fb0d941de837c8da300b406786d0909f437405882590119211e25090f88f47166c3d1843c9057151c8758c5c90370f141e68fa08ffb056c25c922a8fe30f9c30e843c8f83023c3f0470584de09b47b144f79c5638941358e30861b12940bc417d81c24872035c0d101aa372a034c1532949019e23c84731875019600a807902fa088c341403b802a03b466084f680730b3497a403780660ffc1e288ae806b175c2f38264802b00d41828014806b01940348293006e00d49f78856806f0c6400a4035a21a019a00ac067006e00e47f8830d119e005401a803906020974432401580ce53a4186803b233a2444186888f050601940348293061a24342fb80150b5e0c3445b888f27821f0436c806b05b65064423406b80ce00dc01c82c8802b0c3445b8069002a07cc447806b12364fdc48785b103d63d5a37ec1991cf50d0623a839d1f550c36032806905260d04445830d006a00e46fa824d1e8d0d0601a803904ba218401a803904ba213c1868037050639a43fe8df4861b1b0c186431f85063bea186c31f00d620ac18b886680d70194034829327de01ac175834110360a0c19a806500d20a4c37e94930d4e00e401d834f1e863dd418687b50e0a0c0442f47058bee16049e0430d80d63f3c1808d2080d70d0440d8283066a019403482930c520c3435380390076019c886831f0e0a215c1a788a51e863dd4355858112b5019e032806905264fbc033885306261fc2033c06500d2019c035831706221fe240dc06500d20a4c37e80391036232c886906b11420c44430481b863e0c04430480b8bee0cd431490af20c6423a3fec1890fe11bf63fe8065007201a440582930dfa3d1a405c30d12220a0c1a047fd861a24441a082830dfa0c34032803700d20a4c73487fd0566228a3fec06500d20a4c01b8341061a244456286a700723fc41a746fd8d4e1b121a0c34100ca00dc01c80691fe221bc1808d5f109d0d06434831f0622213a18fc06500d2357a186c7fd10360c7c37e830d068221bc436833d21910d061a087fd90360c7c37e87fd10160c6442c88548dfb198c33086fd11d921668f8830c90170c7c3fe8319109d1ff60328035007201a430982350526098218fc859066a202c886887f0cca0c34864831f0ff921661868873103621f42c787d31f9e4eac436480b90360c341a0887310fa21bc2c787d31f9e21621a0c81b061a0d0445e88a50cc647c21a0c341061e206c405830d0c36198c8c687fc90ff206c1868891112e198c864485992e221b240dc81b0fa63f3c42c88ab1105216642c881b0fa63f3c1868d65110214e4854485990361f4c7e7830d29721aac45480370076358a40dc87f061a17e430d803928ae462433288870fce1dc442c8fdd1132206c886830f118d216601c803b10e6236444a8593233a16bca258858910f00ec01b830d28ae358c32188f090ff23cc186861b110e52e401b803b1ac621fa443c4790bf200e401d87e70fc61dc436986390c7a344c2d7827b0b264fbc443827f10bd23ce186861b006e00ec6b188f31a1623ea455c6ab115535c623c8fbc90ff21fc35588a89acb00dc01d866f1ac621fa186c30d00ca01a44308d5f85264fba186c0370072357c1868ff11195357e18a88a09a8707ac87f4d37a15234a681e94569a4f186c1a4918c9a4b1f9c3b8947a9a4321849d588549a3b186c31d46e980821ba268bc5030ad5344e33090bc91e3186c3548d1311e614e44784d138a7e152c47d4d0b87d2308267bc64921511c6638c842e99a70cbc7f14cc5a12e44ea65dce591bce060c75b4c99832a06347434c759c3a06447034c2985663b2a612c65d099d2e6618294849677197426649d99d5e1adc75d47599d5e1d6473f49d79da23cac2c08f1692c712c478d48f7a12e505a431ce5b281e3ae23becf192806396a393ced31e6d1c661f884908e0b231ca4988ce8e0301f406791b3294d1bf6305941a8d931b242a9855b11b91b2641c854f107d0e7e1b2805b25ce1d6c25691ff073d00362c0800d06f50f461e894828b6b03841e9933289c348fc8ea9240879701bc03992c7015d0e8e19b832916b50e6e0699338870f12e432f41ef873626ba0f6c2511a790716338898e834b1574926404fa782257a007c04f001e346c06683a2809f))) (q (q (ReplayFast.packedGroup 6 0x18b44d489b503f614dc0f58f650d663d9a7b8c29d135e0a7c36085330632250c7b889a91eea413c323892524e626da7bac95f131e1e1c3c490c10fba46244d9860d239a30ec2d79113277e26d27b8c29d05423b4c360898f0aba24940a089ad02664e727a3c7b9291d3d0e4c9899b1342265c4cc899f08ea1da2769ced31e330ca419289229da70a74492832f131d3a8615d900e9cdf126c8b1939a9cd303949ee4e43850a2ae271ec5391fca19c433487e28e6b17ec3b887610802456431c46ab918e41820aec15d01d6215233ac5750c1a17ca315c6190cea16c431c926d0b3511068e286aa84f302f431590b304f21cd42e98440802b011c00a4ac587b64c2432f921f158938c60da81d89c5717a42f084668de712f4295448b87b2122a21bc3bd06ca10dc97783a10eb61bca712c15f0a3137c68448219145d372e28294b90a7e2f8a6e3c1bb03ed36de70c8ee304da3bc2588c16914e92c266b38a788a971a9c580854a95e711c4579454b8a962c2a580cb090a7214fc5804b09962214d45844c098ce219b43378c0895df11e45774db1830639426d7c0df00f1366616690aa9b23099c8ad4cd1954e24c4a2e8a70954f2a9c94c89b0954f05940b789fc952b2a4c54a8aa719a2153466e4d8f86ea495c04d91009b070fc431784669b03277c30e84750a6e505c1f58787288650043b58a17143a10f41ca91709afb012c10c807899974a3492c4a9b95361a12663c6670f8d32765f18c5c836f06dc0ef4c4f989e1a8a58dc1891cb9152e2a58b02953713fc58d8681075e1eb254aca95198e2a6a54ac553152932566ef81891ca12e2e5c5847316d530de23c847113b530b650689c308e6275258fc6670b092c7614f94c90d050d1e1a3895e8d9b19dc3664aef88e62bba126c24d0b021e52550c067186e317a033c067186611d46164a998c36342a549ca930a8e150429d8cca95272a4c550853515312a4e29f853915252c6ea178680806300cc018802d1be12c4e2878528950743bc2a385430a7e2a0a57dcc9d15f52c3677e8ecd05623942542c02700520a9a1e0c3c10a72151c5424b0580ee01cc28c4afb992a43b466e4af18a360fa428e89a702ce29a2574c29d24891e563ca8b1292a311e4875479594662c7c5868ae912a10d0e1a1854702de1e5256ac29f03b528ce6be8a32958306a47574a33958228cc56a8afb15e12b5656a929316262c1458640cb81960324010806f03e52bee5898b0d16362542574c5391b021f8c83f8a3302ce47b49c8851f15f62c741f4919115d1360629c8fe515a935f63618b1d06362542582c32d14662c146be816712a135fe32f84c906ea026a6bec133093615040d0870f20fe147258dc55102ce4a2c3c3876b163646145604d79a4a21e1a58dc475163535d636181b89ae7530c039821d24560b0a6b2c06d05d1357e29d8167212e147a694ca11144211e44e64d2183123772660c5fb08f21902623d0e10b4e0f4433f84cc842f07cc10b82190d0530ee83a81f2912f0fa444b4c0fa19642c43414b6380ea46925a1c21f044a0b12599c5fb08f2523256dcd2929712b161b58390946b088410e825c945f0b0414f81f28f0b03cc97b474581ce094c046933a8df3033c97645c98b9a17243c240f9a64a0ffc3a240bf8aa61472005c5750cbd001e514853922e90016100800b0df202fc002800701f128ae0ad84c5264d1ac610d82c08ba319c451487890a721a3424c851b0b9a174435894b30fc528a63f487a98a72317435787a90c522d0a4adcfeb263102ce04680b2923715a4a0f86389223047401281d8921f02d405b801f2401100e016803307ce17ec2398402921b40cc090490b8c1a08d48e481d71fd24f123b4c673073a188c2a483eb09361da421e4015802a390a484c015266d241e00a945a920b00547f04903802a4e5a47ec01526ad23ee00a935a90d7005443548f3802a427a478c0151fa911ee00a847a91df00548ef48ed802a2d8a475c0152285236600a907691af00548a248cf802a45021b8c01506e1232e00a9092918f005483e4291802a0a4245ec01520d922de00a900a805700540154079802a01e2457c6290e9d22ae32c946f01351f160fc8a6304321a22334c5710cd20a643e248a98cb219543bb48a58c5a07da451c01507be4312450ce2103323a2a3e7c5350f9d22663018c46912f0cc4a54400d8416003244ac15b2455171e32e902c848b171c12246ad8a721ab23a7c66f0e9d224633194448d9f010c367483f8cc220fa3e6c5f70f990296052809a8ffb19543fe47f188e61fc21cdc03f0735223e1f08db687831a9c1e0488d86622b6a444c1ff23b1221e300925c8007050c001485f81ea217a09ac3bd026922160ff933c90bb129ca294853894e39ba426c20721e1210604a81788d9f06c4367483f8d1646aa41dc5e528a91f3630c90ae814b0434052472da6923dea36ac68f181d18d63478634880f059c2034111865a1cb2050c03325cd00de33886d4801317ec599400381e60442000c3ff00061bb40508001001200da25dc58d06d612ec99647c3a7ca0c1418c8a288d930c6c42941ad8c1e40520d5c047009a1b24232856103561f0c443883700be017442281ad08f23c9a3e1c1ab0d92213442088d7120e011c02684650a66005447e8019002e006c44287c3120a18bc9dc47c38696) (ReplayFast.packedGroup 6 0x1b122edc6950d261b1432a84fb1b8244b42f685db0d2614ac29684c1173d1d8e29d8ca28e7b1a5434986c51b691cde6998d451a1e17ac16182fb055e06144bb858500f62e62366c5d90bd210aa356cde7030e3ada348cdeb030e3aea33ac2bd0cbd080633a8691041e08047af46918cea3d4c1028f728ceb080c108820d1ead18ae15782b31e9113d627a88a88c0310645b1459b854a171a2c4c499000d11ee31786970e4a11ea2c3c7e302ce41fc05f458598de25dc180893e8aff06140c38dcc8ae31d640c9818f1c0d0016136800489cb24c40f8893689c7138c64c8c7489c7383473a819b1d750cee6ec8dcd1ba637746eb8143059e080c158873685db322c89642d585aa027a16ccfbd1c020ffc7d242d386e623ea0b9c59d087210d471b41718d76175c350412d88ea425a088cc9b05062d9a060c2810a3100de02780c1244a45dc4d08a0d022227ac2928a0313920fa409689db12de1b0c51085390c5200dc61081e303d627dc8468a18825b0304912811113d614948bb89c9141a280c769812d0d862882096c6ad164104460609177141a26843618a210ce204444ed87bb14050446769804f018245dc50689a10d8628840b987e5218e19c414f829712de08bc3148f6703d62864a20862f21c227dc1ca8505092e14fc27140c18222013a03bc04f018201dc088c30112a901de060804f05a605c43f486d70fca431c39987e70ee243043ce81110c36030432b865b0cba4c3c0e0804f1da60a7c14b867105b20bb4a64901103b61a1c03b807303fa140c18087ef0f2a253c2fb9465128e4c1c4a985b10b3651ec92185850b0e2c7c958848108fe191c1cf853f025a1392176c17102221fa436b87e320fe1f9c3b880c1009e4d3417685250602186c32b865b0cba4c3c4a78949129a126429c851b0b8a0cec31d85af1a2e1a1a19dc28312790bb630d8301128a253c23c873507d225320b8c0c10222013c4b882d28183044476980c1133605c43f187a9133105c606089a103ae26742fb8ed3038204444cd86570cb61974987879702e2190c336866f0b0a267c4cb85af22f61a1c4c985030a8611d464e41718f2e075c060899d13420444769905b0fce1fa43b886d70afd030676981c10222075c91282bd052e19c40608a0d142615c40b987e302e2272429289eb0c56280a0b9c671287225ba0b8c60120fe1e5c17689eb140644eca3489f70c8e16246b140c1822219c4769804f03ae48944b887e70fc61fa43ce87710dae15fc50480c1138a17ec23c941d12d9030640c82970ce225c43f2873305b21f8c39e907f0fce1dc4397861b0a4a279c4ff84990f7614e419d80070a3605cc0b885d30b8a0fb44b68283283a410c9a781e7090203022bfc111244a195c32d865d261e0a5c2b8857f0a4a19d44fe862b13c919d62fb81c10cea2c7c9e089648ceb0a5c2d785b10d0e140ca3286750d22422498346918ae2273c31589d28ceb15c44f48a010c57199c9d7457f838204440e986110cae196c32e930f053e0a842bf8805138618ac2d785b10d0e271c2819465137a11ec31794870b4d18ae2fb8585278246c22bfc5f70222186c76981c1244a195c32d865d261e0af4294857f13fa0fa461089f10a1e358c34383750b5e161a2bfd24308f216bc34385030a1e327429f853913dd044608889a50afe181e36191768aff044402782d386022502088c6570cb61974987804f022252643618fd71639044608891770d8634a44e68a2103ae285c2fb8571009e281c1f489730d2208bc1694111a2ee1b0c5108a11244a184429289ed140e0a84416829f118e075c50b85f7009e1a4432d865712e608bc0888d81143a18bc80a90e1049e094c1d5886a85a7187c3d5941c84ef17248ed404f853a09dc4dc898f1da6197432d82970cae26c42bf86c3137626dc33888030fce1f943b887330c0e013c2d7868705b64c3c169905303c626cc2fb85b1136a169c317895f186a26a2027c29d1da6263c40187e320fe1f9c3b882771372490c4d39191135e26ac29c84990a3617140274607853a3b4c4c789b104ee26e42bf86c31376200c3f486d70a0626bc29c856a8aff0a744d882771372263c4d78f710cea14cc7ba812f134e15fc34291310a0618ac4d689a9227611c43c0457f853a26bc13b89b91eea04bc4d383e922ee250c30389b11ee2263c32e865b052e195c15d930f1fae26cc4db8571050a11e43b1850f0c5619fc4d684891f821b342bf8f4e8ec711e432e84cd22fa0dd43b18cc09eeb0a7413b8c4f137118ae4d886750cb6195c9498925261a18aa7b8c29d1da606a41a88f149ecb0e040154277853a3b4c4c782771376200c3f186d30fce1dc47b24f678fca1ccc3f3872f29a20b4a7b2c3192312250c4d991cd0b5e26dc943895e900719c4a1c895e84ef0a744d882771352257c4db85f908ea50743db875f0da60c645f89189128626ac4d9919d1fbe0dd49a989a68ceb07c44db4277853a263c1508277252624940a0862b935a04cc9344277853a26dc14e82770632250a13bc631053a200c47e865704ee198433189b31356467433a8385046e23ea13bc29d1eca1adc40188fd131e257c141861f0bf218c483394570b5e1f6c8e6872f21821dc44d9862b283a26d4237909504ed09e60f58557073a09e27b2c29d1362257c14e89af131e3b4c14f8f710c62)) (q (ReplayFast.packedGroup 6 0x314672f81891bd90db68af836c985b1a549f349bd985a30dc23a89bc985330a472b43d587aa0eda61fd21f085130a675a81831bc92fee0aa879c97db056c8a64b8f8402326c01f443781362e3c6828d4d1a9610dc67e436d8d2a4fdc2d2836d0b452f96309842c975318dc77a4a6799360d72446c88d14b60cac5334ba397f611e460b4ab388f22fb41828c168df30a0c59c830516511ba6142828315651b8637086e90dda374472486f91c092b3e5d48acf17452ea661f8ba908ea50d2567cc3f159d2ea617f8c4097472e8c23a8ba884b7096c99f4701896e345c1c743c380560a441b9426987920f0c7ce4149a83e18f201fc03f0e363cac6db8f011e3e38645db86d11dc600bc0a483c30b324db2120c24104d21c025eacc291c960ab47274bcb86663bb2158c2b11cad2ede7948e1908763c7a021c043055e0ab473342b19e020ac476844e189c2395a3b4cbb717ca2f543b48bca856726d46288c410ed23162021cf4b056639b201fc045008600fc7114da787aa4d0a6cdc02f006600b46e74b67a65248545b3473d822e1cf261acc351c8a05147274a7d94f629f2089ceeb1dda39ec7098e4d059a06640894b8ba4664eca5aeceff1e123b2c1268ddc8127037c06280c90046024c40cc3b523e909265c58e5a841301f410440a79dfe3c2476580a71bb9045e5ae80d901aa379202bcabd00ae18dc08b8f0080af3b5c7848ef91cbe0ac402b4001895a406412488190c6e3c5c6f28e8301aa00026c3c2f10cbd20668148b5d10323baa124d0191df23c746f68e890492000238cc3df0e3135866c494ed0f2933fe04d825d19fe361c1268d609b03023c2344abda0521c6c7788abd1bb5206e1df881a9a5334a47c28e99059e3d82694cd291d2a0b2c7474d29859a0b447ad46cf859a0b447ae40f7859a0b4476e40859e2e38647418f011d6a3cac7688f1f1dc6021407b82ad0b020d943674cc18bbe47ca45ec0d309024bfc6608a528217042c45e4d178af2440264ece7b0c6e3a2264dcef50c6e3cda640d279250640e21e7ceeb1cf63b6c1e78e4c8deb1bd438d44e19dc63c0475a84e11da128961af85b28f770a0c51246f5a03240a437a87ba94673bc43acc35f1e011ce6020873887f74d0c23283fa8ae31d642b88e0d033239d238dc71b1cad25b61658e788da31b44519473d8e7a326a4a2d32110ee40ec280473d8e7a3c7c7418e57128a3caa39ec6370e791b4606c896c84ff4fdc3a8420780de1c6203ec20f040e08344a98f4c800340a425686e90002051472784c31e09000625686e90082000404f92b309120384219807d1c06130c70d409f9cae130c793407d80fa00b437086d10dda09fc04f48199bb63bbc73d901910323bc2104c95304111cf639e83bf1e452af623780d71579077e0db81df16cf15ec32f495383fa4a141004209841208447a2471b9c9a18dc72f46f588de1cf431b8abc8b673bac31b8f08822f3bc48148e831cae3cac76882b1022e1bfc14482850e3616cc910436d86da0ec2368c6d10dea46da3ddd01912a51ce602280431d19014602887391e12082c765405188de40643dd805108fa32023ddc46f20321cf45b38c350f761ba40008e809903375c76780d7000111f606b848108fa37b46f0858119011ce610482111dad1b7e975821b28664ca2171c1450dbe1ce464e82e300023b82660c2ad1c21328e025821500f132766e98ddd05c63762614c2af18512e2e2378b211d0a3cdc5c58f0491ab11e423a88d49143228478a4c9b9c9a3b6c77c82051579326653d8aa48b17095c2c54c75878a03e261ac149028639f240cc1450001029e2c080a685ab38846f7807d05a9000e72b8de5000620647414b9f808e36ba42fc0cd1642011c03c439b9de23bbc7758e4d20523aac709814910be0e6c37f4b679cae40647278e451b9a397c729814516cd1c267288e471c9e391407b870885c70b3c1714b8b879a08443744b67842200025b1ce2d23a237d25b0c21b04420b225aecddb01ae3bc2509ce131bb639ec5098eec96432d745904a7b88f211d453d4b5d81ae034c6e44b219bca033c70c4b1f8522133c0858f64963b3afc710818d1d152af67788ef91cf60f34374487f90fe3c32520d2b3121252442484003805e385470c8e071c3e0524020800304220f348cf4a33a18641c47144a1383324742320ce131cf6066c77b463f9482271c2af45c38c82170c31f49c9850a0a0c55e42d59bde398416a8e8a87bb0f741b383d10b6e0eca16fc07f05bd1c6638c8492938f18c490242d389261124222805d05a527167368df71c5e206474a497386be3c2a4b8c6950c5a0254481496f96ba2e2c5b0496d81a238624a9c6e91d05200e02588028493036479540579bda035476b8e891bda081c12480570dd125161e186e8927b45ac1d8836f86de133a428c2851465206603e82d4900723ec01581b3058d1fbe142828310a11eee6e98de107921ba22d9c5b303951eae45586c50d0e145c445879d8d2a48ea3cbd2a325520f7c26647818d0e145c287813c8e7b397c3748e8889e713cc3c08d5c8ddf04dc377921689e71e04279415f82be4c9a279c73d09e61a542f685e31b8a159c57d8dbb0bb74bcc23444f38e7a1a4c2ed87811b8214b429583fd1b8a12b426985671b7613cc2608da71b3610d49584709859a1c223c0c6950d26) (ReplayFast.packedGroup 6 0xc01786310cfa145433c808503524a8498a846907f202c40728ba8810b00bc0e784c5014e19e494180030352145433e8695079e07546e98bed010a09720eac5790aee17a41da81d4879f18c436186790d2a4fdc1e783872066374c5f6825d27e20a7496c8469030211f40278f3717c20c144e58a1508f2275a23ecde9030e3ae21e7c5790bd24d0c0ea41cf9156000c01781a90c621a5433c867d0d86073c1f8861321161f7c2178381243e36bc1e7824f05922f541fdc977060a262a1e7c3f10d2a18c430985f3046608dc2178be504ba0f3c0268d2f11f649da1e7c4870c621a547fe949086130f3c1848db50b620d7c78441cf8a2e19f428a86791156000c01786310d2a073c1fd92d908fa0f4461282c30ea24c1c10a9039173e4fca23ed1f508ca4fc410d8b9e87f71a5412e8dbb03aa0f4461282c30ea240e498341d58c6211f20e7c6310a2e145433c86950c1a4a0c80981cf03aa0e1427792d9049e2e7c1fc8c3b07f513be31886c11b7640fc1a644e189c60dfa23ed04d23e90dfe49c81f5862a2482018c70509ed000e01786b7035218c425686950cf2145433e85170d86000c01880ab07e2184c05681f50972131493d900d036a114423e938304a2328c37b809b1ab234fc1bf8d4088fb11f412f85eb046a45341c3817b06db0db447d447da5ba374a1b6c4df0ae20b8e182884883eb184c1f880ab11561eac84592370be605ec1298251046615c41648a6725b6309458f84df05fe20ca018c0030a2e19f428a8679005e1adc0d486310d2a4a8496893150062010c8a6838711fa37b4533404389de38aa018c6310d2a00c49c1804280634a840df4003805e000c2628031014f0fc49cc4031805e000c93d84c503ea205c36185170cfa145433c86b7035212b411e869525b20db41e6914d070e0aa414e808502f613847698ecd1e1a01442b8845d173e1ce440d81fd0062029c742847d05c5138637084e117462acc1878be889c33a1407b8f1086db374c10d84ef173e38aa028c92708f224c2001c1f50d8619f433c802f0d6e06a4318869511561eac6d780030c26422c3df89c4800706a434a86b70a2a19f4361881703ea36bc33c87ab0a2e12b411e92d900060b2443c80df19464d9c8dd870100a21382001c4ad047a086c42f8b9f000507d640b86c30cfa19e401786b70a6606a431884ad0d2a0db412e8dd70f5636bc0fa845110e2184c84589c5985a15c449ec939117b0c14492487188de140c959887100de15c4133938902f6479481081dc82270a0c0894871925e24c449388711271205e33e8679005e1adc0d486310d2a15d43068591102e09543a28a66902f19e4306859103aa15d434a8df70a2e00bc91d87df0cfa145435b81a9095a08f440b8b9f25b221e65908002902f18342c881d5239a15d431881f5002a111481f8c2d1b5e15c4403c92106bb0bfc49241f586ba36bc5128abc805f06a40fa86791936201c35b81f50cf200bc3ef84890cfa0d72403c1a9100d0ace5cc82b306360c544bb480783ea19e4017928322d616943ef8489202607542ba8695243e131433e880722ae371c5c748078cf21f7c244867d0ed336bc4de8a328dc33c041ac8f0c83eb19e401787df2506131485c9013270612240ea85150a2e217c5cf85750cfa12b411e879d000506d605580ad268900be01785150d2a06d437081f5225a038c1b646e19dd20db21f9c67d0cf22ea21b6c25d1bae374a0dac02f0a2a1a5445581b5035207d2134c35f1ef906d6919849109123ba402e861304ba36ec131842f036a487c1c081dd054221aa0fac6790cfa00bc5d441bf9dea3cdc31b8f26805f157c0174085842a28ba021c8ab01ca06fa017d0b90a2e145433c823d005e12e4262804325121a5410d8dd327062e7c0fa8579076210da021d31100864a2485c867d0cf209a4072825104b2328c1b683d5010a196c2f482c1258e3702042d1570d6a19f433c8695229a0e1c819808d0be6465c14f80b102fe231c26f80850606205c23a880684d309a41e6c5d90bd60992134d28908521a548a6919704d226f4181806684d34a2479340939bca061c75a4043a51242e4361869510ee1b042eb85e70bca1784213914d1ba64f148a980930ae23c9c0338305193100be33e90b90a2e22ac017879d0d6a145436186790d2a010c0728255037f094412c808d194617cc058840f184a133c0df829100c2412a021c515127a169445592890a2e12b411e86950a0636bc02181c104ae086c1278b9f10be3fcc39c826907ea10a41f98375243e485447d8829164e2072134cc351a2e0da44de8dd11d46366c13489c504221b82021d3f105922f944de80430ed225e44c2898112f633d44bf402f8d8248a433c8515127a169445590b90a2e19f425685031c0a024c43c80e504aa412c65181fd0e72373c2b88e071e6e0b2461a83cd1cb622f45ea8e85005e03cca354e078592010c6948a4690f336bc43c8ff31bb1381645585170f3937de2ba84c51ba616526fad3f7076200a40f94ded84a209642f94dd9937a34a47a14ba99e6e2ea45194dd78bb217ac1314dd382b640cc90983869ba326f47dd4dcf8d2a37360448dc584ce05e26e0d345016136ee2ee91869b6f445c03c42498bae511a001cdaf1cb609244e282af000536d65cc89b49b5f396c0c48de89a2f1a5404a913f02f1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a41db93f70196138a134c20d0b4a07ec100873d1f32138a12fd1690d8109564638f650785082e4558c3e83ef0b0c150878083672b54164403f8a2e19f4001848903664e8c97188b3278600fc8b7931109c615fc519403f8cf2000c0d980b500464c5c2d2801f004202dc03793c311664b8c9d184890a2e19f48b7813d09c615fc0fb8201007d06ce33c8003036606a42618489051a06fa104cec5030e37ea0d9c4890cfa19e4001825f036606a410484b504161a544de828d12de0a0c12a82f106062a8212ac2c30cbe002c0ef8cfe841312246d7825483671b0c296855f04be122433e820900060a3443b84890a0644b406e90f500de07e46ec8df903660a344b7828309ee09c47aa425f891219f400181a9041a09564de820b851a28ca104cdaf05bd06ce1348f888007082c0018209015a1a5433e912d0366245444a865b0582095496e41b38416000c10480ad225a1b4458286c30cfa19e434a81b30c620fc412f86b729ae14640aa838d06760a4c8e0433b87e2184c19d438d8c621a541f891490156042c1c683b08217196c32c810a871b106c95483f107190ec6318869507e245248fa927f0761097e31886790d2a0fc48a480ad225a1b0c295825f096e1b8433c92a90d2a452433e912d096e0e3612d84de84bf0fc40da927f10c906ce1058003041202b458286c30cfa19e47d781b30dc61ad4211904b0da22c1430980ab0d2a4704133840f0592489c12f9017071a08cc32f8a850055103e309825b081e0e9c46344238dc61ad410581b3041202b4896867d0cf21a5437c938304a20c2421146f98416000c10480ad1f5e44b4361867d0cf228cc2958c9a8dc7082c00182090d8619f433c8b05209602b47d7912d0dc5108e8a5842309bf396c26f86f1830a3ae2371c52b14cd1b863098695185a099c93a86aa881f077490a8029004a43520d9c20b000608240568faf225a2c1433e86790d2a4a0c8098421081e45ac12a91490d6606cc8ab8b8e8dbf0c145d246d180c6017c28c457f94f629f42398a868417000c5828c8b0526000c10583df1c4a15fa002c2cf000915fe361867d0a563bd41af8f048417082c309800319162c14361852b1e7e0a4c13144df85922f543938984896f4acc20d8d50876b056c8fe438d871a0ec629581b4871b0f6c1b5838c8413000c64592b304110db60f9934284a7457c6fa85a4836706cc452420b8006082633c8b050d86322c89682930a6206fa0ddcfaf085501f638c84288073082403e8f4104163dca001c003098612d40dd8797095a145433e85170072094c044836d07fa02b489683fb0af215dc04d80851a1a0ec46db8c35001e07f41da43fb8d2a3712129c0030d8619f426181bb0a5a02b48968309000606ec34a84b50cf21b0c29680ad225a1044309867d09861e5c25b86b52296405c129825105921c6c5ea83fb0df2061475544b78d2a000c25a865f0376130433c86c3007214b4056912d082202ac28b867d09861e5c43b929b12260f548ab8373247615c425b88fb0dfe0954640895307370e6c512803e80731b0c0dd80030d2a1adc35980390a5a184c208833b0cb646640bd433ba02e4f9a01cc67d0006130c0dd836d015a44b4184800303760db4056912d08221adc35986790982145c33e84c3096a1e5c25686952296094c12892370abe48ec233890903fa15c4732871b20321b8436880388613196c39b42df937a1b82158ce5703123792106c57f1baa391a050c20d056202840c182df23dd02867558eb11d5a028475942b19c9a395472780a11ca508366f08de31bba376c050c20d014106ee00184b50562401433c93f7037640d4158867927ee422412e42e386060c6c53b42b18612000c33c84c109861a5428a867d0a2e1b0c37190b90676468c5b082c9058607341508b9f168e095c3c0836d05621ad412793e7118e137c27182e286771b8c85c86c30a2e19f428a8003098219e426184b5047a1a5437886df006a4fc45fd836d0c26441c8308ca327ce0cea37fcbd509c629241828a568dcf0c544dc433b97aa0cec1fd857f0312391a371c3091bae36ec12486c106da41841a644ef86060c6c4da8b5918ca16c41418ef8861319e418490b90d661adc00184c1096a130c34a836d0a4a19f428a851709de0b241618b47049e07341508bab118d13be309823d0d2a1bc436f93f120c210ac8838c2d25120a4c651845103fa4c342b88bd506761c240c483fa86db000c361852c86131a5400184b51bae197c12e84c11b761acc35b85170d860c248a981d30f3a14b4309842b04c630b43738b2b002a08dc1b9836c896f212418284de86131b0c34a8003096a375c32f825d098219e494193091b761acc35b84c3095a32045b3806f225a12dc3099061085630b49198451261a15c41848c9506b64ef225bc52d00050ac6360929b251248c2079cc350e36406401c8d291de23b44158884d1dc500e661a85b3193a010407986e30dfe1c1c08a803916190f3e00783b58142352a0e7d10f19f902162bc85e9103100be1118b9e80070214001802f035218c428a86c1039e0ed46a8908b06990ed6318869525424c540ea84691ba617742f883f91a21073e001802f0c62145c33e85150cf202140d486951156073c05583f10c2602b42f9825104660ed425b8291036a01840238a40876b133c20b8ba8839f) (ReplayFast.packedGroup 6 0xf7c01f92e9006200e431880030d2a02143618c8b0a32389433e84931f9a1b041f882f31fea468c2368d2d0dee36bc36d837f05061902042c6c3035200e445586310062015c1ef803f25d2000c34a86790cfa1b0413382f105e60a340bc91a3243e1bdc04787e11b5e4fdc844837f0b261904a1489c910a214ec7a8405780ae322c01c8031007e18c47fa84690bd20fe41fd4057807e00c401c86c30c6214543608057096a0284047806b020e2202035c6950cbe401404240578c621a5445582672712445c0bc88cb1b0100fe01f86c30a5600fc02b83df0006322c01c863100621b04896867d0cf2124c035834d0c621a5406292370046007c048872d095607dc8ee919703be137a035c039006218c401f86c300ae0f7c28c81550006322c249912d0cfa5244035851902aa322c361912d04d101ae6968695018601aa02bc031007218c401f86c30cf2322c02b83f500ea2c14318852707e221ec23180c5004600841b64057807e000c6458b05052a44b41f9403f8d86000c146803f007200c4318834d0d8100fe33c803f007200c425a852d098218c436085170a2a19f40d480030d2a04fc02b92a30832121c08980c51ffa024432d82fa82270fc431886952922013469688cf05de17ca02bc411095a1a543ef86cd0cbe465c0db820d00ad028643d852c807f000c01f92e30cfa06a433c87ab186a00e445586310a2a12b434a811301c211342498ffd07fa105477a8289050a0282089c679035206fa01fc6790cfa1eac01881a9000600fc13440c39a7a1bda01fc8ab007218c401886c10a2a19f433c81a90d2a00fc0619491009a23c4267865f1a5e1054177901481871eac950806b841a468c270403f8cf219f43d58039035200c4001841109c600fc21340318072030c0018c8b160a0a5489686c30cf21b4403592e90d6e18c4219869502f614ac7db82eb0226112422883df092616941fe81f91b5e257c0188a1282274e2483c8d8504ce1dfc465846703e6369a061c6c300d64ba401c81bd08a211241ef9117271205ec0d484ad0d6e000c34a86790cfa169461a8517022612d4260852d23ba0ff4243807903fa084c0ef828d0185084e8cb83cf0135044e34a88ab04ce05e4044828d095a05ec17581a91b5e044c4af41bd8d8601ac01c80030d2a084c14681bc85bf3c4474281991c35084e3bf845925c6099c2ec809b11560dd4100c42b0a5906f601c85170a2a01ac0bd92e90cfa19e488b938920f206a4256863100061a54021826702f2232c044846701de24249a182131fe206f421186c9164906f60d4805681173bb40c78eaa80d71adc01c86310866000c34a81a901161b0c645852b160a19f414a81bd08a24c0c1ef84930ae201ac468891c80d73bd4788806b083a0b7c057406b986a3c1403591472236366475c41bd8116045e0018c8b160a0a54361867d0cf214ac0d486b714cd022e01c808b08de112422883df022e4a8c26081a90d6e14cc34a85030cf219f436185a50a5a08348ee81bd0ae20c2498641bd927224c449a89330bf218642d8891a822f22ac045803908a21adc00186950a2e1b0c91d828d035215c40d484271dea0c6c59240f387e2429a045c03900061a5435b867d0d8619e42568631085a12d4260852d0fbe022c98686cd246e010a045c08b051a06a42b89237041a045c37a408b851a06a434a8427041a0c248a5865f011606f4057806f019a07cc0ed82011cca03ca216c67d0cf206a41468ba8884f2474212c3191271108e6ed81891c991046971863108d221ec1fc80b4881f0f7c28c43f58a32535c1f8852687370fc4307842c841308241fa863707350fd66f981871d810e6e76481871bfd00160a28004807300e4361852b07350ec698d82b28737000c01c867905da322c58282951f5e06fa1c6c5310ed10cee1fa809885bf0c240464253853a527204fc30306360c5c570403f993600fa020c0411d3d00fe75a8de50306027a01cc0030d2a145428b86c3007e00e426284c304a63ba4971922f05660e1c5f69033053a1e748b782df00de3edc13442df853a4b8c00880a902fe09a2159c5d90bd2109a129c0390986131433c803f0fbe1b0c001869508522e2c6b4923303ee0e1c5f6829d04a613bc9f5804e84bf245c13441f78bb217a42174039800600e40fb936901124d1c28a8ee90cf21a540bc8c7704cd07de01c817b007e157c01c81a9000619f436186790fbe1a5428191a3051a07dc25a84c103be097c91984190812094c15986b505e635842f942b3851a468c15986db1e860dfc1a282831dd90ace64a835916b9097e34a92310d820bc463b865e83ef468c6d781b38d92032e4ab8311131500e62af86790d8619f400180cb25c648bc01c91a303ee09a201cc0cb245e157c361867d007206cc1848bfa8367000c91792e304d100e634a80030cf200fc3ef81b3096a077c06584250822130491785150abe19f4891825f051a00e415983b727ee401417785a285670a349718ee90b4a07ec1cd41b380060a340d9426989c61f0a0d9c0cb245e145477483f2819700fc33c87df0cfa12b400180cb05920b0c0fb901103664fdc03781fd16c248cc1ea912d041a1cf2065c0030cf21b0c06582690006140c896806f04a62b3c1594269841a1612065c55f0d8619f428a8679095a000c8d19123051a06a48b3820d06fe)) (q (ReplayFast.packedGroup 6 0x29e07683ba80af00bc00180310abe18c4224844504ba087c0bd903f211210c2018c0010d06000c01880ed16d100c66eb8001005e000c34184ad0d2a097451a80570f3e12d4017936b260a00042af80a725660334075803080af1a0c9879126806308f46d782d48007000c01780310d2a0f8c02b85192522373202bc003006200bc34a80570112208405794db04cd015e01780030002512402b80890d2a208425a81b50abe099c05680c50085015e01786951156099c410800380025124018802f0d2a0f8c00185192522099c0bd82f1176a197a001c039005e1a5402b81d50005015e0d480390d7200c41f1802f260a000434a80570d4612d40da405782f60bc42af84ad0a5a22ac6d7826710821dfc44187510b6e185411e80571f7906f6151802a82170d1413c40318216322c58281bd15ae00c4000855f0c621a0c0b0890910c9044e4508112806306a40de810b1aea14ac6458b0515ae00045f28295006106f60858c8b160a00e435c802f0002157c0de85270d421a0c2ee816112123fd423341bd852606f213fc9bd1b65042e0009115007200bc2af810b096a082402193671b39082634a865f03ab0bc40bd41b582f614b41788c928217157c35c86951156099c0bd9389037a21043bf82f1206a09fc44140998d4214b203ed3eb12860c644dc402f813214cc000802f00fa0f7c712810b08360752085c02f00fa0f7c28c8281005e01f41ef851902b6322c7d78451260600040b08099086638941fe820d1aea14ac88c897316c501f60008099005e2c14645829300fa19fc6ba852b037901f60178b0519160a4c04c82ed1aea000429589731f0100be04c855f07e218c40008695005e130c085844908a2121c03e841d036a04646df8df7098a145c28a820b04121a0c030804b0861082637b808d1a7a08cc1e141b58d2a130c28b81b52299073e6b78d32836b00046df407d8986131428b851500fa07dc2ef860b229a082c819838706761a0c14f83c31afa0184218410b8986131428b851507e218c434a8429056606d407992e3229a082c819838708ce1a0c14f8209075500be04c855f000200bc224845107e6459c1fc848707e218c434a810b053a271a085c5170a2a0fd419d81a702161a0c1728079039e2c743f641cf839e17cc20c8862821735f45a1810b0b5a40742f943f38132157c017845108920fcc01c410ba206042a1f9c48700020fcc1fcc48707e218c434a841b083a22ac04680af202e271a1f9c517034e08348b38517034e000409786950c7e0dfc9c783f305f60fd62ef85eb243e197c25a807c87e718c432d82a505de422c1f9833b01861fbc12a420980de16ec10480ae875722dc2e080a90756240a017c02f0a2e145404c855f07e218c4000923708ce013410981a9005e459c04c855f0c62000491b863f00862c7484587bb1df500be04c855f00021a54001865d005e245c4e3402f8352145c000802f0cfe4594018402f8132459c0d4820d0a2e1454000812f0d060fd401781b687eb2c741bf43f38c62422c14643cf8c26098a1b6d4b110750c262eb947685a716145cc82b998de0c5c56342479c3e3af40c68e88822715fc7bf8fab1e9e091c433409981320004089809905d90a2682f8b1c83bf196c45582c10239026600080990512077a04cc0990cfe0004153c1a9036f25cc77d40998002026414481b683f307e400542898a5a09a68bb828c836f145c28a809900021a0c1108b9f1db21a5493581b70416097e021916e8417453415d8386836f145c81b8515036e1a0c1108b9f1db20834105421381ca0192105d119124e35c4498409980021a0c28a869503be130c25a84c104164a848fc92b3091201bc02e84450a5a1a8493585df119e02641699126841700040d480308413008ca5e41f9a506164c15c821d22e5077e000853303520756a039448837f3afc745818f1e2906f67de8f810c6e3f220dbc0e525a2019208bc283269d044e2948f3881ff087c8b940c39d56384c0c68e7a8143037c0324085800201ae0d48f3880af11bc0d48b2105a900e60009448802701e400985c100360a9c0054031a0123bea001c20b096a1304366865e800300c40ad8001081e00e40018631000200c40ad8695023e009c07f80fd200a52f423185e91129000e08b80018062056c26184b9035200047cd817b1aa2465a000c695006200040ad86c307be00e426181a90972131493d86310006015c360806b090e021448b834c810b04748a6801f015e07da035d27b0d2a124c0ea80e104be453202bc6c309721a5435b845100ae0212000c031000200e425c815b0c6203ec7cd817b222e4e2483c8179053a232c0479005297a119a000c031098a130c00180390002104421484b90c621a5428a86c100d607545f6829d0699000634a80310d6e06a425c84c3098a49ec00186c300ae0004214923701090006001828d00061a5401884c303521adc33c86c30972015c05092e30cfa131493d82090001028693d80858ae21f0a02bc2f90bd600fe8cb8bec806300e431880030d2a00c401f805707be02140508c8b0a32389433e849325f23f3436080c325ba4f9a061c3f10c621a5417882f31fea40543a8846c814306a404284c1096a015c1ef92a3007e00c401c8631000619e433e86c102f61a5417891a3051a197c00581df1ac1021601f817b00ae) (ReplayFast.packedGroup 6 0x5bc501441194fe11c4544440f866a0c9c4dd43f9a92a1a7a1fbc1f71f710fd63628f3887e7065470b426f9f8e09ac1378e26831b06341f9818f0326382a1f9ce0f033239da0c6ce331d3a063476143db875e360a1e1c1690b110f066ab8d35032a341a16ac3a305a90eee080882087570eac4ea855113f90eae29d854513a50e8e1c68a110aa627f21c6c53b0a8e281a1c0c85719520f045464373866e20aa1b6c5f9291d010e02181f8838f07fc0e3433b87ee217218fc61f23710c2617888d880770f7c01d42ed80ea231216cc6230f450b56497893b0a7224c2166ceed0dfa384a14acca907821d8a144c32d064e296a13cc333074509b6194872284c30d4c2b84041808a0102105c5e30bda11b2104c67112e904de7008e731c823a9c4ad813683f317a42f0846883ef07dc0fc89df0a72274a0fcc5370a86281a0fbca1113aa153c4fe41df859a0b2c74841d59f7e21d47c141bb8a962c0458c41b59f7237f41ff8fa283030d7c783417fa0b6418c68e41738af215dc2f485e1297d057e77b80d91e5104f62d98f0082270a0c1428aba820b1bc472d40eb859201dc16140c1a48e18f2042ceb91d0a064479a402f9d7e3a2c0c88f3c802703847fa4003805e3e9a000c00300021aec2f080130d2a218404240a1808e0282032c0eb1f5d004e000800300261aec2f08bfa8027004c060800101ca0a4c0308b050a2e145403240c18002000c0f280130d76178434a810502263734060411388361222060c00100060794009915701821e941ea8b1d02260c7c51f411382e63cb2082c0011e720306917801280af05cc2d4859c80633a2c79e819b1c41009e32087ec8027009c0b0800300021aec00981e500ae4c9c01840278002000c0f280130d76175c01386a105921a0c3d283e3043e17042c6803103ae0a347128489071902662fc85fb1395009e000800303ca009c02b80130d7600c41ed80c0804f009c00180010d76179c2eb826300ae35d40f28013013206cc8aa820c804f015c00180010d76179c2eb82631aea004c0f28031004e02640d9842327a21eea018c5e50bae10ac6458fae804f1a540aa813d004e04140818030813317942eb8c8b02be06ea02bc00300021aec2eb86a1002614c4042402f887638e2009c00300021aec3d281e507aa1a5428b802f00ae004c14e817b022619742f285e70bae05fc260842b06e63ebc00a809882ff17942f385d7085e20ec42c83810133017419d88fa8027000400186bb005e1a5402b85e10d7e004c17880988027000400181e50d7600bc089851705d200040018517005e1a5435d80570cba05fc0f281130a2a17942f385d70f4a1a0c0c085c109823f740099173220e098a089c06f022506062f285d7085e09e441d417f8d7617840f28695247606a410686db09ca0a0c14493de822748cc1b640998d2a364202bc5e1243e015a017c00300021aec04285d70131000e017800301f62084089802f00063f9c0ad817f145614641ef842882ff1a54000802f0006044c7f384c5097207dc184865f03aa1af2089c02f000603ec0ad86950226022408e8bd90416374c932817e8227000c017815b23fa00bc00180fb00021a5425c81131a92197c0da86310d7a0bc40c041b5805e4554089c1b50d2a0004017800303f2082430a81130d7203ec0ef8577108107e67f386a283bf000c017811303f2082428a85c1043e1ae433f81b51fce03ec0ad86950c2a077c4204209805e044c00184b90d2a0754005411383f206d428a800309721314017930500021a5486586bd0bae1784318865f09120f5410490871fb20bb48968112841316fc2ca82bd22e507e60da8515000612e4262802f1fce056c00086950d0607e410482610576082c576930b0ea209b476c82d919de230c643426d852a33fa130c003249e00ba104c2bf12cd06d6001815b000206d433f826d0d720b5410485d90bd6536c6cb8ad126260982104c001005e000c13684b904110bb615e821f24290b5635c802f000603ec34a85750c1a2102136c1b50cfe145434a90cb0d7a175c2f38df7181e421c96041b58d2a1a0c0da92cf079906d651a84b902b6197c15d82e8807338c42f9403180164eea001c02f00021a5400183df00624a84774841b0c621af401c81610a3222ac0da4039805e00c4000800307be3ba431886bd25421074954841b0d2a00e41368595036a15dc4558b050b8109b600086828073039c9c18683043e00e20dad2a1083a1bdc17993e680730224057911723820fea018c001000600c464592b307be3894582802f052605ec9b58d750a564e246d781f30db639047c0826d1edd00c6001855f08920b54000802f007200c4097846b1fb24e249c240318abe00bc0bd803105aa0004017800328921ae434a82f105e606d40d484b51ab6197a0dac28d088a22ac2f98615090e44b40da42d5800600c401c802f000251242af84450d2a1ae40bd85bf276615d417882f30cbe17cc25a860b08d603ac0da427987163f6201cc0010d0600c428b802f00060f7c01c86b904f22b5c3ef855f090e44b40bd82f30ade1a5488b8079043a0b546d78423082610644288cef0be50b5618f86da84f31a0c2b792b300de03ac13c817a852b33bc42842798d06145c34a82f120024e240ed800b096a06d66d788d30db5015e32f84b5061100c6018800300ae))) (q (q (ReplayFast.packedGroup 6 0x93669f8cfd049a356237ec5d90cf61a8458b45a990aa23442f085e90cb2194c37e8d49252a3434031804d11ca231426b846d0b5223d443c8dac8dfb1bf46a8485591a2196c481895310aa1a1c6a889670a5a16ec4b6c88f2522256e10f895a92cf196c2ba857b00f65324948895b85823e6a42ac8d11206254c6a486530aee15ec0ac92cf279e403c25685a924fa342442a868121fa353c04d83c701f6473c45b800f0d6e473c2b084d3119b026c01988cd074921562ec867b0d4214b42dd94db222e21524a9c0fb1041246e20d94cc922f1b1434249039aa2367c37ecd5b0bd6196c48186c305f6070c1aa86fd1a8d240e2f5865b11a20bec29587630232473c0ab81cf05c523662ec86a091a306a4468453f8a7e150c46d48d19aa216fc46891c711a742dc03d8d6a91a316fc32d85750af6232c295852900f616ec7db806f00da536c0ed90010d0d233e2df852a829b05346a2400d8e2e1c7c00648cd828e346a3e8c5eb29b61f42465cda11a65231600c805f023d062670181891b9122de0bd91e520411eee6a281451a350ce609585770af607ec19c8d228aff1eec51b4411882215fa19cc339182a04aa25fc4bf24550ce6095833914e922ae1678ee48117022c73d48a595ae119a443cefd059e3b7a440c1a9221121c64388e6090f3106c953457f8afe2a8a0f0ce3120aa078243ac41326ba3fba432c4ff009a2192438c1851d7d219e6f781891cc11c1e1c584cc8c67112c31942758c5209d2137c26f1eee3d641388e2c8d9f1c1c09786ce90bf0394433479f90be1e7a433c1ed278d1b3e092812300da4cba0efc6cf03be3a5a432c4fb0cba23ba09cd281295e04e242fc4a1027121769e58e4e90b3128427e48518ace32ea38dc851056110e69128706886b184430793a2800710d400140059c363b947428f05000a3bd221ac435087238d209ec13d055e1c6a42bc5671de51f863f08eaa90a317942b38de703123962426c5130a2201e2420d36f0502328a41dc5b71fdd20ae198867121ce498a40dc6c921c920664b68e7c902f0f4427e47ef9a42393a315c62b1cc60ab473547e1830a39323ebd2b5024a245495594048f2f01ec3cb41d9843e076237ec32b0df91ea64a887a88f873ad40c28e568f57254485a47a3894251b427c479fa5024a3427d4139824a048c48a81388dd31ba4566476386261d8a15cc30305711e766b1903b108d1e5e11a8611049236ec2f941ed81ca07b48a5440d89961034266478380de359201cd25b043e182c01c4769a51e1a1a3b1c30306362eb23a8c5090ad51cf629a847919891ce623c8148884f11d42b687910f1e41fc213473786062eba251c479094505260a4856c8e4741442e28f468e3311d46e5470b9f4e137475147098b5e0db2238c471191903ce3ef924901e50e262de83888e0f02d438580b68ae7008400f86cd0245148e13e8b06891f148c24790a0885b15cc21647058ce6481a380c22f064e045a37fc62f063d1bf619a8b228c6b16dc31a91708df3075c46646f18de21b9237bc12f071e133237ac6c304591bc687b939a8d9b182c36646e38c26096c21546e186262f72366c38b27591a7e18b8abe8c7f0c4c5de42d9873a0b6231ad16b250500fe34b803e8c2b03948c891e88c1b3abc6d88dde8bcb2c6c6f5400581a200121b7c5e30bda11a20ced4bd1a5e0dba0c7c18f1e2506460c88eaf033a39d22dfc65929ce026a2ddc09b06ea1b32144c289147a0c9451d45b39bae19d412e45a98cb619646bf45a586ce4c022d1c07526c90b9e1738305062a2922208ca7b082116762ba82668aa31544799459384f222322b7c6a50d89154679e85671e5906460c881971cfd152e75f8e2103263c52290c0e51bda02ca26fcae715de2c52235c0e721ba34f491144599f863a9c26e8fb0831f3aec0c78e8687eb3c6426f895e86ef19bc3388996848b349462e408398121aa2040c08301021e320ddc1bb0bb21a9468141bb87ea11ac22c854b244a1a9430781bb269a33746768cbf19ca321458c83770aa22ba40b18521110e1e1c3b082450c69154658c831117bd06ee352860f244a06ec146943d1de9152e1fa846b244a152c58c83171421152e1fa846b08b2464491286930ade154457488f1099645342a5806d016e11f22a8c46b07ea4644912856f0aa21636142828d1de915468c88163229e15422b7cb1516162c0c54c8ae68aa3333466c8c83154619bc24d83e90f064ea222cc551244a1a94307856f03760c046298c4b1866116462f858d188906ee58a8b0b16062be40dd8ae70b1b186c337907a8aa3464491285510adf526c63145518aa20c046298c4b18662a6462f4551a84a2b722a5c311130513dea1189b089df0c5c0dd44e1a71a25f226fc335066624ea267c61b289d11ae54985611e6910a67ec846a85cf29dc17f8a56813f0b9c214407d813e01f2262cf2f1e6a159c793418183023bda25bc23300550d6e25b835b06b23baa25bcefd06be3bb2255c1cd2985124e140916488b3312463144519e22386c1388ee4830739746f581831d7509de29c849904ed0f2675c81951c350efe1df83c51f3d0ef604d83c9077a368a224cce70fae17343f186ae888b0cdc789443b887614ec2a28ca088772a7429b8a8888630cac19a8a3c885b1a34336915d216910a61728078884f3f3c3a54415936e) (ReplayFast.packedGroup 6 0x8160078697232e4532101cb9b03d62f42100c803272507fe0ff89fb0a9a281a0ffc5530ab227ba0fcc28d2392124a0c4c1890bc906461978484831f06440c741cf801e482a0e1d06527f506260cf8188832f070c0e78197033e38320e7c1c31d76064c70e41c39e260fcc757417384da34520b0d059211e19c44cf415b86364f320abc2592785053e320835f27ad053600780688297003c12d941281f3151c22240f1865a472a05dd459029d029615c8584807b187c01e409da0ba4344854409b8d1e38f203dc07b23b501fe93a847a80f7172c2e440598ce6167a021c5491cdd00f6193904280770b8c49e400f8352027404d80330cb615d42bd805900fe00ec6ad86790086018c024803d0096013402e805f001e1eec05283bd00f60b046568dbd047a02ec96c83fd1f5e3ffc219839f1a0102ee03f803b0cb601ec1608dbd047a15d42bd8cad00b2356c33c804300960134023843680f7027403f803b00b2356c33c80430096029402683bd013600cc01e8049001e1eec36e86fb00f6017c05d407b809a012c024865b0aea15dc5a382c51136224c44e889f044e347c6c987851a31010e6a88059008600ec03d807e814b029410882051ad902966c982031aed01ee261815b0cb615d42bd928d058232b410d8dbd114601ec2dd85308087026c1ba807f00762d1c44d865b058a01646ad8679013a15d46c489848077016433e8dbf0bd6196c02c803b1fce0bec96785d90cfa1a8433f809d01360dd42ba8cef039d00ee02c867d1b7e01fc2ba857b0cb602941638cad0aee49f42ec80590cfa088433f8161013a026c1ba85e90086441c01d842a808701fc2bd857724fa088402c867f02c219f404e804301da00ee01d890901f1010e02c867f0aee15ec93e807f02c219f42ec86a101e202842bc8043076602742bb88c304fe286207cc5771186207a078c0590a2a14c2052c07f00b205848b2407f80b2356c33e92dc80b30294343805900fe03e444780f11aa103e632d84d681e301fc02c80a50d0e259c04d83750bd217644a9820080ff0294343865b05864b0c04e81f880b3354405286870bd6196c2ec82fb00b2052c48d8263014a196c343888f043e0b0404e858480b3029434385af013a07fc82483d7040e055c5f380f119fa026c1ba85e90bb210ac0b9814d047a01ec1e681c11a9e35346998d4b01ae0ffc97d807f06ca3ffc376805901f21d343cd850508e24c7a078cd8d01e1055e052868703fe41241eb81570cb6194c2ba857b195a0b043eb9281095a003c9648d8d1a9e070c6a58d1b09ba0e92103c1ff014a1a1c5f380a50bd6196c17d81ff040e1a1c2d7809d0aea01ec1e681c114121e6c50742078d0e09ec2d7809d0cb615d42bb857b195a282450589b1141a0b042fb8619130618ec18394dd129e01ec50741ff814a4b720abc0a525ba02943438be7014a1a1c32d82c32586226c2f582fb0b7e01ec0ab86df178507e632d82c50b7e055c95740a5814a07e496789531ab619ec1e6809b0aea09320fcc0a5259e027404d83750bd6196c2ba8d5b0cf6362417d89b3060a0c0450a807b0f29073e50a8305136502966a881cf0cf635646a78d0f013a02920e7c5d90d42233a0e1cd3f03fe35020a6c14d1a9d05ce04d83c5078e36a20abc09b06ea090a08cc331132902b60948936813b06a40fc809b06ea17a432c865b0ca617642bd809d07be02b408c81571b3e3f9c21781730cfa19e496c82c10b66081c9ba417383f202b408c8d9f1fce3ce208cc0ad03f202746a884c311a502c636e871f06f902b604e91c70516232a04ecd5103f202740e1850f076a367c0ad81250a2202c404d83750cb617642bd81190cfa0b041bc806f26ea01ec0568530823307e40e188d91b4902760e180b103f2027433e8d5101360dd432d85d90af6130c9468da5160a0b0403d9374813b02740fc81c302e6178435d88d915f6369479a409d83f2356c33e81c30bd649ec04e81571b3e3524021856500021adc8108338813b07e40e1815b01360dd42f48119023e322c00f8db9013a37020e1c1f90cb215dc2bc81c3042614448e388cb1a1a14040e783b28427471c0fc81c302e6455c2bb8579297a34142c18d55152a000421d8ca4838707e40e191c70426232c32d817b222e23b491b80431a55084e0fc81c31196196c0bd855f0ac2010c35b919925c5070e05885d9038623243508ea8838716a48e340b183f219fc1f186790162056c1598519098636fa058d1c703f219e42f080b10d76070c1f1867f0cb2196c12f88e50a26232c161821301124b0c3e8425f82e62a0c6e140b183f20f8c058815b04be07e433c867f0567176435091311af5097e28c84c31aa1055e9468d5082330acc0fc811902ae097a159c1f901360dd4946891522de0acc98a80428163471c0fc86790cfe17642d486a1226202c429583b08b5307e42af81cfa46e010a058c1f9262a010ca6d91e90162353400f84112306073a0fcc1a911a2196c42a89031a9216a4343896d03f1135e039895a874b026c01983c7029a0e920fcc6591b5a07e4a1084f924f6135c64b85831a0916a646889031a9221542bb857b259e4f3c2568d4f24fa34242d486fd21fa473c04d83c70cb213ec00788cd1a5a135a37ec5a90aee2344481900f05ca15d461545a991a2026c2d492cf079a21542ba8dad0dfa)) (q (ReplayFast.packedGroup 6 0x29bc53487a914e900de1c281a90a4a085c01b82450aba0d44176816508290bb61a881a9154e50c475742458d26052c25085630f46143c3619131119246f40a682bb05ca13f47eb86f7075a17020b9cf0d0d6e3cb201bc38502d606a42928217006e15741764037870a05ac0a581a90a4a085c2b184890f4600dc76989bd1e1a1adc2748ec682970e14289869d0352149410b84a10d26143c3618563048a05cc3438fef0b22053426384fd06a2117422d84550ae2052c106880682e7091428986c3070a149410b85330b5e16dc1e883bf0a3e24dc49d892708f217ec0b9451f877e0c0c53c8a6914ea1eac4da43d18a261b0c1c2821707a21714553851e8b8b144c36183850a4a085c28f816582ca059c62d8c3109ee315a28fc5130d8606a410b8351082b09e475743d1835214940b582ed86a209b47578675026a13dc20a42458a261b0c2b1850f0d260e14292821709420bb48e783f30f76363c6b1417382e60912176c50f0d26149425084fd23160f446b1843b05da1da2289c3850a4a12843498fd70a1e44c41da814d102e358a27bc47906e513a609a8c371e5911860488460870b143c9a69191094217d48d383d1256d085e1c282171fda1adc3514217870a1e8c15184a108ae149425086930d86232489891bd0d420ed410b8fd70bae311c3d6438589060a8c152856309421a4c287887d06aa510417c823b00560cec1d4838509fa11cc94787ba89071a4c1ff4275807e4ada0b5c27502d645dc27b427582d645dc4a786db04fa07a614687d482db1e1c3f3874a82d7144c3618a0d077e0e8c508833718ba1f8c83f87e70ee21cbc30d89fd102a204c28f83fd232213a43cd816d02d6444424c89d50a36174c2e283ed12d60a0c9e08275283a09cc2d780d30906078c983876f141607a4365451f877e0e8c50889fd0a3e33445e989830622253c2d1c3551225147e1df833713860fa462e87e320fe147a289c9fd077e058c3618a0d14220e8c19b8c5d0fc641fc27486c7138513a68c884e8832b138c8e781948a234e3c3088309a2a6472488b830889d7143c00044e9a3d61e6a1dfc3bf146213a427589310c0e50341898a5289d724c418d8aa489d324c41818a70877f0c5c49843818d861f52034c53300d22a5214ac3e100da1f242d18601089e0e7a0a2d161043a0094994414385261f5209ac9c1134e05bc493412194be2e1a06ec8731c11036614a8380819f033c70e40a18ce251e202dc55303410106a75927d0d0d00ce27684eb094e12a427486550a22144c050850f09a610cc23185dd0be20fc4350872d0a4e3ef47c08fb11f4a3a9c02083bf01b204d4019875b01ba07f402d8143028a39cc7c682e502410376023884d01ba3ce234dc09502f10cfe7528f8b059e3daa118c53b053608bc3a186470a7605bc19f82310fa61d0434d87890b8a42ea3e7c3f32135178630983cd04c907b62f081ed02ad0ed61da8cca8f7f44ac2bd47bb847e1a1a25bca01140e12dc4cc47a3894214623cdc79b15f20c5c4f2479b869632fc303879a8f3f06a45e5479b93ca0c6c65e434b951e0d2c4f2463fa69a4474574434b8c7e2dcc1a58caf0aa618a49bf8c450d5e1f8c83f80bf0f0b125422b4777887e1dac634475d89d200023a6c1630b111d163a6874518f91d364df874d062e2b923a6c6a7137e0c0c6178313281a2ec23a2c74518f60c6c4df474598f22d7c14186c30e3f06a477d860705190ca61948ac08dfb4dbc76c416992be3c6436d834d035225a40bd81691d5d1b8e2fc87ce8dbf0aec36ec4bd06f91aae32e84bd0585097e8a7825f155d19d66b389ba896f0cc43de416982d205bc48f4237846e12da0cace5d1c06065472345b9831e16e40cb425f84be154c2ac8cc88cbf41bc4dd83251349196e133817880870e740214659851a3bda329c8eb08ad193e1418e428c33269c82289aa8be7058c58745eb949a0c4451645e982ce2c4216cc67305b107860b3816914ed003e00781e0897f003c25f4039801e00e20f6c00f03d91786007885e807f003c01f45d9801e1b8a290c00f0a41172e007923c8b93003c33a45bf801e1dda255c00f095516ee0078dec88d7003c23545a9801e504a1fdc00f07f5167e0078bec8b0b003c4b844f5801e13d22c1c00f0d5515ee007923a8af3003c5624577801e35ca2bac00f0e8902ce00780b28acb003c486454d801e1efa298c00f109d11860078460849f003c1274519801e400a280c00f0ff90e1e007838689af003c4304485801e2252221c00f088511ee00794c288e7003ca524471801e422a04ac00f0129115e0079196811b003c0464445801e4b5a21dc00f2299099e0078266886f003c22b4407801e48aa1ffc00f0fe90fce007923887bf003c8a543cd801e488a184c00f06110f160078ffc877b003c89243b5801e40ca1d8c00f20c10e96007902a873f003c2f9437d801e197a1bcc5f928f501a60078697226201a4a57434792b20c744c6433d82ce089a19cc90b042502fe0b380be860f04a455642e387ce0024239875d0eca10fa163c33d068d0b1649a855314010ace3219456851721dc99087a284ff003c34a8d868313062464a425f99c6153466b425b82ce4fb462c40598c9e0162126c6e51701090e0078bd1232e26d2113d4cf17f2101a109c31b279108463cf912e840f003c0ac91510cbd) (ReplayFast.packedGroup 6 0x222a187c4e512520a442d78533061e24ba190c4d912650c3e01989390c06433c3c3877127f624da148c255052223244964291a1a6139212ac3bf126e0954000892d125600cc282852b1f85095649b83bf03e214cc9498929006624e449b85f91256198ca22892e806700cc49b423782d20a0c38f40338d8605a4141917703d1005e00b80328417005c28f41bd802e08da0ddc0170ca5057600b815c813f005c04f41af802e06ea0d5c01704a9069e00b858282ff005c4834143802e241208fc01711f903de00b88fa81bb005c4354079802e23ca031c01711e1018600b88ee80bf005c475405d802e235a02bc01706e1013600b88c68097005c148402b802e00aa024c01700f1011e02380f7110d011e40c8e7e804f1a541ff852a803b0c6c491401b864e0c9459e40199dee215c7784017804e005c3618142802f069c0de8017008e01340d7817f08ca23e426e81bd008e01340d7817f08ca236c437886c802f011c02681af02fe119402488e9034e011c02681af02fe119400e801b002e00644718057037a137402581bd00bd012e023804d035e05fc232804b0cf216ac43788c111c1015e0138047009a06bc0bf8465037a069c1df84dd08b23efc368812f11a901260bf81af009a011c02b805d1232069c1df830f0091017681187e320fe01749cd890080bb1554024c17f035e069c026804b00920efc23a805d1f5219f433c839d067e16ac4564027834e0efc0d58027008e01340d7817f08ca06f403088db08ea21bc5db4061808e01340d7817f08ca018429a853d11b901860de800100bf011c02681af02fe1194437853e80bb05fc0d7804d008e012423a811f01b9009e0d581bd034e017c02e806100c6009c419883d1092212c3328ada804f0c3c023804d035e05fc23280270416229a187c047009a06bc0bf8465037a069c26e88f90a7a23a2013c1ab008e01340d7817f08ca06f4013820b11b623a447386771a6e1984190830f11be216c48588ba841705fc0d7804d008e1b1402b41ab834e21120bfc17f03561b0c10541ab837a15840d383bf29b2210c0d58341107106ae0d7817f009a011c44186a082ff069c1df820b29b206ac4218341107218c40bf4341834e06f441e8845035e01341a0420b837a15820d5c6b302ff06ac0de81af02fe14b20d5c1bd034e0efc422883d035e06ac000820b0bda1acc23c817f106d12466278ea8837b21f443781a7002e009c00c8179108a231402e806110620a4c14187e0835f017c02e81af092231543078019002e1a940bc81bc892312440d3802710920c3c41a449198aa01740318491034e009c2768631109211c4190882e89db1b140a1c1a70285123625e8456837b009c00b92190a4a12320a1c845028620c20d3c1bd222e017c02e81a7008e01241aa8570837b21bc00b801902f2011c02481bd09da15c22f6c04d00921c2c7da41bd90de011c02481bc870f0e1c161453f809a01247908e871e6221b487944dd8a7e0efa246c8c50419030630d80c088c73a4c7b484dd1ed9116602680491f8a12347d94455806e1582220cbe30d510ba683f9040858319bc8ca420b809a012422c417f809a011c452855e823f21a47d44027841620a40139177104e009c3ff8463041620a402f805d009a018403186c3105a4eac30d87e50e66047c3fc817f1a6245c440f8d430fed05fe02e8061069e0a4c835411f82fe082c414805f003203ac08f919110fa20144088d0b101d05fe01387ff041620a402f804d00960184174860722ee20b433d8827239a16ac40e881f0b6211043fb40278ffe009c41686710fe6118c191882727560a142fe83110fd605fc3fd86d90b5e0c040278455041620a402f80190036018407582c1023e076c9a68609098e3fba276c6b71639118e3f68047009221bc88b85708417009c413869902d21b140a141bda22e138a013c827037a05a4141805d00c2017c0d78293008e012410586b7004d082e02f805d035e011c02482cd0fd906f63fb814380ba0184141814282ef0db43b687f0826f1874a3f40ed8a6e413a019c107037a05da001c0030e750056317917b211a0864019946702aa03b400a820b0f9d03b623185ed08e500ce8bd83e3211a086431787250be201e433c85130cfe13b4250865d0caa10cc269803301da121c00a935f01ce22e48fd82630d42404429380310582159409b45f189da4482019c03308c909f613e89548a47148c5bd45dd8d3a36ba2e2c28302d1169618b816889f70fc427d451f91f60df2119c61304660e7a289c3af22e113ee309839e89d34d443b987cc863f0c7c4da44b7809e0ffa22ec68708ab0b6c1b04415973210543b189b8882b1d8c18a830512ed10462ad8627017a1dda1f9c3d5156e1a021e8c5fb0c3e0a0c39c43ad8a721e1c3f38cf70a350e1625084fa848700dc25086930a1e52bc42383f3072a1eec2d783d708e6473c11f91a12256222c6b186c30a4a0d9c1c785a524aa0b2425b885d06060c4c1ac8bd70f7a090a0b9d1cf0b3e13ea0b2c3d31dd100de1c28525042e14cc0d4803702ca248c49b8925124e0c9402885fb02e624ec7f282ed8fce09163b8941d02d105ce49b80510aba12240b94165806e0efc0a583850352149410b853302ca15743d1848908220c0c3e18a6914d629d415d85fb0c3a1d640a4416586a222347578b090606)))) (q (q (q (ReplayFast.packedGroup 6 0x2a4404d8cc3066e1e6c51487890f0a02fc4f5409b8d8609dc35081292929016e0058bc1062627aa005c00b0c0e016c00582350c2207d4175879b0d4a14a4350809b008227b44be89e7101a20244ca861b0232478493182dd053207043f2882b0e6643fc07889e10582142c610813107da0fbc0ba81e702d103c60b484d30c36265493187eb0db21f94399873105320b7441582831a8650644f486ef0a26420415b409b8c221a4c350804113da25f44ca861b0a72026c931849509361f944f08733084e0df44e782a3288227a46a1816880b7002c117940c801707a400581a100b61e541888bbe80b7002c27081f501e2002c3cd817f0bd60c5c02d417f8c360fa414d83ac81e32bfc0d6800b83ea091c101879b053a03c40b18b3f0d26001c24a800a81e30a740bf82f705f608a42f3864f01e2133c57a831713c103c629c832318ba1f9c397861b01e22ae413981e315a64efc0f58afc81e314e462e87e70ee21cbc51487790dae186c2fe907320ae0c5c09b848112ca08ac4f0934f04e619cc078859909361d4485584e6848f06843ca831713cd06860d081e98d8607a20d0c1a104072bfc18b89ec835b0c445e241a183ea0d2c0d081ad0fd61b643f486d7040508ae3b8864f026e05a44a489e9139e08ac37f42038b5e14e42b5856d0a0618dc59f845c835b14e430d81ac834314e430d85f703421ed47e781ada1324e9c52e41a38d260a7423d41a18c36193c31d418b8a72154c1df412792ee26b425b89aa822b15b445f879081470454051856101462d6c13c8a3d16a22d4c5148789024e2d348f68168824f28f408a8b5101462d6c13c812702f600da093cb5b16a628a43c48b59272205a208ac0a316b62d4451e8553024d028e0518b4b022a0d34990412782f6049a08ac1150d862d640a3c31b02d1049e0b481a9297504565ab8001169e2d4c08a8b4d0a0a06a47994115824e2d2451e8b5116a62d3c097811516b2462418a8b5516523f7c03e412796ae2d445a9873d169d028e5a98b5116ae28f423a83eb014504563e990a5257a059c0b440a39abe05a2020c0a300820c4c39b40a380820d440d480a3022a0cdc0bd8eaf19a2059c07c845503e90456020831306062922051c61b014612640a383bf111a0f0c1898a4881470c4c1818ba6808306a41fe823d0d2608d48c8938f024e186c051811514be062c1898b9b179e19c41b98a7308ea140c5d981ad06aa2cbc02082031dbd062e1898a50822b12640a383130229051e2c393a6822b0efc52383310b12058c2d140a38f3607d402d83131499016e29c861b066e059c1b98a290e9e001c23f86d70e1a1c4424f856b00b6068c0a3850d0ef61bac37d80a3062604540c54127a71e46440d483c5048e1264093831314b22f7c5d0816723da14eca13832f0f16429428287130f1e2f340d181a10ada02e4167846f08ea2ee41ed81fb06aa3b7a093d191046a23fc91281270801091e1898bc4824f0c4c33d869314b22f7c5d0816723da14ec197878b214a1c4c36c878f034606841b0856d0172049c13d8637048e10c63cb842584ce2082200c7ef1c9e10841898eff14b22f7c5e284af0962509a1fdc0ab01b90d4e1a9920c878b0c4c5eb437f88c23eb21b8ceaf030a394213cc27908610d762a38f3c86830894a79433f9e063c042b38f0683d3193c0f443218bce1ad4810429b87d211e439a42778d861a8a0fac1f518860c0c4f141f593c60a6c13b922503ea14a214dc31b196d09de18b8af683eb07d48c08607196d08be288917683eb30044f181f506262eea0faccb916e2242c65882350d2e19c43cd81f528761f9c3b88cb50bee202c1418cb3026e06b464841f5a30232da00ac3af0029035677b80d51bd503862f385df01c20f120aac1550af501461178051127200cc49d81f50fa63f3c7f2892280a30144490835d00660144490827702c6168c14d4277806624ec0b483bf20d209dc4958589125d09de019893b02d218a411790690d5e1f9c3b8827685370c4448e4277877e00cc49d81690c52464449b8927050651f2117c03305a901461df8051123a00cc49d868d126e186c19089251a2a05a41178283124619c49d5829b0fce1cbc3b8827328fa07ac493893523221be4495892f1266199c13b432180660144a06891c80a30efc11e80331276014449389370c360a14a3e87b51f9e4eac4914051923a0144180804e80a3183c8c7891d00a20c8449583bf124a00cc49d892f0f8e248a190c033127646441df892b125e41bc019893b0be61622028c03312760c04492805123220efc495892f20de1d345e940518642014449b43218bfa24da028c2850c8600cc49d805105aa03020fac6990632462448e893303ea242c01d403384aa00cc49c831906fe00ec48e890b22a624cc35a81690bfe24dc14183bf067e1f6c3b8941d026e01441908928867f00cc1bf89390632247401d890b231224ca193c09507f50c3e1fe8479080214b486d4255806624e412a8631061e0fc419383b111790c9e48e803308490c8649c803b063211c448e430f89ca095401989390aba24b44978533124e0c5487d892100760c64330891d121624ca12ac2550abe1392148c2830fa9095618782910b5e095401989390d2a1284898850f040e358c383837506410c3e12a80330d2a249c187892d0a5a0c962509131040e) (ReplayFast.packedGroup 6 0x4615f916c801f1f7c008838b001e195426683e30cae178c305927107e219fc6b1851701fe0124a1580db08ce4cac1618382801f004407380e300ea01b4007809f0a2e1aac383400f81c601b400880e70a4a182c1c592710fbe3f741f88e310d9a00e400780210c2e02bc6b1851728562a54383829501064e240d481828107125454a808302c6448c16940e38022182c1c592710fbe3f7407f942b25c6038c1c180391ac64cac2b084648107046c04187e320fe1474502894d063a260208dc3471445038e1c5860b0fbe49c407180ff87c2121c02440e38fbe16f41c5860b28563f740e880e70a4a49c402480a90096115c03e401181ce1494305838b24e21f7c00883e1090e012408d80e30d2e0b4a071cfdd0fbe0f84305838b24e2121c024811b01fe1b7201cc3f10d2a18c401c401181ce12f4305838b24e23f74a15820f12220af428c838b01ce3f7430592712856083c48887df0a4a004407280e30d8a0afc0db40118b7a0042107c06d023615cc05740e78c160e2c93887df07e210bc85680e7015e0f8400880210a2e4eb408d84d083ef06a4757803303ee06a40c38dde83ef06a41df923703ee0dc401941f7a39e4b7c2b84151916a428c0a89335234107d60a6913083430efc0b5c337065e3062098c06d0b71046608c83bf006604c436194c5035205ac0d081f502f607dc1138283194907de0d482691d5507d609886c3035205ac8bb943f051a3aac34a822d03870bc41ff8c4e83430efc66c8c9f017a0a0c8bb828d1d564554709416b826206a436183bf0d2a00cc0b18cd102ce45dc3258243287e0a345e787d7276e1e6a098c3bf006604c40b3811519b504c60b5852b022a33ac66d8119077e00cc0d48283066604c49d88f111dea1adc140936702ef1e9c9ec416b822a00cc250830318c2115c370413199b604641df80332526089c6534119822a00cc5c686c322ee1a7a08ac31b006700cc4d88305034100ce0b58b17034204540d0942d00662844506861b133619c419190590fc61b4c0d0890b286d00ce4cd8a0d02d6068408c8169006606a418a861f0506260c48591c9141219842748a0b0c5a04c417281770b4e16bc8334177a71207ca098c457272a18b434b91c904ce0a749328387234607343438685239e069c01585850b161adc096c08f0c8104660d08115a2a650b2058c695064e4722004c10b001208ac12381f5022a17ec51189ed187a163c0e18319142e1f6c2d789590ec20462022c45706a10026085811507ce18740fa812d0012140c28780450162150c220864321bd011634583e70c3a17ec50889fb0a7a437c2b486450f261e343b5877104ed0026096810b048e04540fa804503ee2844004813113f612840bb845718e105de18a898c80130f9c30e85fb087a05dc3b387650b5e1d7c36987b500121014689863d06ea285c125928312b104c61ca839d143a04c43ed8d1322e2285a098c61d0bf61dc431c85af19e1011609684ad022a0f9c0fa8131008a02c6498841102d101162fd85550cde030481187e70ee20de410783e70c3a1dac21f80d1087a0e5c022876108061f8c36984411a26002428480b08263045412089f10a8625440984241825a128412042378fb61f9c11b4241822a091c085908507ce17ec0fb89fd061e128c3b08fcf0fb608de15990a8825b091c08583fd091204541f381f5144606843468543025a36ac11b8241075a281211bc5430c3a268c1a48c04825b0ff42964119a8be4a0a085c247022a07d4085811907fa12242968fb9075604b44984119846e042c1fe82470a5a0462096c53d0259042e0fa8115048e08dc1fe84890abe14cc275861d07fa1284028852d099613247de91cf06ea1adc17181a910fd016608581330aae0e7402c4237848e08dc13941c38bf6070c2c7427383ea0ff4244827284830f9c30e85fb0ec21dac3b8878d080a44cc1208136848f091c0fb827902d109ee3c9856c84f31a641e881a084ef3f6c0b44115822a277411589df048f06a436181f507fa3132115c1f50bf60bb40b041158d320ff4296811507fa122411581f507ed08ae08a81f507fa08ac1238119139e198c44c816884e706a479341198d2a13ac1ff88470bea222c08c83dd05761a1a123c6990a5908de1fe852e8457045434c81f507fa12244ea852d13a23ee429a89d2822b14cc0fa89d3022a27520fac3fd137905869d5861b02c2263c19586af060a268c0b58539045505860b493ab03ea080c4a0861b066a0a0c7e881610a6608dc4c985130c5e45ec1d78471133a16bc42389910732265211bcfd12756153c4cc422ba7562662101c285047a1a9c0b481c1851a0d540e041f5932e51344cc41a182d6283a0bac175034226b20bac17513f61b0c11b89f682eb27dc4d68175135a0bfc4bf41e9817a0a0c30e8475026e15143da872b0eca411c8d741e78c6211c20e0c79f00a106b60d691530d4e0d520d6c9ad02eb05d40d0c30513f105d64d6861b13e205d44cb872f0ee205a4180803d0506252c0f5947d244a27d43a285250df227844f78cc713e505fe4bf899702621f9c18a89f9058e05a43b8861b050651f43a2919113c217444f741758fce04c69d5899681f30d5407c412d93ee11d4028854524c104661c29281234d03c60969416817f05ec0b783510651026e25282a506f9016e02d800b03ea)) (q (ReplayFast.packedGroup 6 0x5220bbc191183e29844ce81a90d2a06d40bb8c0700021efc340868523ee3c920dac99d02930c6c60e401d9826064460f81f1003a1b0c60e401d981a064460f814917fa007429d830517de2d0418c83d10f2a079c5fb41498bf2187423a8c0d0a6e2d041418148833b11d46af899c8323267460986a70636307453084f706060c5c5fb8bef0f2a45dca06804082ef304c6068177183e0cdc2a38167060628a42c48bef0f12016c3ba919117ed05dea628bfd181a0cf45a0416d8242062c522414d84421ac2034c14d03521a4c3508c4f0d4610d403483b50bc9053683c8fd70d261584627913107fe070c464850f0372032c92b8b3a825b12f4103411d8426014207ec537296903ce028815b08ae00ea04dc33902b501be69d8390800b03cc11a825d2496082c1e7800300de00146dd82490d8a026c79e40f3846a0974925820b079e000c03780051b76092436280690a4e3ce404dcb2b0bb5001606c852d01361b1400287d481371a5c984867d0cfe15e417a82fb06fa0c8c0b18495091207540da8c7f18e646d42478c8e80df06a411a924b04ba026c98482fb00de000c10586c50aa21e6443380328137000c105891680df000c105806f01361b14344409ba1b201bc04d86890006082c362409b84ba492c1058235079e000c04d930905f618843628489153606ba04dc235079e082c296406f800608d41e7820b1b760924925825d043e0f842e0806f091241341d7852d035d01be1f0935e800b0d7c7c74003846a0974925824904160f3c36080f305f61a5c0018a35029a099c00881a90a5a01bc6d78050800706a49258249041608d41e7825d21121b0435d80f305f6000c2d386790d2e0df42d681f30a5a099c002806f82f2023c9ec4005877e131400980048007092411a825d2496082c1e786c101e60bec00191a3039a473c296869704ce06a483c838700561a1c047842900dd000e0d482490d7608d412e924b1b76082c1e786c101e60bec001867908524a3c7ec87a71fea14b4037c4c5029e0efa001c23505f61a5c296806f07fe03f404d86871b5e05e40ce851509d6023c3e0904d0006276a037d2cd271e36bc0ee805100de01cc7fa817681fb0df425c868681e70bc4152829d242a01cc09d88b5023a0834028852d0109032e807916101fa0bda050cf0f29aa3c4a031c19700a1009e292802703d22812013c0630142009c18c895880c7032c07982eb009e115c04d8079051a083c10c82f500c61aac35b81a9047e05e4096805081971b24013c0270a4a032a013c5250142288c07982eb0066013c01389f90a6a14940508a23143e255c14282eb009e009c0d4816d051a401a0b6c05113f21a5c4d185bf0321028610481d1006605b410b822b128e003c30280a10f2908ae71f8954842f0c640b640a18cc20b1c050420982da07a618c894c83a3250410189a082db14944ab8203143d03ce292807c801300240b6898b03d21494079416d83a226344c0809d02da25ea004c09d12f200244c4416d9c7e262207cc1d1131a0cd404e897b130205b4633872f0fc641fc9be81630b460144908893e813b26040e8898d006614e407c897f0cde126c89b878f013a44d44be409d82d207444c68981006614e407c897f0936027433791370fa618a4610910507d21f9c4bc90c10a4a262c8c489850f961f7c4c385af222625d207cc033130207444c680f900a207a4104897702f60d0c01b898a841300cc0e8898d130214e4104898b042e191c3248d371311085e0f4809d041214b4429898b0d2e03e4028803303a226344c0853907fe026c14b82a312ea00ac3388349237e20fc0b18985028a003e3e5800e841307a407c8033013a26040e8898d0a4a085c4bc8163112e25d20f4c051006607444c6898112fa12642e78977066e16240b185a3127e080c4c440f9806607444c68051035203e2079c98903a203cc4c6409d931207444c6809d131603ce1019225127d02760e8898d1302262401985390c3617e404e8979046e1dc40f486630cc225f4079898483d326040e8898d0a72082469b41d1930208ac4c486c3131600cc0f4897f03a218c4182873d12ee25e423886c883a308ac361898b00662624116897d03d225fc4bd81d10dc64e6c3308787130a1dc438487de845b08ac01981e912fe1b0c4c4898b17e21f7436b947300a108ae4ba805103d225fc099869503521efc74541e9931207a44c58033045a08ac4bd800908ea07c44bc8533025e260447b897c83d300cc115897b03d22622116c033045626244bd81e90d86262a0f4c0510bf207a40b4422b80a226041158979131205a4019853b07a108ae94986c313024c84191898b00a208ac4bb803302d208c44ba422b9316079c36442278ac2063a10cc28d0faa083e0b485c504f907dea1881f6828b184c1bf41138226148a072c2bf0289020e072808284171a5c3cb403f8a0200fa0f9c65509e903862f780e081371a5c04d4015a2f6423410c83af002a18bc23681f30baa01b47e941e18bae21d20efc57508d5039e16f80e708a228ea073c1df01cd07460048978820704ec09f84a9020614620dbc1a91aa5046e07b820b07fe12ac02f40db84b6036a07fc5e928ea315a073cf6303be3a6c1678f8681c7128420340db83c22a7a041c46b0a6209441e64075a6e21c54866404d888a455a01cc04d1821) (ReplayFast.packedGroup 6 0x2fe0d481391cba0abc783867d047e409a01ac60706a2002c028860700be0024136803505aa02fc4dd817b03523c4c01b80dd135500d617f89ae801702743088693023605ec83c9389020e0bc411a9177002e1a6c04482630016161499086b326de0ecc2cd400b813a046c0bd9079002e022404782f10352017c00581390bca06240b68c948017027408d817b020e184434982350d36197483c80170112098c01a908905e2058c02f81a90a66158c22d8281092609d42398047192a13f409581a10242140c287909d0015046e04e805f0cba046c30385a303520d4408fc59306e1046e3498173006e1f5a07fc19102090276303809d095206d204ec69307fe027206ec0330ba20bfc4c7409d8352037408d809d0a5203fc2c98f1081ff037408d8350813b037404e811b00be06a41a885931dda3c5407f8283008205a204ec0dd0236017c0d4812306a2164c72881a906a2164c78a813b01fe124c0208efd055e027208dc23505f503fe0d4859306a604ec07f809d05fe26da06ec17b00ef0d548cc40078066280c0038a2080bf1844349922500ee046c1ff815306fa14a42bb84a9094e055c02f80dd25a63eb41aa88b6823701dc91286110d2608bc28c87a302f6054c25484a702ae017c294857701ba4b4c7d64077a2ee1b0c14e817b0cba489434980450b2604ec03b811b023e00dc0a28528823f184414e86930cba01142c9813b023e0a8403b81bd073e046c0bd81f7035248942e3845f08963eb458980a0827706a42b180d91e2501de349865d008a0a740bd82a103524894308833b0752171c01b8529084201dc140854d0276101c2b8820d00a1055e9128693095212842538153005602ac29440778d2616cc12e820d00ed054e01480210235053e84385c103a64d820a4c4df02922b8c23a8aea821f11f421c810481c315fca1f8547172d035e3518693053a070c0d740d5a7b215fa069c169041e070200dc01b01460cb45f540d1914245540df40cf862e080a052d177035221c403480a4819b12b41ba8c7521c5031e1468290802b14cc12f855b0aa6005465040b3895a031c0879225274a06a40598acb0b1a2f6a059c4ad018e04349d281a9244a02cc08780cd019e4ec48f690a50f1e3ce483c8533035212b434b86c324be15b42b1850308de1df4133817901120e6c9a68392819f29542c68a26819b3cd40c5853b14b21b0c1fc40c7895a4e9425686970fae06a472d40b3895a043c91293a5062e2b2201cc6c30ac21a4c13391e520f24e240d480390cba3a84178820505020d6a01cc03f0d26099c015808907fe1f5c20381cf08f60a04343921b041618fc88e8529052a00e2053c693239e06a436180a70166031c9c4907901f600ac04780cd1c3a3a1c0cc8f1305e2473c0d4803f06fa033c0d784bd1791033e1be94af01c6073c1408180819b1a4c8e781a90d862a54a578407039e0a040a740c78d26473c3618ebb152a52bc2428864816705ec75d85470a76316a053c1a905d605ec3618ebb06060b52021c6730085021e8d48034810705ec91b88b304c101d61f5839d0a9235e482040559dda3bdc0cf8e1280a74e240d3404d89c60142006c0cf001a48dc069400d819e00342eb8d570bce013470e80d11dee01d40e88ee6801b02cc11e80751dce033c0538f3b00aa014c0668d5701063bdc0688e1d010e4c540be80c725b60ff420e840b04663c842198f1b03be0d9476a837b001a16043a987570e3a0e840e58597055a49f478340b380ea3b9c06780b31c3a034477b8215294102ce97180ce80eb02cc05380cf01aa38740688ef727063b540d88f3b019a0384789827101ae0f4c1ec93731e423c6c11e807481c3355c06780d51c3a034477b80e104a209649b78f3d2546054c1e686b50add054e06a8e1d01a21bf477b40e181aa387406886588167035470e80d11dee0a3406a8e1d01a23bdc06780b304e23c4c6ab80a727063b540668b691e0e0ab411e825904a222242cb938708863cf41e686b50c6502ce06a8e1d01a23bdc06780cd26f2035470e80d11dee033c0538f3b019a3b5444287210e2e02cc78d858126e2072411e82a9051e39a41e5911e81673b5444287290eb61c8438b80d51c3a034477b80cf082e055c06680cf091610cc1ec84171daa035470e80d11dee029c02a8d57016640bc790938707420d8c2c8838e816702cc290823d06d215f40e340d78596054c78382210091035691b80cf9bd6033c06b8f2902be16d406a8d572452111c229824f01c217849b7904c83a30334420415f851a03520a9c2d105963a1c0a98f06814f057c70e80d1014e3bda0afc15f014e035404392191e69029e053815f9e52035c6f5815f0446412a069cf2901a63872013c52d004e14aa0e6c2bb0dba4f3a049c1cd01260d340504093839a05ec04992370646065c14441cd8bce073417c80a120420bd41ac82a5067e05e406580890e3507361aa86c30aa1024e35680930ace1a420e1c67d070d06d6349837c833b17d40d74191841a106c3e141778cee194495e414988f22bca097cfd722ee076a00ecc1b181a064460f81490c5a00740bb8bfd0aba304c603873d17ee04bc60e830517de11c418c8794825f00740c88c1f02ee2ff42ae8c0718261cf45fb80010d8606a40978f330a0a300a0bbcc1307d6067453041498322307c4ce81770d86))) (q (q (ReplayFast.packedGroup 6 0x70c30786a5000e076c01c8023015e10840369375080e19ec8d14023800e0a34011800d2322016c0d4800b277a1ab40898505287d00e6003800d006e0a3411d803503721a4c0d4826705e6050c33d835a806f00d4006829d004646445e482fa804700d4006829d037201848c880070c1e1a949c7911d0d26115c084869b094e01740d185770386008c20981e126ea19ec8d192e501c60a5427f4023806a003414e81b900c24644003860f0d4a4e3c88e83890d26070c22b8057051a196c044808f034606a421580ef0976027c343400d835205ec0068041009a002c34993bd0fc200dc01184d70082001c00593bd0faa01343f08037004635ac77892e3008a00e429292e501860efa01cc69d006a001c34980b7121e16a425e86df098e00d4003800b0d261a1c2e485951fb218bc033830b0291008e00386a5269a175c3078063016a243c038802300de067400386930a1e0efc0aa8082806f010477a8041009a00e42b080410016013401c87e10d2600dc29281cf017d00de01b85288073002c3f093bd000e3bdc277803900910136020838080933bd46b58018808b002c00382d680830104022800715be0a0c0514045862e002a020c303001500e6349850f090900d601a86c3008100d601a800b035200e410686930fae002c01a81a9007208349408455295e2a54348404180d6010434983b48083002c01c8035110100e6003803900160a34361803503521a4c35183b508460c4c374403980164e240bd80350352001c34980450ac6099c0bc8049009a0b6c01c80411b5e0254227828d084615fc374812917aa076409e40398092011401c817a809b0124022817b0072012400580450d26099c0bc856302f600d40d48007008236bc3f780950cf6113c1468c510562108c31b81290afd01160d48007008a3e6c80781391f9a2a540c04049801601a40bd4045801600d40d480070bca0a340708422808300d400581a90bb900d63498425006a1b0c02080450f06018a020c04d0d2601240038073016a003402081a900f60f7c58782ef06b501ee003807324a602d2039c04900c600d400581a90d260234054869d021d018e0038693016e02bc307808c809b1b0c01a4049806a1b0c022c3550bce0be4020c00b000e0ae201ac035008a158402080070f0635d405b4045806a313c350843502950106153800703724f0a01ac1710016001c36780a4805b14ec078400b8016001c069400d800e0a32005c0070d860862003c60706aa181c026802d001a058c020800b00660124022919100b6125c0038169006a08d43089153233203e414b81070cd6018c4578719085a274c03f8a0080c700b4005860722ee01040198049009a01148c8805b02d2454c07c866b23320a5c0068163092e141450389a50d1e0b740bb8d8b0cfa3652026c0410c0e0fd2024c9fb13ee06b40bf4045808205a401980350c0e01145038a03138219bc14184790bf60302022c04102d200cc01a800d02c6181c24d82c1000e0f444e64041805a181c02083bf0626503400681630c0e002c5988bdf178e2f3c19988ae808300b40068693008210c4303800b0ac206a401a9225001a1a4c9b782811f361794825861503da4a8c5828092808300b40d4829d008a4dbc140814d0082012476c848725110116006800b005a45dc349829d0386181c2b080351e624894308820b074e0604044826706fa0734015804b06d639744b1805a80830034005802d22ee1a4c14e81c30c0e15840d480350c22053482585e501f6024c34d40358c0e002c54a402d82f600360d486070016158430385a3001601140ba804d064600b4019860700822a5401a8ebb1e62397407a85050a12141c00687471f9e0bfc60589ba801b003417f8801136e4bc414382e106c101360168045008200d448980ad00c600cc303804d0cbe0282026c00b02ea181c54a85b5009a3e547388f9109b6135417f82b5055626bc03d89ba809b181c32f402d8c221a84352804105524a0402280330c0e002c54a8035047a02b402680732322131c98a8051014e00347988e871bd63c6c976802d078e1bb49bb81fd05c24b4c9ea825d0cf60392039c60700162a5434981cf024a060403992d2815b181c0058560808b0c4c020c045015a0434303800b01ba158454a8ebb0c221a840c38deb246e06541df8a51149e295439e8041149502b6303800b0ac22a5405640dd81ba181c00585612392181c0058a950b263c4a022c045001103768e48607069d01168e4800b0d2603742e5804481bb472400580eb24f60116303834f0c0e002c1138050806b01148bb867d01ba00d40049225098603aa01ac607008a046c8bb867d0cf2037430886a5098205a420792830d2612d41be82a90b3e047c01a821b2429047e30391770cfa02fc08dc6070b4503760058c8b160a0a4c02291770cfa1a4c24280eb0012184435282a900162c148bb86790cfa14a406e820b224641ac210932881bb181c05fc34f06b501168bb80dd0c0e1a4c05f922503864724292865d090a011206ec6070d2645dc05f922503864724294865d09860116022811e817f181c0058693152a167c2b080ad9cba061475d409d8c6213ea02fc1ed041900d61a7862a8017027402f81a90016002430382d5006a0a948bb9225017e02b40b483f50b460d5414180391ca23bb415784931df9) (ReplayFast.packedGroup 6 0x468c0f38039239e0052027c0db0f5e03aa020c00d01e100ae08d806a800b4f64042923726ce0012011c55d08d1005678288ab1d09003618d8051002a003418d8305062a0354004804f06322c3c0b18041129a008c4ac8553066200aa020cb0f02c64664485832313fe00748f38a16805719c48df401586360c1418a80d50012013c18c8015001a01dc4ac400d8636035418283150012013c0b48333063200cc0d4800d129a001ca60400d83524e3c34b91c904ce05e40158b35017e52ac79c85330612095c006402ba3921a5c1338179011e06a41ff9031005600e474294ab0336386a015d1c90d2e099c0bc808920f2466411a81a90082079c0158053280e48a41de9230802b19842ff833721220c6c35383370cc217fc00a81ff06ee478a00ac0d506360c1418a8009009e1a9c5878337271e134c0dd80e1012e19c435386610bfe478c69380150589038619b831b060a0c5406a8009009e1a5c4cc89970aa60ffc224899481ab0c6c00740cda0fe1b4ca5680ec81030f2479a406382363ce201ac5f90bee015a015c613074e0fec015400f80c6046c01a80e10066014429d800f1e3200d4070806300a206a40b7817b13b1018e01a800f00a204bc9044035860a003e01989b7006a05544dd805101aa003c4d989af0a7646243e990a501020f941f887b30a36018c30c8175092a055c27581a5136902064d780d5001e26cc8c487d3214a00d40aa89bb0fb61cbc3ee86d7010215740ba87b30ba6014431881690ee217e4141833327160c7a040c03502aa26ec02889af0a7603540bd86310d2a1b0419181a90ada0c6475d846f08f2250c09a846909f602e40b48229022d003e4d7803502aa26ec028810b0c621a5406a853b28ae1f643e98755214a003c4d58619017e0fc4305839f010211bc66093e906ea48dc259887b0aba05d2040c10b21d20352007c10b01aa515c3ee86d70fa642943ed87710ec200d40aa89bb00a214ec2fc86310d2a1a2c007806300722bc423c80a326b2502424a864d093a187c04080cc801f0fc47ee87df07161f2c00785d90b5e26d4237948c821700d40aa89bb0d2a035433286610cc600244d989ab024e26dc4d7873d00c63f7c0074035935203544db85f908ea00d44d58bf1048a1f6a01ac155137626dc085806301aa26a44d780350cca198400489b31fbe002a01ac03502d1055606a89b70bf205544d49083135d055606a816d136a19b44d78155156a018a0b6c1731366186c0b887cb0b6e269c8bd816d02e905ce0b989ae82ab05c406a89af136e05cc4d9860b071620ec00789b5233a19b4004866502a905ce06a85390cc2071469b417181aa26ac0e281ee82db342c4d740f785420a7c07b83670355021e043824882bf188417e823e82bb3aac77681931c25056e046812b012a01f403f805900e1055e2d88b3320ca344a0aac5391a6d01660f5862500b1018e031831b134d03a60748fca82a71a140ae868081bb02fc4b08038804b30a44288182804300840128200804f080c06e4007800e009a04dc0070135053600381b281e7001c079411d800e047206dc00701b5052e00384148293001c0ad4145800e0c1a04cc007013100ee003803a8287001c6d2413d800e206a09dc007162d04e600382e68263001c379412f800e4fb2092c0071911048e00393da8243001c5a2411f800e4f8a08dc0070d89044e0038c22821f001c5fa410d800e2e12084c0071725041e0038b3881f7001c54b40f9800e2df207ac007188103c60038a8a81df001c52140eb800e2992072c00719d503860038a0481bb001c4ab40d7800e268a06ac0071371034e0038a1a8193001c4ee40c3800e272a060c007143d02fe003852a8177001c54f40b7800e2dd205ac007182d02ce0038ce8815f001c55840ad800e288a054c00718c1029e0038cce814b001c53b40a1800e2aaa04fc007194d02760038b8c812b001c5564093800e2dba046c00719a9020e0038c2680ff001c655407d800e2e5203dc00719f101e60038c6c80e7001c6704071800e33ca037c00714ad01a60038b6480cf001c5404063800e30e2030c007158501760038a3880b7001c5544057800e2852024c00718c901160cb818f008a012405d804d82064c8403680c88093065c91b8049008a470c0c791cf041a09b47894049832e48dc0c791cf041a0e8c0cb9237031e473c106804905f246b499091788093065c02481310191012699081750a8200ca022c197246e063c8e7820d000e00245cc81b312261b9a020c033071a02741d54039800e14b201bd46310b100d6a2b87db0ee21dac2fc853708ea25747ed864d0da9008e0038ad906362502006c0890009002e03e8007806a003414e8023000e2ba417d852900f2115a003c023001a002c003805b0a5202ca003c037035200d4006829d0d26001c1ff80d6800f003401a800b000e00e401b802304a606a40208a95091a1792020c00d006a0a742414039801a00dc01a829d0d2615841ff8023001a518401a4037801a00dc17986f4806f001c0068035051a0a7401194610f4606a43499021206200dc047803906421adc04a869d01aa3bd201cc00d006a4e3c01194610d46123401a800d23463fc410e812e806f003401a938f00465184025827e804700d40068457001a00dc11c800d006e08ec01a919103461a4c14e85770372)) (q (ReplayFast.packedGroup 6 0x4e00983150219004e316863102c601140068109012600b423a801b016e01ac359806701f1001e000800d0b4a0182002c0011226470c00680610622041a001d27523320a940d3400180060a340008913000a000c140803d0d2e0a3400091c9087622c435a805f02090016001828d000200f445882350502014448986b70d6a0bec15182a50206069c01c80048003000c01e88b105020a340229367000e1adc35a82f10f4e0064009800127b20efa009d36f051a48a42388ed8800313140098000803308d434b81ed0072184c029926f271202c42ce913880271a5c1ff80bf27b2010a003c003050200f434b828d22a610ec9b388b1046a0bd43d38493054a001c359939f0b76014c12780391b5e01441998036800f22c41468045003a000434382230086412c02081890011000e0228283007a1a5c021800700061adc0d482cd0116099c3bf40038352001c021803d0d2e4f7c320923722aa004c94d82f10006016409d81c30031001e021803d0d2e473c0d4804d003e1ad43e785bf0232006477a869700da001c1798055073d01b62048038800f00e41d8841b2216001a02ac4190071007e00f8054809b00f435b86b3008606a434b91cf003e05748188101273e479477a839f007202fc20f8d62803f013409f814100da007a01ec0710f4a079402281f1022a0efc05a8119007901c6022807105061f54140903703f201cc898849080e707e402280010d0901c600d86b906461a5c022807108ae099c3ae86850d020b6c2d7804505060d8406387491216014c3b88125278101c6022829100361ae434b8281206e124c785843b1cc20abc004886703da3ce2035c62300e9016609e814c809f19540714045801a0304072804500f60c0c03c811b012a06a4035814506b90116022804f0d2a0304072805900e601f404a81a902ce0cf403f855d264231ac79a82f107fe02fa02cc073012a14ec072404f81060254022807d068a013c03d8059011a04cc03881290d6e3a6c4128f1080e30234099804f00f603942a086950b7e06a47434059809e01ec02c815b0abe1e9202cc04f00f60234022813303ca04a475388251e71013e039808d0ab203040b38cd319be1c3c2e682e8808b01e418180c0803b010c35f80590cf219f499086c1009e01c42f385d7008a21dc8e6901f246a4fd4023801d025616c4006811280e31afc02c86790cfa4c84360804f0d2a21dc02280670bce175c2b2814b05ea407c91a865d27ea01044a28fef008e007409585b11739013e8ab804e80b31b042f39321008a046403884c5245212241e7805902ca13e2038c69510ee011499086c1017e019ea5784a107fe211c287879d020240ec26482111d42208c3c083d7029d016632e84a923324ffa027c08701be0922022c04500871a9c006802280834f5c15793d2806f18ac16480088037006c01b86bd0c62010c3ea8281009e03a4020805901a22fcc2a54059801a03ea027c01b006e00040274043803600dc35e86310222006c01b8043009f00340464043803600dc14180f916f217e45bb80cd00ed010606f8fca8037010486580370d7a18c41ea80010a06013c00d805900ce0e747c98043166d019e5ff832d23350166a288a630d05013e865803700820004006807080830104342801b006e1af42f385d721961a543e285cb00ce013c3ea826b08c5013e3408685044a4dbc825828d0926421c0eb82648083006c01b86bd0c62432c7fb83b9076e2adc014868924fa4dbc137401b806e1af431890cb0082000400d8b8916d645f437287a120fe4e6c5bf401b803600dc02080010d7e14cc86586810b5e013c02c8108809f11d416c87230dc9006e02780370082000435e863121961a541f986850036172c033cf971f25013e02086bd0c62179c027847500ce024a027c0370082000435e86310bce1afc29990cb009e0164033c31520422cb202cd17d0bf20db43dc87b720a20334126404f8212024c08683eb22fa0b62020c6bd0c62432c5c88b6d1706010c90186f0807b029c04f8059016500de02780850146019c35e86310d4e023c01b8023015203d40688475017a1c0c71d803d02a500de35e86310d7e013c0338085011e185c29985f9012e0efc0208a6f07d611d444880cd14da1d9c2758036811f023c53a4097809e019c35e8631011f0344381817b031902160278305023e45fa03bc79101f9019e34a81f500cb02fc035404f8d7e013c27886bd0bce057c342404fa4ea1af431885e721961a54810847705ea07ec8aa826720f219740bc8089009e143c05f80650352039a032c0cb035236bc16f8254809f1a049bd84fc803f007c062403da5260192008c21d0021008e0578015809e048c00a8771012a0efc08e8023008211d42e185af239a01bc18980508047047409180150ee20254077861f28fa019c02790c10e5e18c41f881e7014a00f438081e301724efc05080770b5e170c237846700460e5438280fa80ef473409c404f824600543b8872f012a03bc30f805b0bee1f3431d863d014216bc9fb81e3007a02941df947d08ea019c02081e700ba04843d84015877e005439f804f00a1005604a801508f2019c23a804103ce017418b8050802b1cfc0288015009f029402780ee802b014413d8749017614d429b80fb00824c8419180eb0352048c1b08149023a0b6c9c7829d2996) (ReplayFast.packedGroup 5 0x2402281a90006001400386970002002c09681ce8017056401f8205009e06ba003c0050006052c15d8159002206a40058007023619ec34a91cd039e12fc36f8303001a1c9c0244007800a000c0a582bb035235741be81311e710016002811b03520d5400d40058352000c0028687239e00040a58007069a37c402340058d2a13ac24240038352003c000800320f21a5c08d88671e720eec04480bf002e0c34002400f82f60414001800f0015000e0018105041a004c2b0400f8002052c00780bf09d606a400a817b0419005601c80bf01ba02ac025400f80520082004c045001a00640078001002a086411a81690d2e02b40b082830fce1dc400e86130012034c80a8635019200d409b80328013003c00080ad02c21f9439980d7002a08640b4880b1a86015c4858008803b003c00080ad02c21f9c3b881690506187c04c80c30c7a11e40194019801a007400780ad002a009c032869709420c9489888c90a1e115c01c83b5081a33ec3c1929706821c1c1d891290b421eb200ac019001d001e0068001021e0c0c06b4003802a007c8e781a9004600ac0168039017e00bc00192370b7e046489784130049000e00381a900060d340cb402f800e06a4001802f06ae065a017c02d017e00e40158023000e052c0d48015003e473c91b8183152a0364250912f07fe13e420f80f7012210da016c02b002a06a48e7800310c648dc040402b800e003a011c015003e1f3a003c1a90062005400f87cf002a473c003802f007206a40168007003e00ac91b81a9002a473c0018033004616fc306828b02d5001e05f8006805f06a401780bf00630004031402f802a1284454402d899a104c00c8550805706a40018197004700041aa401f8352000c1e08695003e03646ab401f804611346ab802308de1a5432a800307462a5427c801f1aa6050c07f40238d2a1a5c00a84f319a234e406c836f02a234d200fc039036d005600f81a9069a005200fc0030352000408d802e800b000c79c8867246e00c400280dc803b0004007401ba2fe0d6478540198002046a00ac18f0005004e05f80390842358a003c001005500161d2856080070034022800300b603ac01183310ce21a3482d87e3000a01bc334849501e5001601d801500460d548a980cf00b9000e01d809b00a100060018001000a00e40d48043001a04349f0809c800b00040b480050c6211c4003831700c1001e0008146800b00340008169013a0004086809307d61a9c02284751abe008a001c0450002010c0028163000e454c34b801300061b04299801900360034086401b801a01a423c90970d8d004e00c8013001a041a00cc00d0139))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30127 : (runProg 6 (evenMask 217) (s30127,get4 s30127 0) p30127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h79 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30127 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3995 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R Z4878 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1945 u46 46),(R (R Z5465 u91 91) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4222 u87 87) u109 109),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1187 32),(R Z5000 u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2050,(R Z5687 u112 112),Z2050,Z2050⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7194 u16 16),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4636 u109 109) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5157 u109 109),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R Z2241 u123 123),Z6002,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3418,(R Z7438 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4791 u78 78) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1743,(R (R Z5287 u87 87) u109 109),Z1743,Z1743⟩,⟨Z2576,Z6470,Z2576,Z2576⟩,⟨Z3733,(R (R Z7684 u46 46) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4033 u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R (R Z5499 u91 91) u120 120),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R (R Z6945 u16 16) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z250,(R Z4298 u120 120),Z250,Z250⟩,⟨(R u121 Z1271 121),(R (R Z5035 u79 79) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),(R (R Z5728 u109 109) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3206 u94 94) u122 122),Z7275,(R (R Z3206 u94 94) u122 122),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨Z490,(R (R Z4735 u78 78) u79 79),Z490,Z490⟩,⟨(R u30 Z1520 30),(R Z5183 u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2320 u46 46),Z6186,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3500,(R Z7471 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z728 u16 16),(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1788,(R Z5326 u91 91),Z1788,Z1788⟩,⟨Z2645,Z6642,Z2645,Z2645⟩,⟨Z3786,Z7801,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4096 u79 79) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,(R (R (R Z4933 u79 79) u87 87) u120 120),Z1079,Z1079⟩,⟨Z2003,Z5540,Z2003,Z2003⟩,⟨(R Z2885 u64 64),(R (R Z7033 u46 46) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z303,Z4388,Z303,Z303⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5067 u87 87),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2173,(R Z5779 u120 120),Z2173,Z2173⟩,⟨(R Z3263 u123 123),(R Z7339 u46 46),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4753 u78 78) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1568,(R (R Z5216 u87 87) u91 91),Z1568,Z1568⟩,⟨Z2408,(R Z6298 u16 16),Z2408,Z2408⟩,⟨Z3595,Z7501,Z3595,Z3595⟩⟩,⟨⟨Z864,(R (R Z4841 u78 78) u109 109),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z5378 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u120 120),(R (R Z6700 u46 46) u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3832,(R Z7842 u64 64),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4174 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z4960 u79 79) u91 91),Z1125,Z1125⟩,⟨Z2023,(R Z5570 u112 112),Z2023,Z2023⟩,⟨(R u57 Z2951 57),(R (R Z7081 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4536,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1405 32),Z5113,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2207,(R (R Z5833 u109 109) u120 120),Z2207,Z2207⟩,⟨Z3353,(R Z7415 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4772 u78 78) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5251 u87 87) u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),Z6354,(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3675,Z7599,Z3675,Z3675⟩⟩,⟨⟨Z916,(R Z4859 u78 78),Z916,Z916⟩,⟨(R u68 Z1863 68),(R Z5404 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z6785 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4009 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R (R Z4883 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,(R Z5476 u91 91),Z1952,Z1952⟩,⟨(R u117 Z2784 117),Z6914,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4236 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1202 32),(R (R Z5008 u79 79) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5696,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7200 u16 16),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4668 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1507 30),Z5164,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2249,Z6050,Z2249,Z2249⟩,⟨Z3428,(R Z7442 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4795 u78 78) u120 120),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1750,(R (R Z5293 u87 87) u112 112),Z1750,Z1750⟩,⟨Z2585,(R Z6490 u64 64),Z2585,Z2585⟩,⟨Z3739,(R Z7719 u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4044 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z4907 u79 79),Z1023,Z1023⟩,⟨Z1972,(R (R Z5505 u91 91) u120 120),Z1972,Z1972⟩,⟨(R u53 Z2821 53),Z6976,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z258,(R Z4334 u91 91),Z258,Z258⟩,⟨Z1288,(R Z5045 u79 79),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z5737 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3232 u64 64),(R Z7291 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z499,(R (R Z4740 u78 78) u79 79),Z499,Z499⟩,⟨(R u32 Z1556 32),(R Z5194 u87 87),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6214,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3506,(R Z7476 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z4815 u78 78),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1802,(R Z5333 u112 112),Z1802,Z1802⟩,⟨Z2662,Z6654,Z2662,Z2662⟩,⟨Z3799,Z7820,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4116 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4938 u79 79),Z1088,Z1088⟩,⟨Z2008,(R Z5551 u109 109),Z2008,Z2008⟩,⟨(R u57 Z2921 57),Z7062,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4400,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5080 u109 109),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2183 u122 122),(R (R Z5792 u109 109) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3319,(R Z7393 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z560 4),(R Z4758 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1572,(R Z5223 u87 87),Z1572,Z1572⟩,⟨Z2412,(R Z6318 u16 16),Z2412,Z2412⟩,⟨Z3617,Z7513,Z3617,Z3617⟩⟩,⟨⟨Z888,(R (R Z4845 u78 78) u120 120),Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z5386 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z6716 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3840,(R (R Z7851 u46 46) u64 64),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4190 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R Z4967 u79 79),Z1132,Z1132⟩,⟨Z2027,Z5579,Z2027,Z2027⟩,⟨(R u57 Z2955 57),(R Z7117 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4552,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5132,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2216,(R Z5845 u112 112),Z2216,Z2216⟩,⟨Z3372,(R (R Z7422 u16 16) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R (R Z4776 u78 78) u87 87) u109 109),Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R Z5260 u87 87) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6398 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3683,(R Z7617 u64 64),Z3683,Z3683⟩⟩,⟨⟨Z930,(R Z4863 u78 78),Z930,Z930⟩,⟨(R u53 Z1879 53),(R Z5419 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R (R Z6789 u16 16) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4020 u78 78) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4888 u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,(R (R Z5487 u91 91) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2788 117),(R Z6932 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4254 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z5017 u79 79) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5709 u109 109),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7223 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z461,(R Z4714 u120 120),Z461,Z461⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5171 u109 109),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u124 Z2276 124),Z6114,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3465,(R (R Z7457 u16 16) u46 46),Z3465,Z3465⟩⟩,⟨⟨Z718,(R (R Z4801 u78 78) u91 91),Z718,Z718⟩,⟨Z1762,(R (R Z5303 u87 87) u120 120),Z1762,Z1762⟩,⟨(R Z2608 u122 122),Z6510,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3759,Z7779,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4056 u79 79) u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4914 u79 79) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1976,(R Z5524 u109 109),Z1976,Z1976⟩,⟨(R u117 Z2846 117),(R Z7005 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4354 u91 91) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,(R Z5056 u79 79),Z1302,Z1302⟩,⟨Z2151,(R Z5762 u109 109),Z2151,Z2151⟩,⟨Z3237,(R Z7299 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z509,(R (R (R Z4744 u78 78) u79 79) u112 112),Z509,Z509⟩,⟨(R u32 Z1560 32),(R (R Z5201 u87 87) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6232 u64 64),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3566,(R Z7480 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4819 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5354,Z1813,Z1813⟩,⟨Z2667,Z6666,Z2667,Z2667⟩,⟨Z3808,(R (R Z7829 u46 46) u64 64),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4124 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,(R (R Z4944 u79 79) u109 109),Z1105,Z1105⟩,⟨Z2012,Z5557,Z2012,Z2012⟩,⟨(R u57 Z2929 57),(R Z7073 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4416,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1358,Z5087,Z1358,Z1358⟩,⟨(R Z2188 u122 122),(R Z5801 u112 112),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3327,(R Z7405 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z577 68),(R Z4762 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5227 u87 87) u109 109),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2416,(R (R Z6334 u16 16) u46 46),Z2416,Z2416⟩,⟨Z3635,(R Z7561 u46 46),Z3635,Z3635⟩⟩,⟨⟨Z899,(R Z4850 u78 78),Z899,Z899⟩,⟨(R u68 Z1848 68),(R Z5392 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6742,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4200 u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R (R Z4972 u79 79) u112 112),Z1146,Z1146⟩,⟨Z2032,Z5586,Z2032,Z2032⟩,⟨(R u57 Z3012 57),Z7142,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z387,(R Z4590 u109 109),Z387,Z387⟩,⟨Z1485,Z5142,Z1485,Z1485⟩,⟨Z2222,(R Z5859 u120 120),Z2222,Z2222⟩,⟨Z3378,(R Z7428 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z618,(R (R Z4782 u78 78) u87 87),Z618,Z618⟩,⟨(R u65 Z1703 65),(R (R Z5269 u87 87) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6418,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3710,(R Z7631 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z941,(R (R Z4869 u78 78) u112 112),Z941,Z941⟩,⟨(R u117 Z1900 117),(R Z5426 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z6798,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4025 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z4894 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,(R (R Z5493 u91 91) u112 112),Z1964,Z1964⟩,⟨(R u53 Z2807 53),(R Z6940 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z225,Z4290,Z225,Z225⟩,⟨(R u57 Z1239 57),(R Z5028 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3158,Z7259,Z3158,Z3158⟩⟩,⟨⟨Z476,(R Z4720 u120 120),Z476,Z476⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5177 u112 112),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2290 u112 112),Z6162,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3491,(R (R Z7464 u16 16) u46 46),Z3491,Z3491⟩⟩,⟨⟨Z722,(R (R (R Z4805 u78 78) u91 91) u109 109),Z722,Z722⟩,⟨Z1773,(R Z5317 u91 91),Z1773,Z1773⟩,⟨Z2623,(R Z6626 u64 64),Z2623,Z2623⟩,⟨Z3776,(R Z7795 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4080 u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4919 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z5530,Z1986,Z1986⟩,⟨(R Z2880 u64 64),(R Z7023 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,Z4376,Z281,Z281⟩,⟨Z1316,(R Z5063 u87 87),Z1316,Z1316⟩,⟨Z2166,(R Z5767 u109 109),Z2166,Z2166⟩,⟨Z3257,(R (R Z7303 u16 16) u46 46),Z3257,Z3257⟩⟩,⟨⟨Z523,(R (R Z4749 u78 78) u79 79),Z523,Z523⟩,⟨Z1564,(R Z5206 u87 87),Z1564,Z1564⟩,⟨Z2404,Z6284,Z2404,Z2404⟩,⟨Z3586,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z849 65),(R Z4824 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5372,Z1817,Z1817⟩,⟨(R u124 Z2700 124),Z6682,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3828,(R Z7837 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4142,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1118,(R Z4951 u79 79),Z1118,Z1118⟩,⟨Z2018,(R Z5564 u109 109),Z2018,Z2018⟩,⟨(R u121 Z2942 121),(R Z7077 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4490,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1367,(R Z5100 u91 91),Z1367,Z1367⟩,⟨Z2196,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2196,Z2196⟩,⟨Z3339,(R (R Z7410 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z586 68),(R Z4767 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5233 u87 87),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2420,(R Z6342 u16 16),Z2420,Z2420⟩,⟨Z3645,(R Z7577 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z911,(R Z4854 u78 78),Z911,Z911⟩,⟨(R u68 Z1857 68),(R Z5397 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z6780 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4211 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,(R Z4978 u79 79),Z1155,Z1155⟩,⟨Z2044,(R Z5676 u120 120),Z2044,Z2044⟩,⟨(R u124 Z3095 124),(R Z7189 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4620,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1497 u94 94),(R Z5150 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2236 u123 123),(R Z5871 u120 120),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3385,(R Z7432 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4787 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1734,(R (R Z5278 u87 87) u112 112),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3722,(R Z7669 u46 46),Z3722,Z3722⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z4874 u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1913 117),(R (R Z5450 u91 91) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R Z6852 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3996 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1947,(R Z5467 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2761 53),(R Z6886 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4226 u87 87) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1191 32),(R Z5003 u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2052,(R (R Z5689 u112 112) u120 120),Z2052,Z2052⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z7196 u16 16),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4648 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5158 u112 112),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨Z3424,(R Z7439 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z657,(R (R Z4792 u78 78) u112 112),Z657,Z657⟩,⟨Z1744,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1744,Z1744⟩,⟨Z2581,Z6474,Z2581,Z2581⟩,⟨Z3735,(R Z7686 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4034 u78 78) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4903 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,(R Z5501 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2818 53),Z6964,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z251,Z4306,Z251,Z251⟩,⟨(R u121 Z1279 121),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z5731 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3207 u94 94) u122 122),(R Z7279 u46 46),(R (R Z3207 u94 94) u122 122),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4736 u78 78) u79 79) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨Z2321,Z6198,Z2321,Z2321⟩,⟨Z3501,(R Z7472 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4811 u78 78) u91 91),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1790,Z5329,Z1790,Z1790⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,⟨Z3787,(R Z7812 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4104 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u30 Z1081 30),(R (R Z4935 u79 79) u87 87),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2004,(R Z5543 u109 109),Z2004,Z2004⟩,⟨(R u57 Z2914 57),(R Z7035 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z304,(R Z4392 u109 109),Z304,Z304⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5071 u87 87),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2175,(R Z5785 u120 120),Z2175,Z2175⟩,⟨(R u124 Z3291 124),(R Z7369 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4754 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1569,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1569,Z1569⟩,⟨Z2409,(R Z6302 u16 16),Z2409,Z2409⟩,⟨Z3596,Z7503,Z3596,Z3596⟩⟩,⟨⟨Z882,(R (R Z4842 u78 78) u112 112),Z882,Z882⟩,⟨(R u4 Z1828 4),Z5380,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z6706 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3833,(R (R Z7845 u46 46) u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4175 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1126 u94 94),(R (R (R Z4962 u79 79) u91 91) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,(R Z5571 u112 112),Z2024,Z2024⟩,⟨(R u57 Z2952 57),Z7086,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4538 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1418 u60 60),Z5127,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2210,(R (R Z5834 u109 109) u120 120),Z2210,Z2210⟩,⟨Z3355,(R Z7417 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z4773 u78 78) u87 87),Z599,Z599⟩,⟨Z1659,(R (R Z5254 u87 87) u120 120),Z1659,Z1659⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z6358,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3677,(R Z7601 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z917,(R (R Z4860 u78 78) u109 109),Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z5408 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z6786 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z4884 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,(R (R Z5477 u91 91) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z6916 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4238 u87 87) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5010 u79 79),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2078 u112 112),(R Z5698 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7201 u16 16) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z436,(R Z4672 u112 112),Z436,Z436⟩,⟨(R u30 Z1508 30),(R (R Z5165 u109 109) u112 112),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2255,Z6054,Z2255,Z2255⟩,⟨Z3446,(R (R Z7443 u16 16) u64 64),Z3446,Z3446⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4797 u78 78),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1755,(R (R (R Z5294 u87 87) u112 112) u120 120),Z1755,Z1755⟩,⟨Z2599,Z6497,Z2599,Z2599⟩,⟨Z3741,Z7720,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4046 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4910 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,(R Z5508 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z6978 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,(R (R Z4342 u91 91) u112 112),Z264,Z264⟩,⟨(R u30 Z1294 30),(R Z5049 u79 79),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2131 u109 109),(R Z5748 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3233 u64 64),(R Z7295 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4741 u78 78) u79 79),Z500,Z500⟩,⟨(R u32 Z1557 32),(R Z5196 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6222,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3536,(R Z7477 u16 16),Z3536,Z3536⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z4816 u78 78),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1803,Z5334,Z1803,Z1803⟩,⟨(R Z2663 u123 123),(R Z6657 u46 46),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3801,(R Z7822 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4118 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1090 30),(R Z4940 u79 79),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2009,(R Z5552 u112 112),Z2009,Z2009⟩,⟨(R u57 Z2922 57),(R Z7068 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4406 u120 120),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1346,(R Z5081 u112 112),Z1346,Z1346⟩,⟨(R Z2185 u122 122),(R Z5795 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3321,(R Z7400 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z561 4),(R Z4759 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1573,(R Z5224 u87 87),Z1573,Z1573⟩,⟨Z2413,(R Z6322 u16 16),Z2413,Z2413⟩,⟨Z3619,Z7516,Z3619,Z3619⟩⟩,⟨⟨Z890,(R Z4847 u78 78),Z890,Z890⟩,⟨(R u4 Z1836 4),Z5388,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2727 53),(R Z6727 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3854,(R Z7852 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4192 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z4968 u79 79),Z1134,Z1134⟩,⟨Z2028,Z5580,Z2028,Z2028⟩,⟨(R u57 Z2956 57),Z7119,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4564 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1447,(R Z5134 u120 120),Z1447,Z1447⟩,⟨Z2217,(R (R Z5848 u112 112) u120 120),Z2217,Z2217⟩,⟨Z3373,(R Z7423 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z612,(R (R (R Z4777 u78 78) u87 87) u112 112),Z612,Z612⟩,⟨(R u65 Z1694 65),(R (R Z5261 u87 87) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6402,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3684,Z7620,Z3684,Z3684⟩⟩,⟨⟨Z935,(R (R Z4864 u78 78) u120 120),Z935,Z935⟩,⟨(R u53 Z1885 53),(R Z5420 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z6790 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4021 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z4890 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R (R Z5488 u91 91) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2789 117),(R Z6934 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4256 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5021 u79 79) u109 109),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5713 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z462,(R Z4717 u120 120),Z462,Z462⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5172 u112 112),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u124 Z2278 124),Z6122,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3467,(R Z7458 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z719,(R (R Z4802 u78 78) u91 91),Z719,Z719⟩,⟨Z1763,(R Z5305 u87 87),Z1763,Z1763⟩,⟨(R Z2610 u122 122),Z6526,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3761,(R Z7781 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4060 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4915 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R Z5525 u112 112),Z1977,Z1977⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7008 u64 64),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨Z277,(R (R Z4355 u91 91) u120 120),Z277,Z277⟩,⟨(R u30 Z1305 30),(R Z5057 u87 87),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2157 u46 46),(R Z5763 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3245,(R Z7300 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z512,(R (R Z4745 u78 78) u79 79),Z512,Z512⟩,⟨(R u32 Z1561 32),(R Z5202 u87 87),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2401,(R Z6234 u16 16),Z2401,Z2401⟩,⟨Z3575,(R (R Z7482 u16 16) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z4820 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5365 u109 109),Z1814,Z1814⟩,⟨Z2678,(R Z6670 u64 64),Z2678,Z2678⟩,⟨Z3823,(R Z7831 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4126,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R (R Z4945 u79 79) u112 112),Z1108,Z1108⟩,⟨Z2013,(R (R Z5559 u109 109) u112 112),Z2013,Z2013⟩,⟨(R u121 Z2939 121),(R Z7074 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1363,(R Z5092 u91 91),Z1363,Z1363⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨Z3331,(R (R Z7407 u16 16) u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z580 68),(R Z4763 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5228 u87 87) u112 112),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2417,(R (R Z6336 u16 16) u46 46),Z2417,Z2417⟩,⟨Z3639,Z7567,Z3639,Z3639⟩⟩,⟨⟨Z901,(R (R Z4851 u78 78) u109 109),Z901,Z901⟩,⟨(R u68 Z1851 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R Z6749 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4206 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R Z4974 u79 79),Z1151,Z1151⟩,⟨Z2033,(R Z5659 u120 120),Z2033,Z2033⟩,⟨(R u57 Z3013 57),(R (R Z7169 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4594 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z5144 u120 120),Z1487,Z1487⟩,⟨Z2224,(R Z5864 u120 120),Z2224,Z2224⟩,⟨Z3380,(R Z7429 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z619,(R (R Z4783 u78 78) u87 87),Z619,Z619⟩,⟨Z1706,(R (R Z5270 u87 87) u112 112),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3716,Z7641,Z3716,Z3716⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4870 u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 Z1903 117),(R (R Z5427 u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z6825 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4896 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R (R Z5495 u91 91) u120 120),Z1965,Z1965⟩,⟨(R u53 Z2808 53),(R (R Z6942 u16 16) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,Z4291,Z228,Z228⟩,⟨(R u57 Z1248 57),(R (R (R Z5029 u79 79) u109 109) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5721 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7261 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z482,Z4730,Z482,Z482⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5179 u120 120),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R Z2316 u46 46),(R Z6174 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3493,(R Z7465 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z723,(R (R (R Z4806 u78 78) u91 91) u112 112),Z723,Z723⟩,⟨Z1779,(R (R Z5319 u91 91) u109 109),Z1779,Z1779⟩,⟨Z2634,(R Z6628 u64 64),Z2634,Z2634⟩,⟨Z3778,(R Z7796 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4084 u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4922 u79 79) u87 87) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z5535 u112 112),Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R Z7026 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z291,Z4380,Z291,Z291⟩,⟨Z1317,(R Z5064 u87 87),Z1317,Z1317⟩,⟨Z2167,(R (R Z5770 u112 112) u120 120),Z2167,Z2167⟩,⟨(R Z3258 u123 123),(R Z7304 u16 16),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4750 u78 78) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1565,(R (R Z5208 u87 87) u91 91),Z1565,Z1565⟩,⟨Z2405,Z6286,Z2405,Z2405⟩,⟨Z3589,(R Z7486 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R Z4825 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5374 u109 109),Z1818,Z1818⟩,⟨(R u124 Z2701 124),(R Z6688 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3829,(R Z7838 u46 46),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4148,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R (R Z4952 u79 79) u91 91),Z1121,Z1121⟩,⟨Z2020,(R Z5565 u109 109),Z2020,Z2020⟩,⟨(R u121 Z2943 121),(R (R Z7078 u16 16) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4520,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,(R Z5101 u91 91),Z1394,Z1394⟩,⟨Z2197,(R (R Z5821 u109 109) u112 112),Z2197,Z2197⟩,⟨Z3341,(R Z7411 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4768 u78 78) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5234 u87 87),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2421,(R (R Z6346 u16 16) u64 64),Z2421,Z2421⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩,⟨⟨Z913,(R (R Z4855 u78 78) u120 120),Z913,Z913⟩,⟨(R u68 Z1859 68),(R (R Z5399 u112 112) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z6781 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3877⟩⟩,⟨⟨⟨Z175,(R Z4212 u87 87),Z175,Z175⟩,⟨Z1182,(R Z4991 u79 79),Z1182,Z1182⟩,⟨Z2045,Z5678,Z2045,Z2045⟩,⟨(R u124 Z3096 124),(R Z7190 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4622 u109 109) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u94 94),Z5151,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2238 u123 123),Z5947,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3413,(R (R Z7433 u16 16) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4788 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1735,(R (R Z5281 u87 87) u120 120),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6458,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3726,(R Z7672 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4875 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1919 u109 109),(R Z5452 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2756 53),(R Z6870 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4004 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z4881 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),(R (R Z5469 u91 91) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2762 53),Z6895,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4228 u87 87) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1197 32),(R (R Z5004 u79 79) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2053,(R Z5692 u112 112),Z2053,Z2053⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z7198 u16 16) u46 46),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4656 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5159,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2243,(R Z6042 u16 16),Z2243,Z2243⟩,⟨Z3425,(R (R Z7440 u16 16) u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u30 Z658 30),(R Z4793 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1746,(R (R Z5290 u87 87) u109 109),Z1746,Z1746⟩,⟨Z2582,(R Z6478 u46 46),Z2582,Z2582⟩,⟨Z3737,Z7699,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4035 u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z4904 u79 79) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,(R Z5502 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R Z6967 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z253,(R Z4314 u91 91),Z253,Z253⟩,⟨(R u121 Z1280 121),(R (R Z5040 u79 79) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R (R Z5734 u112 112) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3209 u94 94) u122 122),Z7280,(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4737 u78 78) u79 79),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1554 32),(R Z5188 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2391,Z6206,Z2391,Z2391⟩,⟨Z3503,(R (R Z7473 u16 16) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4812 u78 78) u91 91),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1796,Z5330,Z1796,Z1796⟩,⟨(R Z2660 u123 123),(R Z6650 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3789,(R (R Z7814 u46 46) u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4108 u79 79) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R (R Z4936 u79 79) u87 87),Z1082,Z1082⟩,⟨Z2005,(R Z5544 u112 112),Z2005,Z2005⟩,⟨(R u57 Z2916 57),(R Z7038 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4396 u112 112),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1338 u122 122),(R Z5072 u87 87),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2177,Z5788,Z2177,Z2177⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7384 u46 46),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4756 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1570,(R (R Z5220 u87 87) u91 91),Z1570,Z1570⟩,⟨Z2410,(R Z6306 u16 16),Z2410,Z2410⟩,⟨Z3613,Z7510,Z3613,Z3613⟩⟩,⟨⟨Z885,(R Z4843 u78 78),Z885,Z885⟩,⟨(R u4 Z1831 4),Z5381,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z6708 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3835,(R Z7847 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4182,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1127 u94 94),(R (R Z4964 u79 79) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2025,Z5575,Z2025,Z2025⟩,⟨(R u57 Z2953 57),Z7087,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4540 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u124 Z1435 124),Z5129,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2212,(R Z5842 u112 112),Z2212,Z2212⟩,⟨Z3357,(R (R Z7419 u16 16) u46 46),Z3357,Z3357⟩⟩,⟨⟨Z602,(R (R Z4774 u78 78) u87 87),Z602,Z602⟩,⟨(R u1 Z1663 1),(R Z5256 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6378,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3680,Z7602,Z3680,Z3680⟩⟩,⟨⟨Z924,(R (R Z4861 u78 78) u112 112),Z924,Z924⟩,⟨Z1871,Z5410,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6787 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4011 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,(R (R Z5482 u91 91) u109 109),Z1955,Z1955⟩,⟨(R u117 Z2786 117),(R Z6917 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4240 u87 87) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5011 u79 79),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5703 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7220,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨(R u30 Z1509 30),(R Z5166 u109 109),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2266 u60 60),Z6066,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3456,(R Z7455 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z716,(R Z4798 u78 78),Z716,Z716⟩,⟨Z1760,(R (R Z5296 u87 87) u112 112),Z1760,Z1760⟩,⟨Z2602,Z6498,Z2602,Z2602⟩,⟨Z3756,(R (R Z7729 u46 46) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4911 u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1974,Z5521,Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R Z6981 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z270,(R Z4352 u91 91),Z270,Z270⟩,⟨(R u30 Z1299 30),(R (R Z5052 u79 79) u120 120),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2136,(R Z5757 u120 120),Z2136,Z2136⟩,⟨(R Z3234 u64 64),(R Z7296 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z503,(R (R Z4742 u78 78) u79 79),Z503,Z503⟩,⟨(R u32 Z1558 32),(R Z5197 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6226,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3539,(R (R Z7478 u16 16) u64 64),Z3539,Z3539⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4817 u78 78),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1805,Z5338,Z1805,Z1805⟩,⟨(R Z2665 u123 123),(R Z6658 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3803,Z7824,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4120 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1093 30),(R Z4942 u79 79),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2010,Z5554,Z2010,Z2010⟩,⟨(R u57 Z2926 57),(R Z7070 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z334,(R Z4408 u120 120),Z334,Z334⟩,⟨Z1347,(R Z5084 u120 120),Z1347,Z1347⟩,⟨(R Z2186 u122 122),(R (R Z5798 u112 112) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3323,(R Z7402 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4760 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R Z5225 u87 87),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2414,(R Z6326 u16 16),Z2414,Z2414⟩,⟨Z3620,Z7520,Z3620,Z3620⟩⟩,⟨⟨Z895,(R Z4848 u78 78),Z895,Z895⟩,⟨(R u4 Z1837 4),Z5389,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z6733 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4194 u87 87) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z4969 u79 79),Z1135,Z1135⟩,⟨Z2029,(R Z5582 u120 120),Z2029,Z2029⟩,⟨(R u57 Z3010 57),Z7122,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4566,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1473,Z5137,Z1473,Z1473⟩,⟨Z2219,(R (R Z5849 u112 112) u120 120),Z2219,Z2219⟩,⟨Z3375,(R Z7425 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z614,(R (R Z4778 u78 78) u87 87),Z614,Z614⟩,⟨(R u65 Z1698 65),(R (R Z5264 u87 87) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6406,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3686,(R Z7626 u64 64),Z3686,Z3686⟩⟩,⟨⟨Z938,(R Z4867 u78 78),Z938,Z938⟩,⟨(R u53 Z1888 53),(R (R Z5424 u91 91) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2749 117),(R Z6791 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4023 u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4892 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1962,Z1962⟩,⟨(R Z2805 u120 120),(R Z6935 u16 16),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4266,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5022 u79 79) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2083,(R Z5717 u109 109),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7242,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z464,(R Z4718 u120 120),Z464,Z464⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z5174 u112 112) u120 120),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u124 Z2282 124),Z6126,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3488,(R (R Z7460 u16 16) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z720,(R (R Z4803 u78 78) u91 91),Z720,Z720⟩,⟨Z1765,(R (R Z5308 u87 87) u120 120),Z1765,Z1765⟩,⟨(R Z2611 u122 122),Z6581,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3762,Z7788,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4068 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4916 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,Z5527,Z1982,Z1982⟩,⟨Z2865,(R Z7018 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4356 u91 91) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u30 Z1307 30),(R Z5059 u87 87),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2163,(R (R Z5764 u109 109) u120 120),Z2163,Z2163⟩,⟨Z3246,(R Z7301 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z514,(R (R Z4746 u78 78) u79 79),Z514,Z514⟩,⟨(R u32 Z1562 32),(R Z5203 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2402,(R Z6236 u16 16),Z2402,Z2402⟩,⟨Z3577,(R (R Z7483 u16 16) u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z843 65),(R Z4821 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5369 u120 120),Z1815,Z1815⟩,⟨(R Z2691 u60 60),(R Z6672 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3826,(R Z7833 u46 46),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4130 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R (R Z4948 u79 79) u120 120),Z1114,Z1114⟩,⟨Z2014,(R Z5561 u109 109),Z2014,Z2014⟩,⟨(R u121 Z2940 121),(R Z7075 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4472,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1364,(R Z5096 u91 91),Z1364,Z1364⟩,⟨Z2191,(R Z5812 u120 120),Z2191,Z2191⟩,⟨Z3333,(R Z7408 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4764 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R Z5229 u87 87),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2418,(R Z6338 u16 16),Z2418,Z2418⟩,⟨Z3641,(R Z7574 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z903,(R (R Z4852 u78 78) u112 112),Z903,Z903⟩,⟨(R u68 Z1853 68),(R Z5395 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R Z6764 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4209 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,(R (R Z4975 u79 79) u120 120),Z1153,Z1153⟩,⟨Z2038,Z5674,Z2038,Z2038⟩,⟨(R u57 Z3014 57),(R Z7173 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4596 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u94 94),Z5148,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2230,(R Z5865 u120 120),Z2230,Z2230⟩,⟨Z3382,(R (R Z7430 u16 16) u46 46),Z3382,Z3382⟩⟩,⟨⟨Z620,(R (R Z4784 u78 78) u91 91),Z620,Z620⟩,⟨Z1712,(R Z5275 u87 87),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6426,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3719,Z7652,Z3719,Z3719⟩⟩,⟨⟨(R Z966 u87 87),(R Z4871 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1907 117),(R Z5429 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z6828 u64 64),Z2753,Z2753⟩,(R (R Z3982 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4897 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R Z5497 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2809 53),(R Z6943 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z243,Z4292,Z243,Z243⟩,⟨(R u121 Z1268 121),(R (R (R Z5032 u79 79) u109 109) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),Z5724,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3198,(R Z7264 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4733 u78 78) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u30 Z1518 30),Z5181,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2318 u46 46),Z6178,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3495,(R Z7466 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z724,(R (R Z4807 u78 78) u91 91),Z724,Z724⟩,⟨Z1782,(R Z5322 u91 91),Z1782,Z1782⟩,⟨Z2635,Z6630,Z2635,Z2635⟩,⟨Z3780,Z7797,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R Z4088 u79 79),Z88,Z88⟩,⟨Z1076,(R (R Z4923 u79 79) u87 87),Z1076,Z1076⟩,⟨Z1998,Z5537,Z1998,Z1998⟩,⟨(R Z2883 u64 64),Z7028,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z301,Z4382,Z301,Z301⟩,⟨Z1322,(R (R Z5065 u87 87) u109 109),Z1322,Z1322⟩,⟨Z2169,(R Z5772 u112 112),Z2169,Z2169⟩,⟨(R Z3259 u123 123),(R Z7305 u16 16),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4751 u78 78) u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1566,(R (R Z5211 u87 87) u91 91),Z1566,Z1566⟩,⟨Z2406,(R Z6292 u64 64),Z2406,Z2406⟩,⟨Z3591,(R (R Z7487 u16 16) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4838 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z5375 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2706 124),(R Z6694 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3830,(R (R Z7839 u46 46) u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4164 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1123 u94 94),(R (R Z4956 u79 79) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2021,(R Z5567 u112 112),Z2021,Z2021⟩,⟨(R u121 Z2944 121),(R Z7079 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4524 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1395 32),(R Z5108 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,(R (R Z5822 u109 109) u112 112),Z2198,Z2198⟩,⟨Z3351,(R Z7412 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1611 32),(R Z5247 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2444,(R (R Z6348 u16 16) u64 64),Z2444,Z2444⟩,⟨Z3671,(R Z7584 u46 46),Z3671,Z3671⟩⟩,⟨⟨Z914,(R Z4857 u78 78),Z914,Z914⟩,⟨(R u68 Z1860 68),(R Z5401 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6782 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4214 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1184 32),(R (R Z4995 u79 79) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2046,Z5679,Z2046,Z2046⟩,⟨(R u124 Z3097 124),(R Z7191 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4624 u109 109) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,Z5152,Z1499,Z1499⟩,⟨(R Z2239 u123 123),(R Z5970 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3415,(R Z7435 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4789 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1736,(R Z5283 u87 87),Z1736,Z1736⟩,⟨Z2560,Z6462,Z2560,Z2560⟩,⟨Z3727,(R Z7674 u46 46),Z3727,Z3727⟩⟩,⟨⟨Z970,(R (R (R Z4876 u78 78) u109 109) u112 112),Z970,Z970⟩,⟨Z1924,(R Z5458 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2757 53),(R Z6878 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4008 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z4882 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),(R Z5475 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6902 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4230 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1200 32),(R (R Z5005 u79 79) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2060,Z5693,Z2060,Z2060⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z7199 u16 16),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4660 u112 112) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1505 30),(R Z5161 u120 120),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2247,(R Z6044 u16 16),Z2247,Z2247⟩,⟨Z3427,(R Z7441 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u30 Z660 30),(R Z4794 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1749,(R (R Z5291 u87 87) u109 109),Z1749,Z1749⟩,⟨Z2583,Z6486,Z2583,Z2583⟩,⟨Z3738,(R Z7701 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4036 u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z4905 u79 79),Z1018,Z1018⟩,⟨Z1971,(R (R Z5504 u91 91) u120 120),Z1971,Z1971⟩,⟨(R u53 Z2820 53),(R Z6970 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z254,(R Z4328 u91 91),Z254,Z254⟩,⟨(R Z1282 u91 91),(R (R Z5041 u79 79) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2123 121),(R Z5736 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,(R (R Z7289 u46 46) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z493,(R (R Z4739 u78 78) u79 79),Z493,Z493⟩,⟨(R u32 Z1555 32),(R Z5189 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2395 u109 109) u112 112),Z6210,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3505,(R (R Z7475 u16 16) u46 46),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4814 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1799,(R Z5332 u109 109),Z1799,Z1799⟩,⟨(R Z2661 u123 123),(R Z6652 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3791,(R Z7819 u46 46),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4114 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 Z1087 30),(R (R Z4937 u79 79) u91 91),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2007,Z5546,Z2007,Z2007⟩,⟨(R u57 Z2917 57),(R Z7053 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4398,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5074,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2180,(R (R Z5789 u109 109) u112 112),Z2180,Z2180⟩,⟨Z3317,(R Z7387 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z555 4),(R Z4757 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,(R (R Z5221 u87 87) u91 91),Z1571,Z1571⟩,⟨Z2411,(R Z6314 u16 16),Z2411,Z2411⟩,⟨Z3614,(R Z7511 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z887,(R Z4844 u78 78),Z887,Z887⟩,⟨(R u4 Z1833 4),(R Z5383 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z6710 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3837,(R Z7849 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4186,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1128 u94 94),(R (R Z4965 u79 79) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2026,(R Z5577 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2954 57),Z7089,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4548,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u124 Z1436 124),(R Z5131 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2215,(R (R Z5843 u112 112) u120 120),Z2215,Z2215⟩,⟨Z3359,(R Z7420 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z603,(R (R Z4775 u78 78) u87 87),Z603,Z603⟩,⟨(R u65 Z1689 65),(R Z5259 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6394,Z2459,Z2459⟩,⟨Z3682,(R Z7604 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z928,(R Z4862 u78 78),Z928,Z928⟩,⟨(R u53 Z1874 53),Z5417,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z6788 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4016 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z4887 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z6931 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4246 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5014 u79 79) u112 112),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5704 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7221,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z459,Z4702,Z459,Z459⟩,⟨(R u30 Z1510 30),(R (R Z5168 u109 109) u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u124 Z2271 124),(R Z6110 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3462,(R Z7456 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z717,(R (R Z4799 u78 78) u91 91),Z717,Z717⟩,⟨Z1761,(R Z5302 u87 87),Z1761,Z1761⟩,⟨(R Z2607 u122 122),Z6502,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3758,(R Z7731 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4052 u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4912 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,Z5523,Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6986,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4353 u91 91) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u30 Z1300 30),(R (R Z5053 u79 79) u120 120),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2145,(R (R Z5761 u109 109) u112 112),Z2145,Z2145⟩,⟨(R Z3235 u64 64),(R Z7298 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z506,(R (R (R Z4743 u78 78) u79 79) u109 109),Z506,Z506⟩,⟨(R u32 Z1559 32),(R (R Z5200 u87 87) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6230 u64 64),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3540,(R (R Z7479 u16 16) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4818 u78 78) u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1808,Z5339,Z1808,Z1808⟩,⟨Z2666,Z6662,Z2666,Z2666⟩,⟨Z3806,(R Z7827 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4122 u87 87),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R Z4943 u79 79),Z1103,Z1103⟩,⟨Z2011,(R Z5555 u120 120),Z2011,Z2011⟩,⟨(R u57 Z2928 57),(R Z7071 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1349,Z5086,Z1349,Z1349⟩,⟨(R Z2187 u122 122),(R Z5800 u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3325,(R Z7403 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4761 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5226 u87 87),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2415,(R Z6330 u16 16),Z2415,Z2415⟩,⟨Z3633,(R Z7556 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z897,(R Z4849 u78 78),Z897,Z897⟩,⟨(R u4 Z1838 4),(R (R Z5390 u109 109) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6740,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4198 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z4971 u79 79) u109 109),Z1137,Z1137⟩,⟨Z2030,(R Z5583 u120 120),Z2030,Z2030⟩,⟨(R u57 Z3011 57),(R Z7141 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z384,(R Z4576 u120 120),Z384,Z384⟩,⟨Z1484,(R Z5141 u112 112),Z1484,Z1484⟩,⟨Z2220,Z5856,Z2220,Z2220⟩,⟨Z3376,(R Z7426 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z615,(R (R (R Z4780 u78 78) u87 87) u120 120),Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z5266 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6414,Z2507,Z2507⟩,⟨Z3691,(R (R Z7629 u46 46) u64 64),Z3691,Z3691⟩⟩,⟨⟨Z940,(R (R Z4868 u78 78) u109 109),Z940,Z940⟩,⟨(R u53 Z1891 53),(R Z5425 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4024 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4893 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R (R Z5492 u91 91) u112 112),Z1963,Z1963⟩,⟨Z2806,(R Z6937 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z219 65),Z4274,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,(R Z5027 u79 79),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z5718 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z466,(R Z4719 u120 120),Z466,Z466⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5176 u112 112),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u124 Z2284 124),Z6146,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3489,(R Z7462 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z721,(R (R Z4804 u78 78) u91 91),Z721,Z721⟩,⟨Z1770,(R (R Z5309 u87 87) u120 120),Z1770,Z1770⟩,⟨Z2613,Z6622,Z2613,Z2613⟩,⟨Z3763,(R Z7790 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4076 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4917 u79 79) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,(R Z5528 u120 120),Z1984,Z1984⟩,⟨Z2878,(R Z7021 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z280 u78 78),(R Z4362 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1312,(R Z5062 u87 87),Z1312,Z1312⟩,⟨Z2164,(R Z5766 u109 109),Z2164,Z2164⟩,⟨Z3247,(R Z7302 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z515,(R (R (R Z4747 u78 78) u79 79) u120 120),Z515,Z515⟩,⟨(R u32 Z1563 32),(R (R Z5204 u87 87) u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2403,Z6246,Z2403,Z2403⟩,⟨Z3585,(R (R Z7484 u16 16) u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4822 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z5371,Z1816,Z1816⟩,⟨(R u124 Z2694 124),Z6678,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3827,Z7834,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4134,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,(R Z4950 u79 79),Z1115,Z1115⟩,⟨Z2016,(R (R Z5562 u109 109) u120 120),Z2016,Z2016⟩,⟨(R u121 Z2941 121),(R Z7076 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4488 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1366,(R (R Z5098 u91 91) u120 120),Z1366,Z1366⟩,⟨Z2194,(R Z5813 u120 120),Z2194,Z2194⟩,⟨Z3337,(R Z7409 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z583 68),(R Z4766 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5231 u87 87) u120 120),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2419,(R Z6340 u16 16),Z2419,Z2419⟩,⟨Z3644,Z7576,Z3644,Z3644⟩⟩,⟨⟨Z908,(R Z4853 u78 78),Z908,Z908⟩,⟨(R u68 Z1854 68),(R Z5396 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R Z6779 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4210 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1154,(R Z4977 u79 79),Z1154,Z1154⟩,⟨Z2041,Z5675,Z2041,Z2041⟩,⟨(R u57 Z3015 57),(R Z7187 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4602,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u94 94),(R Z5149 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨Z3384,(R Z7431 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4785 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1729,(R (R Z5277 u87 87) u109 109),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3721,(R Z7659 u64 64),Z3721,Z3721⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4872 u78 78) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1909 117),(R Z5448 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),Z6833,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z3984 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z4899 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1967,(R Z5498 u91 91),Z1967,Z1967⟩,⟨(R u53 Z2810 53),(R Z6944 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z249,Z4296,Z249,Z249⟩,⟨(R u121 Z1270 121),(R (R Z5034 u79 79) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),(R (R Z5725 u109 109) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3205 u122 122),(R Z7274 u46 46),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4734 u78 78) u79 79) u87 87),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u30 Z1519 30),Z5182,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2319 u46 46),Z6182,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3498,(R Z7468 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z725,(R (R Z4808 u78 78) u91 91),Z725,Z725⟩,⟨Z1787,(R (R Z5323 u91 91) u120 120),Z1787,Z1787⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,⟨Z3784,(R Z7799 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4092 u79 79) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u30 Z1078 30),(R (R Z4926 u79 79) u87 87),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2001,(R Z5538 u120 120),Z2001,Z2001⟩,⟨(R Z2884 u64 64),(R Z7031 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z302,Z4384,Z302,Z302⟩,⟨Z1328,(R (R Z5066 u87 87) u112 112),Z1328,Z1328⟩,⟨Z2171,(R Z5773 u112 112),Z2171,Z2171⟩,⟨(R Z3260 u123 123),(R (R Z7306 u16 16) u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4752 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1567,(R (R Z5212 u87 87) u91 91),Z1567,Z1567⟩,⟨Z2407,(R Z6294 u16 16),Z2407,Z2407⟩,⟨Z3594,(R (R Z7488 u16 16) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z859,(R Z4840 u78 78),Z859,Z859⟩,⟨(R u4 Z1825 4),Z5376,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2707 124),(R (R Z6698 u46 46) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3831,(R Z7841 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4166,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z4958 u79 79) u91 91) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2022,(R (R Z5568 u112 112) u120 120),Z2022,Z2022⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7080 u16 16),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z366 68),Z4532,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1399 32),(R Z5111 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2204,(R (R Z5828 u109 109) u120 120),Z2204,Z2204⟩,⟨Z3352,(R Z7414 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4770 u78 78) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5249 u87 87),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z6350,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3672,Z7586,Z3672,Z3672⟩⟩,⟨⟨Z915,(R Z4858 u78 78),Z915,Z915⟩,⟨(R u68 Z1862 68),(R Z5402 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z6784 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4218 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,(R (R Z4998 u79 79) u120 120),Z1186,Z1186⟩,⟨Z2047,(R (R Z5683 u109 109) u120 120),Z2047,Z2047⟩,⟨(R u124 Z3098 124),(R Z7193 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4634 u109 109) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5156,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2240 u123 123),Z5982,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3417,(R Z7436 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4790 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1738,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1738,Z1738⟩,⟨Z2575,Z6466,Z2575,Z2575⟩,⟨Z3729,(R Z7677 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4877 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R (R Z5460 u91 91) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R Z6879 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30127 ok30127)
