import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s26650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752982736926) (lf 57349) (lf 57349)) (node (lf 130304007577771) (lf 116561923440716) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472298815684) (lf 828759097989267470) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 132507057873069)) (node (node (lf 13624270987) (lf 900806791724908574) (lf 13624270987) (lf 13624270987)) (node (lf 7852236821) (lf 1062972118612672548) (lf 7852236821) (lf 7852236821)) (node (lf 119311307415701) (lf 1098979475154960420) (lf 119311307415701) (lf 119311307415701)) (lf 16174948529)) (node (node (lf 10671579275) (lf 918828887084220460) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956079) (lf 738665109706276872) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956932425629850) (lf 1098979475960266800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17047617760)) (node (node (lf 57727649128485) (lf 112162400469046) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302181895) (lf 1044925280483049484) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 8707800055974254477374) (lf 15906676901) (lf 15906676901)) (lf 3522881))) (node (node (node (lf 1335443) (lf 112163272884270) (lf 1335443) (lf 1335443)) (node (lf 34637770743847) (lf 1008922872817385556) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 7674701296663068655630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826438324303)) (node (node (lf 113260302033034) (lf 7527136360068471586846) (lf 113260302033034) (lf 113260302033034)) (node (lf 105015642841239) (lf 116010288382000) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 792724797909237798) (lf 1777875) (lf 1777875)) (lf 16443654356)) (node (node (lf 12819095703) (lf 954863182198259758) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 8560081958509419560968) (lf 105015911309471) (lf 105015911309471)) (node (lf 2089183) (lf 8781695110963702595632) (lf 2089183) (lf 2089183)) (lf 3293453)) (node (node (lf 128104447385737) (lf 8855364999165921312826) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 1098971775351734284) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040911015) (lf 3424599))) (node (node (node (lf 882795696851320965) (lf 13087801408) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7583703085) (lf 1004399483054063624) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418185) (lf 828759098391920660) (lf 62127843418185) (lf 62127843418185)) (lf 1144045712696983758)) (node (node (lf 12013707411) (lf 954849990474891294) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 950373883335802942) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 7674638261661448142890) (lf 729173) (lf 729173)) (lf 1693419988264484952)) (node (node (lf 1351717) (lf 105561169854510) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 1071931485487333384) (lf 12953575601) (lf 12953575601)) (node (lf 876611) (lf 127555697705020) (lf 876611) (lf 876611)) (lf 3490079)) (node (node (lf 90068884532266470469812234) (lf 9371846814931498893376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 114361557975052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108608430249) (lf 3178857))) (node (node (node (lf 73733) (lf 1144037463741677664) (lf 73733) (lf 73733)) (node (lf 133603213631667) (lf 116012436029452) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353741) (lf 765702100633337892) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107241)) (node (node (lf 12282159239) (lf 9371765736944066543656) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 1071931485486940168) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007643) (lf 1071950177185005610) (lf 1007643) (lf 1007643)) (lf 14093884496544365527102)) (node (node (lf 127005875314855) (lf 1144037459110920238) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 78069352218636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1099008063799459948) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 24741897609229) (lf 8855355999663247949896) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1071971067906097164) (lf 44535388872717) (lf 44535388872717)) (lf 15906726091) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907620) (lf 131955086458956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100948774286038799349235726) (lf 7674638246268285353998) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057627309)) (node (node (lf 5167751181) (lf 1144001175226794014) (lf 5167751181) (lf 5167751181)) (node (lf 11437512784544503578646) (lf 1004399485335765034) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406084) (lf 1062939679261163556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846332147)) (node (node (lf 1269909) (lf 102266124582956) (lf 1269909) (lf 1269909)) (node (lf 69823216705591) (lf 828753600028393480) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1044931877553012784) (lf 15101305045) (lf 15101305045)) (lf 139654084690112)) (node (node (lf 101716168335525) (lf 9371954895824997842998) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 936839987327189004) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 8707908152260916215888) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 1597486) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 139652204838996) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 8781587005880947834894) (lf 1712209) (lf 1712209)) (lf 110620845065368920025317422)) (node (node (lf 5435940877) (lf 9371810767442782191646) (lf 5435940877) (lf 5435940877)) (node (lf 7010591510958326464662) (lf 950373882396278832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 936849888703545382) (lf 1777815) (lf 1777815)) (lf 2023543)) (node (node (lf 1581215) (lf 12214255662) (lf 1581215) (lf 1581215)) (node (lf 864796144299327646) (lf 7674647250169005228040) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738600517712) (lf 936849889508851762) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490065)) (node (node (lf 128105521160329) (lf 123157785346106) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 855780690384781324) (lf 128106595147973) (lf 128106595147973)) (lf 1908841) (lf 3375457))) (node (node (node (lf 9597689991) (lf 13691805772) (lf 9597689991) (lf 9597689991)) (node (lf 91882494649641645491191848) (lf 950373879711924232) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192777) (lf 801722101559345172) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946225)) (node (node (lf 696341) (lf 10604183582) (lf 696341) (lf 696341)) (node (lf 67624059232299) (lf 1098994321514725456) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 9002803834970951778346) (lf 8120901705) (lf 8120901705)) (lf 8523833451)) (node (node (lf 774711505958748292) (lf 109959216431150) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953526449) (lf 8560145008904202862600) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 936853188446388286) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 129205167022219) (lf 112163071557696) (lf 129205167022219) (lf 129205167022219)) (node (lf 1663051) (lf 104457765879820) (lf 1663051) (lf 1663051)) (lf 132506789159081) (lf 3195245))) (node (node (node (lf 4899282953) (lf 1597560) (lf 4899282953) (lf 4899282953)) (node (lf 1089973376620322978) (lf 950356287928270862) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898670280) (lf 792723698397610020) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192074417)) (node (node (lf 153937533648916) (lf 105564391079976) (lf 153937533648916) (lf 153937533648916)) (node (lf 4094124077) (lf 6493893499862860808200) (lf 4094124077) (lf 4094124077)) (node (lf 1810635) (lf 7674728333653995716650) (lf 1810635) (lf 1810635)) (lf 17114816751)) (node (node (lf 1035927981128999074) (lf 17046683694) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377215173) (lf 1062927584632881164) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 936856480001851452) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 59926403964941) (lf 954873080219074632) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 738668408241160206) (lf 114912724082885) (lf 114912724082885)) (lf 16040943787) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 1144003926154002462) (lf 1597573) (lf 1597573)) (node (lf 129754184655012) (lf 116562057658446) (lf 129754184655012) (lf 129754184655012)) (node (lf 131405666967755) (lf 828760197500911630) (lf 131405666967755) (lf 131405666967755)) (lf 8855504637150434525356)) (node (node (lf 5301854223) (lf 819742001653530654) (lf 5301854223) (lf 5301854223)) (node (lf 101717107957911) (lf 122606955495466) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 8707718976887310499876) (lf 729159) (lf 729159)) (lf 16846315699)) (node (node (lf 10551960965571011592206) (lf 113261241024556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638307647519) (lf 765686707470549000) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810645) (lf 7674701315354766327856) (lf 1810645) (lf 1810645)) (lf 3252619)) (node (node (lf 128104984289447) (lf 864793391090106426) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 101166478606348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 9003074071839315427408) (lf 7449927751) (lf 7449927751)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 16107110512) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 8781713106670514438158) (lf 5436465229) (lf 5436465229)) (lf 132507192058063)) (node (node (lf 3288440841) (lf 9371846796239801221150) (lf 3288440841) (lf 3288440841)) (node (lf 9076653869361651826838) (lf 1062972119417978928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 1044926379994873894) (lf 1827015) (lf 1827015)) (lf 17114783987)) (node (node (lf 303139) (lf 102262634922030) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 936849886690279432) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1062947375842558002) (lf 15101305041) (lf 15101305041)) (lf 3424537)) (node (node (lf 8560118005452542083208) (lf 1144016568390189114) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 1062946276330831884) (lf 128107132035269) (lf 128107132035269)) (lf 62129454227497) (lf 3490145))) (node (node (node (lf 10134610055) (lf 116561319755860) (lf 10134610055) (lf 10134610055)) (node (lf 131954281685164) (lf 122606552645644) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858317001) (lf 1098979474081218580) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695761)) (node (node (lf 1237015) (lf 837761893560336424) (lf 1237015) (lf 1237015)) (node (lf 138001528610995) (lf 792708304429219848) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 936849888971980842) (lf 14564368585) (lf 14564368585)) (lf 17114816699)) (node (node (lf 1026915284114751620) (lf 1008918473160097838) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 8560226073697495678984) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1062957276547874884) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 8633913990596238000266) (lf 113262583201856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 129749620326412) (lf 13758980235) (lf 13758980235)) (lf 1080992019110232232) (lf 3211631))) (node (node (node (lf 900812293645844612) (lf 6715371534432717832222) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094058533) (lf 950352989795991572) (lf 4094058533) (lf 4094058533)) (node (lf 1728707) (lf 801730897652367396) (lf 1728707) (lf 1728707)) (lf 16175177961)) (node (node (lf 2080595987) (lf 9371846801737359360040) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244535) (lf 7674485120582419595272) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 828760199782613040) (lf 2056415) (lf 2056415)) (lf 17114718399)) (node (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 101165002031116) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1062963868517138492) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 33538393350157) (lf 131954818023496) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 8781388847497343172622) (lf 130306155323589) (lf 130306155323589)) (lf 1941613) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 13087637548) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 131955220676686) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 936826793187835918) (lf 113813078204559) (lf 113813078204559)) (lf 1957999)) (node (node (lf 113810124955783) (lf 837756400163045406) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802505339063) (lf 1044951123436044330) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 8707800041680603316260) (lf 974919) (lf 974919)) (lf 8121131109)) (node (node (lf 86441664369572064459407374) (lf 1144008871808794668) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 96114251527134608856891438) (lf 792708305234821128) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1040479) (lf 8707800048277673082928) (lf 1040479) (lf 1040479)) (lf 3514795)) (node (node (lf 97318121808009) (lf 900822188109135930) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 936842186350477324) (lf 44535120437257) (lf 44535120437257)) (lf 15638257863) (lf 3490127))) (node (node (node (lf 13221568645) (lf 12483584058) (lf 13221568645) (lf 13221568645)) (node (lf 4362477615) (lf 122604673400840) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192783) (lf 9002749779680795328532) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788374758)) (node (node (lf 1225023082331226124) (lf 927828392710619166) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105565532897448) (lf 129756532932668) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023575) (lf 6567833617236861780010) (lf 2023575) (lf 2023575)) (lf 16577781943)) (node (node (lf 1351843) (lf 918839882200645678) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 882780298319200264) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 9002866889763781591090) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 32438747504683) (lf 8265042170506912530496) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 936846584397053964) (lf 128106595131529) (lf 128106595131529)) (lf 66527500509225) (lf 3195235))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 7717969971) (lf 122607358050316) (lf 7717969971) (lf 7717969971)) (node (lf 132505178595529) (lf 828753601907441700) (lf 132505178595529) (lf 132505178595529)) (lf 111225344864161882050265136)) (node (node (lf 10671546515) (lf 1008898681950552104) (lf 10671546515) (lf 10671546515)) (node (lf 138001260109995) (lf 882780298318807048) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 882798990016872490) (lf 761883) (lf 761883)) (lf 2089087)) (node (node (lf 88859811084653856798556166) (lf 13825065006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 738668406630367244) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1098992670636671056) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 33538393350187) (lf 131954281152576) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634004080183119200394) (lf 1062953972912341004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763) (lf 3482023))) (node (node (node (lf 2885787659) (lf 94568603549726) (lf 2885787659) (lf 2885787659)) (node (lf 7852154917) (lf 116010826104868) (lf 7852154917) (lf 7852154917)) (node (lf 64327135043605) (lf 855785095276511268) (lf 64327135043605) (lf 64327135043605)) (lf 132507057660081)) (node (node (lf 1269907) (lf 8265069178910537269288) (lf 1269907) (lf 1269907)) (node (lf 35738356211759) (lf 666607515668217864) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728667) (lf 936849889374634032) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 26940786663433) (lf 105565330604086) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 101166075904012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1071986461069115452) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 59927477723173) (lf 8265069198701746569292) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280989769924) (lf 765690006005432334) (lf 990906280989769924) (lf 990906280989769924)) (lf 110016382146554406048989228) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 878301993499017246) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 8855446073854818779212) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 792711603769704462) (lf 1695823) (lf 1695823)) (lf 130307900154029)) (node (node (lf 11476885643) (lf 927828389891784734) (lf 11476885643) (lf 11476885643)) (node (lf 7852040213) (lf 950352991003951142) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771093) (lf 855774093315112996) (lf 134704738771093) (lf 134704738771093)) (lf 8892402629997261095088)) (node (node (lf 12550660251) (lf 11543101484) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 7674584199774221926408) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 855780690384879664) (lf 6510321749) (lf 6510321749)) (lf 17047617728)) (node (node (lf 57727112224777) (lf 116560447045686) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 1062939679260966924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 9002947961154144174142) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 1597587) (lf 123158389325870) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 123159530176596) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 7674728318260832927758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826438094895)) (node (node (lf 113260302033030) (lf 7600923336363444011038) (lf 113260302033030) (lf 113260302033030)) (node (lf 135802505322675) (lf 122607358148656) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827033) (lf 7674638259462424887334) (lf 1827033) (lf 1827033)) (lf 134706416615636)) (node (node (lf 12819095695) (lf 1008906378532012078) (lf 12819095695) (lf 12819095695)) (node (lf 140200551866551) (lf 8707655911099364409352) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826975) (lf 8781713125362212110384) (lf 1826975) (lf 1826975)) (lf 3375377)) (node (node (lf 101716705222793) (lf 113262180548666) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 801737494051029004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577781927) (lf 3359067))) (node (node (node (lf 1105927) (lf 1144019869408149568) (lf 1105927) (lf 1105927)) (node (lf 4362477609) (lf 116007604027400) (lf 4362477609) (lf 4362477609)) (node (lf 5436448841) (lf 792714902304587796) (lf 5436448841) (lf 5436448841)) (lf 1974385)) (node (node (lf 12013723795) (lf 116558836432926) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399027) (lf 950373883738456132) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 8560081977201117233194) (lf 6510288969) (lf 6510288969)) (lf 1693419988130267224)) (node (node (lf 88255274378863047984037892) (lf 12885426222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 1098953083654209544) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 129754720993340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 102815948431499) (lf 7600977398250670227520) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 129754720993292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789388489) (lf 3211625))) (node (node (node (lf 335881) (lf 131954482544752) (lf 335881) (lf 335881)) (node (lf 133602945163411) (lf 129756532932620) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353737) (lf 7674611236765148987428) (lf 132506252353737) (lf 132506252353737)) (lf 16175194349)) (node (node (lf 819742003734659206) (lf 102265856147496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126002723126591642) (lf 6051171642093026263048) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608356753915930) (lf 1098971775351881770) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884494345342271550)) (node (node (lf 127004935774343) (lf 16107044910) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 855761998686830604) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 936853181466918972) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 59926403964965) (lf 112163608428616) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 1062977062656868364) (lf 59928820162573) (lf 59928820162573)) (lf 15906726059) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 10940039198) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 13691191372) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 8560081961807954444302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 130307497500845)) (node (node (lf 9887797121270128132100) (lf 6863008537417445982238) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512780695877238806) (lf 950357389318963242) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8117540287063797563540) (lf 1071946878650122276) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662515)) (node (node (lf 1810581) (lf 105564659515436) (lf 1810581) (lf 1810581)) (node (lf 34638576082975) (lf 747672308961034248) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305037) (lf 1062946276330930224) (lf 15101305037) (lf 15101305037)) (lf 16107962560)) (node (node (lf 92919941079177) (lf 131953610063926) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 1044926379994693644) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 8781695128555888640080) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 139651063988270) (lf 4630585349) (lf 4630585349)) (node (lf 34637770711055) (lf 131956428636256) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523156041) (lf 9002947934765865107470) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735787)) (node (node (lf 3288457225) (lf 8855337962174994251806) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651925158) (lf 1004417077924724784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 1044936279760633894) (lf 1728711) (lf 1728711)) (lf 8523817079)) (node (node (lf 1843359) (lf 864793387331960878) (lf 1843359) (lf 1843359)) (node (lf 9371810785588751548574) (lf 9002812823478508863496) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348696) (lf 1071957878330212402) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522833)) (node (node (lf 6789194545579406164104) (lf 9371954898024021098554) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 882802288551657484) (lf 110514274869385) (lf 110514274869385)) (lf 66528037642343) (lf 3408225))) (node (node (node (lf 10134560903) (lf 1144026468625399884) (lf 10134560903) (lf 10134560903)) (node (lf 106114751766697) (lf 1004417075240370184) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223433) (lf 9002812830075578630164) (lf 6510223433) (lf 6510223433)) (lf 62129856913489)) (node (node (lf 14295408787) (lf 1144001175227400222) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115755) (lf 639585914816921608) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 828760199379959850) (lf 729161) (lf 729161)) (lf 8523833403)) (node (node (lf 1026915284316102818) (lf 13422362670) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1581241) (lf 7674728314962298044424) (lf 1581241) (lf 1581241)) (node (lf 1876163) (lf 1044939579503476798) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 837764100167843978) (lf 9371864829330008408128) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302231115) (lf 107756703416332) (lf 5302231115) (lf 5302231115)) (lf 1080992019110461640) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 17046986878) (lf 110512261111943) (lf 110512261111943)) (node (lf 1089971177395601554) (lf 936826793389326350) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898653896) (lf 7674638258362913259556) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175194321)) (node (node (lf 153937533648904) (lf 7527172394363048755240) (lf 153937533648904) (lf 153937533648904)) (node (lf 4362575917) (lf 639585917903945736) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 8560226092389193351210) (lf 2056413) (lf 2056413)) (lf 17114816703)) (node (node (lf 1035920284480454790) (lf 7084387493895012302902) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 1071934784021839884) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1044942872669356092) (lf 7047258149) (lf 7047258149)) (lf 3408183)) (node (node (lf 33538393350181) (lf 116561655005256) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323595) (lf 7674584203072756809742) (lf 130306155323595) (lf 130306155323595)) (lf 16846250155) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 107213926809644) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 8855446074954330406990) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 7674647253467540111374) (lf 114912858300559) (lf 114912858300559)) (lf 1080994218401956012)) (node (node (lf 5301985295) (lf 100066161770526) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 950363986388828202) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 9002866882067200196644) (lf 974937) (lf 974937)) (lf 9224480056519836713138)) (node (node (lf 10551960982613777399830) (lf 116559775957036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216672815) (lf 7231889363602151653384) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 7674728336952530599984) (lf 1810637) (lf 1810637)) (lf 3293443)) (node (node (lf 101716168335497) (lf 105565599039546) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 93462515236876) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 8781713156148537688168) (lf 7449927719) (lf 7449927719)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 139654083887216) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 6567779561946705330196) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735759)) (node (node (lf 5435924489) (lf 7600977379558972555294) (lf 5435924489) (lf 5435924489)) (node (lf 9076653868811560468630) (lf 1071972721602969648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 1062940778772791334) (lf 1826967) (lf 1826967)) (lf 16577880247)) (node (node (lf 319523) (lf 12482723886) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 1044936277747367944) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843421) (lf 1098976173398392882) (lf 1843421) (lf 1843421)) (lf 3473689)) (node (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 1071953475719790604) (lf 114912455598217) (lf 114912455598217)) (lf 66528037642313) (lf 3514795))) (node (node (node (lf 11208351879) (lf 14227767331) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685160) (lf 116009885581324) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573325) (lf 1062930883168141332) (lf 123709085573325) (lf 123709085573325)) (lf 62129722695729)) (node (node (lf 253975) (lf 864783491727212584) (lf 253975) (lf 253975)) (node (lf 105015911211163) (lf 101164196659208) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 1062950678538584106) (lf 15101272265) (lf 15101272265)) (lf 16846315707)) (node (node (lf 1368103) (lf 13690830894) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 8707800026287440527368) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1044949475108126800) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 1053944578863022218) (lf 8855392024062220468288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 130849266171916) (lf 15772278987) (lf 15772278987)) (lf 1080992018976014504) (lf 3342703))) (node (node (node (lf 109962438189190) (lf 7600815249972386922526) (lf 109962438189190) (lf 109962438189190)) (node (lf 4094058517) (lf 950352990869733412) (lf 4094058517) (lf 4094058517)) (node (lf 1990867) (lf 7010564478907416199204) (lf 1990867) (lf 1990867)) (lf 132507057856689)) (node (node (lf 2080595979) (lf 8265060171711282511912) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244527) (lf 8559928836122088685576) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826971) (lf 7674647272159237783600) (lf 1826971) (lf 1826971)) (lf 140204578889919)) (node (node (lf 26940786663461) (lf 9371783759039157452854) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 81367887151116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1071971067906097212) (lf 6778560549) (lf 6778560549)) (lf 3195197)) (node (node (lf 59927477755949) (lf 13422755912) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306960662733) (lf 747675607495917582) (lf 130306960662733) (lf 130306960662733)) (lf 62129722712141) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 107214597963822) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 13825409102) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717199) (lf 1044913185855340558) (lf 131405532717199) (lf 131405532717199)) (lf 69826572574799)) (node (node (lf 86871016292486) (lf 102265185058846) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107859607) (lf 1062965521945559082) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 8781587017975575740452) (lf 581655) (lf 581655)) (lf 8121131093)) (node (node (lf 10671579287) (lf 139649520484396) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 7010555456314998652936) (lf 106115691405495) (lf 106115691405495)) (node (lf 778271) (lf 8781587024572645507120) (lf 778271) (lf 778271)) (lf 3547567)) (node (node (lf 128104984289445) (lf 109963645616186) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 1044928579017981964) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831) (lf 3539279))) (node (node (node (lf 11074183301) (lf 13087752250) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446959) (lf 950349690455752712) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223439) (lf 6494019607249497178132) (lf 6510223439) (lf 6510223439)) (lf 1080995317913796814)) (node (node (lf 1225023082331226120) (lf 113260301500446) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12886417590) (lf 129757338239036) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002143725928598) (lf 828759099868315690) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543863466164312)) (node (node (lf 1368227) (lf 927847081589604398) (lf 1368227) (lf 1368227)) (node (lf 175926223011888) (lf 936823494652952584) (lf 175926223011888) (lf 175926223011888)) (node (lf 876645) (lf 104465953177660) (lf 876645) (lf 876645)) (lf 3408159)) (node (node (lf 90067113590792198824411146) (lf 8855337980866691924032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906121) (lf 12348522508) (lf 128107668906121) (lf 128107668906121)) (lf 108807456308923179341512744) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 1080987068958376032) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7718002739) (lf 14160461836) (lf 7718002739) (lf 7718002739)) (node (lf 132506252353743) (lf 747687702123823140) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510795824)) (node (node (lf 12282159251) (lf 92367030173736) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 936823494652559368) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 679963) (lf 936842186350624810) (lf 679963) (lf 679963)) (lf 69827243663423)) (node (node (lf 88859811120682653817520134) (lf 1144027563506122798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 765690004797243404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1062977067757174888) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 26941055131661) (lf 12885884992) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 936856480001851404) (lf 1679437) (lf 1679437)) (lf 7449960491) (lf 3506545))) (node (node (node (lf 2885804043) (lf 819741997224280094) (lf 2885804043) (lf 2885804043)) (node (lf 7852154901) (lf 116009483075620) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632900) (lf 936849888569327652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175145169)) (node (node (lf 1269899) (lf 116559507521576) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 7674512142180183867400) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 1044936280431722544) (lf 2056395) (lf 2056395)) (lf 17114734817)) (node (node (lf 57727649128487) (lf 9371810780636921724982) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 90163980304396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 7674728344649111994430) (lf 15638241445) (lf 15638241445)) (lf 3440961)) (node (node (lf 59926403915789) (lf 8855365009061525962828) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697860) (lf 7674611224670521081870) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13429720636300764741676) (lf 3506559))))) (node (node (node (node (node (lf 548871) (lf 1008913529518686238) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 123158993305676) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 7010555459613533536270) (lf 61028331806735) (lf 61028331806735)) (lf 132507057823949)) (node (node (lf 13624500363) (lf 86869472034846) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 116009617293350) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 936838887815741476) (lf 134705007206597) (lf 134705007206597)) (lf 1990771)) (node (node (lf 12550627475) (lf 100067101294636) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 9002749773083725561864) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 882802288551755824) (lf 6510321741) (lf 6510321741)) (lf 17047486656)) (node (node (lf 57727649128457) (lf 1008906380142968886) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 792724797103849484) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 8560226106682844512324) (lf 16443547813) (lf 16443547813)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 13087211566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 131955623329876) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 8560226076996030562318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 110621361578709332567834702)) (node (node (lf 1006739465) (lf 864777997927317534) (lf 1006739465) (lf 1006739465)) (node (lf 100617327796375) (lf 950363986791481392) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777863) (lf 101166210318374) (lf 1777863) (lf 1777863)) (lf 134706416615636)) (node (node (lf 105014032031887) (lf 1080963973643681838) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866527) (lf 828760197098258440) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 9003074054247129382960) (lf 1843297) (lf 1843297)) (lf 3440913)) (node (node (lf 128105521225897) (lf 8855392020763685584954) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485861384) (lf 101166881308684) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15503777959) (lf 3391835))) (node (node (node (lf 2617319431) (lf 13423370312) (lf 2617319431) (lf 2617319431)) (node (lf 7583703081) (lf 950363984107126792) (lf 7583703081) (lf 7583703081)) (node (lf 6510223437) (lf 7674638249566820237332) (lf 6510223437) (lf 6510223437)) (lf 62129856946281)) (node (node (lf 1220629) (lf 123155906297886) (lf 1220629) (lf 1220629)) (node (lf 34638710399019) (lf 1062965523690389572) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 8707655929791062081578) (lf 8120967257) (lf 8120967257)) (lf 2056315)) (node (node (lf 95119098552453) (lf 1144019866924613678) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581247) (lf 7231979435594699227144) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 130854232637500) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 129205167038635) (lf 8265060184905422045248) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769480) (lf 130854232637452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789388457) (lf 3342697))) (node (node (node (lf 598025) (lf 16107724912) (lf 598025) (lf 598025)) (node (lf 133603213598867) (lf 129757338238988) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322191048) (lf 8707628904894762926116) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192107185)) (node (node (lf 153933104447496) (lf 7379562412976084877352) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362575931) (lf 6124958618387998687240) (lf 4362575931) (lf 4362575931)) (node (lf 1827037) (lf 7674701312056231444522) (lf 1827037) (lf 1827037)) (lf 115457101795695841518534718)) (node (node (lf 127005875298439) (lf 983086) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 936826793187459084) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 1062953972912341052) (lf 7315726437) (lf 7315726437)) (lf 3326257)) (node (node (lf 33538124898317) (lf 9371864833728054919240) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 7674512145478718750734) (lf 51132458639373) (lf 51132458639373)) (lf 16846282987) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 10603749406) (lf 1204357) (lf 1204357)) (node (lf 129754184655018) (lf 139651667968076) (lf 129754184655018) (lf 129754184655018)) (node (lf 100949364644900102929432590) (lf 8707655914397899292686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1080994218402152652)) (node (node (lf 1171471) (lf 7084369466302363254814) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 116010826154026) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 1098968476816998436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846348531)) (node (node (lf 14765211796) (lf 109962706092076) (lf 14765211796) (lf 14765211796)) (node (lf 69823216705583) (lf 7674593206973476683784) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843421) (lf 1071953475719888944) (lf 1843421) (lf 1843421)) (lf 3187075)) (node (node (lf 101716705222823) (lf 12214796342) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 792726996127137804) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 9003056057440805912656) (lf 7449944167) (lf 7449944167)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 837769597188259894) (lf 2483134469) (lf 2483134469)) (node (lf 61027123585063) (lf 15033368672) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412365) (lf 8707908115977032499214) (lf 53331750412365) (lf 53331750412365)) (lf 132507192090831)) (node (node (lf 5435940873) (lf 900806794946347038) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925142) (lf 1044951123838697520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 1098979475289178150) (lf 2023635) (lf 2023635)) (lf 8121147447)) (node (node (lf 1843393) (lf 900822184887795758) (lf 1843393) (lf 1843393)) (node (lf 1144019871287689374) (lf 101164197052424) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457315920) (lf 1098979476094484530) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375385)) (node (node (lf 8560118009301034123428) (lf 131953878499386) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 936845484885409804) (lf 128106595147913) (lf 128106595147913)) (lf 66528037642341) (lf 3440993))) (node (node (node (lf 11208302727) (lf 13826023502) (lf 11208302727) (lf 11208302727)) (node (lf 132503030833321) (lf 1062965519663857672) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965257) (lf 101165002358804) (lf 7583965257) (lf 7583965257)) (lf 62129856913457)) (node (node (lf 14295408773) (lf 139648580960286) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 738665108095467528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 991321) (lf 8707664936990316838954) (lf 991321) (lf 991321)) (lf 17114816755)) (node (node (lf 8412490009117514285188) (lf 1144024264971190318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581233) (lf 8707745983091911983112) (lf 1581233) (lf 1581233)) (node (lf 1876131) (lf 1098982775032021054) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 1053944578930204834) (lf 8265069192104676802624) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893214411) (lf 114354578489356) (lf 13893214411) (lf 13893214411)) (lf 1080992019110461608) (lf 3342701))) (node (node (node (lf 92368171745412) (lf 17047249022) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376418857106) (lf 950373880114577422) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 8707655926492527198244) (lf 696403) (lf 696403)) (lf 16175194289)) (node (node (lf 153937533632520) (lf 8265042157312772997160) (lf 153937533632520) (lf 153937533632520)) (node (lf 1423172670715281452) (lf 7010402333927667777544) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810587) (lf 8707800044979138199594) (lf 1810587) (lf 1810587)) (lf 17114783983)) (node (node (lf 8486322021408760414342) (lf 8264979114614571089974) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 765693303332175884) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1062957271447273532) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 26941055082509) (lf 123158724870216) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 8560027918612425900046) (lf 130305886871749) (lf 130305886871749)) (lf 15772246187) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 918828892922937388) (lf 1204359) (lf 1204359)) (node (lf 34637904994347) (lf 123159127523406) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967695) (lf 101164599705614) (lf 131405666967695) (lf 131405666967695)) (lf 1067481769849749676)) (node (node (lf 43433863667727) (lf 9371765731446508404766) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091751) (lf 950367284923760682) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 7674728330355460833316) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 10551960982613777399822) (lf 123156845821996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216672799) (lf 7674611221371986198536) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 8560172052492199690288) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 128104447402121) (lf 9371810782835944980538) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 855777391849848844) (lf 57729796874311) (lf 57729796874311)) (lf 16040927463) (lf 3440975))) (node (node (node (lf 10000343173) (lf 864793393975787578) (lf 10000343173) (lf 10000343173)) (node (lf 3288719405) (lf 17046683768) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434569) (lf 828752501322055700) (lf 62127843434569) (lf 62127843434569)) (lf 140203773485263)) (node (node (lf 5436219405) (lf 918821193455861790) (lf 5436219405) (lf 5436219405)) (node (lf 106115288719529) (lf 14161477692) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023623) (lf 1071947978161750054) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 352291) (lf 1144016568389681198) (lf 352291) (lf 352291)) (node (lf 175926223028284) (lf 1098979473275912200) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843417) (lf 7674701316454277955634) (lf 1843417) (lf 1843417)) (lf 3490073)) (node (node (lf 8560118009301034107016) (lf 7600959383852160712768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 1098975073886666764) (lf 128107668906181) (lf 128107668906181)) (lf 66528037642281) (lf 3539297))) (node (node (node (lf 13355835527) (lf 14228414548) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 122606955347980) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1098959680723976212) (lf 132505178595533) (lf 132505178595533)) (lf 62129722499121)) (node (node (lf 450583) (lf 918826688060964904) (lf 450583) (lf 450583)) (node (lf 138001528610987) (lf 74770817318920) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 1098979475557613610) (lf 761931) (lf 761931)) (lf 16846250171)) (node (node (lf 88858040197222780681601030) (lf 1008919572671741998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 8781587002582412951560) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1062963873617641552) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 134148203708428) (lf 13893197963) (lf 13893197963)) (lf 1925227) (lf 3375473))) (node (node (node (lf 109962438189188) (lf 92369580261406) (lf 109962438189188) (lf 109962438189188)) (node (lf 7852236851) (lf 950356289404665892) (lf 7852236851) (lf 7852236851)) (node (lf 1728659) (lf 9002812838871671652388) (lf 1728659) (lf 1728659)) (lf 16175177937)) (node (node (lf 3959676955) (lf 112161460944936) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 8707502788712033533960) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 101166881407024) (lf 1728715) (lf 1728715)) (lf 140204578824383)) (node (node (lf 22542605918217) (lf 7527136373262611120182) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 765702099425329164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1062977062656868412) (lf 15906709733) (lf 15906709733)) (lf 3162431)) (node (node (lf 59926672416781) (lf 1144024264971583560) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 7674593210272011567118) (lf 130306960629957) (lf 130306960629957)) (lf 62129722466349) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 102265520603182) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 1144027563506466894) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1062927584633257998) (lf 131405532684431) (lf 131405532684431)) (lf 69826572574767)) (node (node (lf 927828394254614662) (lf 9371783745845017919518) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669479) (lf 1071972721200316458) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 8707908128071660404772) (lf 974871) (lf 974871)) (lf 134706416615636)) (node (node (lf 10671579279) (lf 837769590141796398) (lf 10671579279) (lf 10671579279)) (node (lf 140200686117051) (lf 7231916385199915925512) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843423) (lf 9002947953457562779696) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 101716168319113) (lf 8855355991966666555450) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 1062942977795899404) (lf 57729796874249) (lf 57729796874249)) (lf 16577847527) (lf 3391829))) (node (node (node (lf 13221666949) (lf 1144016570873266234) (lf 13221666949) (lf 13221666949)) (node (lf 7583703087) (lf 950352988990685192) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 828755799856988180) (lf 7583965263) (lf 7583965263)) (lf 1144046262788374734)) (node (node (lf 1204243) (lf 9371873817837565493278) (lf 1204243) (lf 1204243)) (node (lf 105565532897448) (lf 130856044576828) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 792726996932493354) (lf 6510288981) (lf 6510288981)) (lf 1693419988264583272)) (node (node (lf 1400995) (lf 954868679756480558) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 1044909887320457224) (lf 12953575609) (lf 12953575609)) (node (lf 876647) (lf 107764488110140) (lf 876647) (lf 876647)) (lf 3440927)) (node (node (lf 90068884532267570048622626) (lf 900825486644019264) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262142083443769540) (lf 104465953177612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789404873) (lf 3309923))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 92487031319406406267060242) (lf 14965768204) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 123709085556937) (lf 7674593222366639472676) (lf 123709085556937) (lf 123709085556937)) (lf 13577312605488242360368)) (node (node (lf 10671546503) (lf 11274666024) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078634) (lf 1044909887320064008) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 1044928579018129450) (lf 1007691) (lf 1007691)) (lf 14093884496544902529118)) (node (node (lf 88859811120685952352403462) (lf 14227767342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 792711602964119564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1099005864776204392) (lf 1990851) (lf 1990851)) (lf 3326251)) (node (node (lf 59926672416811) (lf 1144019866925072448) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 1044949469739221004) (lf 42336231399437) (lf 42336231399437)) (lf 16040960235) (lf 3539313))) (node (node (node (lf 10403045515) (lf 837756396002197534) (lf 10403045515) (lf 10403045515)) (node (lf 4093943829) (lf 122606552842276) (lf 4093943829) (lf 4093943829)) (node (lf 102762089264516544363790356) (lf 1044936279626416164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175145137)) (node (node (lf 1532059) (lf 123156577386536) (lf 1532059) (lf 1532059)) (node (lf 69823350956087) (lf 6567779555349635563528) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 1062950678941237296) (lf 1663131) (lf 1663131)) (lf 17114734785)) (node (node (lf 57727112241161) (lf 109963377180726) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 855774093314916364) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8560172060188781084734) (lf 16443613413) (lf 16443613413)) (lf 3473729)) (node (node (lf 59927477723149) (lf 927853681478058060) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472298815690) (lf 8560054940210190172174) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 13429734148748914294828) (lf 3539327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080971123556745246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634470564) (lf 9371954907919625748556) (lf 96768634470564) (lf 96768634470564)) (node (lf 100949364644900102929465414) (lf 7231916388498450808846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057823917)) (node (node (lf 909820593553129611) (lf 10603577374) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34638307680295) (lf 950356289807319082) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 1044925280483246116) (lf 134704470204565) (lf 134704470204565)) (lf 16577896691)) (node (node (lf 12550627467) (lf 837764096744439852) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148511) (lf 6272640657369000624136) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 936845484885508144) (lf 6241820749) (lf 6241820749)) (lf 139654084690112)) (node (node (lf 97318121824421) (lf 123157516910646) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503794375) (lf 91263491948556) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 9002947964452679057476) (lf 15369543845) (lf 15369543845)) (lf 3227973))) (node (node (node (lf 1089541) (lf 1335342) (lf 1089541) (lf 1089541)) (node (lf 61027123585067) (lf 14228062292) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092016033906830) (lf 8707800029585975410702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 110621361578709332567834670)) (node (node (lf 3288457229) (lf 105563719991326) (lf 3288457229) (lf 3288457229)) (node (lf 105015642742935) (lf 936845485086998576) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 855785095410728998) (lf 2023641) (lf 2023641)) (lf 16443539668)) (node (node (lf 8191210140077751713934) (lf 100063611633710) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 801715504489578504) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 101167015624754) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457297)) (node (node (lf 128104984289417) (lf 116560715481146) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 96761050169356) (lf 114912455614661) (lf 114912455614661)) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 2617368583) (lf 13691543628) (lf 2617368583) (lf 2617368583)) (node (lf 7583834161) (lf 950367282642059272) (lf 7583834161) (lf 7583834161)) (node (lf 7583965261) (lf 828760197903564820) (lf 7583965261) (lf 7583965261)) (lf 62129856946257)) (node (node (lf 172037) (lf 131951999451166) (lf 172037) (lf 172037)) (node (lf 33539064487979) (lf 1062965524495695952) (lf 33539064487979) (lf 33539064487979)) (node (lf 794713) (lf 8781442906086034505770) (lf 794713) (lf 794713)) (lf 8523833459)) (node (node (lf 125905692598437) (lf 1080973869248479278) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526449) (lf 7674701293364533772296) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 134152767569980) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 129204227498123) (lf 918839885153534016) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443753096) (lf 134152767569932) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108474212521) (lf 3178861))) (node (node (node (lf 4899282953) (lf 1335416) (lf 4899282953) (lf 4899282953)) (node (lf 837769598262853778) (lf 950352989393338382) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898670284) (lf 828759099465662500) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194345)) (node (node (lf 1261056275651919880) (lf 7527136365566029725736) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738222026797) (lf 6272532570977943535624) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810643) (lf 8707718980185845383210) (lf 1810643) (lf 1810643)) (lf 17114816759)) (node (node (lf 819747502366670982) (lf 139646433427502) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112713432342661) (lf 1044913185854963724) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1098982770468175932) (lf 7852597349) (lf 7852597349)) (lf 3195187)) (node (node (lf 59927477723179) (lf 113263120072776) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 6493992582353198022670) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 13087522846) (lf 1335429) (lf 1335429)) (node (lf 129753983303844) (lf 8265096221399022469198) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644899552838074382) (lf 8781442890692871716878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1080994218402152620)) (node (node (lf 3154370575) (lf 8264961087021922041886) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 116009885728810) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 7674701308757696561188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880243)) (node (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 6494019600652427411464) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 1098975073886765104) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 97318121824393) (lf 139650191573046) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 801734195516096524) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 8781713142954398154832) (lf 7047274535) (lf 7047274535)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 1008913531129298998) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 139653010145376) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 8781695092272004923406) (lf 62127843434573) (lf 62127843434573)) (lf 140203907735783)) (node (node (lf 5436219407) (lf 109961766567966) (lf 5436219407) (lf 5436219407)) (node (lf 9076626847213796245654) (lf 1062965522348212272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 936839987327369254) (lf 1728663) (lf 1728663)) (lf 8523800631)) (node (node (lf 15033958558) (lf 1008908577555300398) (lf 15033958558) (lf 15033958558)) (node (lf 1144019871287656606) (lf 855785093397463048) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305049) (lf 855781789896507442) (lf 15101305049) (lf 15101305049)) (lf 3408153)) (node (node (lf 8560081976655523119240) (lf 12483231802) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119311039013061) (lf 1044931877552914444) (lf 119311039013061) (lf 119311039013061)) (lf 62129454227529) (lf 3473761))) (node (node (node (lf 13355786375) (lf 1008922877850550356) (lf 13355786375) (lf 13355786375)) (node (lf 105564995944616) (lf 116009482878988) (lf 105564995944616) (lf 105564995944616)) (node (lf 7584096337) (lf 936849887495585812) (lf 7584096337) (lf 7584096337)) (lf 62129856716849)) (node (node (lf 116558232961156) (lf 819747494782418984) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276715) (lf 765686706262343688) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 101166478753834) (lf 15101272277) (lf 15101272277)) (lf 17114816747)) (node (node (lf 1026913085091496068) (lf 927853678659469358) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 9002893888271801679880) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 936856486981271620) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 1053936882281627786) (lf 927847084408291392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 127550328635404) (lf 15772262603) (lf 15772262603)) (lf 1049465172316979368) (lf 3162479))) (node (node (node (lf 109960357789828) (lf 756691601904173086) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929061901273685835922) (lf 1004417075643023374) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 828760198977306660) (lf 1745107) (lf 1745107)) (lf 132507191877809)) (node (node (lf 1269787) (lf 900812292504485928) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7231763262812585050120) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 8707908131370195288106) (lf 1827019) (lf 1827019)) (lf 17114783935)) (node (node (lf 1035927981061849222) (lf 837769594302578742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 792714901499052044) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1044949469739221052) (lf 7315693605) (lf 7315693605)) (lf 3506487)) (node (node (lf 59926672416805) (lf 1080973869785677896) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301381) (lf 8707601871202370748430) (lf 121510062301381) (lf 121510062301381)) (lf 9224444023324234301610) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 11544059948) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 1080977168320561230) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532717255) (lf 936849887092932622) (lf 131405532717255) (lf 131405532717255)) (lf 1080994217999302828)) (node (node (lf 113810124955787) (lf 7084387480700872769566) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091735) (lf 950373881993625642) (lf 105015777091735) (lf 105015777091735)) (node (lf 778263) (lf 8560226089090658467876) (lf 778263) (lf 778263)) (lf 8121131123)) (node (node (lf 10551960982613777367054) (lf 11543707692) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216607263) (lf 828759097586614280) (lf 69823216607263) (lf 69823216607263)) (node (lf 778319) (lf 8560226095687728234544) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 101716705222821) (lf 8855337977568157040698) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874309) (lf 882798990016725004) (lf 57729796874309) (lf 57729796874309)) (lf 16577798375) (lf 3457359))) (node (node (node (lf 11074084997) (lf 102265521111098) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622121) (lf 116007603634184) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465225) (lf 738671706776043540) (lf 5436465225) (lf 5436465225)) (lf 140203773452495)) (node (node (lf 5436219401) (lf 112160789856286) (lf 5436219401) (lf 5436219401)) (node (lf 105565532897448) (lf 116012436029500) (lf 105565532897448) (lf 105565532897448)) (node (lf 1630359) (lf 8560226090190170095654) (lf 1630359) (lf 1630359)) (lf 17114783927)) (node (node (lf 417827) (lf 900825483422728238) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 855758700152324104) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843409) (lf 8707718984583891894322) (lf 1843409) (lf 1843409)) (lf 3522841)) (node (node (lf 1400875) (lf 7822320312737077985344) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 101167015542796) (lf 119310502109321) (lf 119310502109321)) (lf 62129453998121) (lf 3162467))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 11208417415) (lf 11208417415)) (node (lf 3959873587) (lf 116010288283660) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 7674701299961603538964) (lf 123709085573321) (lf 123709085573321)) (lf 62129454063665)) (node (node (lf 3691241495) (lf 927833887449923624) (lf 3691241495) (lf 3691241495)) (node (lf 102816351084699) (lf 855758700151930888) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 855777391849996330) (lf 1007709) (lf 1007709)) (lf 1144052310303654074)) (node (node (lf 88859811120685952419553314) (lf 113257751363630) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 9002947931467330224136) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1071971072872398928) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246155) (lf 936853181466918924) (lf 15772246155) (lf 15772246155)) (lf 7449976939) (lf 3457393))) (node (node (node (lf 1006739467) (lf 9371702681051725103134) (lf 1006739467) (lf 1006739467)) (node (lf 3422855189) (lf 1004399484933111844) (lf 3422855189) (lf 3422855189)) (node (lf 1744981) (lf 101166076100644) (lf 1744981) (lf 1744981)) (lf 16175177905)) (node (node (lf 1302683) (lf 9371864816135868874792) (lf 1302683) (lf 1302683)) (node (lf 69823350956091) (lf 8781289765007005958152) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 855785096081817648) (lf 2056403) (lf 2056403)) (lf 140204310388927)) (node (node (lf 57727112241189) (lf 864791192066850870) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 792723697592205324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1071984262045827132) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 33538124849165) (lf 139651399532616) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 8560036925811680657422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13429734148749317144620) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 105564055535662) (lf 1597579) (lf 1597579)) (node (lf 61027123601455) (lf 139651802185806) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297862) (lf 1071934784022216718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856700463)) (node (node (lf 113259295359110) (lf 7379562407478526738462) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841255) (lf 1098994318964588586) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 828759099599880230) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443654372)) (node (node (lf 10671546511) (lf 864791188308672558) (lf 10671546511) (lf 10671546511)) (node (lf 140200686117047) (lf 7674638242969750470664) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 8707908134668730171440) (lf 1827023) (lf 1827023)) (lf 3244301)) (node (node (lf 128105521160357) (lf 112162668904506) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 1071950177184858124) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911047) (lf 3359063))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 950356287525617672) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 765693304540315668) (lf 53331750395977) (lf 53331750395977)) (lf 1144046262788341966)) (node (node (lf 10134659219) (lf 8265096195010743402526) (lf 10134659219) (lf 10134659219)) (node (lf 12886417576) (lf 936853181668393022) (lf 12886417576) (lf 12886417576)) (node (lf 5973385289) (lf 7231916403891613597738) (lf 5973385289) (lf 5973385289)) (lf 1693419988264583256)) (node (node (lf 1466531) (lf 1008911876090232878) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 1062924286098374664) (lf 12953575609) (lf 12953575609)) (node (lf 942187) (lf 114361557975100) (lf 942187) (lf 942187)) (lf 3473695)) (node (node (lf 90068884478223274941366282) (lf 109964048269376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 107764488110092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789404841) (lf 3342691))) (node (node (node (lf 73735) (lf 15033983072) (lf 73735) (lf 73735)) (node (lf 102816619585683) (lf 116011630624780) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178579145) (lf 6494019616045590200356) (lf 132505178579145) (lf 132505178579145)) (lf 13577312604388730732592)) (node (node (lf 12282224791) (lf 1144006672784932904) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078618) (lf 1062924286097981448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 1062942977796046890) (lf 614427) (lf 614427)) (lf 14093884496544902398014)) (node (node (lf 100616656707719) (lf 15033172014) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 101164599328780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1071986466035187820) (lf 1990819) (lf 1990819)) (lf 3178801)) (node (node (lf 33538124898341) (lf 139650862661696) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162629) (lf 1062963868517138444) (lf 59928820162629) (lf 59928820162629)) (lf 16846266603) (lf 3252619))) (node (node (node (lf 11476787339) (lf 864777994169073694) (lf 11476787339) (lf 11476787339)) (node (lf 7852236837) (lf 1062965521542905892) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400632852) (lf 1071957877390688292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132506789224625)) (node (node (lf 10671579283) (lf 11275272232) (lf 10671579283) (lf 10671579283)) (node (lf 35738356146207) (lf 828752500516749320) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056347) (lf 1071957878195994672) (lf 2056347) (lf 2056347)) (lf 16175079617)) (node (node (lf 26940786647049) (lf 8265060179407863906358) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 936838887815544844) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 8560226103384309628990) (lf 15906676933) (lf 15906676933)) (lf 3506497)) (node (node (lf 97318390292645) (lf 8265096220299510841420) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464516) (lf 8781415869095107444750) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057873101) (lf 107212987285534))))))
set_option maxRecDepth 524288 in
private def p26650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d1c5988b3b04ea2d5c241833d867a0aea241c58505da2d1c6ff8b1f1492292c59d827316622bec0c4819f052e0a64586821b04322d5457886a70723120c24384bb07820d5402a841d0b3e0e42176cdff163e085c586821d83122cc210acdff163e04e46fb8afb007603043428d9b02a215242bd85811b2e2d445a986531c861dcc1768215039e375403f8b47043a2bc23b9c1f316750bb60b882490ec21c3c3b982ed167539162ec81bc9c8737dc57d813900761a140a885491b2e37fc58f8b3b06662cc41468b468d0b37dc57d80c1007605c46ff8b1f027207547218b151c8a2cc40c4819f1c6a2c341098b51050a38442c78d970eae1d643ad85510aae1574342868b0da61c34387871116ae1d7c3a887bb0ace056400280430a8600942ed810716aa0b847268e4f84920cc415d4e4d8c86392e37886389c931834723c5df0bc21402708cdff1c222c7a10acb15042a2c7a722ce431bee2bec060813904ce0a1471a8b30842b084c10a829f168d38d671a8b149c8737dc57d80c11bfe2c7c09c8b3b1c86099c59882b5051a2d1c19989929c87080c5a98b3b03aa030401d81711bfe2c7c09c82cf03862d1c1998e430aba00940218b310312067c5868b51042e163c329815904921d3c3f6875e9c8737fc58f8b3b168e0ccc09c8d971662062415a8b0d042e250a71fc561004a059471f482195b62d4c1a98b4b07f60f9c4104e3f8ac2009435c8e3b81c20ac26fbcdf7162a38ec71f858516ae39061408b3a9c7f04e40a8800b001a38fc136855703a138fe06282d716760a045ab8df11c6f14440864e0195b637fc58f81f1167537de6ff8b1f1bee076c56d4df79c6e0a1471d8b31033e2d440db8dff0312084c5868171163e38042c085871bee2d4c5a583e715b538062c7813902a20034013803f04d62b6c5a585571c020f6c1f3861516a538f609c85850d160544006826a9c77051c59d828116ae38e6345869e9c6f2cc40db8e3582e237fc58f8189033e2c341098b510b1e055c3a8870f0eb2384656d807903b606ea6ffcdff1c222cc2709c751029b1fbc3ac4149829a2d2c09c814b1c260522719c5e3039d37f61108dfd162938c633b860e9c5f04e400581509c5b03f416f4dfd845a08ac6fe4e2b82720542714c353007e161c1bb4e278de21c22712c353007e161c1bc4e23859e18fa70bc1390af6052a702c7ed0ead10062f1861087f7100427483fa9bff04e410281ff16a62cec56d8b151c2e37fc5a585871c0a053a710c35306f6009428983d107f9387e00a80ce9c3b373408647218f4e1c8270dc4d11c3314442464e038e3e1f7c3c34dff95b600bc1028b5307ce15b41a78b3b03fe2c5470b80790bb204d40ea81391bfe053c2a4858516ae17ec3e387cb0e1a1c443ab878703820d8416082c708f22ca47018afa9bff2b6c017820516a60f9c0ff8b1500f2075409c8171030e066c5868b510b1e38643868dfe9c332d4c56d856d069e01e42ec813516761d3c3ab87b71bea06fc0e0854315e2088416082c70d0a2d1c594826d002a006c091809a9c2f01e42ec813503aa04e40068027007e00ec5a58afb069e15b41f3808b0e3a1c7c38687110eae1e1c0e0836105820b1c23c8b2916ae3856345826c9c23065c09c814d169638440a58e1380762bec56d802700160d3c09c85470ac616042c28b5316ae0f9c23c83610f0e1c4438f81cf162a01e40f4808a9c23065c707c1390291053609c803f0b0e0532706c7cb1c171f7c3a44e098bda02140e84e078b0a1a2c136800d02a138160cb8b309c070304136481580fe20540a88547039d380603c8dff0e1a1d3c3ab815703760a1412b82c104ce2ca26ffc71d011537f65788b551bf701fc6fcc5e9039d37de2b1858116a6176432981bd0bf21d5c3f687c68c2f2b6c0538af08c27184c2a386169beb04d4023822302b137ce39187a18fea1ce2051c49f0e7a1f9c3d040a18142004c0514df18d161a8a6f7cb03167609f457d4ded808a163c0ac4b4f872e2d3a6f5c0fb1bd302142804de78aee1a726f2c0810a01378e03f85e303a5378619c87e50fce1dea2e9c7d90f21084e5868b1f04262c522e8c5d30a8a17426efc68104a5377628e846f099e12ea6edc51d08a60f342104dc18a3e37026ecc3b5075212ea6ebc5e90c75375609f82cf04da155c0e64dd38bd6073a6adcdd30cae19546ad4dd399f6194467e4dd18daa1b4c2b0410181fe049c0808024878f163c0ad43c1878e12941e04dcf86a6121c2c1837a8bcf04e42c381508bcb179c2f285009b9b03e407d80249b971eac6e4c7f10f39371e08080868f330f5421346e78a4212ec37385008de7148425d86f30a011c6638c8798892f127424b86de9b8b147c1c283cd08a210826e1c51d08ae37061c284249b7f0e1428e8457084136f61e683f69b771b44348826c8c7f17a40e9463d8c7e153c31e4db98a361334069811701d636de39c87f50e5936d635b832c9b671b7c6d8c7410f661fea6d7c4bb0d72158216ec1cb039e03f42f585ed0a010b6e16e84ff05b503fe06c80ff024d36b611c8cf69b570b9419a4da984ae0a226d3c4cd0d7d369632586471ae9368e28a84bd0a0614aa6d0c0d70225367e5aa8b530c922c7a6cec515089e131c29645278a0a145422284c70a4d366e2ad85471b3300ec0a84d97818209aa6cac1310285) (q (ReplayFast.packedGroup 6 0x2d1c586858b0e222d442b5858f02ee050c3a287ed0e9e056c0ab8047044208b45788b1502922d52388c0010e1f069415f458b827e0014581803115f6030470a8b3b078f09fc5ab437b800a2c0c0988a4914960dec1bc83db1bb22d440bb83c70006022c56d425d827e0014581826904ce1a2c0608b5705062bea10ccb3b000a2c0c0fb8ada8377088416281bd037614f4001815c842f165c2b042138712009205ec0790115000658f8005160600040b98b0d02e20a3c09f8181017900063888b1f027e2c3400082190426086c10b8af116aa2d1c03f8e2280032c7c00087ed0e8a2cec0028b03026207ac13f8b5704ba2d4c2b783190285097609f868b04ba001458181311492292c2be858b028637bc2b9856b1b2e2d2c5a8829306a600f42438dd906f1162e0028b03063300b456d4001961a2c7c39b87750eae1d3c09f8005160604c4142870f051a05542c585390a7a164c5a380010006011c5aa8af10eb6050c0df8747162a1fbc2f4807f0ec2074c1608b3b0666092418c86430db218e23adc0050ec62c0a39bc13f0e6e09ac345875b16ad1d8e0f58b3a8eb300146f74737800a03046f7470f800a2c0c0988285051e2c340b98156836f01e40028b03168e04c40db81bb058a2cea12ec291018609aa0dbc737161a1d6438787510e8a06dc0028b03005a2d1c12e820e8ebf190c2e6425d800a2c0c098875b16ae15f43af8d950a72055c143825c8ebf15f40028b031492292c0b8817302ee2c7c5988b510ce62cec6f785cd0ba209c42a885550b32165c5948d970d460a443aec4d109751d6e0028b0304fe2cea3a9c4870d4d1cde3888b308e37190c1294717807a373a388c13b000a2c0c59d8def04e209fc5948b57051e1a2c6cb470d8bba183a082c107020a0092342c7f50fc1185e3ad87531be917f62ca86671c9517de2c0860e8bb317ac28045d58fbe1f2a2b3c1391b310fd61fa83ed0a011506075871b0e6d14fe27d83fc829f04e40a744838a861f1c3f687b6829f15ec0a7433d8b020bb609c814e843b015425d416986a60dea0a8c3fb07ce24020a5c05302d5052603f863e817b05a42cd8b50804f04e40a540058272087400282c102a205240ea80bd029e00341768b57004e38541018b29067a2c52176c151027202f40a7803b1c822bea05ec14903aa05442c080bc829305240a8c1511661096e09c8e0682a30bb410e8005058204e412d858502a2003401d8e1515f62054594425b85da0874002813916ae096c5948b3b0a7e0a0458a848315f5096e0cf8b510ace0624586858f05da05c410e80051bfe04e412d825704f62bec01d81510b02161c5a98b4b069e120c58a82130bb2055c2a187510fde1ee2241cd9b0076087400282c1027207446ea861685db0874002813905da2c542418b2916622cec29fc2c1058a2d1c146826904ce1a2c0608b5705022bea241c2ed162a0874002833d858e2cea176c14503aa05c410e80051bfe2c7c1018b5316762b6c19e8b2904e60bb413a825715f62cc45ab8189033e120c5868b510b1e055c2b286530eaa17f41c8c7170f990cf610e800505ca05c41608dff163e04e41c880c115f60a045ab8b310d1606240cf8269161a2d44142828d06790e4610e800505ca05c41608dff163e04e41338285166206240cf828d161a2d4419ecb470b1e194c10b8763049109663f6874e843b04cc586821d026a2c5409c8e01017a1604101814a800b37fc58f8139000a09640ea877302950966002813904b216040a7803b16762bec140827316ae097671c8b2884b3001405e4215827200fc2c3814e817b009c5ab8b531bfe2c7c09c8b3b15b609d41408b3116522bec01d814f0a9215ec2c38d9716a22d2c1fd828f051a0f9c5868259168d009e5a98dff163e04e42c2814f001a0044013803f00762b6c5a583fb15f60f9c10a80bd0baa175c2ec8b55162a2cec1398b3116521a2c70a826b0ac20b3c1478595168e2c345a8825982f6085c46a421596a62c7c32186531b3e2d442ca85cc817b2d4c2b683e7069e17e43e587110f0e03241b0400596621a1410a8b2902e237fc58f8189033e2c345a8858f1c021efc0a2875d04062cec5a9827304ea15943298afb16ae096405e8005069e15040ac8b4b0e9e373c38683db0f8e17e212cc53f04b2055c3a7870d0f8e17da05ecdff163e067c5a88b530ca6159456d8b3b03122c342c781711492292c19e81570e9e1d44386870f0ebe1eec3b387b9049209742a18333014e02f42eb8b4715e2033c5aa829705320e4219ec189161a0a14143833d168d1eee3af8e4e8ebb38040cf8b5103122c342c78685042a2ca40b88b151c6a384412c87590e1e1d440ac80050f762d4c2b2875c8f770624586819f16a2163c0b886850f7e2c5470887590e1e1d440ac8005000600043ad87110f761d5c386871d042a2ca471a8259028a051c7008b3b15b609cc13a8afb16ae37dc5a58dcf07b6022a6fbc71d0ad2150c2ea85db16aa198c04583db0c191efe10a8b290f7e00ec57d881584e62cea3dfc215165204e40a8858516ae09d459d47638ec6055c3a9c7110ea5185e09c81510b0e2d2c2c08b531bfe2c7c56d83fb07ce205430b475d9c8a17643ae85430e2e1efa6eac1d51bfe2c7c09c800b02a21dce56d858103ea2d4a342c21505da2ca2241c3db07ce373c5a542ed85da) (ReplayFast.packedGroup 6 0x109e28f84268df3148437c4b03800a2c0a594c001165109b609f826c84df04fc137426b827e09aa133c13f04cd09a609f82689b2f04fc6cb4e6f864239ba725c6b11c9506ee09d81ba9c1304f470440ff8a4603fa74cc03907f1049e29181268f3b032407447918222137c2044787879a0ff22a0c5410f691cd6064879c874316e41d047338a3e0e1425d45d5850631da244c5d50f0d0e862378069099a3a6424e849901d61ccc39a87d90f661e443f583a10d860d6434a84889d07133403485b91d0514ae28a852a9d3311bc26685b91d321b0424d87e90fd61f643d987910e6a0e840728359018a122a74cc4cd00d216e407587570d813a5e285845307ed3a5628d80d302251126224865c9d2703140724e918f9a0ce2747c0c509191e3e3f3878e9d1b39540724e8b899603aa741ce8301d5367e28c86cb1b3d1fce3fa85190fe61b7a40ac8150d813a2639880e49d0f1b2c28c83090d5e1b7a57dcafb092a124c3cf4e858d5a1b0223ec46d08f91e7634d879c9ce7146c7394e83893a1b023d3c7930e451c4e00387a70e25373e28d8dce9bf304f46fc4e8181a603a273fc06301d5368628d83151b41393e1c28e4e8f07174c399472b8f061caa719c7310e491e4e3fa879281db04f471940e581da12540724e7d8ed21de273dc0e91cf31cc43bd4e4388de390a3ddc46f0f751f5e3ec87d69bf71adc6fd8e44846f08dc18083389cef1de419c4b5788b237023efc2f501a60cd43ef8b569bf71b4419181031bf639ba6d9c30f0f3f14646d9476b899a1daa3a0c79f0d7d0aae28a8317011e0aac08b87f50e821ea43d9852b0ff6135c36f4e6f8a46037c08181269cbb0f3428047b19cde1afa39cc4c50f610aae39c87f30226138436f42a9855212e415546bb9cba1aea6d9cdb3022539d627584ed05bd367e35582f71b3d39ce0898e1b8fbe0ce23f1c41501411e7e6e487e28ee311bc70d476b81d21d5c6d342cd85120b343b587f10ee11a1634282888ed31fd43b446858d0a1da224fc7f50f3e127a738c6b10d6a1582737c28101d139b66fe83389c3311bc70c4e6b89c237523c0c7830f011ec66d187b10f661fac34d86be9cd308e419c47f98ff21e5e3ec87969ccf01940754e658d5a36a26fdcdfb05c1398e26485b30d81398623985009cbf11d423780ce9cbb12641d14e5b80ca039a6e7cdcf01a61ed408987438f061d0a72cc73d05121db63f3876c9caf03a472ac7ad0e631f9c3984e538a1a1232728c2750fea1da41444d9b85fa366c6ec47cd8f9a1fca727c633083d380670087389c9b1b3c36685609c9711cc36686929c8b148436883250df11236237848c9c870d8c2444e418a2a373a71cc5750c1d38d623784889c471ecc3d84e158182099a708cdb701d101d60698b5680e701cc00480749c0f08ec19c4afb8a322bea700c7f50f512bee29587a90fea1ce43f98afa8f3b1304236879c9bff0cd46fec7b10f661dfa6fbc7a91bdf1fd43f94dd98a321abc17e86de9bab146435783150dbd373e263852a9b3f1b7c6cdc7f30fea1de419a4d99870a0f12586c4c108da140c5864b578a360bd407a8112961b032423f8dcb1b451e7623f80e90e5f1e743f8872e95f7044c24e86de9203024405d48d58f661d02410c6bf102b1ec43d987ea8fbf1ce43e6c7f50ef11f2e1eb8500828700cc0a147bf89a2144424547bb8a1e0d8c24547b9899a03aa3c4c3d51b7d1dd62d285a309751dce2f486388eb3156c2a7804d02d51d5e3f587538f661cd23a7c5830ea51d262ba85cc8e6f020c28043c78b2a06c2000c00116610d862f181cc8633155c307422b8ce615d42cd81910b99088e2ee820e8433176c114807b037d06ee2cd8191029506de04d815d80a212ea0a8c5950c71052603d8223037d000e03f81ce800300041a4875916761cdc1478b0d051a2d1c1428001000a2c0c0988003029207541008b1515b608840a887ed036d05463a787570375052609f8737051e2c341468219168e37f4481400396761cdc1478b0d051a2d1c0a4825f027e00145818b5303f22b6c0018dfd02ba05445a5415d807a033c59d8005078e2c0a001c005160604fc0a4873705220a3412f828f161a2d4c18c87450fda1d3c56d802d02620a1459d81f90eae2d1c0dd8b150e961e9c3c4856f0526292452581c302ba08ac578800308ee0d845a58353007a120410e80248007001458181310e6e0a1459d81f906321d143f68757051e2c341468b470e9e06ec58a8149038604fc000825f15b61d243ef871f0f96000c1f38b4b06a600f470f802480070014581802d0262022c001877302b605c40bb82530cfa2d423b9c005160615bc29e858f0bf22d44321837b834a094a0aec005160604c439b828516762d4c0fc83190e8a1fb43ab828f161a0a345a3874f03762c540a481c3027e0a4412f8adb005a1d2c3d387890e921f7c38f87cb0ade0a4c410877306f62d2c1f3808b000617ec29e815c86f700145818131007a0094021837b02ba15e42c78b508ee70014581802d16a615bc59d847706c22d2c1e3c487078d0c660028b0306322cec0028b0303f215bc098814302e20afa1b0c34f07ce0d823b3ce050e891d8e09f868b04d51d8609f869104d51d6e3d387888e2309643a2458b82ee2c3212ec57d0d3d05260008349043204fc0028b0302620974142828d051e))) (q (q (ReplayFast.packedGroup 6 0x2e9a732c6950ed51dbe732876f1e153c962698f249f6b186c3714e519ca21cb2757c0dd1d5d3d9602e83be9ccb035c73248d581f20f64280476f91aa1dba08ccf6502313ece06b8e111d413ec636786f89f5f072c7d24fad9c161c7a7d5c2071bc608427d4c6ad0d56263a7d2cfa51f563ea465e81f717193eae0eb81ed03d62e4a7d4c1df03c22e9a7d2cfa518d22ddc0f28c5e9f4b3e945ba81f118c13e9e0ef81e31a153e960ed81d916f53e8e05f80e29993343c5da81e51991387e0048e1e9f4300ec7cfc5851c553e76005801b019d3e6e0698e111d293e6601e81689f2f135c295447f8a0e11fa7cac5990b2e12ea7c9c50308fd3e462638a209eef3ddc2944f8f9cae149a7c6c0d501d13e2e06080ce8e831a6c28387409f130d6c23e4f878d561ab44c44f858d1e365a7c1c68b1b2d1e7e26c84d70f3d3e060e285609eff03543b54f7d870a11641e24f7b81fa3cfa7bcc36b019a1efa7aecf5d07793dde3f987a89eeb166c0b74f73801601ba7b8c61d0dc53dbe11e861d0cb93db603f80249ed701ac0124f69847a02ea7b3c41508d117de2f185f69ecb3bb42064f639cd61ea27b0c2890ed21cb27afc0cf02193d7601c81689eb70d5c2804f59862e3d2a7abc5030a513d56319841e9c0338046d14f539b621b8a7a8c23d011e02ea7a7c4b9024d3b5e03285b31dad3d361888f4b811e045a7a4c30701ea1ea43d08ea09e8f17b404281ce9e8b1dbc3b688d51b431fdc6d04afb81ea0c3c3658afa9e871aac35f43838b82171c2b040078706001a7a0c5dd0ac13cf60058f3c9e7f1b4416f4f3b80c63cec3f5875301d53cf62898e1c9e7716d43614f3980ee022a783c0911e0e102a79bc11101de043279ac5130a013c0e07a8f029e670f3c798c51307f11e2e3c5874c9e5f18dc31a85609e5b15fc1bb4ea981ae3aa2795c049013d3ca61ac83fe9e4f154434f4f258b92118c1e24f2387a20ffa790c6890d3d3c7e36886f89e3b12d41e24f1b870a107a78cc4fd07f93c5e2c183789b7b11546de4f1586461be2789ce010a51120e24185fa9e2309843494f0f8b0e05a2786c7970f5d1fbe21687ee9e170c1c07a8ea09e131034205849b1e0f137c0884e65860e3992782c5950c751d063a0847e9e070c3c74a4f018d22365a3cac0d30122039c39887949dff0dfc04887950f1e0e8a77ec359018a122a77dc4cb0d2a123c1ac8ecb9d960e7a77cc4fb07fd3bde0b086b90b4d3bd635b83270df13bce04681269d5303d47544ef1809201ba777c0d30122145a776c7970e7d1fb626380c90fd93bae0748ee9893a1afa773c5a907853b9601c83fa8e5f1cbc07244078f2637bc20386dd89ba1b72771c4e10dbd39ae3d08def1b4339ac6d04ee18ac23b7e1e9862d083d3b762eb85650b7617e43de87c29db71aac36e4ed99b621b7a76bcebf0eae3a1276ac103024d3b4e1e683f89da3154434e4ecf80fe37e23cac73d0f2a145a766cebf0eae3a72765c49b01d53b2624d839e9d8f1aac36f4e8f8d2a3a3a762c5e508360f62761c06f006a0432760c3d107f13afe06a80ea9d7b03140864ebb86fe102235dc5b30d753ae62be860e9d6f0f3c28040db81c2036a75ac8d5022d3ace3d087a90a55372e6e5847a9d6311f46e487ab0a551fb628187ec8fb711f46e487ab0a511c6638c87da9d5f03640124ead898e06fa755c58306ed1a9e1e6841e8d431a9c2a486a09d531b2c183879e9d4f0f2c2044e4f89be102271dc56b1b291fb629487ab1b921fb23c6c5e50c751c4e389878c9c4315e41bb415f82be38ea6f6cded01d5179e01f85e69bdb1cc43fac7ad037d1fc608887a10f5206fa3f7c3cb080d1fb634d847e8fcf00f41bb47e58be20ff23ecc3eb0a011f4e2bc83728f9f0e141de47c9806a00e424547c581c21ece02784ba81b7036c0124791807a388228bc5170f210406291810085bb04f416e45d585021752296c4591c9d050e2b9814286c304f41b041498266052228ac17d1bd9045628d811482ab04cc0aa41bf8a2a14b20acc13302b1055e0998156826b04d40df41c1826a07020dec13503790d761a7835c86bf0d3c1af44098a2e102223fc46d08fd11ee236847a8dbf146436f41198a360462088c51b0221045e28d81168dc3146437046dd8a321b72372c5190dc9103e28b840e881b145c20644078a2e101a205c51708151ca63d987288f0b1fbc3c247478fde1d1a3dec7ef0f911c9e3ec87268eef1f9c3f247158fe21c52271c7f509c50e0e3bb83828f6f1ddc3e947a58eee1f123c5c7770f15150e3f685428f471fb43e745438f6e150a3c6c7bd0a85138e3d184e28e2b1e9427143838f1a0e0a003c715000d3a963558db38d9603d46d9415b8266056a751c5770d3d3a8606b81138a36044a74fc4c70a5314542944e4389a2143c72146e38a321b8a74ec6ad1b4d385609f8e148f7f11bc3df4219826a0862001c13d0005052e09d814a9bc704f46f14e9b8b42375a6e9c13d1ba51e6628f87989b7704fc6dd463f827a18fa1b9c35306e50de61a983788d2711cc349416d827605b20b7c13b02dd072e09e81ca82d704ec0b541678276059a247c46f091d122e237848a87b30d5c1ec437586a60dd21bbc35306ed108628f842083a704f40e941cd827a07320e8c13d03a1073e09e81ce8847147c211441f8a3e107a212c51f0849) (ReplayFast.packedGroup 6 0xc0482e50b18c3e3ee2857c0090016026a856c4d308ae366270dc08f05fe386c08b50ab8a6e3522854c3cb0122044477684089cfb0ce473e8288a14f0b943ef47b181a61aac18187b121331e846f79098a14b0bac11f833a9bab03540748fb30e5a13846f78dd4a14703d417a8e72a14309b415947b18ef21ec419a509f8a0e1cd284ec0cb019a00923d8c4cd0fc21cb43d847f38d560c0c19c8e730ef213843f9509b87063dae2698457070a0ef41e280391ed5426618190979d8e138474a509585ee3a4483d50938a6e341a848c5371ae1423e29b8cf89b6f0bd406990551b6e1ee27d3c3e71a2534de2df85c51c99339e6368fa719891f5634d89d489c7138c3ea4ccd999a339c69b82c71ac933368478cdf05863332847c2cb058a34c2846c35508e212ea46ac01b08ea2352845c5f50cb52ed65da847916dd422607d83d5010d404609f813b055d343e256847304da0aba621cd051a1e11e4621471985ea4042361c57902d119767dc87190cb91af635e84930d85200e37187f91f71200640088030049421e405880f00491a8e2a386a2a10b1adc358826a8e83133406487409f13141c7c4501185e20bdc44a4ff583f640426adcd5b1fe9420e2668e7e9d9b13347664ec589d23b12537c0ab14dd410617e9040a0930c5c8245081806a01b280ac5e320293e9e0eb8fa69f2313347c84f4d81ae3d32742c4cd1d093afe2668ebe99af165466b507f80963e8a7ffc3d51ffd3b0603f81ca8a5b144c76041438a4214b2098c131028541f634785570aa218ec34886f88fb712f428187da9503133c540507b8d960bdc7634fc5884a108c1c68fc48ebb11bc3ae50798dda1bec6ee859f082e18ea83bc46f0a2241d62808ec581023b127b4c0651ed1419e1a9855d0a96144483350738796402240dc2f305e2206a838cced1a3207646b8506f903221242fa8864a0db1a6c42c506b81fa0c7479f4e9786a60d5c74b5069899e142471a50678d3e38d27f6c6d70a01214625f84c910a136266c48d170c92362a7f5cfed1fd5044e18786df093a044a832c14118c207e47f442d385a61402831cff70411373e1ab83551ea9122e288848a9a8b037c1584d2b81c612ea63fcd2b18fe09c46a24ab18d561ce23e7c4590f9d2a06284848a94fb135c2708dce94ef29f453b81eb03f22ac253bca7703e62a02829c82710521582532c093117529468298a5d14a207e45325061827e04f417145158266145282fc04d00d9417619c87cd0dc529f655d8aa303de29f282dc32f05bd416682c8a5914ba07ac5285059a0b229dc0f88a7ca0b307b40fb8aa2a0af148c09741558e22055282ac0f51d29414e82981fb03ee2aea829ca7d03fa2a023a4c6710e9140f681e88a8a0a30c3c4b5504f93be188c4e8461b8c3625620b3c05302cd265618b8994a09b024449d504b8bae17e2824c303062a247a823c03500e105ae026816a91c301340b3487190e221dc18888e090e30c5c189887090e7024c04788729d531abc754504586060bf417b888aa087148428e8706a0830c541848896a07f0cb4156502d808a40b281ec307132940ee0c7804d207316840b5415b808a056a81bc51f0a4218f2537c51f0a4602dc53750358c9a40ce2c685baa063011c117902ca05f0894816c59302b140ae048895aa053190c80250278c06158210ccdf51c260862810c5e92041409603f863e94df02845374f57897a3d5a811c86f0122235a810c5a10c81407e28f8521203b190c31e501b8b42052a80cc18103062c5a80bc0291b29016602c8053084140562c082030c29404e2f18201000540462b7900f1c1b38342fc500f805a3652806c3b31c51311e8068c4704fa31ba806c27304e230d2805c6230dc140261bf84330811401e30f8439081540162ee860ca00718c41c5841ea003143c1e684550c0a0dbc1fb4fff812e371a7fec3b90af200e41bc4ffb898606fa203c4c306fe10cc31181bf080e1ea27fcc513021931a65d38c6903f6342a7fbc21103993fd66aa8cf90ca6354a308c5e30b02080c3084ff383a6081a7f8cc7d166605d46554fef8726172a7f6cfed190a07845e64fed83ca077c5bf4feb99b62e640fb8c6298c33fac6308b9303c62dea630c1e918c13fae5e88c8903c2337a7f4cfe903ca07dc6324fe9973a077c5c14fe783d235c266bc6610e91047608e807d01352e5666b8b9519ce07945ec4b9583ce07f45ca4cd79aca335c0f48bc89fcb005c00c8e709fc71cac3da4cf7990a2f340f68d0698c307ec6304bb783b62eda65dccf119ee0b2c65d48158bd207322dac4c50b6a20542954fe18b02159a013c581004d3f7e20584d50a513f760628fc29fb717247be4fd98a0a14a27ebc099012e00927eac4c7089601940df8e551d7d3f4e3d685269fa300ec01f848a9f9f151c31d4f7f8a2238d27b1c0d70d5a131418a879f8f3e3d8c2954e8f8eee1cc474747bb89a2390c3dd8695018a3dfa09bc133026e0a2a3c1c4d11ef90e9626685b300ca03ac3c183a49f9b13340744fcb899a3b5a747c4cd1d3a3a3c0744f7f8d5a3dfa7e4c69f0b06122a7e3c0ff1f8e049c08084fd071a10827e3c4b701ba10847e2c3d500493f0e26887ba9f8317841ec4f0185c23c0416d4fbf8b763ef63d2874c9c03380475046a38aae1a8a3c5c78b06b93eee20a84669f730f2c2054fb7846a)) (q (ReplayFast.packedGroup 6 0x2516185894481d3034c2668993108220fc07a8ea50ede42cc4ef897913aa11bc2679127137e3de437d89d9088e1ccc4e880912152044424c873d0e621ddc07486bf018a1a5472947338d6e143428e8733070a115c07080db1b9a0f5428086e9083d449e0698443224a1bec4ec5125874a1af41ac869520d11d5e37485008d7b133403285b301d61d5c35e511da166274a6f4cde905b943d6275911c9ec313f4086468585f6034c89183350d5a034c342828104ea3d847e646858d5a034c74e868521e93a8675080d31c36257a84bc38f0b4d386e11c8e1a9f671e846f790969d43123c4eb4e5981a63ecc75082731cb1448e35684cd0ef21dec3b487770e620a2474e827b01d1448631f9113223f03ec280469f8a9a157c34f511d89fe0432793c5451e4d444606d9110988f311c63b8d2704ee313288dc54b0aba1a7a88cc4f5084d445e34d8a2482db1dd40b645538a96154c2e64fed8aba15641ab8fec8b97152c2a985caa21b109c33584208d0b09cc34251018092026a862c2b105521acc136448f825a123a787c03f1e1d38ce71980ba8fc300ec17646a98d7e1f843d08def1dc63a52247c48f0c2342cc511448f825a18442478331021e035c1a5844707b6443448a80fd0c8614442378701069a0d1429086d121920b84280895f038a0f64047823d1802104c67c4611891e1aa4198810f01ae0f6c1a5834d0c8603f438083450da20b844af8611047a319c13f8cf4891f0d3424747bf818209b2247c48f0662043c06b86a9069626a41ed910d122a1efc34a8f450421123e198810f01ae0f6c32190c51352123c3dfc0c50f7d1aa609686a8a1db3e84708ce2920d135862678e531d562a02519cd611a02194c6ae46a98d5228cc0628331021e035c26680d31e7643d447e86ad056a261a354ce1101fa28cc06580cd018a0cc408780d70a2211bc42f84cd01a643b418e91011e761dac47e86a90d5a057c4c350ed81a643b45174e119466031470851158c92355a889c08503a544461c4875ca21f178c0e850c7827204f41034c8184e23202519ca33218d442e09f825f1c7d43fe3218700a18f431c198810f01ae26a426680d30ede3cec4c382b511f9123e4d4848f0ede0c7c4c350c78a224314198810f01ae442c42f885d13521334069876f1e7643fc4c388fd21e60c7c35b815f221a2454863824b20c544362fa8241069a33f2885c64307b643bc87fc77121fd388667a827319e10ec61d88e20a2131e840538110a20f03f436882e09abf33f46af864f1aa94416047823d0171440e2bf85e10c1944067bd90c9027e009287fc64307b611ac2238d58a1fb178c30650fb8bc6074a87cc03b019d43de34486d6a1eb034c3b550f38a8e155c34f50f181221022877d0e104b943b6355876aa1d7012403650e99a8e439e13e8c80a1cb0a8c15084ba8947128c28050e38d16433a247c511091e183436790e2891f15f42bf848ea1c7438434f90051c32129c37c50e18a92155c30650df87120f127edc4d11fb53f662168fd88d631ac46cb448d8b0238aa06bc0d7091a131406285270f5a43763988e80a1b7070c170448d891a1bf406b8a2f217f031406984cd01d21cb43d08f5912bd38464d487bf81a613344af830b0f7d20862c282ec8f7f384482a40d7904223143df882101ae12327a2c5111bab1dc485f4da18afa1a7206bc6fd099a035c3568a2f062a37547a28da105121ddc13d8e9c9b431cf46d050d9871a109a85dc15321751efe41087bf11893cde28885008f7f208424689870dfa431451786ab0e82034c2668a230a221efc4f6806501d61cb43d08f37011e257a862ca2f135241163559044a1731dc451150b58a3e0e143ae4fc98a223dde7e48e188f7f1dc43df836921713bbe35690da9563420c47148219562123441084c50a0a22bc21f85290f5a1ddc3988f770d7e1314282843f0a521eb4398878f1ddd3dde2628f769ddf3bbc03285111df53dde24e8e669b9713142828dca9563123429387ad0e62034c41084c501d62ac437e8a3300ca149c3d487a1098a141422289f70d563ddc85a4f7d86164152558c5270f5a1cc406984c501d642cc03289ea90432ac477787710dfa1a5426288cd0a4e1aac4104eefa1b2230a558cab109a21dc434a84c501a6149c3d487ad0f421e4c3bb873101d61afc35e805d09321aac2d48f7d0dfa287c2228eeea17303f418d90c49563034c86e85270f5237bc35590b9062e2ac44ae50dd8dfa427c51450db898a1afa86cc4450fd9435e30085609e97034c7a5448d891a04a44ec4dcb8d36372a86ac4c50a561eb43bb87311dd51236246870aa1a715fc7cc50d18d5a1afa6e5c43f06b6372c29450cf8b0a1a7a866c0c51465432e37c84fb0846109c1c2846aa19314843688de905c1431e0a28e1ca18703f40864a3381fa38da246c8c71456131406985270f521eb43d087690e6228cc4c590b31d0203ac51280c52186144407e831b00ca27c426887bf091a0da4862cf210d3e098416f50c3935a430682a830b12c528ce06986ad1ec63c2c51989ad063a3dec12a82890622258a85fce29091d42f62228fd8a177133407586c100ba16a40d950b994fa1b7a7bbc317011e3ddc85bc4e10229367e1728d9ea16b24b4822c0d31b6525ce17d82f512e51c668228719113942ce3a0849d213d08ee11d86ab0c3a) (ReplayFast.packedGroup 6 0x1c09b91591b3a1eb439890830f1e1ddc22780fd0da20c741708f7b20c214842628f1504c20d2c1a685e9056a1aec8aa80ef08de144483b90c90a020f6420889ad182d03be47d885913d61a84775838301dd0ad63688f1501a63a0407582811a7e33d47dd80ab182904de0698007056a0d4409b898b1faa3a744f887eb0f76388c6d18a24826f001c43280fd0da20c741708f7b20c2131478a8261069a186409b8a19087602447ef8f071e1a06fa1a8c007056a0d444c58fd513e21eec5128da30f521e847a6896286a31a5400382b510ca03f4368831d05c23dec83084c50a4a3c54130911706960d3409b8e43143211a44f8843b06fe34fc03282810f290ad66ce87ad0e6203f42628e81018a3fe209bc5130a420f3479789a5213503be5198d47202a439a02fc0fd1ff1001e00380f50fe21f94262852501a6017c7858f7d20aa04441779159089e36743d687af0eee1e3c39887d701de1a5435d89290d2a420c35b88dd1052209c4a582b502be1a8477585111ef2031470e40ef9252034c8419159011a1adc865861911ba254c15a80ef1206092c84f8e81135a2574062877108d503be120908a80bf1e843d485271b3a2822003c5250fca017c2628d9d0f521eb43d087770e62001c09b80d3022203bc4cf909f1dd6269c0628e36800f001c09bc08f1265001e3f287f10a4a017c34a899f1b3a1eb439880d315621ea43d08403098a146c08884db01e603c40038971056a427c74089a7018a01867a285d480bf0cc40878996800f1eb439887770f521da42628fd50d5a3a1475f849f0b5604dc02f806106a2001a3f8c7e506621314292810f133a03d47b480d713f610ec04880d30fe13da6262844f037e1ea43d08f7d01ea034c89c8110935b03ac0558cf8933b0cc4292810f135a265e06b899c8fcb265c3f284c5089e06fc3d487a11efa03d43d6873101a60444046809112b23714733894a8d77019435d47e5898a113c0df87b50e5626b43f289331d32266a3f2c3cd098a113c0df87af0fae144c228916b0c3224cc11e87e50cb526b606984c5089e06fc3d487930f4226b274cc08f1ed126b64d189330c3e3c1a4d2c5130c1608442c383fe93433a640864997935a10a421d844b218226844cb83cd22be45544d250c194320f3406990c10f421ea46d189f122be2892860c0f502223df40469164935b26b426281bf0f521e84860516b879a114478d5169879a18dc730516780ca02ea8b2cdc5128d400628f90031cc11a168008684a2c711541e690030a3e0e1476f8e610c0a0d946de4e618ac23744730515f8a26457a8b0c513085210ec2258a1f13ee0f348afc36307f145763d48e9ea0a303d48284fdf8e7e1e843cb87a91fbd3d561e684551ea9456e7b083f8a2b30cc408780d7141132de5a88c9702ea32da8abc38b0975455628180c90d3643528a9c57f02d1454607e90609e2b1adc78a47b78efe388c7fd47558f6e1d52224c5b308911fbe1bf8ffb0f521e4c3f747d18f7a1f427cbc4c50ef21dfc6f78e231f2d44d617d913492e70c0c4b9514fa13a1dc28a6c13f027a0b6a8a5c03b104145262bf857d1c69451e2bf860e926f270418b8936a28b153c3074e998a2613f474c8dcca287156c307415d80aa05728a0c67d0e1544fe1e483fca27b08e44814f979f2e3b1a89dcdf3017544e6048895893a7274c08a5137847202ea89ac2ff123944ce11f8336a257014c04d404186d61f247e88040a24b12ac280511d86c63f0c29691119ef2444484e50b38c120ff284cc2ff05f624a283cce1b12a53ba624a8ee8a0a3034c0884ea7885a3a9a79dc6331dad0f2e18a9050874b0f2c1d24921924214026f0c0910796378276bc6b706463c7a1b9c57f06e53a8634d8a22891f123c0748ea09bc3045c77683a4924b378435f49218da24324399c2e10d7b17b41ec46859ba214021d2c431081103a635e80e90d0a034c70d892881d31af40698e1b074a03a479d83db0e6642cc4ae43a59e761af407480d3099a386c83c8925088e252c1d28ed7224a2482492c0d31c361bec3428924a0f31b4407e850d0a3a1adc19186f92132418417085e92136070c83c894b074a257283cc50d0a3a11bc267906720f244ca84dc5e91bd2073c2378f9d0219426637d8962a0f3140406680db20f10a4614884ba9ca7133c7294fb389a60e1422b83be84270d541094f3b81d21af406980fd226603147e6872d21322b26069912a8d7b44d407486bd1f661bec06984cd07b6447435087d5088e3cec56482bb0a6e3562564c0fd0da24184286851d0d6e0c8c37c8f7b05c217a4130825f0a6e2b2428090c920ea0d5c1ec909b1856023c469513581d21af47d983db0e66143426980d312f23a3c39e8f4d12851cce28680fd0da21474237850106ae3de483084d30d6e0c8c39986f921920b842f483d8a2631c8c05d51278a6e30a27d9c0e901a626ec0628fcd0e5a3ecc4ef49bb81fa44ca35ec9bb0c86034c89387d521661af2893c44701a644944df49bba26226ec89886fb223926ee89389baa2671434086513181a613344df89df00ca03ac3968fb39f660c5c4a149bb8df626ea7aec457070a134c7ae90aca25f15fc2ba83bc874b111c1ad83a481d303a4853912d81a6386c499512b9c3625a2354c4cd0d560c0c35449d39be602e235ec9b70d7a274a894c7150e75)))) (q (q (ReplayFast.packedGroup 6 0x3b3c170404189a20102640cd2d1902351a759c52301ee1e526fbceb31bee41ea759c4c5037d102e3c98def08153a7620f8423071a026a6fec037029d31a66fe8c6903d607b45e84c699bfa2ec40fb8c689bfb07e40fd81ef174d31b66368dfd16ee07f46344dfd83e637f2636cc6d170607c46444dc58bd60732628c46f08e61a92626c44b22cd1fe62228f131e991b7635b86f88817103420584990db91b9631183010472417226fc117022a126c24e84df09c2103c3fc86e4986b0e6c1ae4a17859e18fa4f7c203091926c66268c5104fe30d24ccc5e30005260606a9123066925ce07a82f5022901863c987a100c1124621d89810f521242498c017003a026a48cc0511f45241e1a582ba8e7b10bc858471992e61c6235fc4fd1d891ac625e8f92870312f41c044db8d663c4226ac3ed220512fe25f8f8886e317b48894213899a3baa088d14707f1039e26380d306e2043c292812f042603d435880e709b6371437e808d02221e843d486be81cf084c06b890701ce135421d8a1689ab1e843d4873f0f2e3a7c26a8a3114360244803896481cf035c10989070f421ea439e87310d62131c069845f01ce14a421d8a1a81cf131c4ce886701cd241e07a80d315620442358c21301a60dc40878525025e035c37e89071d5a1ea43d08f7d0d61241e227844b13dd1ac6263849f1291084e07780d7135d039e1b18f791f86134429680c50196084c7b280e6892f0c5c24b411381ea37bc3d086cb02250dc606b8371133a2464483437181ae03bc1b886b11436136c48c87a91c9e36744f7491981ae03bc3d089af1efa3c0c4b346b188763ab43d487a11d4a26ba1b8c0ef01ae0dc44ce86b1120f1ea472046b18f4226bc7be8afb12cd0dc635880d709b60dc43d087a91c9e27ca1b8c6b109b603bc06b890708960dc2483c9f51e0626621b8c0d701de1ac426d846f08aa0f3428f85131d5a1eb4398837109fe3fb448380c5019a032c1fe85ff0dae157c48c9051011a198c7e249199d3a034c26380e6920f13fc7fc437188de0f3422a85130fe203ec1fc83fd06e217fc30481d1091a3fac4838f0312311ac607780d7143610ec75687a90f423a944d886b112613a9604890509d3b01944cc4e658a4245a2558c091011e255a24bc7a11cca125a248c09108762ac40df84d909aa124408a8eed21e13a6e03f912a9ccb023c85b4e5d8c6623ea493c2fb05fe249a72bc60907fd393e2258ffa956310ec74f89810f51269633d867107f51ac626380d3062e188c04a89a481df131c0778e4f01ae1afc51387ad019243721c1d07d1b2d04de72b81be81df034c1c186d10a2603f4290846f0a020f341e48e4f01ae1494087812f063a3dec5588a1b0f5202443d0879301de40241a5861913e604dc78f86b11f85393e1c18525021e1bf409744979bde1e8418b84971eb137f60fa8b7a9bdb030487c4ab19b3a28c2342c06511e10e0e342838294fb0d5c1a983fe946709848854a17889e285a342c0fd0a26035c26380d312ca219c51a88691eb20c5c3d08a7d0f521fec6d181bf1436112c3424a0996ca02c460449eb946a1e7c4c648ef80ca23ba4f4c47508e609aa4f3c5210da21e541fe83f90afe39823fdd00b0ff6025475a49ad871610824d3c3cd21b126967ef8116933b140c513479f898e034c18a86af0f3d1a168b1868513d1265e00c801f06aa026c21049818f261e840488117022a126c727496b81a6045a47dc51f079a115489286a68b8737f40df45bd8b8616f2144c27b05112376185896a90af14147598f7c90ab023c82645bd8b7a1582429c2fb0671209e1e880868fcb18241fe83fb079e444c107820d049a085219bc2e7066d1e562388f5a8e27034c851433784660cda35fcda3037e113c5124699887626d234bc59f0c75188617489928b230f342114517889e06fa23dc525025d0e06281847a856b0bd489a42ab879a449421340f185ce44ca06bc0070a4a043c09740c7879a11541fe4007800e1e5406385250662043c32180d701a61aac26282ab12a5031e3ca80c701e103ce2e483bc81e3034c35584c50569031e0038795104e0c6c8a680d30d56031c07990cd01e103ce262906709a2127c42240f181fa144c06984c50d0a127c1a88e810fca279a063c795000e209c07e851322aa034c35584c510aa215c4298859093e27ac8b18a11087602440df87a90f5a1e843c987770e6203bc08885170d7e3a042c8862101e603c41c086990d2e031c389482781a61aac26282ab1d4a24ca342c46f0a3e0f3422a90030d091fc628f8e5c8f2b1e542928331021e001c32180d7141a1e5406984c50fe21eb48aa8731093e3a045148fdd13ed1fc66d181bf22c228a23f2c73108761fd23cac6fd000d136e1e6845122bd127e22580651bd9001e00383838a4a1c021a8cfc31c86031473242b59ec60aac494428b8a2613f41ff405b896a016a12ac5bb06ba1e143e141379ef609843688f150d6e144c07e82e120c2148423790c90a020d5c1e68e9b056212a4070909d1f9103be21d8f0680c302447844007800e03f4262852501a604dc8ac8d9d0f5a1ddc07780611d3a26048aa89830a2204340628f8e80c303bc0698525000e04dc8ac8d9d0f5a1cc484187770f521da418e8f7b04aa1314740915506960d34062869500c223ec4c186ad21760a2a077c0d30a4a) (q (ReplayFast.packedGroup 6 0x6fc3da878108f61ffc4208869098a213421c81bf0f6a1e0423d8903105511ee1798e0681e711ec426884110d2130c079843b1bee240c436447b88f603ce07980f08a5303c429484d1109e210443484cd20c22012294c84110d2213439488610d6e14a409747298d561b9441144c381e2130c079c0f310bd130e4348841109a0a26419843b05e21ab426281bf0f521eb43b487770e62434406a82891f1910ce2688f7e81e70d4c00883550032134c079846318c1046602e8ee681e30464078870a8233211407888410256213448a8851101e01d439f872701a603d417a843700ca024408c8db71dfe02ec326886281e303c442286fb0a1a21341bf82c1002215642ae8023003e006436b8eb3098621242199086898714341a9835708c20fe2219c42b122103c6422872901e221342618fd90f521e4c4849072866f037c78440f190921ca442684330986210448987b7037e1ed43c08337104a37dc078882b05ea206c3ff47b7909a10cc40982f304721eda394c84d108210dc032882305e608e404991370e520ce2630c06d077d246e5408fa120d1245e1938f0a922b133c83349138a260d4c1ab8e5681e70d4c1aa84d308c603ca488c0f501a642a2487c09f024d24368328c609213024c4144905990231bc7b143f786a60d5c28983f69037206c481c327003e006406f881890f3147428680fd0f29206604f8f08902f06846fe45298a46037c84644f189ee13c425d40b9817214a23fbc60721ad1fae7238e388fd316146f847c5824644023b6c0c51f191d4e07b87f08e7306ac7ba81b48d5f3a1c3fb876d06121abc6d446c981a6386a2e9c7c50f9201b21d1c0650b66113473187e90fd6174c3a983a284af019412b42cd859a1b2448a42cd922e42ec43c890b122e240c26385250e72241416689090472205c48d8ed71f3e1ed438581bf0c6610ec48848178602412a166c917120621e448582f301ee148c08784c70e72241440c881704720ce484a877d0efe246c16687271c461adc7798da3037e149c48689130852447448748798a4a04a486089168e731ce443c86c9122a035c48b47398e7204ac48a4739a1961ce448d82fd122e41ec89e83388e7303dc29190d9219a245c39c907b122636ac2378511121237d43688de8a1b31ab448b4da981aa36a2866c2f91205432e094890aa183245485dc0d710f1399e3968e668d9304ac43c80d3025a242c70d89028907196c36386c909053e7e3c0890b04723e7c43c82ff06713e7e40b8dfa9db3126476c4e5b8996396a745cfd11f3d30d667c8ca902e631ea156c5510d7209b415647f98a0a1fe23d3c02b18690ac618f82b0881b01941bf8093086e02ec3d3840c80d301a474546cb806a033a25fc03d06e9095e06484be824b0c5435780d50d96095c0924ff588b23c6a030c09100c244c272cc3e31fe9049607a81249c6701947198e66859b246c1938878824b3964166407d824a01f485bce9d014142c62108640a14716342dd87c104b2089428a509f8d021c2a84dc1d50bcd159e2c085671e89422e1c9806e87470e8c733507b81aa448a747c0d51d1d418617a80f51f35417624980eaa0a31344039504d9d5e12ea771c4dd1dc5412e7cb83388f6f1edc19c4e799cf20392804c24301753aee21b8eba9df73a4c77d4115862e0452803c0b91d3d3bce24f8c4d01a23bca7cdc0c91f351fce06987f28e531ca43bf463d882a18f27fdc13f02760aa261ac569186937d608186d1064a0b820a4c2591c0a37d429e81489fdb3fb462e817d196d3fb60a08183196d3f8e7f18c249fd31aac3714fe395e20e6c6114ce999d20e6c58a4fdf8aea1832155c51f0a260aaa7eec63f03a617ac36e4f9393d2365c3488500866f0bcc19b4e8d9d1a14aa4b7c2fb05ea25ba7c7c017003a027a7c4c47304d93da683688689c07020404f469b91921a6c461488b8aae09ba15ac2b51c06222c179887a9c070bc417c887c98bf380c045491f83d2317a48ec54522891f563ea89da8d2f24ac43f8307123d08861658221050e2472208c4bb0bca1a5a1ecc5e508220f626d2c68104a126c64d88da51ade19146b849b19ae635dc3288d788bab26c42ea90e898df09fc6374f6584ea32027b1cc7704f2349a70bc19b1c2d3d6e012810521b53d3e3168f1a82330dfc21b809102313d3609180a08e2300a40ad87111b293c5601a81a321d53c4e2b781fb201d37fe2638dff0a553b8e24c840e9d6f3adc2b04e7b8296108a699c4731e5d170e2498ee2866b131c2e18334991b02fc0674c75924a0ce424e8e7a954b1bc45524c559e9e1be2302c6050ac1185e30b814898971bc431e4c498b36052a61cc57906f130de1ef839906b930ce4dc8437139909de6198277189209fc1388c4a986730cc61b8c8d04f631c261bc273050231d2619cc33186e09d461c4c4984ee312413c8c5484ef0a0c13e82771a653c46009800b00d931866308fe903fa079c5ba4f0d8c8e412a785c0df0dba13fc0934e678996399a784c0f7024d12fe39784be9cef0c0c24b82391ced27fe00a801b013d22fe45f848f13fd02e67f180b89c1f0cf41068e0e9e0f144c1e6845521653c0e2b2858f073a19442dd4eeb834601b2762c07f03a531b6024806f0016027a634cc6918d93ad6368852112410e8e24a849b0745351e0338443000934b608186d11c8a) (ReplayFast.packedGroup 6 0x42c72f834104a6066c128820f0aea147c2808e4908a607042b98e9d071600746e846ef82460d041978109215e3d341ab84fb07aa0f4c20c915105c6036c10b80c1025e377406746358a5e04241a08253033609447a683230da218d410782e30dde0f341e98fde8ddf0424085851f1f2518d62fe852f02160d041298251024642bc7a6820100fe026c02a86ef0b821d9c23784f5187218d420f47679e9a0d0409187668ddf048c03f809b00aa0d0412881c504021b448a88f4d0a5e042c08485fd04a61bbc27a876785a204ba37bc19b034a15dc37acf6512090b4602880550a6a0b42377c51f0da21e5420f8e610af2171c31ac3ff0a6e11aa2fec52f0212042c0a6834104a6066c0d282511e9a147c09187e3083616542b985fd04461bd431a850122a239842ba8577041e01fc50b890504e229e2111c6390ee6088a2fec1230fc615cc7a6841b0a5e0424085834104a6066c0d282510a3e0ca41968531204a17f437a820f202214042ba8d328a5f14bc29ec4f909ce0432297c341024604bc29a8123215e14340de809b00a201541a08f4d0a3e12ec861853085a3147c37784ba837b004c00e801f1c39056e29b841e829b06f40ad82d1037a048c1a0814d05820cb437b8f4d0a3e1bd429e850085a30b440de852f0682094c0cd82510a26083c802815a8a7b0d04091814d05820cb437b853d0de201f22fec4b70de2107a29ec1bd02461f8c0ad42d1868214bc129819b04a215d410741bd8682048c0a682c10652094c0d281bb0e510536297834104a6069c0b8825103aa06ec0a682d1150a2a3c0de8a4285a3053430c815b8a5e0d04129819b04a2083c2ba86f71e9a048c0ad82d10a3e392429cc50d025d0b4637b852f0682094c0cd8251041e056c2ba8f4d0a3e048c28986030fe207041aa838b00aa026c00e8e611c9a0cb20e0c3411096107a0adc34100fa14dc8a0414d85a20d040918329050a0cb4297885b04a6069c0b8825103aa06ec3788ce1168232d45e98079029a1d440ad85390a7a405c3b381c085a30d04128852f04a6066c10781231e9a147c0d286f7025e03f428685fd157a14041688c7e8bfb17742fe46f78a5e216c0dd8f4d0a3e048c27a841307aa106420d809b008601441a08253034a069c0b882510dee0b04194832d0d6e12ec29a812e837b176c11281bd1c2640b237bc1d50dee21e44818b0b205e2c42481c903170e2e4c112902c9207240c0598cda920701e442680b3195d05363a3814d202e14ec0e046f78ea21bdc43ccd73168202cc5e9486387263cb237bc14d0dee2c2c58885db03791bde3a3814d202e14ec66781c1037a01e45c341bd844a06f2297c85b0682094c0cd81a502e209440ea8f4d0246080429786f710c60dc420d82cf1a862eec43c83e31a7d21e62b78f130e9a0e4469f8f0d18fd218e03f8e9d156a218a37bc123068214dc09745319b6a0ca2297c12300fe0d047a684e90a5e3a74298812e8a5f139c091807f0136014402a83411e9a147c2ca87730dee12ec297812e90c7147c20d886185a6409242dc34104a6066c0d28c7690a7048c1a0812e90a302cc5bd484d8bb60894426484f8bb6089403c884da05a384c09a484b88a604ba169c2d505a5085e359821690772ed45d5483382063cfa417c08f227120ae2298825825615ca411c12b0135206e0468f08902704a42b9435f87360d7a403c66f1f751a5e15a86968a530c94696449f8996127a019c0330a5120162668f8c8f8b01fc3e248018ada30da394c4750e511aa600f86a88bef080c2fb47ff87a63d3a2b9c3570ae51afe27a86be8d7b021435e47fb9b9e001a3f7ce97000d1ede31a8e648d77132435d478b9ff638fa32ec5e9224110be217865c8ed3041c8644729895e343a354c01d1e7915ce4cb800687970c0c1e544db8da6136a2a9c5130a2205a2294c5730f1604c20bdcc7d02fa31620bcc1791612327c0c28caa82f314a40bc817b166514a658b817d19f5130e2b7901688f72e145d9822f16b9046606f90c480eb0c5c3fd400780ea0464434812d000e217a03ac84108f6217c23d811910d2123c08c807510f21b44434891501fa0044011906d019e3fe4354884a88f721a406b811988f6046442f447b8256203a08cc80f0252203c08c807580ea20ea08cc52502321c1221cc62306021b8a08cc1190a4a21341a98355109210b421c84a90972391438586190cd6199c3f783bd108910e61928103003e0064487440b81122f7a144c40b22b906fe11c82f90671045604a811482331b44290835708e203f479a40f180c6402203ac86900ea035c078407590be04b403a40f399b633040f58c6281e3203c094807580ea21a40788841023203cc087852906a60d542698db700ba14dc1df40f381e206fc26980f3108221341a983550256201c21e82470a6e0ef41df85530352069c84741bf823201d407988691082216c4028247212a240c430411981e621a4420884d023206fc3b7898a837f02444b987a10ef2091c4298832823301d40088023003e006408c8801025620ba08cc07501e60464403812b10b5046642080f110d201d417881bf0ef61ddc39881190256217a08cc35306aa20142698e8502323afa03ac8691082213403a8288837f091c19c407590d21314420884d087606fc3d487a11bee01d4079886510d21314420884d0872))) (q (q (ReplayFast.packedGroup 6 0x1be23dfc56b030636523b1c07902ea0784426471b89823e42370cb3716220b2c59346cb8baa1efc16a45bd8b7a2c2a339d0cf1c2116f62de8cb08c93133c7bb414f8076053a088c1110c2516f60c18c5a868f11d47c441c1868e0704563457191be0c5443744a18582378a238c1f515710dee2b686490bae0f9c2fc434787c2243a199c5370e090a0e01b819d00d9082e1058a52841f067c0a7420b841e082c5398283147a00dc707819d15190a0e10780b1150d083e1058a73041e13e427b847308ea2a34141826d04d60a341704283951e2a2c1058a7304e609d4538914b153d083e0cb8a8c841711bc23a820f04161b2c538420b88e200c41bd8a990ad6083c546820b03460d1c039839305062a0c0bb858f0ae21d343d2871b0b750a0e1078a8d034601cc1a3837b09f212ac25784a120be00e41de825308c623840978295024d082e1418a9f06660504105447185062a7c199814108e2082c546820f00920dec25081a3068e3c44039809f0f9e094a238ca8d041e0a0c54f8049006211bc01c8f1707263bac1bd8a990ad6083c5468a87030215c43a684710f4a2a0c81a819313c1082e370820a88e30dec54c820f00721d343d28333028211bc54385bd06f20e4c1d984710cae2a5a2dec57f041511c62b581770b1e16ea1bdc37b14e21d8c1418a9e86f7265c1074373872601ca107ca3d06e62a5c10780ad14cd083e51e820f142e2a1c0dd8a8302ea0dec01485710e9a0e443a5875b06e62a5c54681a50666075427b84f508e611c423784ab04a619cc3348a9b153a107c2f7856f10023c347c785bd152a0f6c3e9437b942e242c5434373942e2a1c5468347041e285c543867f06f62a32107ca3d0666050454c885b073a2a5c1b9820e90b72a6451e8029030615c43a687a50ad6285c543898b151a13dc2568913152e29e454e858d0b76190c1a4870914a6216c37c4913922628f253cca3d14f2299c0528a5294f3285c543866f13160ccc0a084ab094210547dd846907860fc41074a17947a02c452949e1a0362a724c5ca3d0a6e2a5c489c0b314a50dce237839307362a541f883728ae30ccc0ea8d950ae215ac54f87631531214e2ca89128667262c1998251066619dc1668853151d265e23784750d95262e199890b868e2a323b1c47308de379a199ca87151a2a3c0f5834b12160ccc5498a8d08ea09c413f8a8b153e0a343b1491388e611c42ba8f408ccb1994484c5dd0c75216e05280b114ce01f4543485383f2077c54d44a38942128a314c59320621d5431447c583b22f4229cc5390f8a2e340f38ba68f8b07f40f48cbc8a732ec466281e51a150d061a081ed03ea076c632434186822e0c0eb8b9c868307740f78b74853338a48a58e34829b16340148183073a3efc6ca407d9e9a0d0403e814d22d606c633686f10e0505367a6807d070a14e40a68123215e147c1a0812f08ae42b429a83bd0f8a012477590eb033219b4378811d065a430c0d8912f21a611bc724407d80fa0a620e0c3e7158501f629c8f4d06820704382870b0dd61bc41e6868100fa39720e0cf4d079a14e41a0845303821c0c33b83fc83831bc403e81c08dc315f462842998a720d040918299065e0ca407e812f03833d3437587cd0de2048c29b841f09ea070214cc90906460d04381890910a60c8c09190af06820bbc04682990d2a1a846b080c50dc2216c48980d3114d244e7e6876b0e5a1aac3d081171151216e11882ef099a31d2370c231011a1b8214cc8530cda19dc48989090a6a14dc29c814d024642bc7a6851f13160dd41bb846f0a9a0a641698767921a083c166429988de048c857885b1e9a147c1ea841901b61d9c25d829905a9262e26d885b042e42bc28f8e350b12033c4c584f507aa0f4c20c809b002e01446d7498ba15e06f474e49139212214c29a85370a72048c85783411e9a38a4489866d131613ec3698e9d219e06f471a8f9c9317214c7a68341024642bc10b8539121214d4489866d1c5204e429b80fd10b6147c3e6841f09ea0f5406d84bb0d66433c71a80cf2185244e191870292230194002490f87c62b12484c12306820cb448486eb024642bc7a6851f068211bc0978d61021207044814909825e048c1a0832d0de214e410b90af1e9a14dc06781bd021a13f474e453982460d0429c49058896113c4f0490388de3cda43cc123025d216e00c801f0135212e364896689e30a5c14c84f083630d041288123041e3a6c0d847c59e3636641ea910083630d041298251029a083c3e281b08f9b147c25584190a011d9e28f90e509ea107a394c1b104a51bde03f809a8deb1ddc3988e828ddf110c5a546e1941627cc464844301a638ca31ac3390f9a1b82168cbc105a22f0a2fec51307f9053633e814c8ae709dc2ea828d057114be4df835b13a90b5637a8f6319010b461ef8bbe842f005400d809a83830b440adc3d5013505361a082530336069412881bb1e9a147c091852f021604242fe814d06520704107857502b613d41e68e4882b70cb4084810b025e085c255815a842f147c375850083830424085851f00fe074c1b885eb0e5214020a6c52f0212042c0a6834104a6069412881bb02463d3428f8635065e070409e807f05aa0b3c0e2809b0f2a014415786f7042d070609183410c6a17f42978253033609448578f4d041e15d4377812f0212) (ReplayFast.packedGroup 6 0x2c644dccba70166341a215c9b908562732092c4c70249386e08680f7025d351634390ce8b9b166c2e641cf83aa073a3aacd450ea908be11785d702b1016e25c805a9c27336c7f38bcc8f7f130c7de87be88d70e4c23547b380961eca033c067137d14fe275853e994b13ac77c4c7789da3c620dbcdb7036d2cb66528b2d02ea31da708c513021a1aa427c82dc9c1b161c01f82ed049a38aa6f8cdf11a8135ae7068d6b073a2ce2706c39707322cf2703c443088a23b26f8cca502ee31da2decdf10b79380e60e8b6103f62fa26fec1fb179137c66f8817702fa2c026fbc82f110d37c66438b3d02ea32c26f3cd71190a07ec5e64de38bd23c1214cc4cf05311d563aa8ba69b5336bc6d441cd83aa07326e7c6a900be074a6dbc523209936d675781269b5f02dc0588bcc9b5716542bd85ce9a6740942f48371216109be16c869104dd0abe06d82ae82b3164c0ac421d9c4a0ffa04ec09d1a6608726d4cad5016a00126a2cd4515aa029c5754d45815602c45b04d3781622f42202c5d7080934ce028809c9a5b15bc70684c29a4f0e4c1bb40bd83c202f2687c0bd19fb3eb48074cfb873a30f267ac5130fe102f601680bc9893144c16e4195832a3122673c05310010a7614e84ba920b11144824c5f8c8a40ca4d5c1ff00fe0b724c4c1ff1d9d26160a4874502610d760178c5f06b912360ea848c8c270754309493782560282490c6d11241227e49b889e88cb0e4c23247118b1e1c424b0c5eb1d890c164d58989060a258242ac8551146024c43f497f92fe123c4c2447f8192130423f4ce38bc60dc439b81d299ab03d489445d986e21762141c04905050c662a48318999717ac36b4c9d80ca132c3c78731193909460ea8250880307542004cc9862e04543118f52880331a47d29149080133161a583451a7532b6047902a87930f247944cab80ca018c4724c9f80ca2d42630cdd118c132767648e5a9007188c21880931005320667a81ed18ed31fe2e7868298fb34dc2e2862b0df10be617c88928eab2c640528c0282b305643aa862698eb3cb41084c6f8472221a632c537178131867c082e08e2305d438843d989ea0f62620c9e11f8906f600581bc86bf15a41af42b18d6e0ac23dfc17d1e0500a601487be90df0f9c43746a980261aa23ffc4590ffd1afe27786be8c5718bc3158633000e158235dc44d0d7530f60be90a2987313047cd43d989d20f6261bc44d1d312ed602e8fec90b7163442d4b9d8d722e725d0c05d01c90aa60b082a8973b12d43598ee08c53426444a4405880a08bc3144b93820e0f4473042f985f2221a5c6c23b12652ac65588885012622e25c2c3f520d10f4e31681c507a52e0e28f86b922ad2a1e1aa8357150d2e063f8878c96eb0d8c1fd4b4b860625a244ac89505fa0be444445d388de174a59ac055083a2002584cdd11d6d2b1e311895e958b11bc8a48e48958710840034abd8c063fca2f7c50b0bdd08de0318e79046d2ad618082f710f921ee180887a954713e409344398602188c21c8ee3201521ee19882fd209221ea54fcf850975225644a830110f52a76305902691b708e412188da88a7142c229878695371adc36883230f9d03fe07f826a95331adc1938d44924b391419284b91da918ee2a8863a850f349c65282871a7518ee2ab863a8adb08e426682f901aa1ab419c856d124a1dec398827b1f1917be23090b287a70f4c2f74a979522107a54ac5550ab618ea549c34b17752a4627d84fd05bd2a3e3258d08951b3d2428b411382261ea428b8495092636ca545c4eb09f60fe2544c241200d18162ff8604950f109c00345b5a10612742da4a85950a2a1c64381fd17012a1e0fc81fb179d2a165f18c9d03ee35d2541c1771611287e1088207229243f2410c6bd05a5186e30d8a1f0c3e25a230dc61d0c350a667e882991042375253cc055095614043e68e0294e72cd40be8cac947b0f8c1684a17898e3a323cac0070a3e1e52079c0f3147a077c50b4a3d947a3212538c4a5094e169a533c4e909da021a52eccc3175e07946844a559a0a2eac0f28cbe94a7076c0f88cdc947b03cc0ec8c6a942f336c0eb8d0693c30d541ab841f000d265e4cb89e1174a07cc5e149e183fa07c467e499799ea2eec0fa8d428c8317a4320498b883e25be7678f4708412536664894d17aa076c671494d83e207645d047c59c42310229cc539154629640f28a888a7314e454881f114a914e60ed81d914b9077629c81dd129a076c3e2494d83ba337c0f88b9c83bb07cc0fa81dd17250d062a886b9214109a61a08268923f076c6204913987a335413d8cca8bf707340e585471c5d17767458e3482a31774330815084d317ec13481fb123d09a65bb81e31719074613482670aae006c0e8490f846202dc0558a089217151476848dd81fa0b82467c6cd0d0e1be2438c77502d51d8616d876105c115c64388571119d05fe67d817f18f922662878f2291231ea429345fb8682339a2b6c23905f239f2244c56d10de12242fd469792de224417888988623073c7a381cd020e140215ac2b50d2e23741828311112d237646e888c8ed307343b481ce8fcf41a43f38e5291bf132c3c787311d9520ce19288329103012420a880090df15b4017835c90b7191476e480180fe027a334c6690cde0f123e9c7d306020c0c44047d3929a0bfc45847cf8cda)) (q (ReplayFast.packedGroup 6 0x427486142138426092c0948e8d118a28bc82289a9217e017a125c1250252084c746851310ba231442f86fd1456092c18a89ed00ca1aec22687251ea2257a125c213025223141a58a2301a61a84750873501922f1c26c8fcd069a1cb48848d008427035c09491551186144412588b70a4e1eb4398878f0eee11142828213119a1aac2628f430d821a542d48701187222bc144877106a21e0a125c0d70252084c46686ab07b6092c15686091e0e24bc45d88af080e221a156c8cd1012203426281d5118e145c22787a90f5e221c6f787d70905092e06b81291ca9084e092831d063e0d2c09480d70dfa231c45b85050b6a21d412586b702be131428b87ad0e621ddc2278521101e202c3f688c30a221aec4578f7909a23734562838304261a543b88433229e031406583691f9a08340688085055a393448142138a223af41094383863e41ac368825f1c810c76092812901ae1bf44638513098a145c3d6844f01ae202c3f688c30d760c744574351818a2e8218ece4322360c5623786b70a42144c72183631f86444408483d111321404366825c824b04b40948125145a0c540928d5c843b08747fc4315824a28b40928315131a23244d784c7151a1bf4518431581fa41ac37e831d0706232426387f8824b04a41d189870746231406a831507463e1c0928e8d145e0d447358e6713d90e8e23f81250a22035c7ea88af09a21eec7478fd3116d0c5618a89870dfa049418a80d50d5a3a345158351074627b218ac31508ff035c4494315824a035c2888e010dfa231a10ec60918ed049610e81290e3611fc516871b0252087423f8125062a231223fc76b133a14ac3d58dc908fe1abc6d9447f933a14ac3d58dc913d61a6c45a847f11811abe02f80ef018a1a6c35888c0843b0d34094821d0d5e3a3451646af8d5e04a438d876b0f3e14ac3d487a1135e25947be88c8843b1abc094834b0a2627a445f8609042208343f2837108be08724f4ca2d1d421a846808bc701623b344c348bf8e361dac4d7898d144a23223b5c0d71ca91abe07e906b0dfa0c741c181290e3627a43578a2d01aa3a84356876b019222fa4f4c1290f3e14ac3d6877713d21fe446449e981ae1a6c8688892870727a4368851300be1fc41c14d5d93d62322539ca731ab9215e50588c9135e215c4b24db3935e39444c645d98bb2074a66ac51b19aa41525bac2d51c2a175254cca9107f1263e03590de820f041c4bfcdd1020a009416f826518c104064bf84b7071a04024bfc799084e13f46da492f88be2dd2491c92f15310c2603990eb21020102182c30506120c34491492f9dae406c7374313860a0c4c184892e911f0c743688a968f3f14142818a008edf032450b46af92fe223a092c12511361abc4494125824a1e7c3b78a2c824b14943cf898f146a04944c6498f81a63ea46d9898e99f7151c0a38cfa8f3f26cc4d4879f12e11dbe3b789868d5f1abc4664e8d918a123c5024e55a2aa230a728c8c91d5228d2700cd9d1f961eb474688ae944b03d41838a8d1c0228922dacd9d1caa16d2189c3130609331627e84ed07f11dce210842307161dca448c3f1042116ae83f84ba820f041c00d85aa892f125c4484a97803e004c005801b1c8120161c28a96862b123c7c380fd145e28144c383151ff203144028cc48ff326344b287f91415201606a88051ca21daa752c66b2042016481c4e9984d60b52720d14d1eb5150626380d30a8239024c7c76f131d3a5e0fa8d06851323344438289117516b63fb83d30b592a2625a8e4491a7113c5444245848a234a190c32122990a2604982888d33112c34c48d3847a234a3b0c6451a3518761b885008b5b051c2b040d9a29a040c06c8eaf0b57070c3b042898876188c14444839ede187411e85ad0b56120c76d4c759c5231d267dc60720c502e622280b898bf192c67d4ac395863f1a14cc50905312e4e2b28c5e87a71b541e9437b83ea0dea1ecc4ef07b129e600e8b92896312c453c448987ce1222324c5090c913a362688e8e9d1710ec4e1488d85ee2232178c2f105e6248a743c13d1eda04025c0c513170130e60328efa8173141404480b8866f0c9c19b46bb889a01943bb878f0e623bec35d40ff9cde03fa38cc0f518710f2e38c83ca881b08f430f840c9be7013c6ed49019d4a37cc4804ab586062ad2742c04b009e3772480c43d12013a0e4ef89930d5e25e24bdd0ab165e02cc5de43cb879640f44bd4e21914e0c544bc488d861e38821e5c3cb2082223273ec0a51781399617988889cc7153c2a886d695932b24466440b888e17d42054e5f81a641e272ec0b5162d38be33189e09c430c3443f4db9815e02d45654b5d81662d72477c06311dd35ae0328af097f30bfc6dc49bd937a110c4e349b5936a30a40598b6a936b02b40528be0887f10fc5cc80ad16b510fe05280b317f50a766b58e2e85370a6c14e435f86be2712216cbf903c22fa2215ce2115a90d7e215843f085a26d2015c02b06bd273621884451399396e64684ba8187030c1334e2f9ade2cec1cd8d689c432c440f08b00980738bc7108c029caf00dc1764e3f83b62f3271cc0891f6d38ce289915a95870d541ab8ac29c5f38bc5b04c03980602a46834e2f974e02bc5e64e2580263dca710c0b5014e30624d0c51313412f5653d8aa103da296a5b9cb73179611e45ea4da99b52) (ReplayFast.packedGroup 6 0x3f448183f71e8e1d9a083cdf90ecd036600383f7003e2dd42ea82d50182365c36980cf0a220d5425980fd120612a47bf85510a9212e43b38211059e041c06c805700960ddc1f4830d049a1f3c220867d08fe15c41ab8ff0861b001c5ba85d505aa365c36984b30182033c07e890309523dfc1bb83e90a2212bc3f88e43003e15242a883f70ece0b3c083804b01b2039c1aa82d50baa365c83e844108fe0c341d88449966239f460b43b1889a10dc50c4377800e007c2ea82d51b2e15242a88b7507ee1b4c25980c1019e03f44818767059e041c02580570422039c2548f7f06ee1af422483b108b21ca2224c00707ee175416a8d9716ea1b4c06080cf0ece007c16780d90a22039c1aa812f088211fc224909905f111264e489db01d2229a220cbbb1a7e02a460a43f7800e007c5ba85d505aa03046cb86d3019e14441aa84b301fa240c2548f7f0aae15442a484b7095e0fd4796861521c219dc10382cf0d7a041c5ab8459009619841e2435b800e144c53c4357965a29cc13f8c5902fa2bfa1aac007096612bc02881051bca00921a9c88d128a22a21a4c007097636dc08f8dc684f71a8472541e392260d2413d81e28693247c5b8433f8b421992186c7d3113d0ba664c81f717bd078e5db8cf081df078c07784310876280a0f1c43d088e113c4fc40ef942611144fd401f83c620fc0778839003e429c405401f803e14940f18139027e1a7c16a870504d20aea077c01f061a0ba4405855f0ab615542a680ef108e125c829430d85d24544362914d05de157c2ad85550a9a0c8441890531bb20bde3fe87811cd10ba6165886a803f007c42e42698d6e04ec09f832701be0aca00fc01f059609a441c82e50fbe04ac40542cb8da2454200fc01f04d10a1e33c876684d3078c41f401f90ba04ac405886b04d2083411881390a9a04fc14391510672007c0628f2104ed0a1e38987b1106d09a642e81e3027a04fc17782db04d2210c41e82f502562042134c13d027e0bbc16d81e304d220d4186881e84d304f409f82ef05b60c0417b881c841b04f409c90c71f4a0b32104c20904d20b320f1c0e7059a04f409f833f05b60ba42ad81390a9a0d4c143820d059631c40f18e3119990a1e003813d027e0b6c2af855b0042003c00e813b0a9a0d243c5828710590ba6174883886a704f409c80e7059a09a409f833f05b6157c12e834b0d950cfe07382cd0abe04f409c813f068609a419f825d05a90b2e10680e7059a0ba416583491a75083607382cd05d204f41a48cce804738246e284c50395007e3bd87310ef237bc3d08e950b863a0200cc5451f9d0046003813d1ed9001e434820d000e21248338511122a134442f85170a4e211424f87ad093a1ddc3c787311872369a003c20d122a004400383550e163d5438240118022083448a885e802321a40088023003e006409485e6841b0834003835306ae116c717435786a608342a585590b1618321a9c20d000e0d5c1a985cb08ae20921a9c20d0fde152c0038f5d108a08343f7835710920d4c434885910ca16cc1ad84410a6e36121c0c66d03b90d5e106800708b62092106c20d108220a4003835706aa1124886885f10b211246d187ab1b920fdc4248445047216d404690071ed2217c2ae838107ce11422f3c0d7210d0fde003844908aa15741fb45b58a0621622aec20d0e0a19d43fd4451841a15742a5869d1a4a1c1434087fa88931c2c106c85f0892216443480e7000e15642a584510c2a212410684591b962112106c0e7000e0d5c1aa89e1131619b41064451800e11544094449889221b442c886901ce0b3400385590a96183c43285b5089e3d5c3d787d70bce0fdc22888450b663dbc41445b58ab2152c30785b48893039c16685590a961bf430784490b6b02242da88488893216437e886501ce15642a5860f0a0621a416680070482113c7ab87af0fae179c1fb8451108a112430c8a87011a234a2f3c0e7059a09042ac854b0c1e41bc5d88349178517761cb8b488b6b144c53e420d81ce0b34008854b1c5609a20eec1dd041a0b322c5c82b000d145e42f84451091137e26f887d126a0c0c49544df89be0bfc4ca44df913a0c0444b44d985ea3992262c9031f39124615d81b289131eb439880d50f39120e2828a1688731cfc3a187970ffa10e223fcc7904fe3532219cdb109bd0e0e11883830745101e09e8f8087b30f6468b8d1f0c8e34821ecc3d90ca2192c69143d98ec234621d1cd890c9e19546c943838c9a195c6c7435f86be029c0578bc086bf305c05a8b5e86a32ed465b858b16050c7e34c835e863b2dec64483e319090c5618a8b5903fa2fba18ac1f903ee2da2187c1d916da11e45cb42b183e2079461d8479197d0ab61e783fc851301fc7a38dd30a01092e2f385dc8427003401180c1055d057e55e8210824b44ec4b540e7825a039c09482131191039e07382131459044e18d88dc81cf084c0738125135e2bec089830f0a0a28c42488a0b1e0e286a092c0ef1416125c4b240e7898e084c0948a3501ce215c09286fd146236740738a0b0f5e1f5c3da872b089e075476b815f12ca1864513823d220a30dc064865b0fb617cc244415f8a2211bc09286fd063e1adc290834b01fa41ac368888f1dae248448187950c6e0f6412580e102be0ac485a816b120a23bc000424b8a220d2c18f8ffb111e))))) (q (q (q (ReplayFast.packedGroup 6 0x440404d84190bda13d43b583310df6149409e89ab049a430c03e8a91057e14d40db867d0d1e42b470f8d97050a149c2b183a1165e352c653871118f10e863e9853b07421526180868711090e8643b83a1119514ee17f830304cb20ec4b3417988b6001c03f812b216e19b428e845b000e01fc286816d0ed604ac09e85e9204a03f42a5809b22021524303821102f215ec3c1867282f3387c861416d8ec20b7425587ba800f116c09e80070ec210842118dbf071a1b04005850d088219b4331845318d21c4c7ce40e98e3a2ba2003c84107160e141c6812b0662116c37d813d0a1a1dac0b6866d0cfa19dc12681ff084601cc27e83d506e2043428b84bf0d420afc2c4800709b60cbc4bd887b112a2834074892682db116c42084a50a1a0e2c1c2838d095612d425b812b06621bec28e813d04ca080c33186710ab6108c27e83d506e23b0c08685170d4214ec26d82cf05761ce40b681790ae225ea132c84108b61dac1c58385071a12d409e86d70cce108c27d85ed07aa0dc441b88430b8a310441c82650d421a4a41bc8410dae0e1422d8667071620dc10846d788b614343b5838b070a0e3425584b5096e04ac19886fb0a3a1a0c20b88471d4a01cc36b80fd05a620f428082d905660af40bc85711b591b5e1c280730bd2143425584b5096e0cc428e832d0cba1b5c15982b5057a20aa423c5e90ed6143437d851d027a210c1fb8501108e18fc3fd90f700361f9c7af4847827a210c1fb850d0a3a1534422c14704212106095845b0df6376c2128619107a210437d812b0d922332420c6fb025620f418088409087051410848419cee20fc3bc8def1fd2232241fc3011cd120f629289650d0e20ee444848f14191a1e3d888868ca7194c34348398a2e358241bc569040631fa41ac8e50886239a418c38b105917162ad83770b8a1a0a416c5bf1ded20ae5de8b2f01663522414cbdf03e62eb22b4c5810ad1209608282e2903f204c4878004903b28dc51c8500902b290451f85009027243c6dc44078b2a101a408c0491be5203e88080a107aa3fd471240c381be030a36bc6910dad20361cd83971661202650084450862283a38fc6631dea1c1238ec0af01522b42329c0ad0ca51a1e50480b716b914ee303855b07621a4a0c2c38d07ed05fe0bf81850306319a244c68704b904d62448e9e817b00b403c80bd0e3e1c747058e051b2a14ec09a47d987e61f620c2c18502fd1e3e222844714550f26723857f0c290e7e84d83fe86ff1eb43c787a90f26019475d837f07920e7a30ec3250dd61872329c90f141202945d643d98b02183a1d1c5810e190e0e1ec83830ca60e8a3fec3611b8d15a62bd868284ab169c1bb41d58ad20e5c2c68254820f0754083402383aa008a386c1d50e190d560ea83548513075414442cd83aa3eba003c0070599057e0af82cc84970754125465b8cb60b323fdccfb0599087610e82cc8ff33eac16645ad8b5a0b323fbc89105991fbe54b82cc81cf039c16647ed98ea0b323f5c1d512391f960ea8e108633075418c47df83aa31221e9c3d30599170e2e182cc8abf157c16640ed83aa03b22f7c5ef05991f5e0ea896e8f7707544c547b783aa246a188c1d5062107460ea81d08ed307543b4422384460b32088c1d502211ebe0ea910e8f5707543f5455b8ab60b323cec1d51331159e0ea85668f2b075470b478b83aa3692294c1d50a511dc60ea8dc48ed73c1c166476183aa3d1a3a1c1d51d711cd63f282cc8e5b07546f4472983aa3f82389c1d521d90d860ea83608e03075440a46cb83aa3b3a360c1d51bf1009e0ea80268d77075476046b183aa3e82357c1d51bf5000e0ea80028d5b0754704425b83aa096a34fc1d51c79180e30182cc840b08141664145828a0b3234dc1d51c55080e10182cc83ff07fc166420184020b320e2c1c50599071e0e382cc849f075412741cb83aa072a300c6010599093612682cc8c131824166461583aa1852108c2110599182e30582cc828f051c16646078c0e0b32103c2070599183e0ea860e85bb075416e41c383860b32200c401143e0b3233cc6d90e0d17ee0ea8cbd06c217ec63441d7841619e40ec81d714f519e655081df14e909ce3308273187607945b7466584e62db2330c661174607645c7466183e2079465c430f861e07c40ec8ace861f2b440f28b0e856325341588c4316e6076c61f847919b10ac6158830f1075101e2f48376800f001c203465b800e25fa080c007020116b600385ac8c0b001c7eb45f3800e3a1a0dbc007036d179e00389a0855f001c15745cb800e36da2e1c00718c116d60038c7c8b17001c5844561800e2e722afc0071539157600386048ab7001c3fb4559800e3aba2aac0070f6d15360038e608a97001c8004527800e28ca28bc007213913160038f6a81b7001c06d4105800e041224bc0071e5d11fe0038e7088a3001c7264441800e38721fbc0071b990ec60038dd086ef001c2b04025800e00921abcb3b0c962cf21aac54d22850ba66f382e903f207f45bf430d9a3e34240fe8bae82530b545ba85d501b21d9c16780091b2e1b4c25c8129059a039c1088fa302560c343e7870a861b175406c80091f4604ac09482cd01ce1c12094cb750baa036416a80090ece0b3c00584b903aa041c78f8fa3025204ac38240d981b22dd42ea82d51b2e1b4c25980c1019e) (q (ReplayFast.packedGroup 6 0x7060e08a5f14c60f7c530447188e2296c53181f314ad11c62b384711541159e0f881fd155d0d160438024856311bc23a90f884e711bc23a90f90a79096e3ca819b01ce094a0eac20b03aa296c0ec8a5683ab07940ed8aa081130d3404441138ef22f52044c34b0112039c2f186150b021d02044c34d09e2022407386b121ea044c12d866103aa1994073825b069a022427886b121ea044c0f8827284b707541a58cce83ab039c0ea825b03b22a4a12dc1d5069a13c404480e70d6243d40898273174d044e073825b02261a7a0eac0e7069a13c404486b121ea076c1a5834511ba096c3e2402f805e19d433886630562159c0f8871319ba07546704567805e330466181d5198d0ac601781e503b61c4c68681d51a110226073834d0dae0d3407384f10ace3c3c1588a010112124e073834b0925078e0f189130fa6076c68047d383c62f1a3dcca5503b607c466c479194aa07645cb477f8efe2e7a198cb9b06622f3a3bfcbb303b22f4a3bcca5703d6293a3a0c741190207dc0f88c668e832e945dd81eb16f11ce668381f718d51cde00580ec8e3b175406082d483ab0f840ea471399b638fc6834711888a23f237ac34d09e11b962108423071619b431c46e397fe2ff43258bfa8dbf32445ec81f71ac91b166a181e917751abe1ce8679901a353a189cf7f019d0c16182831312d90e7e3b081b9073d10b65ef81e519d9077e21681de8bf717ec5cd81fd19dd17ee0f381e517c5135e65688bd012622220efcb5b16b2077c5b0449d8ec20b4c18a4287850e13c224ac5e30b021852249cb91174a07645dd433183b22eba18ac7610ee21cdc0e54309a16e116c0504233862a380a0dcc0ed001627ba075c23305ce06e42fd40c9828e06ba034ce790671010619c87790ef61dfc6f787311c4601a424a849d0dbe135c2958041145a017439880e5018a1ddc37a8da70d2a032485c89ec80830cc419c87791bde1dec02e873101ca0314034849d0dc605c47da80c9008101a602e80e5018a05c43dc80eb00d2124c37186af06120cc608b812b118d0c2626384c1066219e44f6861906122b1c50a43099fea2d5c274804906122882357c4930dc613047da8f710082131c4af40418c3201cc357850d025601cc46188bb008243ac6e046af8766115c5408a1083c3034c18183391ce61de43bd84e11bde1cc482e86de83ab192c0ea40bd83c202f2343c1e11a1d084e00d8212860b0b041824313850a0c4a31ac24d0ff50d0e70784f084133fdc10441b1868606c22e1c429102515a6056871c8a9309a43574407827a101a1e9c60107a513c67d28206896304fc345837685ef007c3c842a1a06e2e0212fd14d0b8508463188830822f045c003812b0e721494108848f1cee2592108c8c90dca22ea0decc690421045e0958117119239dc4b2811782561ce4292848f110e0cc436c87d30256045c46e832f01fa0b8c150825f0546098417786ab0a4a1ce424787d322a204ac07e850d1cd2200c38887790e82116c6f788c31fd2133c7e48ddd0c3203342588c40822f04ac3628117037a1a1c17b8ec6822f14dc0958739037a045c36284f11562152411c888512ae034c4b58ed91bc115260508ab1181210c450d44f18fa604ac0de81170da61b5427d86c501fa143427886ff084513c680189310a9613c40ee85811f4913c62ad8209028e15a446d86190c69045e09581bd0a6a045a0dec3030a91045e11886c5022e3a4476341178d02007c33686770fa604ac39c811709e21b5427d80fd0a1a047474e87130a96002c00d81bd0ece2e540a3881f8532033a278c0a115623084218881e822f1a04336823109f604ac39c807d0846045c55884f1103f255c36488b889e31a0439c8431182d045e19886d9065e1b14278833906fa1de43d087931bde1b7c24e8ab1022e0e9445c47d382561ce43e989af214e1ce446487d38a4a123c3e98c6f21291f4e292848f113510ce21982068f970ec43e583768f070cbc7804739823a04ac45b87b114151c4e1c2845b083e19b437fc66303b917be6008b17015a33e2113c22d044e2c1a230c0051cba2b4a08ec12b023910e67d284338cee1d9a08ec43308c20f3428587870bde0fe433b8663023a426c7d2411d8a16118428e811c886710e438984330dfe250a389c6fb0dfe277a219c4390ce604b445389db13a21aac18b862308661b8a21cc6fb159219cc38988c912ca286c06984391eb11c4e38886e58d0e1aac372471192b21b2445d46738ce637da377d09b0ecd1b5e0ee87291f491b060ce835e80eb034c03a4673905e29922e2c60907f516261fe86ad121907be0f78a7514fe07cc53d41ef83de07ac0fc8aae83df2ae40f78aa08ae3272c22189c08ac7280422189b68a77272422189be823b1d843dd842309560e3408e82888a5f107c212812315210d7e1af8ba5180202a467c43a1809200420bcc7610d823a72033c9bf139214bc47480670ddd03a63298005103e03a2003c3a1000e04ac28e845b00fe14340b681792202106429d90ad1e4a3ecc3388215042114ee286817906e2147422d800700fe05b41d0812b027a026c02890af08321dac35f84f50662116c37d851d0a6a06dc29d832f17061584359855b0ad2084229dc7ed0a1a430c548868f1c3e41a4339848904210e8609580070a3a116c03f850d02da05e41b88e9b215e) (ReplayFast.packedGroup 6 0x466378812d0e0500c60168e3a80570464685802b029a3072015c0310232342c0158d79029622040ca414b82320772018c1190062342a08cc34d0232072459f4119851200ac6bc8173183a0a0c5e8814b15722aec0598d710cde10543f1807d04a618f431d8f8f13fe04644c4807f166a200464485370dda00247b38807036e0e4c1ed83af006635b208ccd651966337c3b38df5032e046413682211a610a260158d7902e219b4129417397a202a40528d71167e00ac6bc866f02e50a0e128802b0cda35e20e4c02b1af219b40b9c2530346350a0a5c34d029600ac6bc82890391052e0158d7920762cfc2d08d71015a3074144814a806335c405a8bd0805705cc6b8802b17a20a0c05a80b31a162cfc0cc803085072f440b98d71015230720cacd37167d05ce0ca8b3f02e634dc685419582e6342c0158bd11a860a0c0538c1c82e700ac36281971a8505360538bd0806300dc875402b837a00ac33280e7213e10a4848402b890e322430c8d7100562cfc0248d43029a06f41a68f15034602dc2308c531aea26c4018856b0b1a38ec3a687a50b760e4c1cb8071007235b20a6cc89029a342c0c081731aea0654659414d82e2322405b8d7502ee32cc0b38759052a0a3c3b3807319ce201476240b7869a19f4129402b991200ac0a680b71a8505366b886191aea26c42b5814c816f02dc3878d0a805702dc685802b1a8611de0d28528805702dc6858c891ae2121c30c8d75136215ac2c68183073a16ec3e18785069a093c0158cdf18be32cc144c18d1a8500ae1a68d7515722aec03f80030d7609443b085470aae008c85b810305121a9423b8485005635b205bc0b71ae112561c6806e890f30745e88487092a06f42c4867f0e03069c36fc34d04a516260de858902e21b122c4cbd1092a06f42c4818f0d8b0d346ef4589991235d45e8802d037a32cc81887510e8e199471d4529869a093a24ac0a5167d121e60e8bd1015235c223cc495023a17da184c325095e12b42948ed483d707ac67b42e78d6213c42f187430cea15f430a811320b2144c3b083150e5a3cc434484871b4107ae39c81eb03e22dfa0ebc47303ae04f42f1837685b3154412e42d7803e0dda167c4ad04a9074670387c5089623ca0e4c66f04a5008e41d8767037a1d84006866d0d021bec09580230466108c26b811710a9008e3b0807f0d960c22006c7671076008c362800d0e02072c35d877101061c1462a8802801b008c0068767037a1d8441d8a5103920b6416b87050f9e12b4085850083933dec38240238ece20ec01181cb059e0b9a011c00d14a21d9c0e48083004507260e481bd10762a6c38241c980361d9c0e881c90ece073441d82e78e0a20cc09741c98ece006c0e882d51076151c2f585e903921d9c04181bd0ec2294448186810b1206f43408461049e06940058169078206f4127818d0ece01fc119801b001605c409e86430d021e5c62082e7063f02a436f41d1859e222c0e6400d8ece09dc2ea800d059e0a340e8400d90761d9c0de8a51062a1c1487a876112061f9487a87cf096a1754230824f034a09dc3b086810f2e1eec41e8809063e4214175800d06ea11e218ac4ed09f203f418a482b827a107c620838d002105fe0bf882a82f73fc40bd8a8315fd05ee0c1817a908f067472b48438a260e7a420cd07151e343241ec4a71e391c1e378870702560cba216c5e30c1d079e709842d03fa079c5cc45dd8bba2d1c6bd839b1afd17762ee8b45073a35f22eec3990bb91f4e53b81ef0fbd1ee60f88ade83e707cc0fe8ad08abb33040f38d06892733040f28bac86630cc45298a5c8637012437b402f8ce2198c84b855c804f039c37a909b004e05c418d831903720d340738493005e1ee218dc6f501ce1234006872904da09ac18d87d30372039a37ac6f501ce2104073883b0bc60224289834d1079210616c8770907b4164089831090770d340de463f83a618fc7d843e185a20f8451e8d5083d32c4c0f48ad890731d843dd8800826f131c09b4255895611cc12a4837939a2712418c46701d11d5e25b84af0eae109a417cbdf17ba19145f04105871a0412415cb3320322bfa230c1a3049d0f2e058846086570f2c195882a8b1703f4289858a8d171a2c7514813869a069415c470f869a1c3a35cc51307fd04d628184bd02690d0635c85a7096e0d02406c0db0565200e17786dd0569081e1038ce30379099626f835305e6223413242759006324c13a8c72900709fc1388d388ff71fec5808b0504ea2bf23fdc7fb165609fc59347fb84e209e45a147338e66140239cc73917591e463dc87908d0b32ac08b80630d091f4e87a88dc8f8b23b422288ea8f2f1a0433b82e88ef323dc22188f083f302b40548adf03f22b323b7c2b90d2d162628985888e8338844ef46978e3a3a6223cc47916e50b9e34b82e7134610ec4d4462185d6188223cc47901662ce223cc0b307c22d0c57c847914011c663408c848dbf2e1c5e9840517a11b1636f86c503fa07e45be46c59bfa320a34fc6d10e091a66281876e8d2f1a6461940ff824e03fc0614661858238522b3c6610acd19961a6878a8cc319840f481fd199d19865c881e70d89159e6698bc303ca350a183c5670d2e229418389768acf1a5c4c841f793aa264c38c88a68227044c5ea81f103ee29d2207c797081d0f7e66082c719e5))) (q (q (ReplayFast.packedGroup 6 0x3400580351376074a006c00d009204ac37b400d88b62d5c006418588b619dc3318533041a06141b08438830b083422d811d0a3a160401b84790c2a075476f81851c8d0d862f181cf0f3a002c00d8c4086230d8427684f909e613fc1f5840f0bfe426c18884f0881f0fac201d09b03790fae013867706c21e2c63b4361a136100c33b811d07d610e415383608807426c3b387610bfa009c3c581bc87d741640de811307e90f660139056875f29443968766871f009c741434b804e1a12143c2871fd5093e013824f03fd04561e08002812b036c197407580ea138404a8075022a332426e873f0932103a18fcfc300050c061e682d19e36000a12fcb3b168e0b0c594423b804e2502075c5af0d0d03260ee84f10b021832001c0c91336252c168834b0476097c172812b13da27cc06482f3066a37fc4c084290a0a25f44f180eb0a7e000a075c67701d6182212fc31f115d0326064823b05a2097c4f9423b860227c2064c0c906020b4411d88ab0d92251a11dc38f01920474292823b0df622c424789e4871f08ec37d89f4819308ec4fb830113e20b4409580c913e50c266fa86d101ee1484184872c869b0bfc7a5434b847627da194c12b06390c0618e8301063f0b44364894a863b009c321870a83c3018c0f0423b863a0b4418f823b022e0ca43d888aa86530c7c18e88af05a2091c3f982d0863f0c7416888ad1cee252218ec2d1025608ec4f94301825622ba0fec4ab09ea2b040fe8aa885a3009c4df423b85a208ec4a542d1863a27b46cf82d1060224b2168cf9705a20ce218ec25f13e10c561808da3047239b212fc0c913da27dc4a580d786020c52064c0d7019225f42b6894a81930c944198df505961b4407e86b7066e3bd42a48f3b1536098415c85b519ce18bc12f8c6d0191035e06b88ae862b3e5c73440d781ae27b2186c0271e761c2a128c02704a10b9e013870a85a308e44964003804e3bd4385871f0cda000a15ec0f70a463bd483b83368573009c15f8922856f2ce41f38ad4854f009c34f42a5804e058c0b282bc853f009c382428b91aa34aa144c027106e1114745412f804e04ba141c02713ad09de01382b684db257c4b1811d12a508be00f801300163e742204221804e0ca2104cd4f1aaa0f9c16841fd80fa10820c0cdd70ecd009e013818083c701fc85b40e783ca331a044c3eb0d5a0772013c34d01ce009c07e81fd01ce02243948ff8804f039c0c0909b06960d344cb8089004e1234394800b1c661ebc33a81e30632433a0c0c34b069a039c37a818118d107f61a5899683bf0f642fb85df0bc214e40ea8500839b07cc59141c98392073474b8bcc839b07f441441c9805634640f88bde832b13cc18a4183979e07d41864181988e0b9c16a417787a2447a0b9c3cd135905ae21580ad03bd059e07d882682a70e3c25d80570b4d05363368c4a80e331ec13e8d3e808f0bbc16d82b480870a2c7fc402988a21c12001c633000619ac6018da9009220040ee40038df61b6401580030086011c37e81bd0c864504336909f039a059c0148aeb167601360548ad48053093c0c180290e9a1e940268c1f18320e745c9404d809a02b46b9404d849e00a43a287a30bae163431380930c49011e0018047009a053481c8070808f054c02380430df6316c5f986fd02d632840c08cb10cf602bc657416ba13e32bc0548b8682a7011c00186fb0c8600ac0de866d0dfa427c0b9814d8a4223840b586b70a8a15442d281530f9e13ac27b814d10e20a6c15282d50ba61a720a6c04d21024144485814c82a701341538295053e311c16a90470eba1a72038c8e10eb23b5c104404780e206f40a980430df61b64321802b0cda1bf484f8177008e307c18f8d72808f175c0238c191cb22d820bbcbe9008e322a038c1bd0df619f4021800300e2039c84f816702ee1c645f480a916f5059e60d8d6f01522f3a021c195037a010c00180710cfa1d9c03f816f02ce039c2de8df122023bd415c40438006190c0de819500e2039c0218ddf00561d9c0b7817302cf059c77a8e9a82e7316c65a8caf045e2e1a038c6fd049d010e0de868100e206540de86d90c8600ac33e826d0442010c0b987191602321c1ce81c882e7094c2eb8159045a130c69687450f4605cc218807d1ac509b66458d731aee1efc5a0422180e206540de86d90c8600ac3b388010806073411087450f46094c0b98d730f7e35da0b9c5d702e5094e5a08b3b15aa08be2eb8e58844315bc789901715a9073638c814390a22c02038c195037a000c37d802b0092050c38c8c8b085201c433e8393190e072618e885a828706f43408049032a1b64321802b028635cc2eb85930ece2f344008f1308061d143d186248287012407380030df61d9c4008071028613a48408e1a80e301c477281d0832b19b40de41738b2618920b7c6d112c1052e2eb814a829b09dc14785d48207175c2c985f90fa2189a023c047045d003624a8424800706f43b3824d0ec219b434080030846107c35d807f151242da001c6fb037a093400687670ec214840a680a10d76000c08186d112061a8a0a6c6fb037a093400687670ec205c4290814d039a1dc40e586a30106240a0a6c233037a1bec3cb866d001a1d9c3b085210c861b4454d831512061a8c48581cf002605bc18f414b84360562096ce2500e609340cc82dd0ecd) (ReplayFast.packedGroup 6 0x7a61e0829d0005078e1cd8002838f11bc5c241b384162b041628ab682f706f487e84f082f342b4001406b80d6000a0adc20507f5053e188876a825b39b475640d3870a000a051c6bb0c7e071c762408f86221822039c4d30005019e3578d5280af04ac22980a0801b0f84104400780ae00343b38067000604ac0038057001a0c6c0d981bc80cf0e4c0038057001a116c712812b00ce05e43b340678726001c0398057001a09340de40078df6116c08e851d00ce001c0a7812d02b61434095817b011e000c2648065036a152c221855b072a11b424682650a321aac06980a31eb106d65818b3b04e22ca2047c0030a6208ec04a81e300ca023c18b8a4915e22d1c35f886082f705ec0ad800300ce001c22d811d0a76327a0bdc6670259056e0968057001a0e142698669037904b6006850d08b6019c095815b09f61d841b883d509fa053c00380570df604740de867d049a0434856834b097e000c0bd842500fa44ac7168001056604b20bdc419036a1a8425a82b3169e19e20a7c057001a116c267814f1b3219f40de414f88b614240338007027a015c006811d000606f433e866d025601940ad84fd07aa1d84086824d019603341598361166204b60bd856080cf015c006876680af1434006814f00ae04ac03390ad0092203c37b838080cf015c09590af1de204747148003025a04ac02b814f08b604e400686fb0a3a149410b90af00ce03f44dd83d30a6a07a434186310d7e15342c2831283d30474126881e825b015c0a7800d08b604b42948199215a116c006814f00ae04740968529033209cc28e80031c5226ac0f3c29d03ce073e2fd8397073a07a45a6412d8d061b2c0ee405780ae053c006845b025a1a0c31681dd01d21f5c0e783851c49015e0958056804f009c8274029804e00a2023c027008d162601387408ae7009c3834571804e1882122c027048915be0138802860f009c1834563804e1dba2b0c027106914ee013853a8ab7009c2b84557804e1c7a2a5c0270ac5151e013878286a7009c1a944df804e137a299c0271c3514c601389bc89ff009c42a44eb804e21e2270c0271c4d0ad601382b489bb009c29844db804e15ca199c027066513160139140896b009c3ea44b1804e410a24cc02712f1125601389ca8923009c4e1448d804e2282243c027138d1216013897488f3009c4e24461804e273a218c027127510ae01388a2881f009c4e8432f804e2762196c02713a90cae01389da857f009c4e442bb804e23a2159c027057d0ac601387028533009c3844295804e0cb2147c02712850996013893884ab009c49e41f7804e24fa0f1c027114906de013887e830b009c4534105804e0cba04ac02713b901be013899280af053c006845b025a1a0c316806f027206140a3814500ae1084082854a80af009c0db806f029e003422d812d0d0618c409c81850b5a11cc0a383b1028a18b437d811d0a3a13f41ea8417012a1a8426d832f05be196c34780570a6a12ea02bc0270096015c2484095804e04e43f38d450962377404a8a90836f06140a3814f00de04e408e8789098a3d7406589ba830b053c22d8185004e000c096814f08b61bec08e8073036e078c2dc8d47138e045c50641e3804e1bec22d811d069600143bc8117106906de22d86fb06962c8457980af16a104b6037845b0df604740d9812d03c607fc126829901fa06dc86141e388b61bec037812d023a06cc71482730a3a1edc07e89bb0e5a06de6f682e2825b13ec36a86e480df047403781b31c5209cc0a7800d08b614740d980030df60474292812b025a019a0dacb5115e602a456e41b38cda370a037c14f08b6003437d86830c5a18c40ee8d3303a60e341c2800b08b601bc0744185870a134c10a83bc829f116c0c2814f036606840cd80e8836715ec2e78dab0b3210920a7c667004e053c03f857b02721bec22d851d0256026c85b838d00a213d427d84fd0bda0dc429a84bb1f2a15841bb868f20b5053e0c2857b08b600340ee819b0b9e400c27e814e830b199c22d8385083e13f42e4814f829e0432006c671001905fe3188a7080cf009c19682650bb9016601382e305c20984197400d801a116c33b866302560164278806702b7078c2114067804e42b4001811d09e2001c032845b09f60dc403381b5166205fc41a4067804e0afc15d81af051e0a547164059804e04ac08e845b001a42b433b8185041a198c001851d0b0238a430a829d00b2019c0a281b30576158410882550ab6056c1ea80db0a6a12ec20c80e882b7116c2b0850d0df6047428e841f096e0e341fb85010a961a2434887e705660bbc0ad811705ca26ca0adc02703ed019e013811d215a38a400186fb08b60a641a58067000901662c0850d0cc601640ad84fd0fc204320adc45b200639ea033c443141a045c0334059823a116c00690ad0cee06142c08615041a05140ad84fd00b20fda0adc0270312047422d800d215a19dc0c285810c2a0514095850d041a198c37d851d021a0ac429a80e9036e156c0ad841f0a02152c25b84b50d2240fc195415b80a6056a0dbd0030716168c1ea81b686c300940298c40830b000c2f1860109e20cc4714829d061e0e6c3c8400d830a181c22d811d0cee198c106800d006e14341b08b571eba3fd402483d50a2e11021b0c06f1de20e34212400d8cee13c433181850c02)) (q (ReplayFast.packedGroup 6 0x26bc2b6893288bb1dec3988ebd01c9116e06983bc83c3090c0f04459849a09b222bc3870779115606984248873034c00140b9847e02e2219c0030d860efa151c2a30d1e09aa136c26d083304ac173432f81a61082136c12f065e149451888c7091e1b24136406780ce0452017c017005d101628f875687d703b43e941f983f201321cac55705cd06560ca872c861f3f8c08a42178a420e520e3c51d038d0166369805882330464270417d897a05f20f7c5a9042d075e0eb81ee82ef144c0bb4213861e0132010c02104250f8e21c843287270e4c234437987260de21bac39306e90f161c985d080070f1400143bd877a000a1dfc3bf00050f8622c800287670ecc001436386c6000a1b3c36700050ed61da800287570eac00143a98752000a1d3c3a700050f0e2e4800287831704001436986d2000a1b2c36500050eee2e38002875b0eb400143b98776000a1dbc3b900050e761db80028733134400143898712000a1c3c38700050e5e290861c872340dc3c6415f859a057a1c2ce7515310e0627d84fd0d7a0b821bdc4ab22310db6231800286d7421472240758c4601d20c0c90903010d8622e800286a70d4c56b80a915d90d4e05680b316c502c66108bd7014a2d1a055c36106a602ac0588b62860b04dc182435395ae029c576434f960632a46688d57109e2f02189c6550c8e33fa17ec4f302190a4e29086b5097501c60388c4e8523325c13f8d8c83e30a4c14840d985aa036454f41d98e26124c0f881d917310abe5e08bbf07322b4a0a1c3c100060abc17e8143163d0bf61cb839d16390abe1e080031a2e2c841cc8d14839b073402641e587820794001429d814a078a143c3eb0ec23cc213cc4af154509d6052882e83cb013413a81e303ca33a213acd6f17ba079467541cf833606640e7804c83e70bac02641cd839a07cc3dc41e397b62b6c5ee83c103c5098e2ae907084b3115c001425384ea359c64182791a5d06260c482b2806f1acc01b801b04c6211c157424f8a6e2bc2124c73111be3bf40724245800e1bec50e422d8ade060a0dcc1b90405086e07e82e2842f0f040018fe3073a0e5c577418383060d4c26f41fb86222a2a0c1cab509b2137a0bec5031d61056614c852102b1050e689839b1a2d040e026875503fe209a026c18302061a04081804d0cfa07a2026c17d0dde040c294817102fa00ac0c186430ec20134340866d0f2e050c0fd821704a501360b881870336013210bc67d0d0219b40268bcf179a0e741e980031fea339a0e8cb3b03a230620fac44d167607b60e8844d1831074605680a5179905f60be818384a2040a0bec677020505ae1e1800282b31b4407e87d88207040c18980c68207056408181db0eaa031c0ee853702d60a64290817c82d707740818755018e1154673816a82fb01fc3ef4103818e0a740e881bd03ba00ac0ac8755018e19ec0b5818319ce1164081416b82d600ac0ac80c70cf601340be818283a3074430941db954202c452d41d18cea031a081c0031c52040c1cd80b1179505660638b1915aa07d40f681db00562c0458886750bed055e22f800282971ba414c4133848e0912081cb19042e3422026c04d0cea00ac33586810852190c0de824f0eaa05ac081814b1a1a424c099822d09d6340a099c5d7008a04cc0ac414b808a02c45e98537029604ce36c829e82071d543218b19167a2d0410d85650b1e175c099803f02061fb41c98459206a3d343e087a5166e09643d1876502ae189c17e82488207175c2c785650436190c1ed8455020617e47a687c707222cdc12c87650db60a1a099cb410bae163c2b28b19043604cc59c82b703a20d3c08187c70722150c12c87650d8e0a1e0ab8d9b0491093e02686750d0200ac335824f00060a1c0facb1903ea2b52143c6810cea00ac0c1839b050e02c42018bca850f100c682424f8056060c2b286430726100c0b5858f0b761f043e182590f7a1e140e88515046a38e43d38d0483a32c6459c8ad506f62d020b5cb0b194202c45c34107842a06f2026c04d018f031c6d789b8818f2c6459d80b515a9013633686770056013437d83e0809b0134294802b018e0e4c1f1804d0a5200ac08380b3170e02cc5e980b3179e216c2028445045a2362083c5290c8632bc6b98d6f0aca2e4c61e87c319b61d1c12784c30e31031e0268003018e019459d404d83d2190c12683eb009a000c714816b001619dc01582e9020e2a141ce838082d738a47968eab004501360f4824d07d6013403e816b1fb613441b580a113fe263c08f85f30cee1d9c0cb856682d73c3c0b5800900160db404f83850ffe20e430a876682d73c3c8a981690b06008a026c1e9049a0fac0e88f0f02d60a1c1748233015a0132143c73722a505ae0b5828683a30e4c7ed84d1131e19dc015866d03a10e5624e876883a3190c1ca83d303a10f8633683e083a32cec6578d731ade2e4c2b287c1187a096466d903110023062063c39303a2112c21b8513018e23e21f1cb3d16822cec42d83e315a9101605680b3179201f45b043e1800e190c09580a1072a0f841e98c1887c3001c27f811709ad0f4e05680b316c10e565858b4116761014575438184a62c021b0cb1b17520294602434b837a15f40bd431b8cea0a6218bc67505cd0c4e33a829d8a6e0b9a132c47f053d085e1cd8d04841334f469f83971a81) (ReplayFast.packedGroup 6 0xb9415f41658b0207742bd86350332073c0f241638dd21b3425384a5003e0bb434d8029049a16d477b81dd14e2241c33a818b055e0f2c65d414d81963c2400f80cd0c0a03dc237810b0256148c240816307c6426c10a8e0d028e0774304829f029a349c48186e7070e00a20b1c07f0bb20044153815d05be421414f415385ca0e3a0a6c6bd01020f8c7e08e0d03b9041e02e844d03da02c41618c13014a2ee2047c06504bd00be00d802f011e038e017848106c6041c06680cb08de006c00f826d09620b9c158812b0d6a04240e3844d0dd21b443758dbb00de038c1e28f95029a067c0d4870f120e13c412f865300fe036a0a6c2a920fe246422440e3889a054c84580e30682241c6a990ab0b660c1a071c5a50eea1a9c071829b18ca0284122402f820e0334287801b003e41a42968e350a2e129c0a682e7005e006a0a6c55102c60a940b2833d0d2d00be2a8802e820f0b6400dcf270035011e1b183bc80370fec0a680470b2a16643538107003e165c1e0801b04da151428981bd034a069c1358c770ece17f40868371089a070c27a84ef007a0de428b848102ba1122135c04d09be10d4174414d808e1654083801b04da066c0cf8312808f011c0a641458b9604ba023c51321360ff41e884ef18ee3fe4083814504e6006c2a2801f05ce0ac40b086b5008e0bf40c382f6808f144c63b801b05ce04ac15883fd07a23fe4083814504e6154400f859f02320a4c02b80db20fe03a40588d9703fe011a0b0c073099e0de20a6c01b05ce147408381610a26006c2a88545003e31dc0de876707fa1e1c08684f507a20dc401e847b05621ad417b814d04d6104223dc493099e0b9a0b0c55102c2168417e818d0d2d041e00d86df020d0ed601e83c5076a3e54218c36319190bde01e85450b4e054c17b426b81b602fc1358a90803711ec00d42f7870e145c1bc401b88620fec70687670622093429f811d0aa2153c2a28f27053e158c54d86b50df2074c39a84db0026006c28782f688f719b4218c11d0aa2151400f843105fa18ac14f44318b7e041e08383fa87730b9403743139abe0c4c88a8cf886a730a46128645184d091659880a5182d0896003826c83c300d484540b58c861b7a057c12b0df6045c45e848f048902b6123823d086102a6214826d089a10f4223844f015a0d4c05a80af01520894323864b03c22f8c3808bb083c3115427f86df175e295c52c83b7077215d42e6847b0862253c4aa88d7025638cc7998883006a0784036895b1fca1eca27fc1710a062ebc1db83bb03422eac27884ff16ed140e0b88251031e08040d38b8b173608662c98218844b02a40578bb30dbe068c5e240b5885209b40568353088e08945b580b5181e1b7c128819902e2069c5f88c2f0ca215ac618868704021b8a112c26d015a0d4c32786470c9608946168c0d016f069c05b422584da192c3278429089a02b41a98447044a1b7c159835e844b05c41128c0b076e06841dd8c0709e22f9c27fc42d006508960b8826d04a2063c0cc8201034e1b8c5f68b67044a2fda056c26d085202cc0568653136a1b7c3258b67034a2d7a1a9c26d09fe192c1a980a90ad22b7436f81a515a50d4e136864b0c8e170c2238ae915962bd457986df04a20804102819102e20d4c5718ae5044b089405e44bf889a1154227843d097e255227fcae101522bda25fc43d089a1154227840f142a04ac33988bb17f2286a1e3cad501522baa1a9cacf01522b9a110c06f03a22ca452482c70a020dc458a40f9852a149407c80fb09fa0884279801f097d02c61a980b0867f0934484833f078d13ce03784eb85ca0cac0c2848f057d073e0cd8199039e0452274c37909cb0e1c00144e18c86094226fc2eb081d0d1e16087f884cf0d1c00a805500a2099c0f890c489b312a425b83bc89af110c225847889a7441c037449b858a01ba22fc3890f66000a15dc2e50575102638888f4872b086c163806e87073b5c037437fa04a107a17ec3830d0609b2121c4e505f903c626382431d5a04b43d687b505de1cc43958e7f01e2034440d433b965209c4581432986e6034c875806d084213d43d9426989d23d820fdc2590871028e0ab8683011e0452037c0a312e2117c03740a3814601bc896889a81af14fc0fd8608814701bc06b8337025602344d480a3083209a4188823f06521c9c3be857106750ca603780d7189a055c26989a3087603c405d88e300ba0f0c08a42698832035c051812b13520cdc04680f71ff218243b580c50a26131c4d1843b026e3ab424d87a906fe1e4c0ab913f0811028e4cf80d7064e04ac19b86b7065209b405180d704d204ac4d4806f098e0cdc04680b9217a0ca413684450f6a1cac07887a90f261ba41ca89a31d4e0df4471882d0c6a11421cac0d70d9e1b3427d8337011a01bc0788269025626a41ca83770c6a238a1cac211200623441f082391899028e1ca87cf01460772269c0d31ea9035e03780d7135226cc08b826d171a26ba268c2150916452c7bf40d7935e26cc06b89328993190c15844bf8a2601cc1b083f9097e0d9c01244c39552295c0548a68897f1adc2908013002e03841c484bb08e613d413985fd02be094436f855f00d60f0400144bd871201ac1df449386f201ca246c3cd065d0ad611080a1056a3082236c11d04d911a67fc80f7025d118e304826c88bf)))) (q (q (ReplayFast.packedGroup 6 0x3460558011097212dc25784a90a46007c1a440c78162074427d8381044207b403740c38156011c00884b9096e12bc25480f70a460834278803b0b96030c08f84f103ba16045338e48818702ac27881dd00760834023801101be12e425b84af095203dc291811f069213ec1c0806f0cea198c6018c5502a502ae00880dd1002008e00884af01ee011c35e8523021614042f5812b01ba12e425b84a90046106405587170d12030c06380e904ba06f2063c4650cf605aa061c03500da422c1e183bd0cea19ac0de85850316169c16b40ab8832008c00880bf01be12bc07b80470d7a148c085850104de04f409580dd097212dc06884a9018a030c01a85cb00da422c1e180ab1806136436081bd05aa198c1e4857f0326169c0e1845100de094c1728289060902ae00880dd006a422c25483b30155030e20c8023002202fc06f84af01ee011c35e852302161404137813d025612e425b80d1095203143aa80c30852119433a867b02d606f401e909b0b96070c03782e5026e0a0a061c65301d21fea011c4190022037402380f7095e1af4291810b0a02030c05f80df04de19dc33e868100460934063827705a9031e00880df017e09bc095871709b20dcc0f482a706e602c403782c304ee0abc60880a51649008e25782dd05d2008c119800b0e2e07e484584d8818712a401d81ff21361ac4055cf7f1919011e00880df017e12bc07b8523008e04fc095811f0156156401e803b018603fc780851305ba073c83e8298815705dc1378166808f004406e80df097212dc25780d10952148c06280970256031c10680ed06b200f42e5817702ce011c18880d7038610a40ab806f211602ac0d684cb193a1fd41414047802212a425c80970256031c07684af096e083401e85cb0a4605dc0b385eb06b20374062826d033a0fc410582990ca6300c0e186e900de02a412f817f21160edc11e8247008e09540be81f6833b004409580ed007a06741c98430841715fc30740ed8256144c0768f23062e14b20acc23d048e0a3a076c0f7018e08340958513002212bc2918559007613c40de85d901da0e143048158818f04ac06382e68413097c0e880b103db0b1421f41ad826e0bc20cec513002212e425b84af095203dc29183fb0a7e00f40bb82df0b96176409c8766818f144c00884b9096e12bc25480f70a461a0433b80d707f605dc16f803d0bb2172c09c83e2813f04e41aa8766812f047c008cf09009a00d402490eb2116025c0ce8f1509e206f404f80110cea198c06080c701a614bc0ed409f9e12013401a90eb012e0674024812b01ee13c400880c1013d05fe67982c31a2105b64208d6f0c9a35ca04fc07f0532241c0f68fdc812f05b404f809682db3c240268049006a422c875812b028f0f0c173409f9e120134024803521d604ac07b818b031e13c40de807f002243ec06081ec812f3c240268049006a422c875814d0256148c04f81391bda066420c80c7012e034c1f08edf02da051c3b58f0f077a05fc1bb827b053d05b6085816d0dad027e0268f09006a43ac0d685230216012420c868107c6093403f801102da27fa026c419013e01340a6812b01ee082403782e5041508260f68ded037a198c104829e84170a0c19684b51619028e03280a283db0a9c16f409f809a04ac04f8419053e19b4085812b01ee07b4126820900de018c15d4209854e0b7c060836a83db0c242b841db86e20dfa063c14d1c3e3e7440c409f82560b9c06384fb029a387c7ce8f09013e013409586810cda035c20f80d303b60f8c6f6800505b60ee426b41db82de0a7a063c14d1c3e3e74784809f009a042c09580f70a4603143e680c70d0219b433e88fb083e13d40ed85d902da0b7c12680c100020dac067803d022a135c225844311e6254411b8a0683b719f434083e311ba3834002806f022a0b9426b40c7829a387c7ce8f09013e0134085812b01ee148c12886df02e2031c280881d08ea09cc51d8a45019e00f452381310e961d6c0ed901311ba126c10541db948e09b452683ff10de11ac2268a48818f01340958f0901ee0f3420d8413018e01bc16f80c106d60a62063c26d04be1e3c22782e508f101360a68e1f1f3a042c0958f0901ee148c0ed8a43166e031c04f804d0a0233d420d841316822cec0f6826d0f1e191c1ab844f005606ec4a89013044d07b670f8f9d03d9013602684fb05ce1a04336867d0ed6107c0f480d3007a0dd2063c1db1632031c59b8a43009a053470f8f9d021604ac78480f70a46027c20984150a022d0410f82090da20a6418d876b037a00ac78782b712a50826521804d00de17643fc8ded0dc1076e0a68e1f1f3a042c0958f0901ee148c10480c703b6027c2098501054e1764135c31703b908260a68e1f1f3a04ac78482e703db013400f86810cfa09340f4809f042a0acc01e876b0c0a1c5c38e41e59f160b7a0b2c9071ab5058e1268844829b04ac17380cb1e12007c066860501ee11bc085812b0a4605340b183e300fe0b740b281cf8b8a18240e3c6810379058e0a680cb1e120334085812b02c60a7a0b2c07f0bb20a9c3994163803e181423780f70a46058c03f82dd0bb23ad47bd85c5210a19ac7224163a20e058c71a824b09a2433c12686ff119d058e253839902c61be43e786fe82c701bc27d8dbb02c616042bd83ff08ca05941598209001a) (q (ReplayFast.packedGroup 6 0x154c787804d1a4e0e6413980370cea00fc2c382730272000c27280e90712009404080290a0100de69383ab025e004409082650975001e01382050036405409c803f0b0e154c787804d1a4e085413985250a3a04ac01b836d000e1bec33180a101d2300c03583ab09e60fdc22080250a8e016441687ca806f14748708e4902121922013c027027200fc2c3855300363c3c0268d270732085413980371c1a07fc0cd8187008e012c027908901a6009402d8144809f09b409c846701de000c272800507120fdc1c881ac80970e6402584670142000c07b84b7039e0432025c04d0c0a04ba023c215006e066c013801b1e1e161c01f8d27073204ac02381fb0141011e00d803f0b0e154c09c82151e1e349c013803703fe065c0cd81871c1a013402580fb02561474139808721120f5c027810102560e64023851d0a4a09b425b83a7082213cc4d8404f81f6021c1eb84fb2112006c01f85870aa604e40098f0f009a349c1cc821502e209cc0a087ef104a0a8c02784b7074e1044054834e809f4394145404d802a032c220404b873200941c480478a6e000a01bc02700363c3c2c3803f1a4e0e642a9821504e604e40ee803700260e24023804b0256013429b80e8809b147400d8f0f0b0e00fc693839904e604e40ae80a1071209640ed81c50201012e0098389008e04bc009855901ee064c08640478786000c1b683e10d7a14cc068812f008e0b4c0084047821203442ec403783ba009c00d8f0f0b0e00fc69383990aa609cc09c83f70882145c0688085038601fc09f8deb00de0e9c01b836d025e0374090804c806f00dc29b814a806f109c29b8466804f006c7878587007e349c2a9821504e604e40cc81a1201a01ac1d581dd05fa110428b80d1010a070c03f8deb084202aa00dc215007e161c013801b1ff203dc01b806b009e012c09783791bba35147294037806e011c10283f101d1011e00d8ff901ee04bc27e85370bf900de00d8ff901ee090c01b80270b0e00fc1398139025e05840ae804706f2351470c404786c231dc3018100803704240138e1f06c6120401b80130b0e00fc2a9827302720344061812b0ab20534091801b07d20e4c280838d134e011c25d401b806e09b40138e1f06c611342408587007e154c10a82730272028c1e683cf07da006c13287b3000a03a41c8819b0359028e09c85fd040a03a43d980e30145030e01b826d004e387c1b1844d01a204242c3803f0aa609cc0978093005e244409c8e8501460f3c08040a38bfa07b428040938a6e04ba023c68d02a500de01380471c3e00dc1b14047823a11a201bc587007e0de43048215049a077408e8027002a00dc1d0811f025d00de3048215049a1dac013848103ba04740098587007e154c1398139021200dc027804b01a204bc25d8047009a0f3c132404d8976140416986f3018500de084811d0b0e00fc2a98273027203a40978559009a0e5c19940278b0e00fc2a9821504e604e41fb8441006e0de428b83d102ca093408e86090ed607742fe81c300fe422c0378103025e0b94063867b0cd6103c14780a3072e024c0138af682cb00fc01b8165211609b42268910823f047c0e74165807e161c2a98139088200dc1bc84810a2e09cc1f8908b02ca12cc25b84b9033a0f4409c81ff02ce0d2402b812e833b04e428b81dd038601fc29b812f0242031a0b2c139007e161c2a98441006e0de428b83f1042a059429b8139007e161c2a9844103ba0fdc139812f032701341cb829882cb07fc0cc816700ae073c0974037807e161c2a981390882067401b836105cd00de01f85870aa604e42208363191a067401b82050c060594117819283db1a342af4193832603a20e7c1230099064e41182e682cb161c1398139073a0eac08380d18a46034201bc03f0b0e154c09c844106c6067413680cf042a006c0c98787039e06640d0818b006e05920e7c26d019e073c0cd820f03ba375c18941cf84da18ec4ff80a9000a06b613a8352833b0d8c6f68587007e154c10a8139049a047430481570786077417e81930a7e17a4132874f0d25064e00d83fd079e0b5a0bfc3e104d905f6419806e82a717942ce8376827f077403f80e8825311342db8d16820f12ec080c47f056103fe191806e81db19d413640df8cce09b2068c51d025d030e3468cca81571ba473186408023004425b80ab025603740378097018620cc548910d0531030e07b80970216030c09e812b0156004406f80bf096e12bc2918f8304de37ac2ac803b05ce034425783af037a04a4126827681bb004408f82c1018f02ac00884b7095e042c06380c3025612e425480dd01fe1a0407640ff86e21082076c0f70216030c0558011096e12bc29180ed0f321762076c011095e030c095810b0a46052c32e40dd827a148c0de803b0b962b0c0808deb0cd6052a063c0c30156004425b85e31d8a031c068c6630cea1092063c0110156030c07b810b0256178c7628371080a0a62061c12b0156004400f8fff0ab200ec1f182e6815702ac06383e30216031c061801109520344268824b0499034601d8c8c818f004408f80c30dbe011c09584670156004406e84b7095e12a407b85230216031c01a87010332422c3b383bd0afe3922063c0f70216011c095846701de09b4055801101be12dc2548523018e034401e83bf1f263c04037810704bd) (ReplayFast.packedGroup 6 0x190c04f42b98c860ed2133c2c104cd02a632180a8856f190c7f742b58c860f12071c64301c5058e0b1826c8563190c38042af85820ad206bc0d704d90a1e143826c8437086c037414f829e09b2156c6430695060e16081828557162c037417b8c8605ea064c64301910aa615c806e854f0b0473142a5862209b2150c30d00dd046632181188537190c2b942998c8610b2116c2c10459081e16082068033190c00c4295937601ba08bc11704d90a2e3218a94851320b41364211842209b213dc3e304d909de32183a284eb237403742738c862422137c6430c2509ae165806e84c3190c31d425f8c861c3212ec32100dd057e160815e84ab09b41608634843b087413642538c861dca128c7ef00dd093e32182a0849b190c2e6424b8c861faa121c643063108de1608ce2846718ac136422f8c862b12114c92500dd089e321840084472084037421f8c86088a10bc2c109b904463218110842b0b0481242138c863922107c9a504d9082e32187aa83f7190c62541f9a2a201ba0fbc55500dd07d64f3806e80bf017c03741f1a18601ba0f6c54d00dd07ae160865c83cb190c26a41df85820dc20edc64321dd074e7bd806e839f36f413641cb9cde01ba0e3c54900dd0716722806e83870b0435641b78da201ba0d6c6fb04d9067633e826c832719dc13641878cda09b20b3c66304d9055e319826c82470b040e9411d8c8618e2089c67104d903f6170806e81bb0b8c03740bd81fa01ba049c26100dd02263908f38802f005c08087b2802714dc0094043845202f2009c01302ae0b9a009c513002600fc0218393079a0ffc09780f71ff20044091831b0dd61bc415540438d02004c01f860900861ae409781dd06e20044192829e802719940098093042602241354093908613c40de83f30bc6044c10b85370635022603283608027144c04480fd021a00d4068809309e2044c1f5849d002600448458361025d024e04480fd0a26024c08e81df02cd024e289808901a204bc184829906220c6c2898ca508e206540ee4089811201bc28980930026002c354908b06c20ecc09783ff01ba048c3fe40938a26072c16681dd012619d40ef409381ee024a0b6c0fd040d059e289839f03b90596304805682b7001c0ad4153838a01ba0a6c595121104fe00c863b0b2a101c484813f07f5039e073877e828f07ac2fb81d8828b139c27a83f8828301cc1df405780ae0fea09fc0070ecd04ee20183fa817f19c405f89a4820f0d9c08a410395522ab43258ab2819f144c6718342817f0c4402bc007037900de3748150801f00dc136803f089a003c046806500ae0cec0fa4057806e00e48458015007e03e400380570afe0dbc3b380cf1b9d015e00b803902060de2007c26d006e1134095803f000e015c05f801702760074007813d0136422c5fd8b6517d630a45fa876315e1015e2bf857900ae0d4a05fc26d006e1134095851d007e03e402a8535017d015628985910d4e0f3425580550716026c1bb807f01f605dc1ad86910d9a041c0378183027d03e62898603055902fe09580a1007e09b401b844d017e00e46b540bf82560284136844d14da14740808d6b01171ecc84540378256147413683db007e001c1b3807306ca0c0405080a9006e13c410681bd0ca6178c080808b181230a4127864d076e3092045c03f0142012c329800701222c7c5d68c6b076e1ecc03b802d1a2e01b4045856b02e233f2048c23d015a091c048404b955229b40538a60806f007c00380bf0ece180c1f6812b007e0c0405080a902821b7c289836500e60d9c28e804b03a200dc2af8473020e03f407c41078a0215343758294809701cc0d1818f034e01ac1d582cf009502fe36f83650a2601cc1b3851d007e04f410083fd09ea0f441e78269028a01ac1d58025017e041a0a2c12b007e0c0405080a90a2608041fe8269079e0f4427a813d06ca0d8c03983670a3a09b470f8025017e040425d83a906a620bc0528b5316a219145aa414186c60d9c289803f028208041fe853f18ee0dc40f2826882831b7c1b2807306ce00fc003876702ce0fb430181410346063c03583ab028a01bc0d9801f009704ac28e804b0202048401085aa828b26ec16d80fd0a4e3c020a0c037041201bc8a683b111b904fe69a8d63058e339203dc9b5087e04d403cc84d00f601e45b2413597ea02945c441218aa6110208dc4cf025d040e0808e8481df18a42c440c78afe016a048c091036d030e0f88906807f14dc01f40ab81fa3ad2051c0e109761adc158403f85ce00fc00381c6812f048c04b409981b21752043c283065a04d424c403f807e021c1f082e6810f0fc433a846680b711bc7cc853c80b309e425d811b0a0100fe02c803f000e19d40de40598d0200fa027c511008e430a01fc537000e0e4c23583f107de00fc3fb4047802204ba01fc007025e03dc086801100fa03dc08680110ece0a641cb86f106f500de1e084e4804f05b442086570c9e35da003c587007e006c6938215000e051c0038027040a006c80a8139007e161c2a98f0f009a349c10a8273006e401426a804700960e2403584271061012e1fb8344808f011c1fb83d91c91011e1cc838900d6000c097809908cd00de013801b1e1e161c01f8d270732154c139813901a200dc6ea8441091219d422f40378212006c0138601000e081409c803f0b0e))) (q (q (ReplayFast.packedGroup 6 0xa2c00c809d0c0611fc0a2901f015b14d40454059811e00bc00c828b203a142c80f809d0026001c0b0837902960eac2a7859d03f61ba402c80ad01660a4c00b80db20fe179a059c01308ea00940358133016a130a056c02f203a023c285901f013a004c1e8825107fa05dc27c88270402012c21e8959015a2a94055c30b05e6061202cc27900b20f442e5408f805e24da02fc02f00320274003814b0036004c0b084e8805f00bc02f80130a160f341fc80391022422c246405f8026142c1e683f9005e0274229860b1022407c095809b003a03ec26486e9092e11cc1fa402f817e023c055809d0026142c1e683f908a6182c02f803d005e0de2055c50b0026023c31b809d079a0fe400380bf089a006c2d0835102e6114c1a384a1054e01f405981b30ea6060a047c09d08a6180c80f811d0156080408c84d3017e1134009808e817f006c0098073087102ce04e80130a160f341fc8007003602c4059841d00e6000a059c01b00260f6c2268d7f17ae33940758c8e81570274009850b079a0fe400384530c1608342af845108e605b43f8409f8de243fa04ec09d09c20a9400d8013050e027c08a819303cd027e04e85290332004c143827a813b0274236809f015608fc141843b089602cc20740ab813e144c04e846d054a006c009814300ba02ac14180bf142a10dc26c83f91c6613f4062812f012e049c1778068817f004c04e82a50a263b4a059c0130a26027415280b28157004c04e82a5013e144c22580ab01670c040b381ce8157027c225843b00260274152801b0286017420790a50d321dec50887311d260c7a04fc0ab013e004c554809d0a46144c06b819503b102ae04e8152813f08d411f828e813b090400d8013013e051c04e84f1066209dc32580e7004d0276009809f0a26027204fc013027502762f187610221006e009801b013a02cc0558477039217f407981c3013d02ae0598181013b044c264801b120e044c2ba801b002602fc04e84b701c2037c0d480ab077e007c1b18367191a048206fc01b017e027414b857500261d7c66b824b063a1b740078a8a817f037c15a80be81bf02ac05fc073063902ae00d81a9034a004c226806502b22c7a04ec6b70a4215d400d80130156113405f84bb013a06940ac8aa8817f166415b40ab8aea004c055859901a60ea4296875f0036067c0d2814d02be0e0a055c6b70a4215d400d84bb08e602740d2819f0782075c00f855e813b004c3a4831d19ae092c0078144806f07441e983c6803702cc00d80370169020e07b80971ff100de059801b006e037c0e64037813a02cc00983c1063a04ac01b8083014204fc054408381660c7403984c90076144c00983cd060212343c383f90dda1ba41b3801f10a6020a04ec01b09c202ca041c24f02ba0fda03dc0351c6500de00d80df00f5006e01b80b3017e15d400d825f0152004c0a34037816600ec05f801b023e075401b403b8a3a148487f4037817e02cc2ba801b04be144c009820b01ee0284180844d028d006e05f85750a2602cc00980f9041a040401b84f100363314296814515160fe471987f109de06740cd80e9012e027201bc20d017e144c059803b0026080c0d583f9010614740078853006e081a041c1ed035602fc059803b0026080c289815f0942020c3298159102a2c7c05584be83db004c28981ab07f202fc10180b3076e0736226807a8357077c01d419d8a6a0c720cdc0350202022c00b83ad0a2e396a05fc01300ae00ec00981dd038617f2059c19d017d00ee01d80b302a711b409740df8026066c294815a8167007c01d80df03560674107846d054a001c2788153016506ae00985750af20fea06fc03b01bd02ce14f8265038900ee01d80b30b2a004c28980f9017a04fc08e83cd04d607d201dc03b089a004c18080a90142025c02f41518026001c10183fa816700ec04fc09f023e113400983fb06c63ff42708241002606f40e680e901661b2c5d886471765027e04f80f30aea090c12584e103aa14e415540f38ece1e540ee403b802600ec12084e115562aa40a880f304c604e42bd824304960aaa0a8c03b09c2004c0e4811f8aea0a6203dc0131a7e004c63d827f04e235643458d288077060403d851303e202f400981390406081400d803b07f20514545852d09de03f406e8817018203a401282a3023e057408d8dec80f7144c05e8181002605441fc8a8b079a06ac100822b01fa037403e8013016a0ac409f817100f600020d5c01302a206042ba81ab02660ad41268c35006506ae0098151151607e428983f9079a14b40f881810aea07b415b859b03563cac1af41ed82e2004c296803303da145c1cc84bc8067004c1ed8c6b0066344a0f6c6a10026091c25a8d5882a3144c0f881810c0615d41f682b9003e05440f681f6857300f400982b701c60de20f6c0bd0a26004c1e083b703da2aac5378a4a83ef15d400981330ebe2aac55482b882a302d405e8513030215d40d382bb067e07dc0a8418180260fec02b80070ece144c3c381810577003c262426d80e60ef200bc643002d06063218de2829b190c0a6416582ca09b20a5c643030104fe321813e828f190c0a340bf817e09b2067c2c1019d02ae321814a801f190c007406f815601ba051c6430145013e027806e8203190c080425b8c86096a110c2c1044102be057826c813f) (ReplayFast.packedGroup 6 0x3ab43d68777004e121c7a18ee91dde125424f80230909009e01280210a2203dc00886950a0a009c75e90d4804f003c1954025801e0074141402387320092010c6a10023003c00e82830002003c0088013888a0afa008c021004e008c19b8011030e059c0ee821500250046013802100460c9c00890f51de9008e011800f0931008e263800f004614ac3d687310eda00040148285120e1752014c285001e00747a28086804f007414f400f804e003c288801d0a65003e00e812f00020314014801d00220bbc007823100d2018c47e84090259003e01380cd00521444237834301ee004400e800e8053000400e802908b204bc016802f047200c406280970ca6257c24189528063007409780f71c6e009a017c01d025e03dc01385111d7a00b400e812f01ee00a422c80270a2200bc04b810c805f00bc1728c02805f007409781cb005e0bbc027402f80d2017448385ee805b0004068801d025e00a422c80270a2211bc01f802d073205fc24580c5012e0044177802f00d201743aa80ed05ca088c0ee402f803a08e44af801d025e00a401f8027005a0e64245801105de025c0628429026e0cd406a82e5039624a2016c01d025e03dc01385111d7a0194013801d01ca1cc43bd87ad1c9e00b411c833905de0bcc027402d803a257a014c027003a04bc07b851103e6429402e845c804f0004014802f098e1e7c29587b50f02009c514883f12b9009e0138029146a00bc18a89648053009c016898d000200bc263879f0a561ea43c98027003a00c45058867088a008419b808d017200cc01c8a1b02ae08440148ef480730cdc046801d1f720e9430c837d1dea0a24014c255005100ce0008a0b0d6e071415086191f72286a018c001005e1e7c0138a0b11fe111403180f10a822322017c027003a28b2016c001004e0074516871b0f3e14ac3da8781037e2592013c027000213343cf852b0f6a1e040169155130606fc4ae402d8002008426680270f3e14ac8aa802d0f6a1e044ae883f002628a2013c001003a009a016c00105ca1e7c8aa8dff05e62572013c611140900960008327057a00443668fc88047000428282be804304bc00ec01d022e008c2928021091e06b4425401d8a4a008400e8023091e06b404a80750475008e00081ad141a045c15f4021825606140958117035a233200ec00102560894292801d085602bc459401d80020894292801d08c202bc4fe401d80020894292848f09221b244a7401b89ee13e407e40198002218a00bc48f0309004e12e817d05520e0c0e3809302ce058c1194001802600040a94013813a0004231801302ca056c3b383fb18ee11b4289814f010608742fe802309ea003e1cb829e8003004c00c8001089a02a418080468003004c0008133016a005c3298b1f00360064555809d00ae040c007812b21fe00bc23482290dd600d4067400f8026000409980b5175a005c60480770032164400d8d17013a0f6c00e80390b620d74097800f1a2500764399022802f000405a801302660064555809d00ae180c305820d008e020c02a40018032027400d8013003a011c0548027001e0fec0108201000230a4604864d1849000604e80130032009c00783fb004208040a885131c66007402380a90a3a000401a860b028a04ac07c8171012200cc29a80172115008600e80470a26006405480270a3a0274007800102e2004c012802109e2062c0ac8ca31a36302410c8cc0804b004c2898019013a009c0078e33003a011c054851d000200d41fd860b0a5a051454580f9043607e406080250a6a005a010c019003a011c0548013013a144c013851d001e00040c781a31c6600d41fd860b0a5a0514545812b01f2006c116802d0062085c29a801701161364010403180263522016c0130ce60aba010c02120220092013c019003a011c04e801b002643fc0978229004e0bf42fe815b03be1d9a013c019003a011c05490ff013a04bc01786eb045200ec2898013004e08040258236804f027400c801d008e02a4097846921fe08a448b801b002600b40ad8661004e05641ef402d8032007402380a902e2006c00983db005a362c5ee8c9719d6010c612402d89e200640b8801d008e02a487f809d025e00bc37580f7045200ec2898013006200b46428c6319362fac16385db0b1a02945948617031e3172018c171013a004c5308b9917c22d941fa85db0b1a000430b818f171100b62b5809d0036004c1ed802d00621a1c3a580890dc5011e04180a0803b004c04e80f90a26006428f859106021a9c3c38083089a0e34305809b003a015200cc019013e00ba01cc01b002604a2017c04708d1006680f809d0026142c017808f003200e402c844d0002001c02f814b01c600bc2858039203e023c00c8059089a000402f82610c91016601c80190036004c08a836300bd00e600c801b0026041c00c808f005e142c80f809d089a0004003803d0296027480f850b011e00642268001000e006c2a785a100b200e411881af026500e62268019011e004c01c8653163d01666e7876680731134047801300320274100829502320822000c09d0036004c1fd8a8b07f20c3c0f184fd014e029411081430002080406e40198026006401c807a803300bc80e901f0036004c00c846f099e1bb4056836307f6115c13940198026006c02c802f07f609cc2cf826d203a)) (q (ReplayFast.packedGroup 6 0x2c0a08179016a01a4003851701121d9c387807f0891002e0108005025e01cc00080c500ba01b4005845b06b200341b488c30a0e1304397847c801b00040228005025e01cc036800b08b6001c03487670216202c28f803b00b6145c0658deb010a20ac37480108017069c0d083bb015900160108017003e00e402380010a3e00fc0328257025e06d4461850d08de133c3e482492116022c3bd8015071a012419c8c4101461bb40774001802e008402380390002002c0498007001a0084000800b0072024c00380d503fe0014029800e800b01f40108039017e031c03a829d0009003e0108d7b1b020f9c5eb400d81862eb2005c0170042000401c80470a3e027c10281b9000e341c5538d13175a33041f283dd001a43d4005800f05ea0b2466a400f84d243d46228d07017a240c3f482811a3900360108017008e00e4000809f040a2aa42c0851f00ed002e00b80210072011c6608d07072a33ca000c51f001a006c000857f00ee003400d857f21ea09a400580550845002e0108039001e011400d8201001a0354087851f00fa002c0298ce51ac609d404d82c7003234d200dc767002e011400680d50036009406b816f1695009627d84230dd2027200dc017001e024400d810b001a1d3c01e8109027a0354087851f004a13d41ea802d0062105c019811b0a2e028c84c80a701620262019c021018a0d6401c895d0fb6123c4b24031807a310422a804d015100b600b800f008a003406a807d01ae013c18190990dba25a2012c03d0a3e140448184a3095611d40548421074202d200dc017008a003428f853d21ea09a400d84ed017a07ac17a80d70845006e08780d10219003e00681bd0afe02b2006c00d0042005c01c804718d6341c05780c0801b005c0108039008e011400681fd05de0bd400d8201038100360228025012200340c78032801b005c06a8045004a00341008053012205c400785f1021e147c01682e50122068c05b80bd004200e428f8071021600d409780312116387c267808e80a7005c177830305ea134c4b44033804200e40c8818d048a078a016c021007206d400b80210072011c28d810f087e04d403c802d184629ac5b281ef00a60f941ee803301ea0b24271402d804200e405281490e8a00b201bc37308a9003e0108039008a009400682011ad2321460c803719b6003c65780cf1309003e0c78090801b008401c800d019a00aa006c0210072003464a8021007209fc6a7800f1b0d00360108039001a01ec0078d54801b008401c83e7012200340d181a503c5011604f80b8804b005c010803900fa0234023851b004a0bd407a89731af62afc6b189d30e760f941ee83e70e2a3604164820119c900960108017007201f406a80571ad232146b182fb004a07a459d81bb195e05d402281550261009600b802100720234023810f00ba012403180bb0e561f740128071025e07840184025802e008401c80470b5203340124057804200e4087805718f632540318b03025e1c3c0bc839b192d018e78a8295025d015e00b802100720234023827f04fa015c02e80bb1d121c9202bc0210072015c04881a51ab2018c0064057804200e40da811500ce003c6c3839b0165014e01080391842014c5f58c1900ae09fc138827d1856304c7c18be480a7008401c8beb00a6306203ac021002e011c01c8c09017e031c1874053820a09c460b828d1825002e00580fb0102240c03a40198a3e0024029807500320e6413340d78042001c01c81bd00fa323c6b1827f04fa360c3a78c5681ab1b2400b4057804206dc05e8039070603fc610805701a3143409740cf82e20242066c021179a0f9c6b440c380423e9c68c4017804200fc0098525002e0caa01fc12b0025000e001803f02d502e60498020805b2dfc0988bda8043008401640b1834602c2059c2911add02a601e80b880f700ac6c8827f193101de084810b00f500c6069825904d9003e007857700ee0694793803080ef003c2bb8f270062067c057400f8026143428e82b30022003c09c8585032e3514871818918a23c8435090f3120e02a42678deb1fa2203409180fe801f004c29b80630022004c09585250ece003c03b890701660e0a007c0af0022143428e81b10dd214d43508f2708de003c0f580bd03a6140420b80c28193096416840c783320242060c27f1a3901a62bf806900aa0b42007c14b001d000600080c680df000403740a38146003a02dc00100b502fe12d800e817300041ba40b5800210ca059c00109d502be0078001055902b6007800102f502a600080c9001d029e14d800e813f0004137800e813b094c00740979202003a04ac40d001d024e205800e812302d4007408f801e00041174089801e000411340878c36003a041c21f001d01ee0078001042501de4d8800e80eb00048a9406983ca003a031c00f0002076a02fc42f001d016639e800e80af000483a4055801e0004814404f80021afa025d01d001d011e123800e808717d4007403b800205a201cc447001d00ce32c800e80631d7c007402f889a003a016c001057d00a630f800e804f08f400740258cbe003a010c013000204ac010401d800200240ae80490039008e009812b001e000422382bf0043397c45b401d88de10ca009c31d001d0046264800f803a04bc000800f004a004c0008021004a131c0088695001e) (ReplayFast.packedGroup 4 0x130002001c00980010a4a00644b24001807e04bc001809500ca001429b8000800b009c001802f0ce622ec004812480070014011800f00060174005803f0ce602ec39187a10f26007400888ba8017000c02e8013001e008c0028959025619cc4438061024a025c30c808707060032001c0130a4a000c4b28019000f04ac44340038026008c0028003010e012c01f80a10ce6449a001c0130256004c00780730a1a149400580050ce6005c00c88bb0052004400a879b0b521e04001800709560bbc055806e802f00144648a1b003a3bb4008400d8036005a005c00d013e002c015401785f2005a00ec34d002d006e84c80168033123c010401580be0082008c0590041003e0238016801b010c010400b85d6005a004c2ff002d001e19c8016800b000412c8012800300fc002812f0a1a0024134810d065e03ec04d8005001209a4197812f019214f4022807301a6147c0008051003a05e40a08f950dda001c0414009800a04bc022850d00e6034c28f800b001200040bc8141016a1d3c003846f0012028c044881301b1000600b8009025e001403980d3008e000428f806b00920ca401b84ad0dda028c43a88cd01de0102005c00501a604bc0058035007a0502005c021000a00e4097807302160004022880b01a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26650 : (runProg 6 (evenMask 217) (s26650,get4 s26650 0) p26650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h62 h64 h70 h76 h78 h80 h87 h90 h94 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,(R (R Z5826 u62 62) u126 126),Z1125,Z1125⟩,⟨(R Z1995 u70 70),(R Z7108 u28 28),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2764⟩,⟨⟨(R u65 Z233 65),(R Z5226 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1326 26),Z6336,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2196,(R Z7451 u28 28),Z2196,Z2196⟩,(R u128 Z2886 128)⟩,⟨⟨(R u109 Z659 109),(R Z5423 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1581,(R Z6784 u94 94),Z1581,Z1581⟩,⟨(R u109 Z2328 109),(R Z7650 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨Z1002,(R (R Z5685 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u43 Z1802 43),(R Z6941 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2555 113),Z7804,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4392 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1159,(R Z5854 u124 124),Z1159,Z1159⟩,⟨Z2044,Z7146,Z2044,Z2044⟩,Z2801⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5269,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1398,(R Z6458 u94 94),Z1398,Z1398⟩,⟨(R u107 Z2226 107),(R Z7503 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u80 Z756 80),(R Z5526 u87 87),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1610,Z6824,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7679,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3378⟩,⟨⟨Z1031,Z5734,Z1031,Z1031⟩,⟨Z1861,(R Z6969 u70 70),Z1861,Z1861⟩,(R u113 Z2614 113),Z3719⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4584 u62 62) u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u8 Z1217 8),Z5984,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2061,(R Z7228 u28 28),Z2061,Z2061⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z440 65),(R Z5300 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,Z6606,Z1466,Z1466⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7572,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z883,(R (R Z5548 u87 87) u124 124),Z883,Z883⟩,⟨(R u80 Z1659 80),(R Z6853 u94 94),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2500 49),(R (R Z7736 u28 28) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3465⟩,⟨⟨Z1067,Z5760,Z1067,Z1067⟩,⟨Z1886,(R (R Z6995 u28 28) u70 70),Z1886,Z1886⟩,Z2664,Z3793⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4708,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1293,(R Z6078 u70 70),Z1293,Z1293⟩,⟨Z2089,(R Z7414 u94 94),Z2089,Z2089⟩,Z2867⟩,⟨⟨(R u107 Z558 107),Z5362,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1516 u94 94),(R Z6728 u70 70),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2311 45),(R Z7602 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z971,(R Z5580 u87 87),Z971,Z971⟩,⟨Z1756,(R (R Z6892 u70 70) u94 94),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z7764 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3546⟩,⟨⟨Z1101,Z5792,Z1101,Z1101⟩,⟨Z1956,(R Z7024 u70 70),Z1956,Z1956⟩,(R u113 Z2713 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4245 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u94 94),(R (R Z5833 u62 62) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2018,Z7112,Z2018,Z2018⟩,Z2776⟩,⟨⟨(R u8 Z263 8),(R Z5234 u87 87),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1383 u28 28),Z6404,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2202,(R Z7457 u94 94),Z2202,Z2202⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5462 u62 62) u126 126),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1585,(R Z6796 u28 28),Z1585,Z1585⟩,⟨(R u109 Z2356 109),(R Z7655 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z1017,Z5701,Z1017,Z1017⟩,⟨(R u107 Z1819 107),(R Z6953 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,Z7833,Z2574,Z2574⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1164,(R (R Z5862 u62 62) u126 126),Z1164,Z1164⟩,⟨Z2049,Z7160,Z2049,Z2049⟩,Z2810⟩,⟨⟨(R u8 Z357 8),Z5276,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1407,Z6470,Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R Z7525 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2999⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1619 u87 87),Z6833,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2457 u16 16),(R Z7691 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3397⟩,⟨⟨Z1035,(R (R Z5745 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1866,(R Z6974 u70 70),Z1866,Z1866⟩,Z2628,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4644 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1223,Z6006,Z1223,Z1223⟩,⟨Z2066,(R Z7239 u94 94),Z2066,Z2066⟩,Z2844⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1475,Z6666,Z1475,Z1475⟩,⟨(R u43 Z2250 43),Z7576,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z930 u90 90),(R (R Z5556 u87 87) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u128 Z1669 128),Z6858,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2508 113),(R Z7742 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩,⟨⟨Z1088,(R (R Z5766 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1890,(R (R Z7001 u70 70) u94 94),Z1890,Z1890⟩,Z2673,Z3811⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1302 u90 90),Z6122,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2100 u72 72),(R Z7425 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2873⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5380 u62 62) u126 126),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u26 Z1524 26),Z6736,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2315 109),Z7612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5586 u62 62) u87 87) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1771,(R Z6897 u70 70),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z7776 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3572⟩,⟨⟨Z1105,(R Z5804 u124 124),Z1105,Z1105⟩,⟨Z1970,(R Z7073 u94 94),Z1970,Z1970⟩,(R u113 Z2720 113),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4250,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z5841 u62 62) u126 126),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2025,(R Z7118 u28 28),Z2025,Z2025⟩,Z2783⟩,⟨⟨(R u8 Z309 8),(R Z5255 u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1389,(R Z6416 u94 94),Z1389,Z1389⟩,⟨(R u43 Z2212 43),Z7464,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z746 u16 16),(R (R Z5492 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1589,(R Z6809 u94 94),Z1589,Z1589⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7661,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3322⟩,⟨⟨Z1022,(R Z5714 u124 124),Z1022,Z1022⟩,⟨Z1833,(R (R Z6961 u28 28) u70 70),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z7838,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4506 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1201,Z1201⟩,⟨(R u8 Z2053 8),Z7167,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2819⟩,⟨⟨(R u8 Z365 8),Z5284,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1411,Z6480,Z1411,Z1411⟩,⟨(R u107 Z2235 107),(R Z7534 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5539 u87 87) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R Z6842 u28 28),Z1625,Z1625⟩,⟨(R u80 Z2476 80),(R Z7701 u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3434⟩,⟨⟨Z1039,(R Z5751 u124 124),Z1039,Z1039⟩,⟨Z1875,(R Z6978 u70 70),Z1875,Z1875⟩,Z2641,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4684 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z6044 u70 70),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2076,(R Z7255 u28 28),Z2076,Z2076⟩,Z2852⟩,⟨⟨Z512,(R Z5329 u87 87),Z512,Z512⟩,⟨Z1505,(R Z6719 u70 70),Z1505,Z1505⟩,⟨(R u107 Z2270 107),(R Z7591 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z934 u90 90),(R Z5561 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6869,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7750 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨Z1093,(R (R Z5772 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u109 Z1925 109),(R (R Z7005 u70 70) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2679 u124 124),Z3820⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5196,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1312 26),Z6182,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7435 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u45 Z631 45),Z5389,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1573,Z6742,Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z7633 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3246 128)⟩,⟨⟨Z989,(R (R Z5661 u62 62) u126 126),Z989,Z989⟩,⟨Z1775,(R (R Z6907 u28 28) u70 70),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7783 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩,⟨⟨Z1109,(R (R Z5812 u62 62) u126 126),Z1109,Z1109⟩,⟨Z1981,Z7079,Z1981,Z1981⟩,Z2734,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4364 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,(R (R Z5848 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2035,(R Z7139 u94 94),Z2035,Z2035⟩,Z2787⟩,⟨⟨Z344,(R Z5265 u124 124),Z344,Z344⟩,⟨Z1393,Z6430,Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z7475,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u26 Z2961 26)⟩,⟨⟨Z750,(R Z5507 u124 124),Z750,Z750⟩,⟨Z1594,(R Z6820 u94 94),Z1594,Z1594⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7674,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3337⟩,⟨⟨Z1027,(R Z5722 u124 124),Z1027,Z1027⟩,⟨Z1850,(R Z6965 u70 70),Z1850,Z1850⟩,(R u113 Z2604 113),Z3686⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4546 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1209 8),(R Z5956 u70 70),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2057,Z7200,Z2057,Z2057⟩,(R Z2835 u87 87)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5295 u124 124),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6586 u94 94),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),Z7567,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5543 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6849 u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),Z7710,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨Z1044,Z5756,Z1044,Z1044⟩,⟨Z1879,(R Z6986 u70 70),Z1879,Z1879⟩,Z2648,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4688 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1258 26),(R Z6056 u70 70),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2081,(R Z7401 u28 28),Z2081,Z2081⟩,Z2863⟩,⟨⟨(R u107 Z551 107),(R Z5335 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1510,(R Z6724 u70 70),Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R Z7598 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩,⟨⟨Z959,(R (R (R Z5570 u62 62) u87 87) u126 126),Z959,Z959⟩,⟨Z1731,(R Z6886 u70 70),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z7757 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩,⟨⟨Z1097,(R (R Z5784 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1939,(R Z7012 u70 70),Z1939,Z1939⟩,(R u49 Z2688 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5220 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1316 26),(R Z6310 u28 28),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2175,(R Z7445 u28 28),Z2175,Z2175⟩,Z2882⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5398,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1577,(R Z6755 u94 94),Z1577,Z1577⟩,⟨(R u109 Z2324 109),(R Z7646 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨Z995,(R (R Z5670 u62 62) u126 126),Z995,Z995⟩,⟨Z1781,(R (R Z6936 u28 28) u70 70),Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R Z7791 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩,⟨⟨Z1113,Z5818,Z1113,Z1113⟩,⟨(R Z1991 u70 70),(R Z7098 u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2757,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4208,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z5828,Z1128,Z1128⟩,⟨Z1996,(R Z7109 u94 94),Z1996,Z1996⟩,Z2770⟩,⟨⟨(R u65 Z237 65),(R Z5228 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1327 26),Z6350,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2197,(R Z7453 u94 94),Z2197,Z2197⟩,Z2889⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1582,Z6787,Z1582,Z1582⟩,⟨(R u45 Z2330 45),(R Z7652 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨Z1005,(R (R Z5696 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1807,(R Z6942 u70 70),Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z7806,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4404 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z5855 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2046,Z7152,Z2046,Z2046⟩,Z2807⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5270,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1399,(R Z6460 u94 94),Z1399,Z1399⟩,⟨(R u107 Z2227 107),Z7506,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u80 Z758 80),(R Z5527 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1611,Z6825,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7682,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3392⟩,⟨⟨Z1032,(R (R Z5736 u62 62) u126 126),Z1032,Z1032⟩,⟨Z1862,(R Z6971 u70 70),Z1862,Z1862⟩,(R u113 Z2616 113),Z3733⟩⟩,⟨⟨⟨Z88,Z4586,Z88,Z88⟩,⟨(R u8 Z1218 8),(R Z5994 u94 94),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2062 8),(R Z7229 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2840⟩,⟨⟨(R u65 Z446 65),(R (R Z5301 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1467,Z6630,Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z7573,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z906,(R (R (R Z5549 u62 62) u87 87) u126 126),Z906,Z906⟩,⟨(R u128 Z1660 128),(R Z6854 u94 94),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2505 49),(R (R Z7737 u28 28) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩,⟨⟨Z1076,Z5761,Z1076,Z1076⟩,⟨Z1887,(R (R Z6997 u28 28) u70 70),Z1887,Z1887⟩,Z2666,Z3794⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4712 u124 124),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1296,(R Z6086 u70 70),Z1296,Z1296⟩,⟨Z2092,Z7417,Z2092,Z2092⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z5371 u62 62) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1517 u94 94),Z6733,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2312 45),(R Z7603 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z972,(R (R (R Z5582 u62 62) u87 87) u126 126),Z972,Z972⟩,⟨Z1768,(R Z6893 u70 70),Z1768,Z1768⟩,⟨Z2522,(R Z7770 u94 94),Z2522,Z2522⟩,Z3547⟩,⟨⟨Z1102,(R (R Z5794 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1959,(R Z7027 u70 70),Z1959,Z1959⟩,(R u113 Z2714 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4246 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u70 70),(R (R (R Z5835 u62 62) u124 124) u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2020,Z7113,Z2020,Z2020⟩,Z2779⟩,⟨⟨(R Z272 u14 14),Z5247,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1384 u28 28),Z6406,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2203,(R Z7458 u94 94),Z2203,Z2203⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5471 u62 62) u126 126),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1586,(R Z6797 u94 94),Z1586,Z1586⟩,⟨(R u109 Z2357 109),(R Z7656 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z1018,(R (R Z5703 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R Z6954 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z7834,Z2575,Z2575⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4420 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1165,(R (R Z5864 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2050,Z7161,Z2050,Z2050⟩,Z2815⟩,⟨⟨(R u8 Z359 8),Z5281,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1408,Z6472,Z1408,Z1408⟩,⟨(R u107 Z2232 107),(R Z7526 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5532 u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1621,Z6837,Z1621,Z1621⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7694 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3399⟩,⟨⟨Z1036,Z5746,Z1036,Z1036⟩,⟨Z1867,(R Z6975 u70 70),Z1867,Z1867⟩,Z2633,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4648,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1238,Z6008,Z1238,Z1238⟩,⟨(R u8 Z2067 8),Z7246,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2846⟩,⟨⟨(R u78 Z492 78),(R Z5311 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1477,(R Z6713 u70 70),Z1477,Z1477⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7578 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5557 u62 62) u87 87) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6863,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2509 113),(R Z7743 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨(R Z1089 u87 87),Z5767,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z7002 u70 70) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2675 u124 124),Z3813⟩⟩,⟨⟨⟨Z177,(R (R Z4730 u62 62) u126 126),Z177,Z177⟩,⟨(R Z1304 u90 90),Z6145,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2101 u72 72),Z7428,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u128 Z2874 128)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5382,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u26 Z1530 26),(R Z6739 u94 94),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2316 109),Z7618,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z985 u87 87),Z5653,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,(R Z6898 u70 70),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z7777 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3574⟩,⟨⟨Z1106,(R (R Z5805 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1972,Z7076,Z1972,Z1972⟩,(R u113 Z2725 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4316 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1149,Z5843,Z1149,Z1149⟩,⟨Z2026,Z7122,Z2026,Z2026⟩,(R Z2784 u126 126)⟩,⟨⟨(R u8 Z310 8),(R (R Z5256 u62 62) u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1390,Z6418,Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z7466,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2942⟩,⟨⟨(R Z747 u16 16),(R (R Z5497 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1590,Z6811,Z1590,Z1590⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7667,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3325⟩,⟨⟨Z1023,(R (R Z5715 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1837,(R (R Z6962 u70 70) u94 94),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7843,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4508 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,(R (R Z5871 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2054,Z7191,Z2054,Z2054⟩,Z2821⟩,⟨⟨(R u8 Z366 8),Z5285,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,Z6482,Z1412,Z1412⟩,⟨(R u107 Z2237 107),(R Z7535 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R Z6843 u28 28),Z1627,Z1627⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7703 u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3436⟩,⟨⟨Z1040,(R (R Z5752 u62 62) u126 126),Z1040,Z1040⟩,⟨Z1876,(R Z6979 u70 70),Z1876,Z1876⟩,Z2645,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4685 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z6050 u70 70),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2077,(R Z7261 u94 94),Z2077,Z2077⟩,Z2853⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5330 u87 87),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1506,(R (R Z6721 u28 28) u70 70),Z1506,Z1506⟩,⟨(R u107 Z2273 107),(R Z7593 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z936,(R (R (R Z5564 u62 62) u87 87) u126 126),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6870,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7754 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨(R Z1094 u87 87),Z5775,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z7006 u70 70) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2680 u124 124),Z3825⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5201,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1313 26),Z6298,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7436,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2879⟩,⟨⟨(R u45 Z633 45),Z5392,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1574,Z6743,Z1574,Z1574⟩,⟨(R u109 Z2321 109),Z7637,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3250⟩,⟨⟨Z990,Z5662,Z990,Z990⟩,⟨Z1778,(R (R Z6908 u70 70) u94 94),Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R Z7784 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3599⟩,⟨⟨Z1110,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1110,Z1110⟩,⟨Z1983,(R Z7086 u94 94),Z1983,Z1983⟩,Z2737,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4376 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1155,Z1155⟩,⟨Z2038,(R Z7140 u94 94),Z2038,Z2038⟩,Z2795⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5266 u62 62) u126 126),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1394,Z6434,Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z7476,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u80 Z751 80),(R (R Z5508 u62 62) u126 126),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1599,Z6821,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7675,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3339⟩,⟨⟨Z1028,(R (R Z5723 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1853,(R Z6966 u70 70),Z1853,Z1853⟩,(R u113 Z2605 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4548 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1210,Z5970,Z1210,Z1210⟩,⟨(R u8 Z2058 8),Z7215,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2836 u87 87)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5296 u62 62) u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z6588 u94 94),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2241 107),(R Z7568 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5544 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z6850 u94 94),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z7733 u28 28) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3462⟩,⟨⟨Z1063,Z5757,Z1063,Z1063⟩,⟨Z1883,(R (R (R Z6992 u28 28) u70 70) u94 94),Z1883,Z1883⟩,Z2651,Z3769⟩⟩,⟨⟨⟨Z139,Z4696,Z139,Z139⟩,⟨(R u26 Z1261 26),(R (R Z6066 u70 70) u94 94),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2083,(R Z7402 u94 94),Z2083,Z2083⟩,(R Z2864 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z5337 u87 87) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1513 u94 94),(R Z6725 u70 70),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2308 45),(R Z7599 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3226⟩,⟨⟨Z960,(R Z5571 u87 87),Z960,Z960⟩,⟨Z1742,(R Z6888 u70 70),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z7759 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩,⟨⟨Z1098,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1098,Z1098⟩,⟨Z1943,(R Z7016 u70 70),Z1943,Z1943⟩,(R u49 Z2694 49),Z3831⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5223 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1317 26),(R Z6314 u94 94),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2176,(R Z7447 u28 28),Z2176,Z2176⟩,(R u128 Z2883 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5406 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,Z6758,Z1578,Z1578⟩,⟨(R u109 Z2325 109),(R Z7647 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3298 128)⟩,⟨⟨Z996,Z5671,Z996,Z996⟩,⟨Z1782,(R (R Z6937 u70 70) u94 94),Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z7797,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3616⟩,⟨⟨Z1114,Z5819,Z1114,Z1114⟩,⟨(R Z1992 u70 70),Z7101,(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R Z2759 u62 62),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4236,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,(R (R Z5830 u62 62) u126 126),Z1134,Z1134⟩,⟨Z2006,Z7110,Z2006,Z2006⟩,Z2772⟩,⟨⟨(R u65 Z239 65),(R (R Z5232 u87 87) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R Z6366 u94 94),Z1360,Z1360⟩,⟨Z2198,(R Z7455 u94 94),Z2198,Z2198⟩,Z2893⟩,⟨⟨(R u109 Z663 109),(R (R Z5452 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1583,Z6791,Z1583,Z1583⟩,⟨(R u45 Z2331 45),(R Z7653 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨Z1008,(R Z5699 u124 124),Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R Z6947 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7818,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4412 u87 87) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,(R (R Z5858 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2047,Z7158,Z2047,Z2047⟩,Z2808⟩,⟨⟨(R u8 Z354 8),(R Z5274 u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1400,Z6462,Z1400,Z1400⟩,⟨(R u107 Z2228 107),(R (R Z7522 u28 28) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z764,(R Z5528 u87 87),Z764,Z764⟩,⟨Z1614,(R Z6829 u28 28),Z1614,Z1614⟩,⟨Z2435,Z7683,Z2435,Z2435⟩,Z3394⟩,⟨⟨Z1033,Z5739,Z1033,Z1033⟩,⟨Z1863,(R (R Z6972 u28 28) u70 70),Z1863,Z1863⟩,(R u113 Z2617 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4616 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1220 8),Z5998,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2064 8),Z7232,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2841⟩,⟨⟨Z459,(R (R Z5305 u62 62) u126 126),Z459,Z459⟩,⟨Z1468,Z6638,Z1468,Z1468⟩,⟨(R u43 Z2248 43),Z7574,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3105⟩,⟨⟨Z921,(R Z5550 u87 87),Z921,Z921⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6856,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2506 113),(R (R Z7738 u28 28) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨Z1077,Z5763,Z1077,Z1077⟩,⟨Z1888,(R (R Z6998 u28 28) u70 70),Z1888,Z1888⟩,Z2667,Z3800⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z4716 u62 62) u126 126),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1299,(R Z6088 u70 70),Z1299,Z1299⟩,⟨(R Z2097 u72 72),Z7419,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2870⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5373,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u26 Z1520 26),Z6734,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2313 109),Z7606,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3237⟩,⟨⟨Z982,(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),Z982,Z982⟩,⟨Z1769,(R Z6895 u70 70),Z1769,Z1769⟩,⟨(R u49 Z2523 49),(R Z7772 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3551⟩,⟨⟨Z1103,Z5795,Z1103,Z1103⟩,⟨Z1961,Z7047,Z1961,Z1961⟩,(R u113 Z2718 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4247 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z5837 u62 62) u126 126),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2021,Z7114,Z2021,Z2021⟩,(R Z2781 u126 126)⟩,⟨⟨Z300,Z5248,Z300,Z300⟩,⟨Z1387,(R Z6410 u28 28),Z1387,Z1387⟩,⟨Z2204,(R Z7459 u94 94),Z2204,Z2204⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z5479 u62 62) u126 126),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1587,Z6800,Z1587,Z1587⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7657 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3318⟩,⟨⟨Z1020,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1020,Z1020⟩,⟨(R u107 Z1828 107),(R Z6959 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z7835,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4470,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1166,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1166,Z1166⟩,⟨Z2051,Z7163,Z2051,Z2051⟩,Z2816⟩,⟨⟨(R u8 Z360 8),(R Z5282 u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1409,Z6474,Z1409,Z1409⟩,⟨(R u107 Z2233 107),(R Z7529 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5533 u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1622 u87 87),(R (R Z6839 u28 28) u94 94),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7695 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3432⟩,⟨⟨Z1037,(R (R Z5748 u62 62) u126 126),Z1037,Z1037⟩,⟨Z1873,(R Z6976 u70 70),Z1873,Z1873⟩,Z2639,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4668 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1240,Z6014,Z1240,Z1240⟩,⟨(R u8 Z2068 8),(R (R Z7248 u28 28) u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2847⟩,⟨⟨(R u78 Z503 78),(R (R Z5312 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1489,(R Z6716 u70 70),Z1489,Z1489⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7584,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z932,(R Z5558 u87 87),Z932,Z932⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6865,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2510 113),(R Z7746 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨(R Z1090 u87 87),Z5769,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z7003 u70 70) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2676 u124 124),Z3817⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4732 u62 62) u126 126),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1305 u90 90),Z6146,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7430,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2875 128)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5385,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R Z1543 u14 14) u62 62),Z6740,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2317 109),Z7619,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z986,Z5658,Z986,Z986⟩,⟨Z1773,(R Z6904 u70 70),Z1773,Z1773⟩,⟨(R u49 Z2528 49),(R Z7778 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩,⟨⟨Z1107,(R (R Z5809 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1975,Z7077,Z1975,Z1975⟩,(R u113 Z2726 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1150,(R (R Z5845 u62 62) u126 126),Z1150,Z1150⟩,⟨Z2032,(R (R Z7128 u28 28) u94 94),Z2032,Z2032⟩,(R Z2785 u126 126)⟩,⟨⟨Z320,Z5257,Z320,Z320⟩,⟨Z1391,Z6422,Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z7468,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨(R Z748 u16 16),(R (R Z5501 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1591,Z6812,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7668,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3327⟩,⟨⟨Z1025,Z5716,Z1025,Z1025⟩,⟨Z1843,(R Z6963 u70 70),Z1843,Z1843⟩,(R u113 Z2602 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4514,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1204 8),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2055,(R Z7192 u28 28),Z2055,Z2055⟩,Z2827⟩,⟨⟨(R u8 Z369 8),(R Z5289 u124 124),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1444,(R (R Z6534 u28 28) u94 94),Z1444,Z1444⟩,⟨(R u107 Z2238 107),(R Z7536 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5541 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6846 u28 28),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7706,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3437⟩,⟨⟨Z1041,Z5754,Z1041,Z1041⟩,⟨Z1877,(R Z6980 u70 70),Z1877,Z1877⟩,Z2646,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4686 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z6052 u70 70),Z1254,Z1254⟩,⟨Z2078,(R Z7263 u94 94),Z2078,Z2078⟩,Z2856⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z5332 u87 87),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1507,(R (R Z6722 u70 70) u94 94),Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R Z7595 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z957,(R Z5567 u87 87),Z957,Z957⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6871,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7755 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨Z1095,(R (R Z5777 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u109 Z1931 109),(R (R Z7007 u70 70) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2681,Z3826⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5206 u62 62) u126 126),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1314 26),Z6302,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7442,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z5395 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,Z6744,Z1575,Z1575⟩,⟨(R u109 Z2322 109),(R (R Z7643 u28 28) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3252⟩,⟨⟨Z992,Z5664,Z992,Z992⟩,⟨Z1779,(R Z6933 u70 70),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z7787 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3606⟩,⟨⟨Z1111,(R Z5815 u124 124),Z1111,Z1111⟩,⟨Z1986,Z7089,Z1986,Z1986⟩,Z2750,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4378 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1156,(R Z5851 u124 124),Z1156,Z1156⟩,⟨Z2041,(R Z7141 u94 94),Z2041,Z2041⟩,Z2796⟩,⟨⟨(R Z348 u72 72),Z5267,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1395,Z6438,Z1395,Z1395⟩,⟨(R u43 Z2224 43),Z7479,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u80 Z752 80),(R Z5521 u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1602,Z6822,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7676,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3372⟩,⟨⟨Z1029,Z5728,Z1029,Z1029⟩,⟨Z1856,(R Z6967 u70 70),Z1856,Z1856⟩,(R u113 Z2612 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1211 8),Z5978,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2059 8),(R Z7217 u28 28),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2837 u87 87)⟩,⟨⟨Z406,Z5297,Z406,Z406⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6590 u94 94),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u43 Z2243 43),(R Z7569 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5545 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1657 80),(R Z6851 u94 94),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2495 49),(R (R Z7734 u28 28) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3463⟩,⟨⟨Z1064,(R Z5758 u124 124),Z1064,Z1064⟩,⟨Z1884,(R (R Z6993 u28 28) u70 70),Z1884,Z1884⟩,Z2660,Z3773⟩⟩,⟨⟨⟨Z141,(R (R Z4702 u62 62) u126 126),Z141,Z141⟩,⟨Z1280,(R (R Z6068 u70 70) u94 94),Z1280,Z1280⟩,⟨Z2086,Z7405,Z2086,Z2086⟩,(R Z2865 u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5338 u62 62) u87 87) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),(R Z6726 u70 70),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),(R Z7600 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z962,(R (R (R Z5575 u62 62) u87 87) u126 126),Z962,Z962⟩,⟨Z1754,(R Z6889 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z7761 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3525⟩,⟨⟨Z1099,(R Z5787 u124 124),Z1099,Z1099⟩,⟨Z1950,(R Z7022 u70 70),Z1950,Z1950⟩,(R u113 Z2708 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5224 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1324 26),(R Z6316 u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,(R Z7448 u28 28),Z2177,Z2177⟩,(R u128 Z2884 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5410 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1579,Z6782,Z1579,Z1579⟩,⟨(R u109 Z2326 109),(R Z7648 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3299 128)⟩,⟨⟨Z999,(R (R Z5678 u62 62) u126 126),Z999,Z999⟩,⟨Z1784,(R Z6938 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z7798,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3617⟩,⟨⟨Z1115,(R Z5820 u124 124),Z1115,Z1115⟩,⟨(R Z1993 u70 70),Z7102,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R Z2760 u62 62),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5831,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2017,Z7111,Z2017,Z2017⟩,Z2773⟩,⟨⟨(R Z244 u70 70),(R (R (R Z5233 u62 62) u87 87) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1371,Z6402,Z1371,Z1371⟩,⟨Z2201,(R Z7456 u94 94),Z2201,Z2201⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z664 109),(R Z5461 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1584,Z6793,Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R Z7654 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z1016,(R (R Z5700 u62 62) u126 126),Z1016,Z1016⟩,⟨(R u107 Z1818 107),(R (R Z6950 u70 70) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7821,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩⟩,⟨⟨⟨Z35,(R (R (R Z4414 u62 62) u87 87) u126 126),Z35,Z35⟩,⟨Z1163,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1163,Z1163⟩,⟨Z2048,Z7159,Z2048,Z2048⟩,Z2809⟩,⟨⟨(R u8 Z356 8),(R (R Z5275 u62 62) u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1403,Z6469,Z1403,Z1403⟩,⟨(R u107 Z2229 107),(R Z7523 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z776,(R (R Z5529 u87 87) u124 124),Z776,Z776⟩,⟨Z1617,(R Z6830 u94 94),Z1617,Z1617⟩,⟨(R Z2456 u64 64),(R (R Z7688 u28 28) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3395⟩,⟨⟨Z1034,(R (R Z5741 u62 62) u126 126),Z1034,Z1034⟩,⟨Z1864,(R (R Z6973 u70 70) u94 94),Z1864,Z1864⟩,Z2626,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4642 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1221 8),Z6002,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2065 8),(R Z7238 u28 28),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2843⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z5308 u62 62) u126 126),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1471,Z6658,Z1471,Z1471⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7575,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u45 Z3117 45)⟩,⟨⟨Z922,(R Z5555 u87 87),Z922,Z922⟩,⟨(R u80 Z1668 80),Z6857,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2507 113),(R (R Z7739 u28 28) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨Z1078,(R Z5765 u124 124),Z1078,Z1078⟩,⟨Z1889,(R (R Z6999 u28 28) u70 70),Z1889,Z1889⟩,Z2670,Z3810⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1301 u90 90),Z6118,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2099 u72 72),(R Z7424 u28 28),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5374,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1521,Z6735,Z1521,Z1521⟩,⟨(R u109 Z2314 109),Z7608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z983 u87 87),(R (R Z5585 u87 87) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1770,(R Z6896 u70 70),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z7774 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3555⟩,⟨⟨Z1104,(R (R Z5800 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1962,Z7070,Z1962,Z1962⟩,(R u113 Z2719 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4248 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5838,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2022,Z7115,Z2022,Z2022⟩,(R Z2782 u126 126)⟩,⟨⟨(R u8 Z308 8),Z5253,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1388,(R Z6414 u94 94),Z1388,Z1388⟩,⟨Z2206,Z7462,Z2206,Z2206⟩,(R u113 Z2934 113)⟩,⟨⟨Z724,(R (R Z5486 u62 62) u126 126),Z724,Z724⟩,⟨Z1588,Z6806,Z1588,Z1588⟩,⟨(R u109 Z2360 109),(R Z7658 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3320⟩,⟨⟨Z1021,(R (R Z5707 u62 62) u126 126),Z1021,Z1021⟩,⟨(R u107 Z1830 107),(R Z6960 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z7837,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5868 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2052,Z7164,Z2052,Z2052⟩,Z2818⟩,⟨⟨(R u8 Z363 8),(R (R Z5283 u62 62) u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1410,Z6478,Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R Z7533 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5537 u87 87),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1623 u87 87),(R Z6840 u28 28),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u80 Z2474 80),(R Z7697 u94 94),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3433⟩,⟨⟨Z1038,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1038,Z1038⟩,⟨Z1874,(R Z6977 u70 70),Z1874,Z1874⟩,Z2640,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4676,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z6042 u70 70),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),(R Z7251 u28 28),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2850⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5328 u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1503,(R Z6718 u70 70),Z1503,Z1503⟩,⟨(R u107 Z2269 107),(R (R Z7588 u28 28) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z933 u90 90),(R Z5559 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6867,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7748 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨(R Z1091 u87 87),(R Z5771 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z7004 u70 70) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2678 u124 124),Z3818⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5194 u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1306,Z6148,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7434 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2876⟩,⟨⟨Z618,(R Z5387 u124 124),Z618,Z618⟩,⟨Z1572,Z6741,Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z7623,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z988 u87 87),(R Z5660 u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1774,(R Z6905 u70 70),Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R Z7782 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3578⟩,⟨⟨Z1108,(R Z5811 u124 124),Z1108,Z1108⟩,⟨Z1980,Z7078,Z1980,Z1980⟩,Z2731,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4362 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,(R Z5847 u124 124),Z1153,Z1153⟩,⟨Z2034,(R Z7131 u28 28),Z2034,Z2034⟩,(R Z2786 u126 126)⟩,⟨⟨Z341,Z5258,Z341,Z341⟩,⟨Z1392,Z6426,Z1392,Z1392⟩,⟨(R u43 Z2221 43),Z7474,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u26 Z2950 26)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5506 u62 62) u124 124) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1592,(R Z6819 u28 28),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7673,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3328⟩,⟨⟨Z1026,Z5721,Z1026,Z1026⟩,⟨Z1849,(R Z6964 u70 70),Z1849,Z1849⟩,(R u113 Z2603 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4542 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1206,(R Z5954 u70 70),Z1206,Z1206⟩,⟨(R u8 Z2056 8),(R Z7193 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2830⟩,⟨⟨(R u8 Z372 8),(R (R Z5290 u62 62) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z6578 u94 94),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2239 107),Z7552,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5542 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6848 u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7708,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3439⟩,⟨⟨Z1042,Z5755,Z1042,Z1042⟩,⟨Z1878,(R (R Z6982 u28 28) u70 70),Z1878,Z1878⟩,Z2647,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4687 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1255 26),(R Z6054 u70 70),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2080,Z7266,Z2080,Z2080⟩,Z2859⟩,⟨⟨(R u43 Z531 43),(R Z5333 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1509,(R Z6723 u70 70),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R Z7597 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3153 u126 126)⟩,⟨⟨Z958,(R (R Z5569 u87 87) u124 124),Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6872,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7756 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩,⟨⟨Z1096,(R (R Z5781 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u109 Z1936 109),(R Z7010 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u49 Z2682 49),Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5207,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1315 26),Z6304,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2155,(R (R Z7444 u28 28) u94 94),Z2155,Z2155⟩,(R u128 Z2881 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5396,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1576,Z6745,Z1576,Z1576⟩,⟨(R u109 Z2323 109),(R Z7644 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3255⟩,⟨⟨Z993,(R Z5669 u124 124),Z993,Z993⟩,⟨Z1780,(R Z6934 u70 70),Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z7788 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩,⟨⟨Z1112,(R (R Z5816 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1990,Z7090,Z1990,Z1990⟩,(R Z2756 u62 62),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4382 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1157,(R (R Z5852 u62 62) u126 126),Z1157,Z1157⟩,⟨Z2043,(R Z7142 u94 94),Z2043,Z2043⟩,Z2797⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5268,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1397,Z6442,Z1397,Z1397⟩,⟨(R u43 Z2225 43),(R Z7502 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u80 Z755 80),(R Z5522 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1605,Z6823,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7678,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3375⟩,⟨⟨Z1030,(R (R Z5730 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1859,(R Z6968 u70 70),Z1859,Z1859⟩,(R u113 Z2613 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4582 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1215 8),Z5982,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2060,(R Z7218 u94 94),Z2060,Z2060⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z434 65),Z5298,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z6605,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2244 43),Z7571,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5546 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1658 128),(R Z6852 u94 94),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2499 49),(R (R Z7735 u28 28) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3464⟩,⟨⟨Z1065,(R (R Z5759 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1885,(R (R Z6994 u28 28) u70 70),Z1885,Z1885⟩,Z2661,Z3774⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z4704 u62 62) u126 126),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1292,(R Z6074 u70 70),Z1292,Z1292⟩,⟨Z2087,Z7411,Z2087,Z2087⟩,(R Z2866 u64 64)⟩,⟨⟨(R u107 Z557 107),(R Z5339 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1515 u94 94),(R Z6727 u70 70),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7601 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z970,(R (R (R Z5579 u62 62) u87 87) u126 126),Z970,Z970⟩,⟨Z1755,(R (R Z6891 u28 28) u70 70),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z7763 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3545⟩,⟨⟨Z1100,(R (R Z5788 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1955,(R Z7023 u70 70),Z1955,Z1955⟩,(R u113 Z2712 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5225 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1325 26),Z6334,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2178,(R Z7450 u28 28),Z2178,Z2178⟩,Z2885⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1580,(R Z6783 u28 28),Z1580,Z1580⟩,⟨(R u109 Z2327 109),(R Z7649 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3310 128)⟩,⟨⟨Z1001,Z5682,Z1001,Z1001⟩,⟨(R u43 Z1789 43),(R Z6940 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z7803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3618⟩,⟨⟨Z1122,Z5823,Z1122,Z1122⟩,⟨(R Z1994 u70 70),Z7104,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2763,(R Z4200 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26650 ok26650)
