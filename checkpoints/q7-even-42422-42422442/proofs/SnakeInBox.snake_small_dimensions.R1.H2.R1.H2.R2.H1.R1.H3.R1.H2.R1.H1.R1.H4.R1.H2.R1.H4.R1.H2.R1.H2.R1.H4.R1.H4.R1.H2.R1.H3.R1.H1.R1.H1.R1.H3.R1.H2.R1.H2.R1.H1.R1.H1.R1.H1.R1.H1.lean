import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 57349) (lf 57349)) (node (lf 3288686631) (lf 138550545711156) (lf 3288686631) (lf 3288686631)) (node (lf 1744981) (lf 918839882200645686) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 103365100175396) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1006739467) (lf 98966985670684) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319574676) (lf 810740295393411100) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369941) (lf 122608298328076) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 6567833613938326896676) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237139) (lf 918841538447507508) (lf 1237139) (lf 1237139)) (node (lf 97926681079912863791333380) (lf 9297915704756752678942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 81373255860236) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 104465013604394) (lf 3195149) (lf 3195149))) (node (node (lf 3691307015) (lf 1144052856904466556) (lf 3691307015) (lf 3691307015)) (node (lf 121510062301381) (lf 8265060171711282511912) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930667) (lf 846773496498749454) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 12752224312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 7583703081) (lf 123158187999296) (lf 7583703081) (lf 7583703081)) (node (lf 729111) (lf 1135039055815114806) (lf 729111) (lf 729111)) (node (lf 68727329415253) (lf 882798996190953514) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887797112474035109892) (lf 136352529055772) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279136297) (lf 131948911886364) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 1062965521542905892) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 1098968476816965668) (lf 16980599019) (lf 16980599019))) (node (node (lf 253979) (lf 123151745310774) (lf 253979) (lf 253979)) (node (lf 15503794375) (lf 8855247890182446678046) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 7674584201973245181964) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 129753781469226) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174537) (lf 92369580261406) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806735) (lf 954862082686615596) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167116) (lf 801728704534691860) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3490127) (lf 16375513144) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 1335350) (lf 13221568645) (lf 13221568645)) (node (lf 3691405331) (lf 131955086458956) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568218308758) (lf 9298113881832055013440) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 139104933028053) (lf 1310776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113810124955783) (lf 1008913529518686238) (lf 113810124955783) (lf 113810124955783)) (node (lf 16912982196) (lf 136347495350300) (lf 16912982196) (lf 16912982196)) (node (lf 876647) (lf 129756533588076) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 93469628776486) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 105014166282383) (lf 954873085252239432) (lf 105014166282383) (lf 105014166282383)) (node (lf 128106595131529) (lf 9150449838557864919070) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 792710503989641228) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211569) (lf 12617908272) (lf 3211569) (lf 3211569))) (node (node (lf 97318121824393) (lf 11274731560) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 1117005965339246636) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 846770198366470164) (lf 140203907735759) (lf 140203907735759)) (node (lf 3440987) (lf 16376119412) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 136354475212896) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 8265069198701746569292) (lf 2056413) (lf 2056413)) (node (lf 8121147447) (lf 1099008062188847212) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509573) (lf 1144006675268616232) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691421873) (lf 1144030862041055260) (lf 106115691421873) (lf 106115691421873)) (node (lf 8929278100447367282850) (lf 1062937482117349384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148553160883421374) (lf 12752044070) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 417827) (lf 1080980471888609364) (lf 417827) (lf 417827)) (node (lf 59928820162635) (lf 9371954882630858309662) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 882809989965053964) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 104465550475314) (lf 3440955) (lf 3440955))) (node (node (lf 11476942986) (lf 13825065004) (lf 11476942986) (lf 11476942986)) (node (lf 132505178595529) (lf 1116991671687888948) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 104463537209364) (lf 62129722695761) (lf 62129722695761)) (lf 3228009)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 7449485351) (lf 13690830902) (lf 7449485351) (lf 7449485351)) (node (lf 102762089264516544363790356) (lf 1116998268757737526) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587504) (lf 1098968479770247204) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5033517067) (lf 107215269134364) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796951) (lf 1008898681950502940) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369885) (lf 9395920908) (lf 8389369885) (lf 8389369885)) (node (lf 16712122612) (lf 8560081973902582349860) (lf 16712122612) (lf 16712122612))) (node (node (lf 10805764245) (lf 1080962877555081268) (lf 10805764245) (lf 10805764245)) (node (lf 125908377215173) (lf 918821190502809630) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 792721504743063564) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 104466222497834) (lf 3178773) (lf 3178773))) (node (node (lf 126455112851618) (lf 12080021532) (lf 126455112851618) (lf 126455112851618)) (node (lf 130306155323533) (lf 8265096200508301541416) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 855781795265134606) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 1540152) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 62126769446957) (lf 139650862661696) (lf 62126769446957) (lf 62126769446957)) (node (lf 581655) (lf 7527172407557188288576) (lf 581655) (lf 581655)) (node (lf 66528305913909) (lf 11409817642) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9463480452) (lf 756694358199435294) (lf 9463480452) (lf 9463480452)) (node (lf 11511056563710617616424) (lf 864790088797028380) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843297) (lf 14161362986) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 1062952877159186468) (lf 2072701) (lf 2072701))) (node (node (lf 1279038238836817932) (lf 138551552344118) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874309) (lf 900806791724974110) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 855775198061051916) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 8707664940288851722288) (lf 3522847) (lf 3522847))) (node (node (lf 26940786647049) (lf 105563719991326) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 1135006070465789996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598604) (lf 10738630676) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3375445) (lf 1062957276816310340) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (node (lf 133052988022946) (lf 116562057658446) (lf 133052988022946) (lf 133052988022946)) (node (lf 6510288969) (lf 9372026958916594040896) (lf 6510288969) (lf 6510288969)) (node (lf 136905641074869) (lf 129754989854828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113260302033034) (lf 1134996726899245086) (lf 113260302033034) (lf 113260302033034)) (node (lf 17047224511) (lf 1080969471201902620) (lf 17047224511) (lf 17047224511)) (node (lf 1925349) (lf 1827004) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 8560081975002093977638) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 1135017068199903304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1044945627757707400) (lf 9298059819944828796958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 96766418878476) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326259) (lf 1098982774495150128) (lf 3326259) (lf 3326259))) (node (node (lf 128104984289445) (lf 113260972589096) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412361) (lf 1144030862041055276) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 6567833605142233874452) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3375457) (lf 129755526299716) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188972292462395396) (lf 16644595832) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363716797751741530132) (lf 138554572243056) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728715) (lf 9371954907919625748556) (lf 1728715) (lf 1728715)) (node (lf 7986798647) (lf 747687701855387684) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371454885892) (lf 113262784528428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115624304816) (lf 1117024657037197340) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 96766150443016) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 6567833617236861780010) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 9298275992726942973982) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 8707745985290935238668) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 104466222563378) (lf 3375425) (lf 3375425))) (node (node (lf 128654337392778) (lf 16643981356) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353737) (lf 8265006135112823734324) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 1062952876085444628) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 7449436175) (lf 16107044918) (lf 7449436175) (lf 7449436175)) (node (lf 1098999269653364932) (lf 1135019264605519926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679219) (lf 104464746020902) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 112163272884252) (lf 13624254603) (lf 13624254603)) (node (lf 11437512781245968695334) (lf 1144006672784883740) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14832804045) (lf 122607358967856) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 801730897383931940) (lf 2056315) (lf 2056315))) (node (node (lf 87970997764232) (lf 1144021519816441908) (lf 87970997764232) (lf 87970997764232)) (node (lf 7822338331541218279556) (lf 1116979577059901470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1062937482385784844) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 1098981674580869162) (lf 3326229) (lf 3326229))) (node (node (lf 1384489) (lf 13690830876) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 9150593959243499175976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 1062927584633225230) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375437) (lf 130854635290680) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 1335324) (lf 1409392645) (lf 1409392645)) (node (lf 12886352040) (lf 123158724870216) (lf 12886352040) (lf 12886352040)) (node (lf 2023635) (lf 8265060184905422045248) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 936846589766008882) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112159649513604) (lf 89620801306654) (lf 112159649513604) (lf 112159649513604)) (node (lf 172631513251866) (lf 1008905279020367900) (lf 172631513251866) (lf 172631513251866)) (node (lf 1585320401457348688) (lf 116011228856368) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065690716) (lf 12752027684) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10478164980977407000588) (lf 1008913531800387648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 1116979577059983390) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 846770197829599244) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 104465416257584) (lf 3260709) (lf 3260709))) (node (node (lf 57727112224777) (lf 116558836432926) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 136347495350316) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 846766899831537684) (lf 8523751535) (lf 8523751535)) (node (lf 3490133) (lf 15570796648) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1006706695) (lf 13826023502) (lf 1006706695) (lf 1006706695)) (node (lf 1482805) (lf 138552290541646) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 7600977402648716738632) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 130854635700334) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403094675) (lf 92369915920424) (lf 10403094675) (lf 10403094675)) (node (lf 17047216286) (lf 954875276826345500) (lf 17047216286) (lf 17047216286)) (node (lf 1925351) (lf 950373883738456132) (lf 1925351) (lf 1925351)) (node (lf 1720444884832075870) (lf 97867675353126) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12953329823) (lf 1008918479804039244) (lf 12953329823) (lf 12953329823)) (node (lf 5302231115) (lf 9150512888952648220702) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 103363488710668) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 8707800048277673082928) (lf 3359031) (lf 3359031))) (node (node (lf 1044931881915957412) (lf 136350717116456) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843418185) (lf 1117024657037197356) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983758) (lf 8707655917696434176020) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3490145) (lf 127557308317776) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188989886728839172) (lf 17046986878) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 134702322573477) (lf 139654889193596) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056347) (lf 9298276029010826690656) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 6494019616045590200356) (lf 17114783987) (lf 17114783987))) (node (node (lf 14295670933) (lf 131954482479148) (lf 14295670933) (lf 14295670933)) (node (lf 565315) (lf 1144052852273938460) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 8707655929791062081578) (lf 3326211) (lf 3326211))) (node (node (lf 125906229469349) (lf 1144037461594194016) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114947140) (lf 9297969753449839362088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 936853188043735090) (lf 3506497) (lf 3506497))) (node (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670284) (lf 9371810779537410097204) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312604388730732592) (lf 8707800032884510294036) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 3288703017) (lf 109964048269376) (lf 3288703017) (lf 3288703017)) (node (lf 9003002017000365523092) (lf 1135023662652096566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 801734202898137130) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 123158389325852) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813353) (lf 112155286667292) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 950356289404665892) (lf 794719) (lf 794719)) (node (lf 1007731) (lf 97867541135396) (lf 1007731) (lf 1007731))) (node (node (lf 10738630792) (lf 112163272884278) (lf 10738630792) (lf 10738630792)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 6567779557548658819084) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 12752076842) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241189) (lf 16107044892) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 9372026945722454507560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 12617629710) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359055) (lf 1062963868517138488) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 131954281685160) (lf 139651399532616) (lf 131954281685160) (lf 131954281685160)) (node (lf 1826967) (lf 9371864829330008408128) (lf 1826967) (lf 1826967)) (node (lf 136905641320629) (lf 12751994936) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2080497671) (lf 918823944785068062) (lf 2080497671) (lf 2080497671)) (node (lf 139101174472885) (lf 109955995058204) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 14161428530) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067180221) (lf 9003074047650059616292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1288081172555055126) (lf 1135014321366990912) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 128107132035271) (lf 7527136360068471586846) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 8560054939110678544396) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326247) (lf 11811618864) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999369) (lf 138549069316126) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 1008918473160097836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 90169885884436) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490135) (lf 16376103028) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 136353669906516) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007643) (lf 8855365006862502707272) (lf 1007643) (lf 1007643)) (node (lf 9298262528114529304756) (lf 13154648132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013756563) (lf 1008898686447255592) (lf 12013756563) (lf 12013756563)) (node (lf 21475369016) (lf 1144027563506122780) (lf 21475369016) (lf 21475369016)) (node (lf 1990891) (lf 13959323728) (lf 1990891) (lf 1990891)) (node (lf 140204578824383) (lf 104466222465062) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123158188531870) (lf 1135019269370642508) (lf 123158188531870) (lf 123158188531870)) (node (lf 13758980235) (lf 9298113863140357341214) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 104466222252044) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178809) (lf 8781713125362212110384) (lf 3178809) (lf 3178809))) (node (node (lf 1400875) (lf 442412) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 927840484519755828) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 855781795667787796) (lf 62129856946225) (lf 62129856946225)) (node (lf 3228003) (lf 130857453863016) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13490004101) (lf 107212987154460) (lf 13490004101) (lf 13490004101)) (node (lf 134702859460757) (lf 864777994168942620) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321741) (lf 9372081028500401651824) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 855777398694952996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 139651063988268) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 7527028273677414498334) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 6272559594774731063308) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 855781797144182826) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 1144046257687216240) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114897932) (lf 954855485616865320) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 846766899428884494) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 127555295051826) (lf 3195205) (lf 3195205))) (node (node (lf 59926672416805) (lf 116560312827956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 9371954894725486215220) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 765702107344224292) (lf 132507192074449) (lf 132507192074449)) (lf 3506545))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 3288686607) (lf 139650057355316) (lf 3288686607) (lf 3288686607)) (node (lf 64327403610133) (lf 927847081589604406) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057660081) (lf 104464611803172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2885787659) (lf 107214463729692) (lf 2885787659) (lf 2885787659)) (node (lf 1098977826827436180) (lf 92362600939548) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820701) (lf 950367282910494732) (lf 6241820701) (lf 6241820701)) (node (lf 13872496542763149099064) (lf 792723698129174564) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302679) (lf 954870335466537012) (lf 1302679) (lf 1302679)) (node (lf 97926681115941660810297348) (lf 9371702681051725103134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 738678309214519308) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 1062942977796014122) (lf 3244301) (lf 3244301))) (node (node (lf 6912663591) (lf 10603446300) (lf 6912663591) (lf 6912663591)) (node (lf 130306155323589) (lf 9150503887250951602216) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478765) (lf 855780695753490446) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375433) (lf 107764756545592) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 7583834161) (lf 131954281152576) (lf 7583834161) (lf 7583834161)) (node (lf 974931) (lf 1144046255204073526) (lf 974931) (lf 974931)) (node (lf 68727597867093) (lf 1044928582776586282) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797121270128132100) (lf 138549404860444) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737953542185) (lf 136347495268380) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 1062972118612672548) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 11006312484) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 123158389325878) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 9150395795362336374814) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 8707601870102859120652) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 801737494453698608) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999399) (lf 10603560990) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197556239) (lf 1008905279020367916) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399416036) (lf 87970862792724) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539279) (lf 129755124301932) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 548918) (lf 10000375941) (lf 10000375941)) (node (lf 7717969971) (lf 136353133035596) (lf 7717969971) (lf 7717969971)) (node (lf 6510288981) (lf 9150593972437638709312) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028021) (lf 12752224416) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86871016292486) (lf 1080953531370700830) (lf 86871016292486) (lf 86871016292486)) (node (lf 138551351550132) (lf 138546787041308) (lf 138551351550132) (lf 138551351550132)) (node (lf 942183) (lf 1540179) (lf 942183) (lf 942183)) (node (lf 1139548161054703804) (lf 792724797640802342) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035209) (lf 9298023791147809767454) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 846773496364531724) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244337) (lf 882809992380973104) (lf 3244337) (lf 3244337))) (node (node (lf 128104984289447) (lf 105564391079976) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535523156041) (lf 1008922871206674476) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 855777397621211156) (lf 140203773485263) (lf 140203773485263)) (node (lf 3490139) (lf 8560226106682844512324) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 138553498501216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 8855365009061525962828) (lf 1810587) (lf 1810587)) (node (lf 8523800691) (lf 15839002732) (lf 8523800691) (lf 8523800691))) (node (node (lf 46732801187861) (lf 1144021519011135528) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691421857) (lf 1080987063388209180) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 10738532360) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8707800042780114944038) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 1117009268907638868) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 9150666011339979096094) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255283307) (lf 1062953975060201484) (lf 8255283307) (lf 8255283307)) (node (lf 3506491) (lf 1062947375842525234) (lf 3506491) (lf 3506491))) (node (node (lf 15704875170) (lf 14227767340) (lf 15704875170) (lf 15704875170)) (node (lf 132506252353743) (lf 1135006070465806388) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 1062930883168108564) (lf 62129722695729) (lf 62129722695729)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 7449485327) (lf 13825065014) (lf 7449485327) (lf 7449485327)) (node (lf 102762974726248130400632852) (lf 1135012667535654966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919390896) (lf 11007164452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9597722763) (lf 109964249595932) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508531) (lf 1080956277062172700) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101305045) (lf 9396019212) (lf 15101305045) (lf 15101305045)) (node (lf 136905708437736) (lf 8707655926492527198244) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10134659209) (lf 1080971125033140276) (lf 10134659209) (lf 10134659209)) (node (lf 125908377247941) (lf 954849988058644510) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 103364831576076) (lf 15369543845) (lf 15369543845)) (node (lf 3227925) (lf 882808892466692138) (lf 3227925) (lf 3227925))) (node (node (lf 1035920284480454790) (lf 442396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 9150539916047970631720) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 8781451897892126474254) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162443) (lf 107764890763320) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 112163608428616) (lf 62126769446953) (lf 62126769446953)) (node (lf 974871) (lf 7822320312737077985344) (lf 974871) (lf 974871)) (node (lf 68727329300565) (lf 1062946279820984368) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 112159649513604) (lf 107212987269150) (lf 112159649513604) (lf 112159649513604)) (node (lf 11511308765289750364200) (lf 900818886352863260) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12986944728738600517712) (lf 1004400585250062384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 1071960076413943844) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164980977407000588) (lf 139651063988278) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120437257) (lf 918821190502891550) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 6494019602851450667020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 9002812845468741419056) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128485) (lf 109961766567966) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929432590) (lf 1144013269854748716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399366860) (lf 6493992585651732906004) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391829) (lf 13154877508) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (node (lf 1089970077883973778) (lf 123159127523406) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120967257) (lf 9298276011418640646208) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 134153036365940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 113260302033030) (lf 1135014319085289502) (lf 113260302033030) (lf 113260302033030)) (node (lf 139650863194270) (lf 1116998268757737500) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990885) (lf 129757338910828) (lf 1990885) (lf 1990885)) (node (lf 1139544861982818492) (lf 96768163708966) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8191210140627843104910) (lf 1135017070347386952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1044949476249747592) (lf 9371846796239801221150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899561) (lf 855781795130916876) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375413) (lf 12752126000) (lf 3375413) (lf 3375413))) (node (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434569) (lf 1080987063388209196) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 792714902036152340) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3408225) (lf 134153572876356) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152082650513412) (lf 16912769148) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996995749) (lf 139654083887216) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056403) (lf 8855446074954330406990) (lf 2056403) (lf 2056403)) (node (lf 16712130803) (lf 855775199671664676) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408787) (lf 116559171977260) (lf 14295408787) (lf 14295408787)) (node (lf 106115624304800) (lf 1135039055815114780) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 9127264264) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 792726996664057898) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044227608610) (lf 1117015865977405536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535388872717) (lf 9372080983420424912926) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 107761535320076) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1071960077353467954) (lf 3408193) (lf 3408193))) (node (node (lf 26941055131685) (lf 16912449580) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966728) (lf 8855301945472603127860) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992432) (lf 12617678868) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 7449403407) (lf 16643981366) (lf 7449403407) (lf 7449403407)) (node (lf 990909030104334484) (lf 1144026463994478646) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846332147) (lf 1062940782262845478) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403045515) (lf 116559171977244) (lf 10403045515) (lf 10403045515)) (node (lf 11437512781245968695318) (lf 98959536521244) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353237) (lf 116012436684880) (lf 16980353237) (lf 16980353237)) (node (lf 8523849851) (lf 855781796741529636) (lf 8523849851) (lf 8523849851))) (node (node (lf 10738647188) (lf 105564055535670) (lf 10738647188) (lf 10738647188)) (node (lf 8412634141899923931268) (lf 1144001175226777630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 10738565132) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 12617859114) (lf 3375389) (lf 3375389))) (node (node (lf 26940786663461) (lf 13825064988) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 9298167911833444024360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623227781164) (lf 1071934784022183950) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3391821) (lf 134153170223160) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 1597468) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685160) (lf 131954818023496) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728663) (lf 8855355995265201438784) (lf 1728663) (lf 1728663)) (node (lf 112434676557187076642734132) (lf 1062947379332612146) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13691363460) (lf 107212987351070) (lf 13691363460) (lf 13691363460)) (node (lf 172631513186330) (lf 1080962874132037660) (lf 172631513186330) (lf 172631513186330)) (node (lf 1585320401457315920) (lf 14161412144) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347548) (lf 7674728330355460833316) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873654419468) (lf 1116998271643877440) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135164195684672269221896) (lf 1134993975837900830) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 855777397084340236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 1044931877552980016) (lf 3309861) (lf 3309861))) (node (node (lf 31339370061833) (lf 123155906297886) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967695) (lf 139646432886828) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 855774099086278676) (lf 7584211023) (lf 7584211023)) (node (lf 3539285) (lf 1099008064067895404) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 139651802185806) (lf 31339638579237) (lf 31339638579237)) (node (lf 761883) (lf 8265060189303468556360) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 1556640) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 107213658439720) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 1008918473160097820) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1062965523690389572) (lf 1990887) (lf 1990887)) (node (lf 1720444884563640414) (lf 104464745168934) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15100813471) (lf 1080976073842098252) (lf 15100813471) (lf 15100813471)) (node (lf 99740291179273090748661770) (lf 9298086841542593069086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 1062926485121597452) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408183) (lf 8781587024572645507120) (lf 3408183) (lf 3408183))) (node (node (lf 1044928033423917192) (lf 138549740404776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 1144046255204073516) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 9002803822876323872788) (lf 1974385) (lf 1974385)) (node (lf 3514795) (lf 8781713142954398154832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342520455) (lf 17046683715) (lf 11342520455) (lf 11342520455)) (node (lf 134702322573461) (lf 756691601501437980) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956932425629850) (lf 9372081019704308629600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 6567806592340562624548) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087049461892) (lf 136350381572140) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 581699) (lf 6641584558137745408030) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 720654015100207116) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 96768432144426) (lf 3350935) (lf 3350935))) (node (node (lf 810740302977712260) (lf 1144037463741677664) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344237589254090412032012) (lf 9371756729744811786280) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 134149814779916) (lf 16846282987) (lf 16846282987)) (node (lf 3522881) (lf 1062953977610338354) (lf 3522881) (lf 3522881))) (node (node (lf 59926403964965) (lf 109963242962996) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080987069898670280) (lf 9298077846437966217268) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107241) (lf 9003074038853966594068) (lf 132507192107241) (lf 132507192107241)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 4362477613) (lf 112163071557696) (lf 4362477613) (lf 4362477613)) (node (lf 729171) (lf 1117015860944044086) (lf 729171) (lf 729171)) (node (lf 9224480056519836713138) (lf 93469226237994) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 131952334995484) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 113254932512796) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1004399484933111844) (lf 778319) (lf 778319)) (node (lf 1007723) (lf 104464610951204) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 116561319460918) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 7527082316872943042590) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 738667308461096972) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 8707800044979138199594) (lf 3490077) (lf 3490077))) (node (node (lf 31339370061863) (lf 16643981340) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898083468) (lf 9372080988917983051816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 12751847438) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408207) (lf 1071986461069115448) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (node (lf 131954281685160) (lf 113263388508236) (lf 131954281685160) (lf 131954281685160)) (node (lf 2023623) (lf 8265096213702441074752) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 114359947362360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43432789794823) (lf 927831144039825438) (lf 43432789794823) (lf 43432789794823)) (node (lf 12886450356) (lf 112155286749212) (lf 12886450356) (lf 12886450356)) (node (lf 123709958095008) (lf 129757338239032) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527037) (lf 129753378816036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1288081172555055118) (lf 918844280247222307) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 114912455614601) (lf 7600923336363444011038) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 8707628891700623392780) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375405) (lf 882808892869345328) (lf 3375405) (lf 3375405))) (node (node (lf 97318121824421) (lf 139648580960286) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297806) (lf 1080976068271767596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 6494019607249497178132) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539287) (lf 13154893892) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 138552693194836) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608356753915930) (lf 8265096218100487585864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040562678857908) (lf 13959954512) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1220629) (lf 1008898681950724136) (lf 1220629) (lf 1220629)) (node (lf 21475369008) (lf 1008922871206674460) (lf 21475369008) (lf 21475369008)) (node (lf 1925315) (lf 720652915320127496) (lf 1925315) (lf 1925315)) (node (lf 1148555360443678942) (lf 1071960076548161574) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 8855446048566051340318) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 1062952875548573708) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277113) (lf 129754184122416) (lf 3277113) (lf 3277113))) (node (node (lf 368683) (lf 12885426220) (lf 368683) (lf 368683)) (node (lf 123709085573325) (lf 954862082686631988) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 8707664924895688933396) (lf 62129856913489) (lf 62129856913489)) (node (lf 3309923) (lf 134155988795496) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13490266249) (lf 92369915805724) (lf 13490266249) (lf 13490266249)) (node (lf 134702322458773) (lf 900806791724777500) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 950349690724188172) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164312) (lf 7674611236765148987428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080563207) (lf 98966985687092) (lf 2080563207) (lf 2080563207)) (node (lf 1663171) (lf 7822176178857304195102) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 6493920523659648335884) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 8707664936990316838954) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682161262724) (lf 1144046259834699888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 1008898681950617640) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 8707610878401625505806) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 9003074055346641010738) (lf 3227973) (lf 3227973))) (node (node (lf 59926672416781) (lf 123157382692916) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 9298239976024551850036) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 792723705108496420) (lf 132507192074417) (lf 132507192074417)) (lf 3228021))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 7449485355) (lf 12885426230) (lf 7449485355) (lf 7449485355)) (node (lf 64327135043605) (lf 954868679756480566) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 936838893184614436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5033271307) (lf 10939187228) (lf 5033271307) (lf 5033271307)) (node (lf 1098981675319459988) (lf 918826688060915740) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369933) (lf 950373879980359692) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 846773497975144484) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237127) (lf 1008905283517022260) (lf 1237127) (lf 1237127)) (node (lf 97926681115943859833552900) (lf 810734797835304990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 747685508469276684) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 1098971775351849002) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120682653817520134) (lf 11274616860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 9371864816135868874792) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 96766553096206) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408201) (lf 129754989428792) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 136352327729216) (lf 35737416605737) (lf 35737416605737)) (node (lf 679959) (lf 1135043453861691446) (lf 679959) (lf 679959)) (node (lf 68727597867061) (lf 1062942981286101034) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017453136196747268) (lf 138551552344092) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524816023605) (lf 139646432804892) (lf 66524816023605) (lf 66524816023605)) (node (lf 2089183) (lf 11140751398) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 882808892064038948) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579275) (lf 136352529055798) (lf 10671579275) (lf 10671579275)) (node (lf 8486430125394151096454) (lf 9297969747952281223198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 9002749775282748817420) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 846774598292095024) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 1080962874132037676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 1062937482922655764) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3244369) (lf 130854635929710) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 1597494) (lf 11074117765) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 138552156323916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385289) (lf 9150666030031676768320) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 107764757299268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927828394254614662) (lf 1080971123556745246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 140200686117023) (lf 139646432886812) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 1728700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 846773498109362214) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 105014031999119) (lf 1080973874818842696) (lf 105014031999119) (lf 105014031999119)) (node (lf 1044949476249747652) (lf 7600959365160463040542) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803301) (lf 855780695619272716) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 1044939578966605872) (lf 3162419) (lf 3162419))) (node (node (lf 128104447402121) (lf 109962437656616) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 1080980466318344236) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 8707628896098669903892) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539291) (lf 8707800059272789360708) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 139653010145376) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 8855446073854818779212) (lf 2056415) (lf 2056415)) (node (lf 8523800679) (lf 16375873652) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836931262867980292) (lf 98966985670700) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691323553) (lf 1117015860944044060) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315726437) (lf 90169080578056) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 8781587019075087368230) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 9298239963929923944478) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1098982772079230988) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 1098976173398360114) (lf 3522875) (lf 3522875))) (node (node (lf 128654337392778) (lf 15033172012) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 1144013269854765108) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 1098959680723943444) (lf 62129722499121) (lf 62129722499121)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 2886000655) (lf 14227767350) (lf 2886000655) (lf 2886000655)) (node (lf 102762974726246480931749908) (lf 1135017065582231606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367650955440) (lf 765703206855852070) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403029131) (lf 112155286593564) (lf 10403029131) (lf 10403029131)) (node (lf 65424767508519) (lf 1116985074618007580) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305037) (lf 122606553661476) (lf 15101305037) (lf 15101305037)) (node (lf 16712122600) (lf 9002803831672416895012) (lf 16712122600) (lf 16712122600))) (node (node (lf 10805764233) (lf 1116999922052169780) (lf 10805764233) (lf 10805764233)) (node (lf 117111747289221) (lf 1008893184392396830) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 882793497290637324) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 936852087995236394) (lf 3277077) (lf 3277077))) (node (node (lf 1035920284480454790) (lf 12885426204) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 9298113868637915480104) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630988) (lf 97866064740366) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244363) (lf 114361960628280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333661736) (lf 113263120072776) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103367511432038938879508502) (lf 8265042170506912530496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329169461) (lf 11812470832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112159649513604) (lf 810737553727979550) (lf 112159649513604) (lf 112159649513604)) (node (lf 172626681348122) (lf 918833285130780700) (lf 172626681348122) (lf 172626681348122)) (node (lf 12986944728738600517712) (lf 122607358115888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065756268) (lf 12617809956) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279072873654468628) (lf 918839888039215168) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729259970569) (lf 1008893184392478750) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 6567806579146423091212) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 97868346441776) (lf 3195173) (lf 3195173))) (node (node (lf 31338833158153) (lf 112160789856286) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967755) (lf 112155286749228) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 6567779561946705330196) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 1062963873886077008) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 13691543628) (lf 13221798021) (lf 13221798021)) (node (lf 1089970077883973778) (lf 131955220676686) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120901705) (lf 9372062987713613070400) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461493) (lf 1540256) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1812111379) (lf 1144003926154002462) (lf 1812111379) (lf 1812111379)) (node (lf 139650863194270) (lf 1135012667535654940) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 1728702) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 801731996895559718) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 927853686511222860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1044949476249731208) (lf 9298077834343338311710) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108474212521) (lf 8707664920497642422284) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391797) (lf 107763951239216) (lf 3391797) (lf 3391797))) (node (node (lf 128104984289417) (lf 123156577386536) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192783) (lf 1117015860944044076) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374734) (lf 846773496901402644) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3440993) (lf 8707908152260916215888) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205152082650513412) (lf 16913031292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460787) (lf 138555109113976) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056395) (lf 9298276022413756923988) (lf 2056395) (lf 2056395)) (node (lf 17114800375) (lf 8560036937906308562980) (lf 17114800375) (lf 17114800375))) (node (node (lf 12147925125) (lf 123156241842220) (lf 12147925125) (lf 12147925125)) (node (lf 106115624206496) (lf 1144046255204073500) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852630117) (lf 12617580552) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 846773498377797674) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 1135030262339436640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 810740295527727144) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 8707800028486463782924) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 1098981675117740082) (lf 3440961) (lf 3440961))) (node (node (lf 26941055131661) (lf 17046683692) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322191048) (lf 9150449850652492824628) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510795824) (lf 1062953975597072404) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 1360147563826987046) (lf 16912449590) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 1098999269653364884) (lf 1008919572671742006) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 11141382182) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 116561319460892) (lf 11476787339) (lf 11476787339)) (node (lf 11437512781245968597014) (lf 3624239132) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16980353229) (lf 1310803) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 8707664933691781955620) (lf 1024123) (lf 1024123))) (node (node (lf 10067542152) (lf 107215269134390) (lf 10067542152) (lf 10067542152)) (node (lf 8412670170696942895236) (lf 810734797969588254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 6272631652368769122316) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 1062953977073467434) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174565) (lf 14227767324) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707800064226900869260) (lf 9371954888128416448552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 104466222268430) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457357) (lf 1556536) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 10940039198) (lf 4630618117) (lf 4630618117)) (node (lf 16107577512) (lf 136352864600136) (lf 16107577512) (lf 16107577512)) (node (lf 1827015) (lf 9150503900445091135552) (lf 1827015) (lf 1827015)) (node (lf 139104933028083) (lf 11946688562) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 900809546275553310) (lf 1171471) (lf 1171471)) (node (lf 1414197356559417370) (lf 1116991671687872540) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 123709890896033) (lf 14966718512) (lf 123709890896033) (lf 123709890896033)) (node (lf 1711436585663037532) (lf 8707800041680603316260) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 1144001175226859550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 7231889365801174908940) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 1062946276330897456) (lf 3326245) (lf 3326245))) (node (node (lf 57728186064937) (lf 131951999451166) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532684431) (lf 1117002666804314156) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 8707601874500905631764) (lf 8523735119) (lf 8523735119)) (node (lf 3359063) (lf 15839232108) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764852231) (lf 14228414548) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579221) (lf 123159530176596) (lf 31339638579221) (lf 31339638579221)) (node (lf 679963) (lf 8855355999663247949896) (lf 679963) (lf 679963)) (node (lf 9298276040563618382004) (lf 1062957274937262148) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10403111059) (lf 954870334661230632) (lf 10403111059) (lf 10403111059)) (node (lf 175926222979120) (lf 1080976068271767580) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892547) (lf 13154017348) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 1044926379994841126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123708011454623) (lf 1117004870861127756) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893214411) (lf 8265096195010743402526) (lf 13893214411) (lf 13893214411)) (node (lf 136904835670185) (lf 1098955282677432332) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424567) (lf 8707908134668730171440) (lf 3424567) (lf 3424567))) (node (node (lf 1044931881915957384) (lf 139649252048936) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192777) (lf 1144050653250650156) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 96766955749396) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539297) (lf 129756331606096) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13490004103) (lf 17047249022) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 86864371630108) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 1144050661371822310) (lf 765702100364902436) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1237015) (lf 136352529055788) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 756691602441043998) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 846754804666581004) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 801734195918815274) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682362613922) (lf 1117024662070427760) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 100344827885064449117683724) (lf 864783491727278120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 765699907113009166) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1071961176865095730) (lf 3547567) (lf 3547567))) (node (node (lf 59926403964941) (lf 112162266251316) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898653896) (lf 9150593965840568942644) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 129752305074196) (lf 132507192107217) (lf 132507192107217)) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 7583703085) (lf 113262583201856) (lf 7583703085) (lf 7583703085)) (node (lf 729159) (lf 1135030259721961526) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 103365502828586) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 131954482479132) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953558569) (lf 116553870049308) (lf 35737953558569) (lf 35737953558569)) (node (lf 1040479) (lf 116011228758052) (lf 1040479) (lf 1040479)) (node (lf 17114833147) (lf 1044925280483213348) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612379) (lf 123151745204259) (lf 2080612379) (lf 2080612379)) (node (lf 6912794631) (lf 7822230222052832739358) (lf 6912794631) (lf 6912794631)) (node (lf 16577847527) (lf 846766899294666764) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 8781587021274110623786) (lf 3522845) (lf 3522845))) (node (node (lf 26940786663433) (lf 16912449564) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 98959670804524) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 738678309751390228) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440975) (lf 1099008059235991608) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 8855392024062220468288) (lf 1630359) (lf 1630359)) (node (lf 139104664576181) (lf 129753110380600) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301854223) (lf 954870333990141982) (lf 5301854223) (lf 5301854223)) (node (lf 138551351550132) (lf 116553870131228) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709957996704) (lf 14161526972) (lf 123709957996704) (lf 123709957996704)) (node (lf 139104664395965) (lf 134151425392676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282395) (lf 918844288233209928) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107132035269) (lf 7822284265248361283614) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 93467883945996) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506477) (lf 1062952877964492848) (lf 3506477) (lf 3506477))) (node (node (lf 92919941079177) (lf 11274649640) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 1144026463994478636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 6567806583544469602324) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359067) (lf 1099008064202113132) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 139652204838996) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 8855446071655795523656) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 1062977066146562152) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 1134999476013858856) (lf 46731190509587) (lf 46731190509587)) (node (lf 175926222979120) (lf 1080980466318344220) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925283) (lf 6272523563778688778248) (lf 1925283) (lf 1925283)) (node (lf 1148555360443547838) (lf 12617826342) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 319523) (lf 1135020366734786638) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 9150593953745941037086) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 1071960074803331084) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359035) (lf 134152230699056) (lf 3359035) (lf 3359035))) (node (node (lf 352267) (lf 13422362668) (lf 352267) (lf 352267)) (node (lf 132505178595533) (lf 1008905279020384308) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 9002812830075578630164) (lf 62129856913457) (lf 62129856913457)) (node (lf 3178857) (lf 134156257230956) (lf 3178857) (lf 3178857)))) (node (node (node (lf 900812293645844612) (lf 10939105308) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 846776247694688404) (lf 1008893184392282140) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321693) (lf 1004392886252634124) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466164280) (lf 8707628904894762926116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691241495) (lf 107214463746100) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 8264898036627138740254) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 855765302456254476) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 9002812842170206535722) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1134999473396039720) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 8781397854696597929998) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 129754318340146) (lf 3260741) (lf 3260741))) (node (node (lf 59926403915789) (lf 131953475846196) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 9372026952319524274228) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 801730904363253796) (lf 132507191877809) (lf 132507191877809)) (lf 3277173))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653839) (lf 13422362678) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632900) (lf 1008911876090232886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 1062939682751217700) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5033287691) (lf 13086670876) (lf 5033287691) (lf 5033287691)) (node (lf 31339772796967) (lf 954855485616750620) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 1062965519932293132) (lf 6241755165) (lf 6241755165)) (node (lf 136905708437736) (lf 855780697229885476) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 86865042833438) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 765699906978791436) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 11408965674) (lf 3326221) (lf 3326221))) (node (node (lf 92370185240710) (lf 360476) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960662733) (lf 9298086847040151207976) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930605) (lf 846774596010393614) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 130854501072952) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 138551351017536) (lf 62125695672361) (lf 62125695672361)) (node (lf 974919) (lf 1144052852273938486) (lf 974919) (lf 974919)) (node (lf 66528306044981) (lf 1098971778305130538) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9887797121271134789636) (lf 139651063988252) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 66524816023593) (lf 98959670804508) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826975) (lf 11140849702) (lf 1826975) (lf 1826975)) (node (lf 1144052860663513322) (lf 936852087592583204) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 86871821664394) (lf 138549404860470) (lf 86871821664394) (lf 86871821664394)) (node (lf 1646665) (lf 9371756724247253647390) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 855781797546836016) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061861) (lf 10603642910) (lf 31339370061861) (lf 31339370061861)) (node (lf 100948774286038799349235726) (lf 1116991671687872556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416012) (lf 1098966279941685268) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3293521) (lf 1556668) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 98968060313746) (lf 139651667968076) (lf 98968060313746) (lf 98968060313746)) (node (lf 8120901717) (lf 9298239982621621616704) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205941) (lf 127555966599272) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 113259295359110) (lf 1116999920575774750) (lf 113259295359110) (lf 113259295359110)) (node (lf 12886466718) (lf 918839882200645660) (lf 12886466718) (lf 12886466718)) (node (lf 1892581) (lf 1540191) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 855780697364103206) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191075032088930599054) (lf 1117002671837872200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 936859236700815496) (lf 9150485867354883948574) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789388457) (lf 8707655913298387664908) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309875) (lf 1062953977476120624) (lf 3309875) (lf 3309875))) (node (node (lf 97318121808009) (lf 112161460944936) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434573) (lf 1117009263874179116) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 9002776801278559600660) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 16644333688) (lf 1122313) (lf 1122313)) (node (lf 11363446580124630417428) (lf 136355548954736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1826971) (lf 9298167931624653324364) (lf 1826971) (lf 1826971)) (node (lf 8523800631) (lf 6494001601647080685604) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981059645083369476) (lf 112163272884268) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557105825) (lf 1135030259721961500) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852597349) (lf 855780695350837256) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 8781713119864653971494) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 9372026940224896368670) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 12751831052) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 11945836594) (lf 3350935) (lf 3350935))) (node (node (lf 128654337392778) (lf 16107044908) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353741) (lf 7822284277342989189172) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 9932570644) (lf 62129454063665) (lf 62129454063665)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 7449436199) (lf 15033172022) (lf 7449436199) (lf 7449436199)) (node (lf 134704470204565) (lf 1144024264971190326) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 103365234393126) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476770955) (lf 112161125400604) (lf 11476770955) (lf 11476770955)) (node (lf 11437233557518980268054) (lf 1134999473395925020) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16980386013) (lf 122606956314666) (lf 16980386013) (lf 16980386013)) (node (lf 16712106216) (lf 96768029491236) (lf 16712106216) (lf 16712106216))) (node (node (lf 10805747849) (lf 1135014320561684532) (lf 10805747849) (lf 10805747849)) (node (lf 8412670172896167502018) (lf 1080950779504066590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1044923083876270092) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 1062952877561839658) (lf 3293461) (lf 3293461))) (node (node (lf 126455045701766) (lf 13422362652) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306960629901) (lf 9371900844932887904296) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824881924623630630956) (lf 104463134556174) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342667) (lf 129755123646520) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607913) (lf 116561655005256) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728711) (lf 7600977398250670227520) (lf 1728711) (lf 1728711)) (node (lf 112434528969722038816768052) (lf 103366039699506) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13691363466) (lf 878300893987373086) (lf 13691363466) (lf 13691363466)) (node (lf 172631513251882) (lf 927840484519739420) (lf 172631513251882) (lf 172631513251882)) (node (lf 1585320401457348696) (lf 116011094638640) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436586065756252) (lf 1062953976670814244) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279072873654468620) (lf 1008911880586788928) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729796874249) (lf 1080950779504148510) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 765688906225369100) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 103365904629808) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999397) (lf 113260301500446) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 123151745204268) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 738671706507608084) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473749) (lf 13960183888) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 13691805772) (lf 1105927) (lf 1105927)) (node (lf 133052920774802) (lf 136353267253326) (lf 133052920774802) (lf 133052920774802)) (node (lf 761931) (lf 9372081002112122585152) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 129755124072556) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 3422724115) (lf 3422724115)) (node (lf 139650863194270) (lf 918844280247222300) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876131) (lf 1827006) (lf 1876131) (lf 1876131)) (node (lf 1720444884832141406) (lf 846774597621006374) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 8191210140077751713934) (lf 954875284275494988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 9371864810638310735902) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 97865930522636) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522869) (lf 8560226095687728234544) (lf 3522869) (lf 3522869))) (node (node (lf 792726454291169416) (lf 131952670539816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750395977) (lf 1144037459110920236) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341966) (lf 855780696156143636) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3473761) (lf 8781695128555888640080) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188989886728839174) (lf 17046683683) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 99517816152213) (lf 139654620758136) (lf 99517816152213) (lf 99517816152213)) (node (lf 1663131) (lf 9298240000213807661152) (lf 1663131) (lf 1663131)) (node (lf 16712130791) (lf 91270471270436) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 123158389325868) (lf 14295408773) (lf 14295408773)) (node (lf 106115489988768) (lf 1135043453861691420) (lf 106115489988768) (lf 106115489988768)) (node (lf 7315693637) (lf 12751798280) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 855780697632538666) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 8264952085320225423400) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 114358605185036) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 12617924658) (lf 3473729) (lf 3473729))) (node (node (lf 59926672416811) (lf 12080037940) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080978823360118984) (lf 9298023803242437673012) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312605488242360368) (lf 12751896596) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 17046683702) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 1135020364117164086) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 792727003643379754) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 123156241842204) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558581) (lf 109955994976284) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135030266232471756) (lf 1728672) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1040507) (lf 9002812838871671652388) (lf 1040507) (lf 1040507))) (node (node (lf 10738647176) (lf 109964249595958) (lf 10738647176) (lf 10738647176)) (node (lf 8412670172895966150788) (lf 7084360459103108497438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 6493992581253686394892) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 1098982774092496938) (lf 3440925) (lf 3440925))) (node (node (lf 22542605918217) (lf 15033171996) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 9298239969427482083368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 1062952875682791438) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490125) (lf 936856480001851448) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 13087522846) (lf 4630683653) (lf 4630683653)) (node (lf 16107700401) (lf 138551887888456) (lf 16107700401) (lf 16107700401)) (node (lf 2023647) (lf 9298077853035035983936) (lf 2023647) (lf 2023647)) (node (lf 136905641320661) (lf 12617777208) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080497675) (lf 900827138461597726) (lf 2080497675) (lf 2080497675)) (node (lf 1414197356559417370) (lf 105557411676188) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 123709958095056) (lf 1062972119552196658) (lf 123709958095056) (lf 123709958095056)) (node (lf 139105067245757) (lf 114360215797796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960965571011592206) (lf 1135012670153392192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485861384) (lf 7379562407478526738462) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 7674611223571009454092) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 1098975073886732336) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128457) (lf 136350046027806) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297862) (lf 1144024264971190316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332567834702) (lf 9002749779680795328532) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3424599) (lf 15973449838) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 14227767363) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 131955623329876) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007691) (lf 8265069196502723313736) (lf 1007691) (lf 1007691)) (node (lf 9150688575524852891828) (lf 1071964474192019524) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12013723795) (lf 1008898681950502947) (lf 12013723795) (lf 12013723795)) (node (lf 175926222979120) (lf 1135019264605519900) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892515) (lf 1062965524495695952) (lf 1892515) (lf 1892515)) (node (lf 140204578889919) (lf 11140530214) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15101075617) (lf 1135019267223158860) (lf 15101075617) (lf 15101075617)) (node (lf 15772262603) (lf 9150539910550412492830) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 9395699724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506487) (lf 8781695110963702595632) (lf 3506487) (lf 3506487))) (node (node (lf 1044931881915941000) (lf 12080021548) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12396716465226540220488) (lf 864790088797044788) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946257) (lf 801722101290909716) (lf 62129856946257) (lf 62129856946257)) (node (lf 3162467) (lf 8781713156148537688168) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11342520453) (lf 89620801110044) (lf 11342520453) (lf 11342520453)) (node (lf 134702859460773) (lf 810734797835190300) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321749) (lf 9372063014101892137072) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 846770199440212004) (lf 2039929) (lf 2039929))) (node (node (lf 2080563219) (lf 138551552344108) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 7379454321087469649950) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 855762003921321996) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 846774597889441834) (lf 3178761) (lf 3178761))) (node (node (lf 1026913085091496068) (lf 1135039060579942512) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947084) (lf 927833887449989160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 10738581518) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 12752142386) (lf 3178821) (lf 3178821))) (node (node (lf 26941055082509) (lf 113261777895476) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 9298167918430513791028) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 134150351650836) (lf 132507192107185) (lf 132507192107185)) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 4362477609) (lf 116561118134336) (lf 4362477609) (lf 4362477609)) (node (lf 974937) (lf 1144037459110920246) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 104465014456362) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887652997285959254020) (lf 136350381572124) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524816023607) (lf 123151745122332) (lf 66524816023607) (lf 66524816023607)) (node (lf 778271) (lf 122608298524708) (lf 778271) (lf 778271)) (node (lf 16980599027) (lf 1062939679261130788) (lf 16980599027) (lf 16980599027))) (node (node (lf 237595) (lf 123156241842230) (lf 237595) (lf 237595)) (node (lf 13893181639) (lf 8264952079822667284510) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 855774098549407756) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 127554758180906) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128487) (lf 17046683676) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523139599) (lf 918833285130780716) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127590605) (lf 765699907515662356) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457359) (lf 15838576696) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 442403) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (node (lf 2023575) (lf 9150539929242110165056) (lf 2023575) (lf 2023575)) (node (lf 139104933028069) (lf 134151156957240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113810124955787) (lf 1008895937332641822) (lf 113810124955787) (lf 113810124955787)) (node (lf 16913006781) (lf 123151745204252) (lf 16913006781) (lf 16913006781)) (node (lf 843877) (lf 12752224351) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 6494019617145101828134) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014166282391) (lf 927851487487967304) (lf 105014166282391) (lf 105014166282391)) (node (lf 114912455598217) (lf 8855301933377975222302) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 6567833600744187363340) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 1098981674983522352) (lf 3457327) (lf 3457327))) (node (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 1008919572671741996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 765693304271880212) (lf 132507192058063) (lf 132507192058063)) (node (lf 3391835) (lf 15839248492) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 131956428636256) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 9372026963314640552008) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 15570567272) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004465157) (lf 1135014319756378152) (lf 29139004465157) (lf 29139004465157)) (node (lf 175926222979120) (lf 1117009263874179100) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990851) (lf 765699906710355976) (lf 1990851) (lf 1990851)) (node (lf 1148555359906676926) (lf 1071961176059789350) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 9298167906335885885470) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 12617613324) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 103366038847538) (lf 3391803) (lf 3391803))) (node (node (lf 876587) (lf 13690830892) (lf 876587) (lf 876587)) (node (lf 123709085573321) (lf 1080962874132054068) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 97866467393556) (lf 62129856716849) (lf 62129856716849)) (lf 3211625))) (node (node (node (lf 1138699) (lf 13086588956) (lf 1138699) (lf 1138699)) (node (lf 1098981675319574692) (lf 1116979577059786780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820749) (lf 116011228561420) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466033208) (lf 93469494558756) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3691175943) (lf 864790095440904244) (lf 3691175943) (lf 3691175943)) (node (lf 46734412161093) (lf 9150341752166807830558) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 8707529812508821061644) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 97867943788586) (lf 3326217) (lf 3326217))) (node (node (lf 3691323431) (lf 1144050657881211000) (lf 3691323431) (lf 3691323431)) (node (lf 130305886871693) (lf 1144006672784998440) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 93468018163726) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 134152364916786) (lf 3293509) (lf 3293509))) (node (node (lf 11068532859376786292748) (lf 136351522422836) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728659) (lf 900825483422728246) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 90170691354660) (lf 132507057856721) (lf 132507057856721)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p31172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ae22483d50955453e7f28024a29b1a4c870514b891a0f9c25b51498a8a13848a3c5950d421b028a2c4ff02e942b608e8693210304b484090aca26f1a4c89b8fe6a287124c20a51418d2e44fa881c7690ee220943e9871f0fa2440c09c506987f241a289fc49d227d1ca63ba8728a27f1f243e888250fa61d74411877105661b4410282daa27b11c4362513b90161d5289cc66f0cd6138289bcffb21c144d68478138a267206440b86b0a2631da43b888250fa61c7c3e8813908a612ba86dd0db21c1422e8458822a25f19b4344512d8b820eda895c4a5058a052423886dca1e743cc38f51298d4a1a8c270461b87fa1a8c30d512787f2124420a512587f21052891c3070821448607e90c8a23f11ec24c87690f92205416d84b10bca1ac288ec7710e4e04ea88dc4f90b45446604d812ea22f0fe420851158fa61f42889c56b0be641ca888c0d3048d443e08f812ca21b0afc726510b891e1b12850c5452141442638f9107904a44163b482daa02f145427c9016a20710842575101847e3dba87fc6390c8e138287ec22305b943de33684a50c6a18fc34e90f6a1570fdc85550bf88f642fa87dc7cb1032205c87cc6950d5d3da611f8f68a1ef1b6c87ac5b90b7a1382878c49d21e143ce41287c8a15b127485650f1895e1f2441290ad8e3e208c85650af891242ba86fc4a121bd43be7f490ed85b243ae3e887d30ee143a62a7868c8f5742c43d550e78f9243964128822a1c712542ce86c6a1c3127433386cea1bf122c25d50dd8d9e436e41188250ed20b6286cc5b10da1435e0908695093e03f411f82b10ebe20643908138a1ab199c85a50d38942425a868c22305b5433e18f834aa19b403435750cb9032205a864c49f024204e2863c81b0f5a102a862c7cb1fd1430e3d887d3103e1aba860c3370f0b1eac40c8784a17f1a5435790bda01a3fa23d6c80b0f5942ee24190b787ee42da85cc2bf0c860aea85bc4430816404c7f450b5893a1a4c84386cf2167205c858c819104d42be24e8693210e205c40c8721104e42b609c842b0d9d42ae20587ad10161c5c09650a982a2429e0818112a14b145436d50a38d5e12bc806d00d102d428633684a50a76138435285b90db5427e1fc8645202a138284ec6350c7e138284dc7711fce1c9e3e98726a133206438a5097891e12ea84ac43f0d11424e3e887d3101942467f9908f85b2423638f908b904a1da2844c4a50cda1b72843c6930d5d421608e8ff3025a420e38f9081904a1c4a1aec35d08e516ae25085aaa0ff19b483ec6490d1141ee092814882db00e40b6507989220c1c2094525811e173a291c5250a4611020c6c1650a4a063283bc4dd09a201640c5507589f21562839c4f90b49079e0b381e6a0e315c40f3c08f03cd412e825872ca0b3146c82c40b3812e11ca057c0af001602ca1cdc5210aee0e6c0c7506f8ae2078a139c16904e541b62838652a0d7146c0e1904c84e7034c139824ca0d3122c20a50678aaa1a2a832c09503c9418e178836f06091dfe3e3877e86ff0dfc1c784728b1f17542c750618106029282fc2f1080a0c0a2c7c5610b1d4176040809ea0b7012c20780f2a02f17cc2ad418d80ca0632400c04b202d1bce37988008fc3200c3f0505980be063a380c8130e011b8e3718006828b051406147fb8ff6415e40187eaa0ab0bc427984050609414e0b1804904ea05ea828c70b10061c0a3a2c8110e891b2e37787fe8d871b0c23086ca80c30184220431785ee0c5a827c06508811ff628a855a8efb1df43f987fc8dd7033c3be86eb0e1a039a826c05f0315412e4098740a063058c81847ef8de61fba39bc8110e6d41260b1804d0a1605e2823c7e70b21411617c8061076a147c192456f8ada15bc23947d982c61f6281fc1bb02c641140bb84c7099240fa822c0090016062c26881e48eb31d144088758a0870bdc026850b0625410617b804d0a160c52387c0e70ddf1bbc3875019809e0632002c16103460a1c80c8005048940fe0c5839b802607921cac39b08be0e5281ec7ed0e0b1f1c382503b8e0640e6401877aa06f058c026850b02ed40d63f5872f90061cba819c57b0132079a126c61504991f662848615049a00340bd46e78dce1f642625031848e092400684cb02f516ae24584b88b4f169c26485aaa05f209438f502d8a061b02065c42d0e46202c3db40c98192004c0655029a05a40a41e883c3149940b68148a33078e28b2815c9ff14b218b45365029947629041e58a2aa04f02540f4c57103d11e263fb8788a04b0fe42205023894212ea1dec4a30779408604780a8a03f15dc2e5501d98fe3204220501b8af2079280cc5130309405e17b840f0a0e0c5a80ac5750ae611ca809c7cb0a7320643d545378a7212fc29b50118256403e3d6880b0e2d403640c87ca8f430d441b946f58dea1e82805c4a107be401422f84b6a013128c18f835507b20ee2803c4a107be0ef618f83bca00b0c7c25083df0771400e25083e5091a12da800c3550721173e2bb81e88b9b173c26885cc9fff127c090869702763ff63678ffb8e4e1f4c4164ff9823e0ac27fbc09703cd3fd615282d88b3316642cf84e09fe7127c08e8fe69fe30a5c7f7c23f05253fb621d807b06913fae11f82689fd312642218477095d3f9e07e81389fcb023404884729fc7034c1254fe182b605b27efc0430155) (ReplayFast.packedGroup 6 0x10f41a548eb8c46239634a90a28ee712341ed83908d9f206440b86ae85bf201c33d423382c64512118c2310d9e0b7c336823313b626f45e488eb04563d0216fc9db137a1dcc4ed811f04621b3c47284a5137a23ac11582df212e054c4d182d50ed2209438f90c9084227a429591e285bf26f41158bcd0a560b7c3b6880b101208ec5e689bd175e47bc7978447057610545e148eb8462279a472c9bd11ca0a9c1518bd1174e08ac8e887d18fa21f4c3b882da91cb087c4f4849923864572411c0db22491b3e367823113b626f4411829d175e472c8e6823b05963d2a411c9db04621b3c08f89bd10462f4c5e7822b23962c4c24f82d521362eca411c9bd13b608c436788232396473411d82cb1e61208e34b849d179608ac16b8769104a208c86c4773854e0a745d8475581b6044a367c9db046226f43aa82a30ee610544f684990d2e44fc20f84430d9e2f14411822b220d1dce24c8ba5175608ac34b913f05b6107c3b986cf0eea20ba3c3c443227d1a86350869f09c11d5623e89db095208c44de87870eaa2efc5e9822b05be1dac3b888190fa61c543e8910f1fd2036c5e04787893245743e887d30ee22efc16f822b17a50cd6405878684630cd44ed89bd04623f9c2a787830cda1a1c32086432172187434e9089058e460408f869d0cda129436d847d223a0be48fc88eb11ca110c8eb4fe7937a276c19a8fe70461460647688ef23f13f9e34e866d094a1b6c8448bc91fce0b1c88ec1030882117436385f7043e32ba7f3c69d0cda129436d85c10b7a0be4192801723f12f2685c8688978346dc5e4423193b626f4118829d13b108c64ed89bd043e0b241184bbf8d2e44fc20f90dc976f1f5438ed10f0a5b1dd438e433593b626f419a852d17822edc3c1811f177e0a9c5e64bbf8f062c3434e84a5177e47ca5e0d1cb13ca276c4de8bb793d212648d8915c8a5b26f42968783891e45a2296c52d0eab2f345ea8697227e107c22190dd178e0a8c20a8ba68a5b0a9c8df9185179d0cd64ee8bb7094a276c4de8bc1091e12dc8e583e3134627a408e849f07820a9c296844d223a197419a89d923023f9a19ac9e113b20c6c89080fd0e3e1c8c412880b0f061d5419a819d0529447634e84a50db617e42fe821f1e652f064de89db178227925dfc49f0b822efc10f80bd2239468631e864d21e92ede4de89db178246845da8bb7054e461624e9184a34326f44ed91a12396268c4f4849f054e27b48c2c697230946865e68bcf0a5a1134153865f0d2e1a044029157904a12748d04bc18932483434e8bc122ae2ed25e0c49908922f0432e89e9054e4574296920a9783129436d85c1178246c63e887d30ee246c25e0c44908fa12648ae84ad07922f028d8d1b1176246ae14e91aaa41b48345da8bb7241f112c89f520d8932112489f8bd522af0a9c8ab513f823e11f424c8697227e12ba905d0930d01482641288232401481e4128823240b1a5c8a852038c861a22900c69721c142c633391f723d21d7e858875ea3ff11f434b91fd823e43c687891fb8842107c7fe51f98cda43dc34451f78d2e45528fac6430d1d47ce16386dea3e3112c34b90f0a3df0a843308680a3db206438a812ea3d71e643c151e98d2e479e24e86ce88130fdc20451e5889611f4873c65f0d2e12748735183893e460a8f1c49f05ba1da43b6882510161c7c404813908561a028f0c12d23bf42643b551dd8e46202c3aa91aea23b447416a50ab890642aa8edc29d04560b728ecc68d0a3211028ebc0e321554756071812ca3a7097409646ed800e1f1c37651d19fd22f1c20ac64f0829173e0b385cea2870fe48a151cf893e3f9a896c31f22591ec63e987b08f3320943cc423184623cc28e6c22b13cd07a60b381e8a397123c25dc4a102a612ea30dc6870c3642828e4c45908a204b28dbc3f9236d471e210841f052946fe15391bea38b0fdc22380e30c52120c205512387f2448a83cc3f920f1470e3ea91c1a2ce0b7a8dfc49922ba1f443e9877123551fd63fb87f4a37b12542ce86c0a37719bc29d8686a37312543604411861210428dac6430d8646d434451b78c82450a20ac3f9092610528dac59b0b2a44e28d9c4950d8d46c615391aaa35f05fc14a51ad87c20ef28d5c21f05b91cfe3fb873ea26b127c89a51a987f210528d3c67f2323464440b51a5a1961daa8d1c6971ffb12747fe50dd893a43728d0c8230d9d467e349919d8c4a428a8cdc35508e546663e887d30ee243428cbc63b09c1465624c847b0d26439a8c9c0e3090618a485551919032201a8c7c71b0fa6207a8c6c695231718943574ffd9ffa04e28b1c4a522c5462606d812ca30f0fdc311840aa30b197c86e51838272460684682dca2ff0ecc064508ba1160b6a8bec49922ba1f2c40c871508fa45ee06d910ea2f3188c87c5177823e45028bac65f2169428e24c844b08f6428a149c29322e70ac43a9917190321d7a8b7c3f705fe101a3a8c8250ea11ed641287b5085945b6338867309c1423e8479120a2d71164870516989420fa425b51678eea1dca8b2c82b0f3f1fdc3cf51638d3a1b728b0c64f09261b1289bc49f226d3fbe330829b1fdd457e15c82eea2bb112c23e84aea2b71264330869721cf1b3c87384aea2b30a7c24c9157889611f487684aea2ab08fc7fc441581e210528a9c44d0a521a028a8c49d21b1)) (q (ReplayFast.packedGroup 6 0x4aee283830ea5730ac495bc76510410d661ac8398a56b1ca440752b3a22a2f02309c6130ca54ac6082807ca55f124c3209148a55b022c05452ab853619fa954c3c108760d2a953c31f076d16662cc92a58d421b02951c491224e104c30e82fd23f14a8622b8376a53f0474096529d903e4a6e88a84b0a53301cc0828114a52f170436d45958b36165294ac3510ecd4a4e9449291887e044a947c55123e94a362838314a23344641cc528b8636478a944c5510d194a1e02f818ea50b19e471e500187ba4002823c4c5208d4a0e336868ca2b702d48ad5281a1e612b293fc69d24fb19b436d527b80ce0462378c0db2171001e37880068a97152c270465b8636196a93cc07b023149de2858316a4eb01ec08a527382060562938c43f022d49be3cf87cea4db040c08b526b878a478a934c31f07e1499e17e861d222d49962469022a4c714542e550c185fe11fc8608408a2cb0e948b286d4a4c310fc0a4525f8aa21a3a92ec46d0731496e3ca8718a4b315542a58312a4af1a4c926c65f249949563cf8724a4a71a842395251885619fa927d1cd069149362d786d4a497010401d8394a493123c25b5247808602a28b5d02f21ca45ac8e752458c3a44922ddc35b0b760eda40bc817104d1f162b084e50a6616443e287de8f0b197c36a4337866e1e142035243812a173a920c697247f197c8f3523d8b6a1b4a91dc2fd0729208e30e8822a4630bfc91852398cbe465291bc31b074d48d60208310a467022c058523188ee188c7f49013a026101a917c7950f5d48b623b8629243d48ae1d591650da11fe63dd882c8deb1bd43fc52298cbe489e34991e6a44b141c189522386360eaa910c48f0971196e2d983aa8cab196c2658654a0973f84825822ca43f12b4809840aa43b14840c7521b816a0e9a90cc69d0dbd1bb637687bea42f13f41895215811e02c28fcd1f90cf5484e24584b68bd316142f452118dc61c22906c04d0a1605ea8fcc427066147ce2e091f18d3a1b6a89fd13f0db5478e1a883a4a3af0dc422b86b0a39b10ec346515d80960c4a881d1030145456e1aa83b8a2a316c436951318d264542896c4fd061d440e3728702a16f1ccc38280a6a15b0c7c1a2509f807a0104209405b80b61102837c30b222d418e06d8416a03318dc84f48258906475a40cc4892159204e24c91309023126488146eb84ae1baa405c1652031202609091f09007199c8d747f788ee42da3f9c44b22b51fc614b8fea8fd30f8489647e5844a47320b6c4f702d91f6e24490868faf12648ae47d382ca41ba2c7c4e50b1d1f1e0b3906e8eeb13bc831439b82ce0e6a09dc49f027512ce24c84b2848b0584122430185e20c02181c2f106050c16178830482d7056c0b543a789360e9a205c3f70815101e1fb8406881b0fdc20644b1893212c209bc49f026d1b4624e86d08dab127436a43ab89360eaa1d2c49b07490ea624d83a882df056c0b747658eea1d923a7c7750e9d1eee3e987ba8f171f4c3c5471b8fa61c6a372c8030dc91c2e401870a8df7200c37d477990261de2396c8130e591f1640987e88f2b1fdc3ca478f90161e3a3dcc80b10111ede40c87b68f2720643c9474d90321d323b3c8250f711d76412875c8de31d9c37847c38ece1f923c0c7670f011e9e3e387a68dfb1f1c37e475b8fe61d6a386c7f30e19131640884c486a720441a946e390221b8a3e0c8110fe113163eb84c48f7f1f6c262445b8f8a116a3dec7c108b51eee3e1845a8f731ef422d47b78f7e116a216c7bb08591e3e3db842c8f171ee421643538f160d4a3c6c78d06a51bc63c78352800f1bc400346e98dd2001a372c6e5000d474632f91c38d2e04847fe41858a2605760ae8184895712642554139893e04e2256c499095946fe0f184d903c246c600d824aa247124489146d3893a1b4a208c4930821429625290a4a0f7129c83d511182d2444284bc4a5212d415601b9054a0b3059482c506582ce4192826c165209914960b38524a04f059c813424d82d209323ecc2710fb14606290901ea037059c80d417b82c605ea0bcc16302f10c3e17b830e862b0bdc18a4ff782ce3fda0bac16302e905de0b1817682e7058c0b9418f82ca063a0f0c16703c112e625084b8896f128425b418b82ca062a0c4c1650311061e0b2818688330fe420c441387f2104a20bc3f9082d0c4617b831086270bdc18943b989460ee225ec4a109790c9617c832483c7059c0f141e582ce07921ddc4a307750ede25183b6877f128c1df46db894a1b6a36fc4a50dbd093e0b4824e849705a4125424782d2091a124c16904913f8e0b48fe2829b129c0a64147894e051a0a4c4a70291052e253814a8dbb129436e46e1894a1b828a5c69d211141c60b39070a0d70594835503382ce40ca8a4c6890d1e46ec3359148829f129c0a751458a9e1a1a208c3f90c961042852c673214944fe325863b21e916562ca916ca23b45c43904bcb8c5a2f2a883c4a1091a0f9425c50d989420fa425e50c78f96205e40c881720af122487c44af8912126438a84ae8ef7164482b877a8e2b1f2c40c8715217312248874bc38c5a2f0a84dc11d226d1e5e3e9879697970fdc2448bca9fcf1ec440f4bd38942452a5e8c4ff0ab52f2e35780e3218d2f260bf8edc978b19b4344868d0c72428238fc8250e3e473a5e1c48923ad2f0624c84ae977f) (ReplayFast.packedGroup 6 0x12949e193af1e724f148f68e111a5e07ac0f78d1b2326354a8f6c1ed03ee07ec8f691931d454f167b0823f13ad4ebe14d93af13ad4ed60f781ed276a464c6a653c3815e12547f280a90076010c08a53c183f63c529d7c69d0dbe384474b51ed9c223c0a8c9c56b0a0a4ebc0bd502d97ea0b9c7a54bdf9fca491a47dc2b9272a2fd417388fb17be3ae67968f3904ae09541298f5d1baa4d24747464b8926192c816911697bf2fd45ef8157141d209608f882497bf3ae45ef898b089623ec8b186710d3a1b7c5088845108243d408f93a72326283275cd14b14252f7e10e89d897b3058c0b38e7e91f72fd417382b90d3a1b7c47d8bdf173a076c10e8e111de523ee15c8aa7173a23ec47e8bf505ce458c338869d0dbe17042ca90f517b238449d38bdb09063ae40a88b149d73076c08f80bd02763bbc78a872103f647b2692cd251d7207ec74653bf9d1e349c0fd8ebaa77b398c0fa8e2897eb2fd434e86df1c224eee0ed8e28a76f40cc905c57720f73fdc2394e979e323d2c0f581ef03da3ac47df938b1acd38462bb81e297eb2fd48b193b71c22276270fc44b0a56482c5e04e11887e0bb47208287054238444de81c1022d2fd69db82b922962fd45d88e03847e2e9a5fad14b0572458c21f93b717ea380c83d823f1c3d380e5f0907b03c2076c70d825304ae09546fc8e272692367a5fad14b05724edc8b190d317ea380c74b5363956a08fc5604e03887e0bb408b811301b600f49b18be1271e38e41298e02a71f071c0b95363847e2ad47b2c47d21093a5e591823f16612fd65fa823f18351d4e090875326c537766ee8e971e5207ac74a4e9783de07cc7404e73803603ca6eecefb1dd207e47394dd79fca4e3c0544dad9bae377474b82631b593776130825f1bb9375e7b28dd704ca3a429dad3b51a3207ac69f53b9888e464a9dbc2b9272a38d29dac1f103da3a029d9c50502e94ec602180f2a75f003c008916c8ea71d4c8b882aca75b121c04e8130a50f14849434133a6aa3f82094c12908a604ca9d5d13f17814ea60ed8f12a74f124c2cd864b0d81387e5d381e11c3d4e961d4844f0959387e0ed8e1ea74711e425653a188f20f4c256539f808e48ca994c049009a104a981c4d509b6172a904c0fd0cc2112c89f9329178144fe90487c897e74c0c5e04ba98d8e44fc3624b9f9752161c2c28b9e97532fcc2c48ba8a73b11ec256539b86361e3a1d2c45707494e663dc9152a72f140432953958492186430b86dca727124420c46d38da63fca9c8c00901554e3e0218047082545962da831b06a245927ecc5291fb144fe34e8595227d4e368b686e0a717011499e53898116031a9c3c5330f861cd29c2c697267d4e0e8178ff2887b10f41a452f5a5ea473a9c0c1f91cf1195e26c8656820f048c0838148a6ff18b43fb537da5ae0c029bdc2490c321854362537982421a548b9475781fa4d8c09087570e4e04da134d1c501c608fc13453778a664dd603593738dfa1f8a9b8c3b307e14dbe01d80aaa6db0d441d4535da6c64d748905173847e45cc9b15261a046118c23082c524c24dae16286dca64f123499353698b0a1a543584fcb85fe188c7e5536785fe39629b2c31b01954d8e07e8feea6c31d94216535f89b216929aec7270ead48be23f82ff245d4d6e31288e4a34f11ec8d353598f76207a861c4810c46430c205535783b63c629a5c1e126954d563978702a6a7162c35851a78c4a469a9a8c47b0fe54d2e9a5935326a23bb29a9c1eb03ee34c29a8c1f11a854d2e742934b1ced4d3e0f581f91e1d4d360f98f3ca69707b468e534980924d1e284817aa68b11445e04339867211029a1c5190a2e1102984c4fb26114d0611f8a0ea67f4c7c256533d8a0a05ea99dc4a7094a0b4299cc65f0cc2285a99bc2ff08114cd67f39086a66718a450053318cfe424c256532f80160792996c81b0d654cae1f184b8a653114c2288ffca64f0f9c25c4be397c2188c5f151a7a34e4632992c11f091204ba94fc47d253d204e07e881305b11d263a487ef0b2140062ce9000a647197c990c69320ae42cc8f3531fa2ae1f2298ec71b0ec54c6e87992f8a18b42648625319892a16741c8474f89062edc7f442698f661d3c13453178c4619fa98ac54f06894c4e28d818e8e2b1c547f45311a0ae4c3e8658720a61b199c8a851a38cce468a970c48f25c14c2e02280a8a61313e436145f18a4e085c2f853078d262f2a982c45f096d4c0e8b587c8a6030f741dd52ff8c021a3a97ec041062d4bee17d8472a5f311dc25652f78b820eda97ad0f31fd11b4e7fd86d2a5c31a74336914b0db60b8c897868d0d8e18fc31a851525c14bce9409120a5e3199c8ca52ef8a2a44a2976c6dd0dc244bc34686a50d46145427d84e0a5d7048438fc71f0f914ba6090813aa5cf048434b90f0a5cb01140bd454d8cbe19fa2a1c5430a9a1382971c50125c315ac27047bf8f7e1dfc18052df8aaa1a3296ec58515314b6e0bb800903154b660d48f38a5af1e0439a4f4d9e9a10146ea52d58b8a170c27052d38a060c4a960c6db0b5a4b041d552d1824a02fc0a352cf8b5e1a4c87286d0a59b047409c52cb864a1102964c2ff1f91470e07e91c2a58f2054355522f880e48bc1bc52c585fe3432961c6950ecd4b063d1872902754afe07e914d0cce1e3c41452bd826e1c942d9879f0755))) (q (q (ReplayFast.packedGroup 6 0x1640c754a5879e4cfa32bc4c90cad09f60b1827ca9470f3c51954a183b60acaa4fc2230b660b5c2f787f50edd527616c91350ed61164865918aa93716cc9b65369890a4da4a4cd1a505b5433e1ef90cea92f08ac11489bca5431ac4620c4512541151e2c286ac8a7b14f42a391288be3073c2f881d297cf3104312862317cd31065f78629188152560f284c902f5524e17c83fb088117b62c485eca92341d427c9428a91f1324268855ca91b10cc08953c183da4f0279fcf3b1e7e522e2028dcca913015c01d807ca90f0f4c1e38a4aa90b209c8b882b0a9070fdc23f87b6a903224c44a8024a8ff221c442802480e34db437a85ee80df01bc00080708cfb19f420f8682a5870484961547d850a09f430a824ea8f722c44598024a8f3127c5058a11142a4da434a812106a24d62a3bc8c911960092587c5850b162c3aa3ac4850c460bfc87c8fe7080d4cde23f9336a8230594a08503583fa40d2a39c47d17e5387e3308e1e8ea708fc3a95471890a4da28b9c12122e548c62249230a45b112c91650c1888a43029a6c5710b4931566288c5498a70f34629521f88ee487a1a9c1eb26990bd617a83528f1b0bd43c650af823a42ba7c1c4a51f0523de15c88f6855f141c15753b5891a4ed29e1c103278531660318c58a7ab023c9ea538f807e4e3aa37c09503c11fa625287e882db056c0b64775806a1dd2930c15524c14d2613d9348a8db0a7c848546b888e3e12970d2e121a551a6158876322e21c9c4139450a8cf442409d546582ae437aa31c6730ce244a487a86dea8c340bc24f86952192048421287669f0b2f0c22c8bca9f070fec17c866d088135467c28d5106de3e0a47bc6430d85239e47388f712b216244bb490fa8c2240c311890ea8c318a43128964a18710dc23948f18886430a473c8e70b0a162c47848e792a6161c473477385ee0bec3b9545f8916445a7edc6231fb523a647488f90b5e23c2a2ec2f709be1334209911701e2194aa2dc6a708e53f3608584409bcb3f347a785d91f9d36de6d68de504a636daa2cc5c9077d515e0e38176a78f4f1c4b45455887a045aa29d30324f95146090944fa3ce10ac09c544d845e15440ea531987ba4c624a6c3c1262a4c6449fc94d078a0f3c49f494d929a0f2449e531985ee0bec98c544b85ee0bec24a859d073151266a08d5303de34baa23c2fb05f24bda98ac2f705f24c52a22c1c920394c6e98d8138a887038c24190849f0f190c8974eab9ed63e1c1298eaaa7d74fac2d0856d0db54bb684c90cb23921aca856c3e12159103e2458412855f103c18a42ad855e1164156454b8a82152a2b9c5150ae6138235ac66d25d91ab635684510d69510607e8136a87f12c4879813aa5b7146c0dd84ff25b550f60e48176a877063c0e94c8f83c2078c0058c8ea873059c0f284db00494f1602293c4991f13240bb4c8d991e3232648c08f03c1323e64881eb191d407627f8ccb808a05da21ac435086e10e4665901ca86f32b40fd8cbaa86b146c0c4543384f21a22a18c4ff039650be01f8176a85b0714a0b542b8e661bf4034542989a21692665c1fd1995509e0e6860504755096300823aa8470d0c03e54218a420622a0fc5610b21507601e807ca823146ca08541b80b2062aa0cc059030d505e02c94158a36062a8e1c667238530ae2248c2aa8274d5404f541183160064270540f817a04ea8fec4890d2a47f2a06c05100d1502e0e0940980b214840c554078942129c0ac415d80a60572a02c32f0a65500e2ee94018a1e14ca9ffc4a3094a15dc9ff52f988864be28cac667088646529ffc5210ba11ce63e1873885231484826428f852210ac14753fd806a0c0481d80a0a7f700b47f053f980ca017c1dc503589e24fdc81a8590a70f143c275938727ef00cc7f04317867e410a04cc52105ee059c2e786a10016025c04c831708e5130625f84c10b214fd603593f38f021bfa9f8c695091204748e78721213245c4865812f056607d43594c638b6a1b4262cc43f243a1b6a62acc5918aa0f2463153ef84be095474053eda7da097c12a8e94a7db3a7c12c8f6298a30f4c6284c53878e0f2c6294c51879a0f546284c59878a0f3c62c53eb8ad616829f4cda91c16097c72045bf8926190488b43238b7e0c8c1db5253892a494a9f3c34109fa010418a522f888a48ba9f2c4f90a021a1a049c0d1012600929cec44927394f8e22484b2a7c311f48768bc0a7bf11241ea933ea7bb350c74281fd1e794f6e34593d9822a4f5e02084fd06820c4a9eac04501614f4e44e852911154f463fa87ce862f124c24a8316a79f003c00e80a8a79b140c28386c2a7973d0475681f71abd4ebe9d78eaca7930a14069824ea05b4f248168d3103e63472816c1f520594f266ad8ea903e23c3a7d1c01f002202c26accfa31e1207d46ac53c792d614a44a153c58a0a05da4adc95b278a25141e9893ca78b0f541e7895292b725a44a183cb12b5487e221921e91f723ec7d353c382a2052298dc4432635387e1508e1ea76f05fc4df53b587b612da9d7cd5f03e23c4a9cac15721a547b62848174a3270274504502d83fa39da5fac04502e523ee8a582b9232627fc47d823f205a464c5fa82e705724e548b18431087e1a7436f914b094a4f0c4f493b51a963be40fd93b70d7e3dca8c9c8fb17ea0b9c15c939522c610c421f869d0dbe) (ReplayFast.packedGroup 6 0x147c2e5558387320e541aa83f2ab0339fc75d81f51a4d55fe1e48a1caafb0f54511557b88f6421aabcc3350f724a8a13ec16904f955de5138415143d55d61aa83baaae74034358557188ee101aa90c3552a420efaab7c6952adb161c358556b86aa0f741cb530186aa4c028cdc4a323350c361868412aad302f452855678ef21f7a975d2eb142955961aa83d9254d4e96392902f0f3e1f249d252f786aa0f7497b55598e3e12b28a7d559104d10ce2198105229d3fee7fd8136aac714ac8f751af8cc20a848d7556181b61022aafc2630259557634e90e2a3431a748de91a10db5556e34e93a728c5153630e854ca8c7518c36e46f5843a1bd2aacd1710565555e70581931c294ad6330829f2569541686e954705b13ffe08e92410d2e3ffc413882f22e2459ca8242af80960abaaaac22905b5554e0fe8e2aaaa3204416d554f87aa12caaa6c50b0629552e10d8aa4a56b3fcc95a9152a7c7104c9129124a4d70c6c9f187c90f3249aaaa4d2b30ee1304622587690ee2439488a8c10aa8f1dac84c91c8aa8b204416c55438c9e41a2aa0c61d20d154fe81790c8a37b1a748de553d88c21b72367c69509021b3aa9dc7b9255554e618d83c3066546be07e91aeaa6f140c2809116a3bb03f48ee91ceaa6b0f2c37ac31b017a1bd295ec3cb063602f495e55338912162ca94918f0d6154c626885a28f5748a43d591869dd715fca2481f503f63baa88ed11d05654c5e22393168f13188c3c4552b888e464624086230cfe464487c4c178776305aa8ac2db2a03477c0974e39859e38e29a2c02d02dd308652d8a3705fe2912608d345247d0c4e18995011822308414f812105b61da43b5902f2132432407a81131586036c078812d09063062610c2d3026a0b1c71c4c11aa2a0c4ca808e41054e0a7c5be952b18223082a97c22314d154b610282b298234c9c86c90df1822303460c831126cd54ae03b80ed023130861118c20a30703f48c15529890e027409755158626298c1898813142953b611e82b0a0a341440515469824251a22d5d4ed05b10c4e18985ab2a2a51b450755158b560c4c4cb5507a07a1642387c0cf0e1d0c2e1858418a9c71eec3b15479a1f22084a3ad16721a116ae22595072a150c4e189951913150c4e189862328f10c4e2d584bd07ce51b4a808313141916ae24495010b56538c3119474a9c751b450680f1224e1874a3cc48928eb43e440a881f205e1c6ca8a45ab891251b42d583f7088e188c504947929c651d450345aba8da540450685ab0627122c078840f224a141c18981188fcb1f94a4b89ce8e8f162c04e8d108e1f1c3c3a35179890245e2a70c0c91aed1bd62d986f48d57017c061437186e253843555109a21204e2a93d4e70b820f8c22f8461076e10ec36d52a18e3214b43ca882125414a2e1e1928aaa4b02f41119466a4b7496c1b955238896542a8c3c481230d54862178472aa3f4de455f43a9817a0ea2a8ec48121f1546e40890d0aa330a7c84755178d2a52643575511891a5442a8ac11d027204b407a8754aa2743aca85551187b612e2a87c0db21555436236846122460c1c30985010721542e23d8bc0a663112c99846f58bde1bd41d551c1a382203aa4ec625054a0b643b687b924a252742299134a4a3108492854eda9da44d2a83c7c90faa40bc3ae91672a0d41b6209906d2249475e24291d6aa13463c09754ed8eda1084a7643318a5211343dc8331084e454aa83c1210d2a04eca82c2db2a07080c159550185a60af4726436186c21ac23c4c3d10f11204e225829f102553fe4f8829b14091e2623f82ff0a521e22a55d02f01fa04849618137069e52aa3c4c44d0f1153f605e83a6a9f71a74a7cc2c70db953de2429352a9eb121487c54f38c9a18f427054f1854a0484a788421226953c609082a51fea44d4a76876ca9df0f8c9094557a14a155a8fcc2a523091ebe1ef84b68f13101c3d785390f12201c8fc54e3824243e440a902f28c20d3ca71813aa9db1ee4928530fa61e4482a75c5850b1227aaa74c31f07be0d1a933c21b05b91a0e38086f886631ee419a868324ce0cc2a73c3e3096d539687a86daa9c702d480254e185fa1874a2f51d1a3a22fc2a6fc61d050119fe330829f0cfd537627c8556a9b70d44a4154ad890a52b2a6cc6230d5d1fe634b87f92481526e1e380bd026e4954a4d52b9a57243e2a6bc4cd09aa156233ac4d509be19d4a49545b89be136c17d945aa9ab133426a8556a8b3135417c84db05f651620eac319295505f60be852700f60752a69c057018549de0269276a9a317d436d54cf86a25336a4188268f7b1e3c3de54cba79a0c3aa64c04902f10ade280934c82c3057c0b082b6a98f012499e53c9a79209faa62c08b01854d7e0c3818900c6148a189c33f213e0c4a227c4cb26bd0de6819847286eb0dd42278378a42f0cf490b54c38a16414a8c3c447230d194e26484d90ca5530626484d90ca1308e3308c22a97f0744a5381d69b6b378c6da94bd84a6376a961c49f2585316e223844d18b552ee1e293a2a97314240bc54b78a021942a5ac69d0d8d4096251831f204952ce40a94b1a1ca4532a57c44b08f218a48094bdb8c4618945ed54ad8d2a4d4a934c3c51491308e32f8c2286930d24934834ca95702d41df52ab8cc24aaa809c3cf05fe404c25654a987760efc18f83f4a94f)) (q (ReplayFast.packedGroup 6 0x1e24486950242088c86895252b5a519ca8a87690ed603dc07d80810eba518484c90cb056615a485c94710062001a3d1d4d1249104de24f879d0f461e3c39481368de3589c3788a5702a64c9c51e8103132a1224b0e8a59141a198414f9023097a436423183c107c628bc08f8695028e292418d80b509360d441d3879b0f3a1e8c8b887b72276459c1598425052a080416b5621853e0b62378d1cb0de2296a87ec29f21f956f60a996212b7958a63339504ac4f472c52d5625a40a51d6a3a882e80cb01940c5561da3965872a68c69d0cda534487b86c0ac47423c941561dac3a296a847d0a10d4649f2378d08f147a51c43788820a11f423c378880ea11f2834b0e8a590cc20a7c3599153145e441c0a9908f13615876506961d14ba453441786f1a2ce1bc2b10c09302915876b0e876b0de158764ca92a9a196415c833c61d225d1bc63598a0d05b20b6c14b829f13f229648338a5d238645344d888270206054c84c81130de22652833c85910aa2f14b0e46b3941a216442a8a5508f61acc4fc962105b20b6c14f829d14b2272c8338a2f08922f043e487cb21ca432c9008a5d178a295cab889e2a0cf11ec42c88550aaa01ec4f1822914ae2f1452e914d21aa20b430e911520ce4aa4258562188f61da43b5877121ca432c88a920121f2548c52e861d225e2962359ca0d052e1acc4ca51a78cc2469a359c69522aa45c43b582d887571f548b390fc831b283489589b102424a0c89784fb0c3a216442a80fd0756296c34a818d14ae588452a95ff132a118423a848d24fa28f42c2949b0d66292440a92d50eba18e48aa89f8831b0eac941912f09f6216442a866d094a2f14ad590a10a7627e4ae089cb031a1854aea562188f61a5430e930f0d5d4ae634a92b8ac3f1a5411f92b8875744ac4d89283225e13ec42c88550cda47c487b8635272a16b496a8a5714aa29241e680bd07564e9ab0ec22314ad439e22590e68a2f1b1434786890a2e1a8203ac10500ea045ab0dcfb51d5a07cc789441d883a513c3e454fd891e2f4c25b83c107c62924a7e89e28ecb0d44243811d093e116c3db87290eca1e6c97482b304224a2aa7eca3d06a21e0c517831b132a0474a9487130f3253f2b0cc09d1abd4f8e14b9182a13f427c9f156178c8e13e43475615878a4e8cae187c88f7f0bc43df56138cda1b82b08c51b209918ce2798632ac1f13f418a477d86d20cac1804633880a417c3be863287af175c1d083d6831b06340c5806308815836054808d028d0c4e189899aac17004c005807cac131764a0f56078bae507ab02c0cf01cd0916308824489870a1c261416f832a05bab01ce4d1ca60b84716455d89fa1572b00c2c511f50a4e0908697047e0a4aaffc15720454ac608992b102311b2e09091088c63033c202861101ce1b2c3184ddf9bbe097c12c8f669bbf379c1298ddeabfb096471a5341a68227eaafdcead1bd609647b755f999da0cb47d555f786b60efaafac0150036031a8d7c8050ea246baaf9c36f20692b4623b847908fa2b42af8c66123b9319e243848918cd57be3e584b0abdb1ee4ab1543f823a50fa261c7370e8a05742618244abd713a4196806f27e60c02af4c2c502a2394a849c44b0a5212ac849867aa2570544081866d2255024e08b811300ae00f404955e7807e579627f8178abc745c415655e187fe0fe407955df8cbe1a5c9ef55dd8c2a09229d3c1212881465e24993a7232e1b02a64c27b2991576e02895d9805201aaaebc4e50a260cbc2f08532a7bb002c0634d1da7ba3472aeac29902fe08fc7664cb9ab1e32e28abc693023a442416d842b22ad574e22584b2aa83122484c90cb2172550487c55d18e26205485c90572a83036caa050c7a18e3fa2ac3c66f0cd6138484e9586ab9f170493f55cd8026062aae5c4130cb1572613595bb0496006ca4a55c783564fda74ece831d3a067c7344daf9b5e097475053ddab8e4f740fb8d5aab8f07f40fc8d429a3b3aa468e93dca2171a7488545798af2078aae2c10302a2045aae1c49b08f24a526fbcdf71f42097c75e55c187f20ff432c55bf859256f2867c55500f6433a22ac66d204612f423085fd0db504de22a8136ab7b040c0a9814cab77003400581e509b2092aadcc02909ca0dbcadbc32d060156d61238249002a134c0c755b3a5364c32ad8d08b229956be07e95ad823a4422ad5c66d25112f2e2228bcaab53107c85a51a78896469a879d12121e6548aad3c47d1781569614b82d4a74b0b1c8a551fba1ee46f22a4c5490a7e44a220ec1210d2e47ec25943ab8e4a4e943cf841d0755568e23d84b0ab43005c00e80c2aae311ecab7506f8c8a41ba9ffc4432ae1316e2258c5aa66f111499b52a3889a4a8a6ebc3f91bad4bb624492ec81334ffc04c4eb984a23ae2acfc3c322c94afe24e92be866f111419b457d86ae15f287dc47b21f6542aacbc2710c2a1962a27c12121ca40bc34b944e8d570254355516ba2d6565a8abd1570ed15676872911eab371a4c14b90da9a3b07ec68e55998cde1a32acbc7c909615656024817a86174d1c185817aab270bec17b8398ab231a4c358558f87fe0ff4125558d853a0b72ac5c47b08ee31b294dd29b1059562600c801f05f2030c1dc55878a8a1a3a21ec07b0879189e31386ec887b10f408a52fb87f64beaac2c21b05b555f6abe8a188a3f) (ReplayFast.packedGroup 6 0x43422ddd037082d0c262a7831f215a40942dd8309227158e60a990de9ffb55043b54425884a108c7fe530587be4c149535451904e1c8434b9450a5af4b5c0b6563780be031a882d44f220948ae2da922a8c3719b430d5513aa260b6aa7bc11d22120b6c21587690ed6439484c91c923cd4d4e244935288b354a422c94f6ac6b19248935633802602aab18c48d07b60e4ab17c155097958b60aa90d2ac572edc2565627892611ca8c7d18f0fb54a9624784b70c8216fc8db80ef0d121a3c337921709fa0e0c952561da05e4b32b0cc713213243943e591e7083e2f02b0bc11d025e1c4c81790e52b7b4b342159226ab6f046494883430d19430634786890a4e4302ad9c649235155b601f8118aa931a5c8f4951d904e45c48da47bb8d2a0fdc31187bb103e5472a9fc0f5022554f627e86868deb131c28a86f4aa630ecc2e654fd820656f2a64c50929914d3e336953d20453c7627495b69dcb3c741068ee4a68b3edc7899333841e3b72155c2570555495e240862322e947ee1e792f8a3c7563c7f1861908e5476e03d8116a1834a4493880db00ce430283dd0330ae241ea8c1c11d23053b4e6c78f01041a3b4a5abc2531ef52cbe00b801d018d04165ab8104963b2c6417f8b1c921f073408c47e5964208fc59742278fca276c4e18227144504160828b24921b243c48651d5854a0a5c5094b57a3aa2da43168b56a3ab18943148b58a2a340ec05241058c462c7202dc10500b53aa67548dfa9ce307d4738502b898e54c2754ce1703e2342261fd02b1d52001a5f3cbe7189630fc3168beca11f13d49a2490d92c62434316897c8a3f110480a851ea08b040c1634433820210ca754c62326653a1608e869321ba39de21591349823304416d43539cee4d3c1a98eec9cef3a1475481ef1ced3f9e24985169f8b188c82b8fe7230d3ace7c48ead032a3b72645c5fb211d322603d95c494bb02bc24a8fe494b73ee433c8fb094b307241194a5785fe0cda52ac68d09f644ba524c297212128f6210953f0e2528be24191d4943f19b408184a702a6408c22e846108c6110493e9045028d28360a984bc8eb3050406442ab85561d6412244e78056139c1968405060627e6ab3853493c713c40fe93f6932b265475a84ef1d65265627b84f11f891e8e24787a2884f1e6487291e3084e1b5242cc65f21252156244956c8deb196434545eba40a06368599470800f278c0c68a5513f2001c50f885910aa17ac52c8995023e1bd452d86950912283481184bd091a28f405794ad0b16027440a8c8b191235c43b385a706a24542506c007143e06340ab8a548deb123c15c88f70c86585c28b45eb831a29540038a1f02ae17ac37a8a5a936302bcb0c46f5800e287c4fc82b91c9917ae4f185eb1362283451e818d14aa441c517932714ae14a424684b907820f6c37a8a48941b04844f186952a6626522f5c9e30d2a063452a8007143e498452e8995023e12242f59533147917ae0c68a55264e295cab7881521ca495ca888a48831b06348fd8a5d000e287c16289b1132a283407e92cd0e4245c48ed86950bd506360038a1f23f6297447d8a5b10b221540c6948514b226c48798a0ca90b0b14959c15102064aca8fdc697141a47ec90052b3a47e4f0a935c449079e52b4806d00d274548fe049814ca4731184aff49f993f2001c50f8a0d247e26c44ca811f256629649358a55272a498452d8a5d0d2a48e2935c29b000e287c8d38a5b2c0249aa959c9f9132a047c0038a1f141a0634935ca5d24d31a5c91c45eb8bd6296a91fca0d01fa04844fc8007143e26549ae813914b21c840c6917123ee297291cc23f290a48028a8c3e3149117ae0038a1f0bd629648a8960114ba1a5c91f91fb904e45c44ca91db93c646d608f94a0a2a3001c50f939514aa17ac52c844b1362265423e8bc10f9240bc8908a0c8b2b16542fb91f08bd7001c50f939514aa063452e915123b620ac3fa882722e2001c50f818d14ba054450691b514ae16c44ca91f713f223dc8fa915f0afe149c10b85eaa36b215442c8007143e28340c68a5d236a27e48fb8994a36b0ae48da51f3999a4d7c77051db800e287c0c68a5d240228328a8c9b123fe26524e5c6952941200e34a8ff887573e541708f38800f28341d58a5d227e001a359c29705b1001e8a88a570d66001c1d58a5d141a2654333923914aa2f043eb842108922964517854f23ea27e414b82d92a0a42443b480db13621d44081880324ea272a8a8c0070756297450689950cce48e452a91512b6620b441783c107aa0f3488a9167145e29243eb91db063e29644e5855500f60d2a1d5c6b3075629648f98a57141a48e40038a5504460b6c3b68771222a2f04210841f1f0e27e489d8ff0875747cc52b8a0d2472001c52a844b053e0eac5e051f3941a48e40038a5523e619b48fd51f3941a48e40038a5523e647ee52c844b17821f548b39620a3e71acc8f98a4923e216b40038a5510b2215487b91fb228a28f4517926924d548e60038a5508fa265242bc44b2471214eaa482da8de3107c95946b3800e1acc52d40078de226c44298a5d289e1da40038a5b13c65554a7e8a5690a72654506800714b61bc44d882d328da4e9452c40078d2a1bc44d8812110a6215c4ca800714ae2f4c51e953313c556b682b80db047a18741415503a05e1d74a68d50325d1)))) (q (q (q (ReplayFast.packedGroup 6 0x10fc238936a8a6b007c011812725f50f861f092a689cf47dc08f87630e3628ba149c66701fa0a4a261c2d521d64be21c5c4930d3a2ea2185c3e924250c0e322863721e909c6a7385c102bf118493e40e789f217cc2d1406d8ad617dc2d2402b805601b2013d2910d1900160ed8e1b000a388427780e7064e057c6fc80271c3a09c40b98175007e13fca2a40279c3a06440028e2109de039c193815f1bf215fc1388303004e29649c781bb1c4e388c66f8e0d0cf2144c4fc853509ce341c3ef8d9f008a18c2181c15f1bf2001471084ef01ce0c9c13881910afe58ec70b91df008a58f471392e509fe388c2f186790a6e1f7c3bc830b1b3e0c0c03d8cde861700dc82f4271861609d401b8d9e800b039c193815f1bf2142c026903702f606441288e1b04e2337ca188e37037a388c70b8e0d09ca178c28985331c3a1f74b1e826b0e6e1d147138e190c220012138ce1b02be37e402682711c4e58f470e427182be37e4026850b206e064407383270afe09c470681bb037e58ec70b8e2323be178c33c8e1d0a6e414c3f18d9f0dfa00ac377427182be37e4026850b02f6094481b819101ce0c9c02982711b3e00ac03686f7071638641358e1c8717033c261427182be37e4285870881cf057c6fc86e319be039c1c581910376383470d86eb04e23882384d0531c3909c6026850b02f609c418a90430de712448d4427184a20134285831508020abc1388d9f1c3200ac067960509861c22375c0e702be37e41c581c91c4606ec70685130dc613940c8857f1c3a337c196802f05fa386c18580271c4e046433c804926ea14d468387df0c631de4181430b84ea09dc6cf8e270616417a1c5c15f1bf20e2c024817304ea38721c5c6e302310c2e13b8e27080a09ac70c86eb1c35039e371815f1bf215fcb1d91df008a3874073817304ea0462073c15f1bf215fcb1d91df008a385c70e963d1c4e13b43718cdf0322039c829827509fe142c7118e21065a178c181877f0fc6596429b4303805e0cb41818f1d08020d7c079801b1fbd039e0c8815f1bf215fcb1d91df008a3874b1e8e2709da1b8c66f8d9f005618c471090432a9a0e2c200830b04a209ac70c8e1b019e184407387090e22130c3798e0d0c5e06fcb264631805606440af8df90afe58ec8ef80451c3a58f471384050c621e0437f8e1b0dd61bbc70c832d04d6388c27f92e48c6300ac0af8df90afe58ec8ef80451c3a58f471384ed20be4154196858b1c4613fc0bd825104d618c470c46e382be37e42bf803f0eea58ec70b91df1c3a1ffc0de8e0d040e1b8a3ffc03f2c7a389c81b81731c4209ac13a8e191b3e386c01b84050dd641541af963e8eeb057c6fc803f0afe4e3c71b81c70a12142c7138e210ffe194c683826b04ea1dd266dc01301511ffeb0580a88ddf01b402886e3a55a35d20afc1f31c51009e8f693490a124d1c9728191004e013401f86ef2c761ffc52c81bb19b638946d28e552986384c0af808305e2014c03686f70dc6033c3ec8e3299b707d47108e231c1a0cb4adc805327e91bbe0c891df1a22343466d8a59037613bc6878d05065a144c029806d0df21bfc3bc87c3060216242994653acae342a271c60120e503a670786532c8a1bbcb2b87ff007e50c40e3938f1c6e58f481b825104ea09ac27180e903ea389c71087759b3e386470d8405006a1bac3ba40e99caa39846d28e331c7a4a1401a80e88fff33840fa8cde8ddf194cb2285051c6e338a074c4050c22033c375862f060a1ffc04e86ef01d138de01f94569c5f010496946538ca6383e71481f11c151ce6520809d1331194eb22925924ee194c33b8e5d2cae3914282927b00924d24a6381771c9609bc0c881bb039213cc7178e371c1e1ce47234e5da77a194c92c92772c8a4dd472e92ff0d1e180452c81c9284a0ae42d352ff8a0a1aec13b85a909b2196272ec1f50cee49dc0148e552c8209dc52c91ed1cba530c0c881bb09d24bfab20c1f51b4a49dc72a96411cc14ef692c92772c8a387493d9375a692414c13a84e30a0a4dd239cc513050e0cb439c4653a77a141492c927700ce194cb298e4520a60462b29d645277a594c282927b0092595482994c702ee392c723826f032206ec279832d1c5e38dc70782870a261ce60ae87390a69594e30081c929214dd652c8029009259540b98191037627e40fa8e5d29864bfe709851300a64dd429a49f99c4a388c7108e0d2b720cb428989f8a4b3496497f93bd0ca7142472682770ca54bfe28496450c9219040ba8a590582595c2d3822f25060b2472146538d76194c2d45259ac8a594c97f96572c92596c20b9037009a4964347565b8a0a01240bb81c90d1d4bfeb2992ff2c91530e72e832d1ca94bfeb2294c309264ef497f85a6a9874494a619116aca75914b29965580925954b2d96570a0a05dc0e48e371c8e19e4725565ba0a613fc2829284acab07d4b2a8e2720a613fcb2c8e22aca7594cb2256598cf2386a942ce61250a3972b2bce492cab07d470e56538b760724b28ce651cbe19e4720564f86d628aab26c6791c45592e4c4862513395926521809d1335591eb238d0703d6340ab23c1f703da37e2b22c0af1a2638b40f68e28ac8713642d45641880a001ab1fd63b015e477ab1ec277268d58eeb1d81fb03ea385ab1dce2503da38aa8efcd091a2207bc68350ada3be) (ReplayFast.packedGroup 6 0x3b4c72e8ddd1cd70044266817709aa00640c582871cba45a47354f919d8e0a1c79848e9803e136c0f288450032008c26f824f09aa13342e385a311d2063c8788edf9dbe0a1c7c850f190a216cc43248e989b613542e38f751e4e3be47b981ef11d1394600880190aa2153c03e8116882f105c4244981a53648024b3d281259922f617b80110046007c00c88bd0b7e51da4a6c94d113212242419256929b11ec93d49038242047c43c441d882e2124aff848d109e21440ab95ff08c610742129395106e21b4090835109361a54a4187210ff744844224425a8ca001a20ec01f0032040c0638146882f21142128417083a20dc43680fd09420484247853523461a7443a46118cda53e2212c417083a20dc42886110022008c00f8019024e51fc24484251f0603d496692a90e41109634a86a90942048424d83fb28b624ac246842506a22462308c417083a20dc42886110242549496046118d2a048424d83510c22520c39091ce8c23121400382f7081e036c8428832882f105c430441d882e214420e861110c118be31690d48c234bfc08180110046007c00c815321a61844453889d114a51fc5e992c5204612f48a688911116118c1e0882b06a20c6c0a3879f2435184697f815321a6184424d811f10ea4b041a890df108a21b400394cd2299184634b8695130110762e9841710a2136c26a92ff0b8e21840a990d302064bfc16986111302229c34a84890226036c85c841d213214b43b5882105b61764358461182a64bfc16985af083b0b24728441790a2105c30882f7083a232c2df88bd1fd21f2487282d30022008c00f8019274a233c900947a883b214420b861105a61074317866d1f0603d4864902f0f923fa43fd94fb12051fee23e9234883b214420b8611083a4b9c1e6894d08ee4bba317c12109520bdc4c085bf2509184633b869508f618bc41b812121e2184407e892a8c5f3e0c07a8677106e184623d8695024244d486486cb0e4240bc8b890cb0f92447c15882b30d6243e47f484b10c22095c2b381ef09da0f1431787fb0b21105e97f841691ab0f14ae187c92b45105e46a847b0d2a129c0819493082e1f243e587d521ca4264865916724b21ac490088a7264a0b6c0fd88f8882f129c081949308f61a5417b8fe9082e1c4c296875d21ca208492c86af240218744b38e33256a45544884417a56a11ec25381032926197417b910f01b621d485a93130c3a105c48d5313a1aa187420b8006a56b11ec17b80110046007c00c88a7112a51fc86a861d1c66566c44148d591aa26044949201105a4454481927b88fa11dc91a490390a212c41e6894d14d1235642884a70206524c32e82f70b7e2354495891b0d2e4c7c7f448d585ee16fc0088023003e0064989948124f611f434b92012162436c4168903053a445446a84b1251e4ad2989cfe90f9243949008874a5ff040c7c1494d90a20f241e0894d262a252a97ed0992a514bbe17b89610b7e25da962c3e926294b064278bd310c91096a2884250f6d4ad61e68960a54f1a5c2d786d0a50b25cc4b392f5125549ee17b89670b7e260292bc2f724ad496632e91e71255495e4b785bf12bd48d617b80110046007c00c94810b7e2292914c12125e9485e98b86230d9e201a89fd13f1fd147de3248e32a3e3122ca2e51eba4c23a8634e85349b6f36b46db825504b23a828f0c1cb2bcd460e2228bc288cb11ac2328440a2d345a40fb81f11ddd45a66a281eb1a6534be68d8d2f03e6354a89dd3292bc944362499116a1d70274523508f84c2423a5dfcbbf022d422e2849596a0e709aca4a505f8282534a82ad15501c6472270cc49b06a21d9c70c500181164e449c44fed81e600249ee4f3380ae582c0634f1d86360bfc1a8953923d60e9a40bd2290c46205a76ac0f102253b3617b85be9d8b542c20f92269d874fb46f14e619ede0a1c7c44e5d937a13340bb817f1cde39660d38eca85130a2c14487b483af073c98981d69c1b3b5cada8f6693af088c706429590561e7c945417d82fa472c4f5417d93d64e544ec89eb1346261c11889db1492275c20a80071cb2279c0be89e91f0e470c4f6417d9fe61c8c89d87b901fa4ad4330829f1c4e111c4ee8295042e05f43404e599492275c947946d13d1395637592c48f0b047c86880db23c10e9618d83cb0b5e0e943c24e47832a3cca722c65f054a541271ec00b02f538ce07884169c4f0a7c8c14e2381e258d2710c2ff0dd6396270ec11d226937e64ee8e1d220e4e5486c8df89c3b434c8864e1ba4ae001a70cc79106ed385e30e91a89c270f7c25e4e0fa6b251c2706d08b0da137e62d389e713be53ac7314da587c612f2283d16907d2153c874848b0d1e10ec28346eb8dd648d408c4d9f891a57fa6c0d329268d141e1a2834b0a0e4bf26bad21320d2517c27e804b242e0cf41f3855a9a1f277c1e789dc9a0f047494f908302711d7e333869723ee1d7c36a4d05892a400229dc66f0a761a32671c27723d9338621f8fed00f6200408a4cdf8ea23fc2134c629053609a25d4c47d023a5562214d49b078e10a496049f9805e3c723ffc66d0a921a323baced503563b0a3a2c17f053208fc3778ecc8e2319b4b0992ef0db91c267628d81041a3bb2377c4a528424d7c235927c8dd7012c18846e3824257c2318c189284219cc8f845378e4e44820a5c14d0296)) (q (ReplayFast.packedGroup 6 0x194417b884b1f9621b2367c3c928ca4e54448893d129e256408f844d0c46543c1e49465129e224426f839f099a4e5432881570022008c127891904d2240414181192562072cb28467d92c2188c4bb467982fe086475f45c7879a21921e4c5c70792212442886790cfa20cc08f88610d9e126c43a90030d2e4904a67884e8d9f1d7c422952b10d919f60038679073e19f48f888608cfb212433c85c705ee124c20991170c9e187406d86cf10ea1d7c33e89230e9a201e3b596208d9f47e441e467d8ebe241c3f889228cf3171c42488330fae1f548b38dac8b8f0e7c43444b3891242e4296882121f10f261cf84b30b8e0f2433c84930d9e19f44b5894708920bdc450841308fa036c5db954e8cfb0e7c42484b30b8e0f2433c86cf09260bdc20a8413222e036c30e888b0896201c33f867d0a52245a33ec67f0cfa0a9447e48078022008c00f8019100e20343a691150fae220c3f8947e91170f2433c849305ee445c30e841301b610541cf88490966171c9e38907054a19f449188070e9a1fc2367c49312ea25a417b889d22fa104a33cc5c70966222c4ad83eb10921b3c62d839f29aa0bdc455894512d225844a9847705fe404c7e186791f2d22ae2e384b31116212436788510b660e7c4ad83eb29aa22ac29493031f9d23569d0926f251522ae4ad83eb1286250449e92f90f921e64428936d09b6007c26a801903ca172c0c78ee49117171c25983c9092a0bdc00882fb003e0fcc45546cf873e21444b5897512c60f348cc92f88793171c1cf84b310a2222c1e486cf12d6251cac5897d079a4e743e590cb2ade23d2367c4df099a171c1cf84b311161944a6a86cf278e25bc7ed895e8d9f171c428839f0966222c1e494d5079a1b3c4a5852907e63f42367c851073e212425985c711160f241e68c5b08f6466425643c9928a25d44b4897712c20f2497c86230d9e1f2a445c39f10a20bdc445894512ea25a44bb83c90d2a11ec9ce87cb219643e48c5861d1c66242a445c39f10a20bdc17d888b12d6251c4be83cd273a1a5423d87cb219651c435889550afe12441f9839091170e7c4458d8b023e0e7ca6a885107d6256c66c8fd1278e14a44a5893d0d2a2352445c39f29aa222c248889927a624fc1f58fd091170e7ca2e45c7873e12cca6a884910a2171c44584df099a1d7c8f88651123621a26d7c69509360d44707491b8ebe246c4a589172a56250248dc3cb0a5236dc7ed8daf123536de29483cb0ebe24a46d7c29f293d222e4a28975089a1d7c8f88977142246444b045c789662194424839f10a2171c4bf9475254d171e26d84b309aa171c1cf94d510a2222c43a4d7b820619d2445c5af1fb2212a3ddcebb1ae207c479044b3873e2144259884b0f7622845e988911af6222c4534d7b97a61d7c44891f1114a228417b84df099a22543288fca8f7721a46bd8daf0ebe47c42438351023e126c00387bb10d936be5e9884e9af72f4c434884f10ea222e34b8d7a896721241cf84b31116250c4a387d70faa459cb108916896721241cf885110c212cc22494bb0faa459c4348dadac422112259c84f10a20e7c4248861079212cc4194d9385ee21a443688e511d618749c980068967047c23e844909661f2c84c812f0136512c88780db0f9a21a443693e111ca23ac33c9579000d36467898f4103de3ed26c5c49128b935f62498412874f0f0c1a8831b251635f41d34d898cbe1a5c225933e9afb084c10582111d7d35ee32f959e97531a5c32f85b50da9103e207934928bd23a609092bc85bf1abc86582de915702a41c9475f894a1a7424791cb0a6917467d782e31cb5125e34e84a5092a14d220ecdb71b5a095c12d8dae882f1f24a5d439f883a214424d82f709b6137c011801f09aa0064422824f082e253424b84a72256040ca49865d10c220cc43a811f0d2e23a436a875f104e20f48fb800707ee110c3db818f018e1744455839f267d23a689588750b6a2142455cd8b1b260a1c6be4497906e125c20e8861106647fc43a4497883a21144289283092e153c41b883310c2212c22486a787922ea224bc01909aa125c0c784db0b96136c00f81e52689125e00f8023024e0064062841709be2114127841d0022136c26a84cd11d2125c94180a90d4e36240c782c104f235eca2985cb08c2168c17b82fb073222aa6bdd5ab0a9e4ac2455c85107e2239c4558d7b050e3df26bdcd911f360e847cc48ab9dce3b8c1d08d7a8d4f0044474963d003e02a424b8f83082e4a0c00c80c5108a136c17182e7021a584c47d80e709b6007c0f2802309be093c00c81d71cb9125e474841d082e22ac16884df09b6007c01181271b121a9c17b8011099a006417680a9058247dc13c81132522046421c868d039a01f497d854f2b6e125c47cc5a3072922ae17182e70022136c00f81e5015258f4728887f11de23e48ff88aa9ca345a47438e7903da347a6c4c2f700220bec1fd80230b7e190c35e86b701e611cc21c811305c6333a474c4170046137c12782f70022133484a88e90b7e0ae40bd80f302260b8c7588ddf107923a689782d1082e425434788e905ce045c72881cd046923a6897801f00461a3c4228019018a137c12788510022136c26a81e5015223a42a8818b0ba239742ff8d891dbe3e4473582051e0136267ba8d8907423dc272ec4d50032062c00884cd02ee) (ReplayFast.packedGroup 6 0x25b44648163124e404e124823f01fa3d846838e9384be3a4a209c2f71f0604242094fa58db21a74175c2c105d53dd634e8927125215227b4ce431ed23d32638cb5f18e245cc60e4f698db211c49e1869d0d2226e4536917314293d360a7869d144d3b6636c8e43029e1a8c34e9239057a09247b48c0a9c871a745004cd7850e3b72357c6af0f951c3ea4c86b0829f1a7416982bd029e0b1c721869d05a60af47ba8159029f3d34352847108d61294081870f1f4a053c66b8ed900be148c0c74fdba6823dba387c6d70e1e39327bac69d05a60af41698f7502a63f661638fa68e1f11ac2528fa71e9a04fc0a08fd8819f033c018870f04893f667e88fb71b323f561098edc9fa3148c0314fcf84aa37aa7e5c6551f713f0e85c931d10053e6e08181530291208e9438edc8d5f122434884612132432c09688230d5d3e5e82485092b953e4602495e49eeb11848114f719192232c5b48f5d8a961a327a6c6d91f4d3c2685092829db708341088eda9def084c1078d879b0e419477b4d958eba1da229bc5370ec5335e109820f1b2a41947844cd383ca02546cc4b0f961e2c22428c5d917511bc634b82d921ba1bc43b84311862221441874cd199a6334466b4f018d2a047ca7182b29dd705040ac4ee7aa0e029a772d43102293b7e290818b0026173a769c4e50b21334e1b58cd29d930ff41fd92e29d7f1dfc3f687e3098214ca754d5670a653a8627581990a2614ca74ec4f90bfe156a5e3c62d0c4a2f1a5d0cba70c462e82744c56b0b9539f6302868c80a301440354e6d8382505a735c0432bc1397635d8e5c82df065c016825f285605ba3d2c3690f49154e195836b138e154c5154cf983de34c48298cf89a873cf46a181f51dd939a6775944903da3c0a69dceeb1e69348e69181f703f607b473e4d239a2a348c0f58d3a9a2b07bc0fc8d14994307dc0fd8ca09ccf410ca64911696af09845ab4cd186de334272ec5012b81334e1b68cd29cb7006400f80c29c8f11148b74d939b261a32707c11d28cd36b6195964e8eb305043ac82e51b5a0564a9382cc9b6f560c1fa4dad85ca08da6c9c66d059d1e963be832b20721e941eb4d8b8446297a6b7c3291231340eb238ea899c70c3c95d953c99b34b5493f4cd5813a35aa64ac08b076658da319c5fd26e100de01b863298cf00bcaf54c5b92b2468248cc03912312ede014940c97531224ac84a55812a417a149c29705251df6277877c92f719b452a49778536469a4bac1f72b8d0c1627b830492cf06b4847496584d641ca073c56b01cd09ae13595ba92c711f4633495385f6254a4b0d4590295257e248906e92b7511c0a547738ee6052a4acd319029501c61e3807092ab128ca904953ab12052a4a7c4492a9d0c1601c83048bdf17bc9e892f892974c448904063a676063c031904e928f19bc28d868c928b0544176494388fa259a4a0c12108f6554249fc2b9140524f601d92ac923700ec81045bb99c616ea48cc4f726fa05b248bc4f11fc109b6136935513c509b6019836d0145036613680d90499242e0fc81fb1a050c36248830c92033d347ae48fd87de49941f948f99d3e07ec68d47758eea23e474e819b03463a223bac8fd0eea069c0d78ec891fb39a473381b51cd923e60c981991c8d22ae24a82c0912b0f14526488b82ea05cc428c4c9265d213e27893fa901b047ca994809824a07823cecd6f1faa07f475b467d950205fc553467588fa50fa05dc0810176440a2e8c7451725171e30e86231c66001a1d2c79d10520e9220bd11704f6104a1e4c11d02750e7e240862e868f11249458799082d052e1cf8869079221440a5867d08960d1c44e83cd0b8e229423d84ad0f96432cab7887e8b8f0f342e387c92ba5171e0088023003e006481790e50cea229cb008879224251fa1a3c3470cfa11f4428814b0896171c1e684ad0f96426408f84a9073e17441f8812d01b6364a2e8c47d089612b43e590cb2132047c2e884cd05ee136c097809b11f117464369471109d0d1e428867d0b8e0f341e4814b09520d1c47d8497092a0fc42e8434790a219f42e3847d08960f3425687c921ca19d443a434585ee0be41a2834700f6535a24bc4a5092d19d634b924c8b8f19f423e88510792052c2258675101220b488a85c70959202640488c52c022ea44bd46758296214433e839f12ee19d44a9880d12ed19d622582f7297619d43e5480d9b1623ac4b048098896569c3e4902f2242284233ec86102960f241cf84df099a20249ca91f10cfa2032404c3c9073e2144404888a9123036c30e84b291174e548f8889512ca047c244939512ca055caff848d192a36bc4a7484b891e12848f5480987924e54436840109be0e7c26683c9272a19443118808901b1944404c1571cc91b3e85986b08ceb432c84c847d023e1a5499296150d620dbc66a4497ac023a820a5c6cf10c20f241cf8675109e125c41b8151029621d4419847d0fe621120a5c01f0032052a24bc83308fa04d44048875092e362c436875f91d6001a33ac6cf10a21d7c36783c9073e2144419883710c2047c25386750896203443684630d2a5174b0a83f7000d20366bd87fb858a4f0a0a5c2c5018e052a3afc83310c211f422583c5095a1f2481787fa8ceb0f241cf84a70206580433a46cf8792055ca32932721b21b3c00383c928ca4e5426f839f099a))) (q (q (ReplayFast.packedGroup 6 0x1a8c35290f527191d1628494be8d5f1544a5f467d884258722e8cd990a33081c76e42eb817a19d2082c1050e961464238814f0ff60bac2e886a304921abc33e8977136e11c43fd86a308da19b494192890a7a42843a288a88cfb1abc23887fb0d4622c44598f090cf91abe23887fb08da1a4429b919d0a7a284c34885370d464a0c42090a0820b1744175814f08e21fec28c874b10ee1a7443d8b23023e2394a9186af020921ee43b811f10f64484879872122e2272c5d3487b823e2f8447295230d5e2f6a43bc4710ff61a8c23692830a7a20ec850474b829e1184aff89fb029e146423082eb0d461a743a580db01c6220423095ff08e21fec351846d0cda4a0c94488770a7a42840b4874511b11d2e28c8461029e57fc23887fb05d61744351887b118222fc78484612bfe11c43fd8b5d165a1894348829b1fd61d2c3ae915490f7174486b814f08c257fc507487788c257fc23887fb0d4611b4941853d123e428233ed35b1661176606d81191bbe47842a4cea304aa3a622a1c3d3201a51c228cc5d105d6053c28c869d0582393228cc4612bfe146436c82e305ca150c4fe811f09121a447db8f410bb21ac440a875d2a59150e35182490d4a15242a18fda8a93250c508454389123e247db8f6f1e82095c2ec82550bbe4bb4af74519823e1a743488519078221ec2a4919d0ae6150c1ea83d3000e19f451a950d148519f623887fb0d4619f40b18835202621022a1c54910f611c43fd88770a8619f243bc691233a2d8c86b8a108a9321ec43b84612bfe11c43fd85490cf921ee23095ff08e21fec41d867d13f627fc4d290f313dd19f6351869d08c244bc4bd89270826196228cc4612bfe11c43fd811f0d461a7443d912f12f6196420989270cfa1464482467d823e19f243dc87b10ef1184aff84710ff62984351869d08c227ec43b946b110341b4003487b88c2047c24486a30d3a12c43e59099219604b487c80db20da30fa43bc48901b642e42968821231a2d7486b8c1a8cfb14642a4c8bf21ae247a2a1ca1121ae230a28cc4890d5e12c20a7c8770cfa150c336869d057a0bac2e8811f029e1a8c35284610a92244c60389150ae6301427e84e10a3211947ae8b75212a251c43d8eb28a3319b428c83210d0e2ffc30e844921f515262a4867c90f753247cb48778cfa17440a78461097626a486b8a048dc709247b7467d829e27c22b9c4431785152635182490d3a0af4880454388c21a4434e86a3029e174417582bd0a8609242a48be70caa3db42b988e517d208fc603457397da08fc60445498492047c244906d01b604b484c87cb0a924404603919d181115265f6952317d1150e34e82bd05d6174408f8489029e1a8c23084bb13e2150c83680db025a14b4410918d1682435c604454397ce3f2a29ec2f90296396c2e083be89fb13f4322868685d7303460585d10d4611c417582490ff6150c2b9853d0cda1524442889b25121d1443d4573910e435c43c4549a5061a8c352854b21422a2c3a28a108a8711c460587fb0d4609241758c0d0ba21a9429e912f250618742a18899112e2afc2a587451511150e23d90f9103e445425585432c3e221444387ff1571150e090890310ee1ffc53d453d8a7a312c4bb90d714fd14f6572951f14f90bae5538c0b182e22044418c0d1562152455a844b0a862acc1758a8108e21fec55a82a10dc629da175c5d108f61a74348853d045e0bac36c860d0c120f042bf95730959150e6068ab10ba2152455a844b08e2302c3fd8a7708f6220c4408c170d461a942b9867d1556150c03d8bbf154e0f04979467d9816303455885d108e21fec53b847b09561f248179121154d15ce2a48ab5150214ac6068ab1089611c460587fb14ee2a9c8d791ee8a9311c460587fb14ee17446068ab108f6220c44086a30d4a44bc94185492142149c27d854b15562acc89485731502504422483d504421464553867d095a54d465287c929562aba60bc989182e30342e890d71832312e560935b157d3066351869d08c244bc94184fb0cb2104c60c8885124d30662308c0b225e1a8c34e928309f6196420986a505c622142a58a83227650d47594c1788e2302c3fd8c0d0ba21a8c352869d08c229dc53e887710f24d6c53f912f2506152c27d892714e61964a0882e322763aca606d2391817053c4c64943847e3032494d53709fa1822493c6a32c264a0c4bd85728ba31a744ce84710ba21fec721814f0d3a0af42e881031db21a8c352846b094a0924605823f1ed6249c36b8ef71fa23b3a493ce43029e1a7476c8c0b047e1a8c12482bd2c26312c14d8f5e8ba31a74493814f1c86289c35186a50d3a1a4423095ff049231c460e896f12da4a0c2a585d0924f390c351869d124e250c36b824916661a7411f86a30d4a24a45b48f710e8a2c02606cf6b1e4a08141058d869287390c34e89271db21a8cb098b6904922ccc11f892985363d9a27ec4fd09f6445a493ced91c861a8c352869d08da1a442358461094a305c60c928312f631b449389291eea588c2708c0d14224d0c22483d501ea250a636c6910a6d306608e929f145e036c8368c6d22e6306260bc11d08fa1c4c84c902f0f960f2496691cf016a108425680bd0782305a29bc53722a93b667a68ed90db2390c351869d08e2118425293c31ed244bc941897b0a2a19647d284132032) (ReplayFast.packedGroup 6 0x7f465b4b8d8d3e46c480d4b7996f22eca12ccb8d171e372c12c8f22971f097c1298dc8971b3a0c9f78daa9287006c4a14b8ba1d627b25bbc2e3193e32741738d1f1ca22aac5bb4b8995262e8c8ff815116092e1e77981f11a912e0e6598cb520f52dfe7ad8b7d83fa352238ac7151a892db67a381f31ddd2cbe0058e72956b023c7ef4ab19a4e3a3c0f68e7e95571afc53bc6b920f5234e7ca88d31f81250e00680a891c307ec74f48db9bee236c13082631b71236e6f382651d45234e1308eb086f30de415c824905720de4123800d003646fc81891112bba236c17382e311c2234c5588ab491a7250c14d88d31545250e7c98de104ca3a6a470c2b906f2091c006801b237e40c417382e3152a234e0548e5086f329dc35d86b70d7a236c34b82e705c60ae47ca8b7d06f23d1c79388d3154e2ac44a193631d8e238474381f316e62cba470d1ed241a23840de8f431e8a493c673832d1555234e65888d326922db25beca9515262de611f8f7686f329dc35d86b70d7a0b9c17182b9199a3a5c6678fbf06f207ec0fc84c91ace4b947584b7783ee07ec7574b73824244748904a778572236c5b98b7702a2470c53b4ab1a72a0544558920914ed2dde1718b7096e70ae41718aa716e33f047ca82571eed29ce5398f3096db373c12a8f26951f0b9c74748d3951e2db47438c9f1d5e07ec4694b6d84a63c9c0fc8f72965f054453b4aff95fe3abc0f58f1495ff07bc9c04afb8a124b92059c0b303c12a3e5478e931bb12a3e12982551b652a269a48dc294e73d2412b8f2691c73ae478381eb03de07b47518f9f2716355a470c1bf0465237e01f817291b730244cf48d1808e583a3fbd39502a21fdc071848309ce443c3899099289e1f2c7f48b2c8fef054417188d10fee260c46bc6971bde51a412a8f9491a323447ca47f781b64e543fb899691a72f7c38a48d18d2e095ca3489828e2b358c0fc8d1e8ccb085c9df81f903ee35c206ac01501aa4b2a331ce6305ce3d6a30bc6612125165e30e90c08ae7381471d82531c6115a608f92b8875301541d48b708a6f19b408286dc8847489c331866508461a4c24e8489023a42bc8ab95bd2c2e1c8486587b71752159427681fb06ce411a0c6c18d2401144685480db0e29090eb0c90b88127054408182c5029a1fec23886df0b82052c597809280ab015457e8a7315ea1aa4121861711d6548c4728afb0f9618740789099224e4c9457c809d1379116e8cc8fe885d711eca3883d325390a0e8aa8d950d65090e57f82431606047c23d8283225e2bcc30e961e850719b4897907d0c3a431c57d4243823e11ec24c86950cce489c4c092f12c32209c20d8449088642e499287b715ee2bec06d836320f22be202ac9c10d5204d414182eb15122e4430b88d711b601545c480f104850b7e8b888028487252c30e91210e4245c4401823d0b750156330848902421a5407e849f07ee111c3118fc520ae0b7c95c80e101ba205440f8243205e1d7496187b50f624e9c1598569010e0154288840709d21bb2175c9c1050643cc23d812101fa2a34683912125ea036c390902f08b6426486587c905d604ba22dd0f317150baea91847b0d2a415cad186b10c3a0db48938b8285070a0c5418b7b11a6234408e91fd16fe116c5b681050ae649f45bc912f12f618dc87a92d514222ddc1e682ea88b747f45bf907f16f2419c863428391be2a3c1418695023a14dc5b94283823a0a0c89b8b9485071a5408e848901fa127c8908d07226e1c84817872901b6238c470909922e214e486587c9264a200c04d823d16fa2e6429d8b87171e0fdc98d845b07820d8c5c282830c3a43fc9ff859724750a0e347909505061514a178114970f47dc32496350d1e42549ec4b7d9fd251c45c7963517092a3e897861d12952a064e585870eba4b1a2ddc2810b760a0a46fca890242237c23d8121225e1874b0f8a810c924bd454348dfa26e2a4246ecff3205e1da486846119fe61c848b88803047a432c244908501b6537c87c4457820a18421d4ca8f16022e4c5be912101fa14dc39284570d221a5c683879f1736038c5c688df11ba4a0c89784fb0c6e49f496a90a10b5a2e1c5cb83cd0751185e33b861696e744dc5b94d4789220d6230bc9d3138226fc4e8937913410ee61db83b90b5a02d47fd86d484930924aee86170d1134ceafa8fec994b012486f80f304ea0bba2f4c3d30bd131c687b8b5c98db045493981189897348c7458ef103e2351a60dd0e5222a3b1216ad50105a930666a78e9903e23bfa60bc29f23821a02606c25304ae3af2605c2e111f5302617188fa86f33fdc1bc4bffac76477a136c1fd04d92f6e5ed8bff1cf207d468f4bff83fa07cc6994bdb9ac63abc0f88f14854f2a0c1538ac0978734bc0fa81fd1ce92efe5df8bc31e56094c7464bc384c2095c7404bbf9e6e3a0c12d8f2296eb0484aa24b5d8cda4512591c431202a44e2559d45f22ba41a2557c153214d2a2e0718a2f201e4cda53fc0570766031a53dc5d5283d251e277803506011f162ea87c492870a1c79340c7812a031a493c4eb03623f8248ac053032e01aa481c4c7285123660028d111c4a07c470348c389fe07242ad4145888201740a2455989fe07242ac489b9e3635b40f88eb4910b06fc14848818a0a414a43dc3ab1d62094c7bb4877823e1224a8490568e97)) (q (ReplayFast.packedGroup 6 0x167e08f95288a2f0ae424a864311ee167c28b4a818d2a2a02682c68f0cd61962191c3dd1a0a4f341914de78a2a1a326f0cc911abd2346307839111a20e5a6ecc1db16e51d2e3a594629baf205442a4dd19e820b947d34dcf8d2a193442a4dcd9c2215e493e4dcb823e272a6e3c6972a3a48126cacd952941370e6ca82b0819f370c84c9171019d370e3e588271d8936f634a911f0eba0ac46de82b29b7f01ec6364dbd823e088c86881dd2a2a1dac84c910f00624144b024db38faa459cac24c5b800a44ca4e5c6670e2925160ed8944901353b414047498f921f2c3ae9099019f432c067424589da1a5408f89cb10060acc12281df0e91193695b91b48c7b4844b02457da37a18f4326869d094a25642ce849518b6518c87a843122da0b1c1ab857d101211ca6d5c9cb1b2a56126c3c751238d3606082927c8cb702f432d4d7d83e63d6a6b2c4951ac7190c8a44d4b82b239326a1d3cb20e24ea221fc43f0fad34ee3e595a6887f4e0c3e44149829210fc73e82ec99bf0a5c9f082d90842107c66f87689a631a5414140cf823e200c244905721724c948e980ce978f047c34a9532882f2f1c82184169a5f1a4c367c6cf21c11e4618d80bd2455109e903881486e316bc34984850b0a0d442138791102a0dc25e3d3291cce52e4892411182a6040c0884305a5ae0c125d0cbc7174106c66768ead03623ec2695cd5f1f6a07d47894d25a13a4522691ccb10ee9347e6e58f3704ba3c8a5e1cbc31e0634bc0f88e9e9a33052c25192fa9a2f00349d84b579a2e34240fc8b569a2f094c12b8d24981b30347b38e9904c23dfa684cd191d0207ec74a4cff996226f267ecfcf1edd33ee7058e352bba444473282651b5130366068ea304b63e822cdc59b0b3a16fc89c804b228a4b4a675c95f0d4133a6004963299cf014c289937699cb3d0463fcc7f1e2532ee65d8ef31b0a08347654cbb9b3232de1018f12996332dc658942d19763ce40c98ed69977065472c4cb79d463a3c0d9819b19ca50b47374cb5937a32c47518e8f03663392658ccb119d6069c6744cb1835a4b621dbc2f905f60edc0a54cada65e05da655c63b09c111fe23f8e468d8f1f1c34fc5790d8d18ee249869f0c761b12651cd1d19220d4a10cc2191e95327e24d94da993b190c8dd4c819e5e373412a8f2498ff07b46af432388da0c8c35040b19a8602c463f81ed1ab531fe78780b183f607bc698400d803600340584c4b84c638225d5c3f92c4d08ce68189bd1c5a38545d5819f0466397a5d5d5571c592a4e5d18bab152647fc5824c099de607e47904aff9cfe2e6c747493f801e008407944718a764274ac3868882474e5415c8123127e11c457f82b913f52f86af08fcc927f0ae44c44471927e302c2384679802a002407946318c6219e25bcc08f28712dc60718483202247125b6cf231d2207e47b14affa3fe2692553caff16d90dd61e882ff06e907ae002894503d638aa4a2c0051c4907ae0f58e0688e30de415c84710f8e2e24485cc910fef1fdc4858e0703ee34423fbcdfb2aa63422238c1db06f238a2145c03b127a5832091c3790572040c14590a92b8a235c3fb82e114e600f40818123128a051a091c4a708c611c409180f31bae340a547cd231895251649e8d028fef42a4ae2803d0206041c0a6894501e6015c2df86410d1e07341a0941c851758041bc82b905162f945538be1051b047c3fb428b83b6040c5398f07051a56d477f828b140655244c44a7383c251bc04b8146851b076c7838ec1050e0a341569171104e47a450147f78cbe1c5634b81db229e47a21bcc2b902a20de44d282b918120de450191c30fed0de63fb837905721c548188c0905c629cc8588b7891af00fca1893470d1d234e249920d1b0244323fbc2b90e2a1fdc640934905c62dc446947f798fe2a3c46982b90e2a48341718d7d0fee054446b8b0a98ff2a3c6048bb28833124c20c4c7d83f63ba25bbcb771b7e3c1412e8ef496ef2ddc6e382551df92dde13182571b792a3e53988d295132a240f681f51ba12a2667d81ef19fd29ce38a82e705c60ae45c48c7d15122a3c5398b771f2a327412a8afb1a9531f65c482e705c61f646408c9d193e31f463f4c9f993e3e5264ecb891f2a327464fcf1704c6370a64ecc7d16ed320682984cb1fc531fe0f681f51b9e22047a34c7d98fa07b479882631e9131f67ca82631e9235940f7938b1f792a267ca8ef904ae09545448f169713078c0f084c91c792aae7348d3a94e74d244408a7303de2aaa5bbcdcf19fa07bc9c58dec95573dcc7c782571f792a3e0f681f514e61aec7a348d3857227ba38acc0905721aa4469871502fa2e245d54715951e2aac5bb81f70e292aae17382e30572324474b471585ce0b8c7288c7f0e2a32045554b9b83d607bc75d4b8783d607dc69e4a8f85720b8c1738a8f1d2d2e0e5c38e8e951f2a3c35c86bf05ce2e0a547c2e71eb60b9c5cd8b7d151d312e6258c7d03fa39c263ecd1703e634aa5cdcc9105ce3a3c77981f30cc52db65b68e869723167405748d385c63e545c882e31736097c6f7827311a52e6e1718eb097230b8c7bb8eb104a63e525c7cb8f172231f25cbc1f927da52f476145499bbe15246dc4b9584a63df25c9c1f91a9a094c6a94b91972207e465b825319752e46656825319552e3ea1b8b8f194607ec64d4b8f84a6) (q (ReplayFast.packedGroup 6 0x116e65f814f08b61e1c5354cbf88b6297a5f2c9fb2162283a22dc45b17c9202608f86971012443a369c6670da52f960a7962514c921cea3a930c90df472c5088a6b238626d2431d0b1142121462aa8ce125bd208642882db0ed21dac3ae909920aa2082428cb272b5e2f92410cbe5023e28ba404c0db10111dbe5018a17288626ea2f8d2490782472c35482d323ea0b2c08f817d04525554a8a8f4b0ede08ec0e1942703921fd42f881fd1d61206608f8a2f13de480450143cb879629a41e5814f14d6206410f95b1142120660a78cbf079629ac34a8819136a1e1684d87849033219443182d3059253f2122c0dd04891e168578e8510a220621e5c14f0796589453843cb8e9e0f2a296c6930e2614b441043cb997e053c43788730f0a26ec46e83ca8f0b120c3c28aae8a470f0491140658882148c0324d319fd245dc5384cbf829e32fc0a78a6314e244fc50a4cbf997e284452f8fe90f9243948a68a6a997f116c3a78a64996b329c7f491fd0f9252c44d34ca7941e426c4d94aa7942e3fcc4dd4a1f853a436a4ebc9d723fe470c60e49d796be44fc5994851a8d203741554821a1ca208442886d0927f120c31695a9260d23a6111870f2a8e0b6a205d3350815234607e80ca8f2f038c14b96288e9f16c434989d68e1f16c44eb46e18c3a0aec885465b81c61d3a236d02f281d053e0a78a1308da196c370909702a6053c16983f7136e299c24f8ff301fa549c3c194fb0e46293c51a865d088a4e6a370c46d0cb6425c0a9814f0d52120c4db811d1fe603f43909099025e1b84b24817c8dc3400c9da8a3511d2293a365c29d212119a634a870e851342648b882888cb7053c509846d029e0b4c15f850d0aeb054c726450d88ca56bc4db4471844a5632236c14f14c2110c241814f08ca214a234c21f13a1119610d89e88797120c1118dcf26d21b2c07c850d1c1d06061e5865a829f06040a782d306730ce40af845684e30a8c14b8af482bf09c40a58bd32b5619b45e285070d1a005c00e800f02c6059c0af8ca70bf619a20a7c14f030108560b38163001e007411880a9151d053e10a84010cda43a4169814f24fa16e42e085372b5641140ba8017001e24fc03e811482eb1a342fd85f30a8a052c23881748777005408092ca82eb0b0c0ba83bb19fe149468e421585a619b4ad5868d042a04d4a7c853d178a059c0b18ca70db217cc2fd8aa719fd0eee1a98cfe842b56ac7c384010776085441b8bc5117e15d445843bb8a7619b4874868d2b564bfc5e28017003a003c0b1816708ca0c942e0927d0dc201f4236926d02824c041dd80ab0bfe18145478cfe88cb4bfc5e2816702c6003c00e8017020619b4874868d2b561294220846508ba11a493e85f30bf617e44688669815601f45478cb482bf17fc2f9815f096d15d614e90ee8a7b0bec29e4403a19a542a0c0c181143e0ce42ba8403142115d620083390cda0b4c2418f87225e25ec34689b510c62194534861d0c7204743888ca7208a1a54334851525aa036c87f8a4d022a15ac2ba940f0f2e4f9c3908a412132123488c4a1f8302287c29b82d306720b1a65eca0128862852653c66d058e1b8250fc48308020ce47c3912f0c3a287c08e8ca72a5e0b6ca3391090ed602d4ab484210a724ed48058c21080d329e897861d28f1287ea3c89b88d33549450543398cda12940818a1f141a12ec22e844106724732201c9b5288627f20c0c18108061a646534cb3a25249f2653c9b50f6748a450846998d32110c4fe906710491a667c38103088619b42418a692a161f243e587d50eba42648659167221e0b6c87c80db043e1a6430e81150f66273a482cff30d662692201c45b0303060452f4289a1961a620c0c181194e283c33681030512452c2528483080619b48a58d8b05b61dac84c82d324fe4bfc344868d0c6a1af44828239039a45ec6364905894a38b479c8cb3027a0a5c51e9015120a152a144c66d094a0b4c15e8a630512100e6628fd11dba09247304289a1a21da43ae8d8b09060fdc65f8cbd08820c647c08e072a2e200c2018288994f26cc4fd9443141d28f614e829716dd1fc64fd8d31141d06060c08a0e8f67072c34541819f0e120c531885f10b61a54703870f03011c7638e87b28f17118c0a3473d82fe471a334c11d090604b451e90aa8a1b1fc405b80b901ee038488142ad9baa4444796421580aa2c020efc0e326fd077610a82870559060607080dd1b9e088c34a811f09060fdc868873d2a2e1da43b884030c4218ac3ae82b303be077405187030dca1b9c02780ff03021434334831d031e329c3c54e07a15a443a702c32f19cd31068cc8bc08fe3047409684b31f861c4c84c902f0ed6432416c82db01ee08ac1554797a81e327c3904429817a10a2387c2230b0a1c3a376c4bb08c63e6a34dd2d10182009234cc8032b5a42e2313c65f1ffd099ea9490831fe5060e24684ba81f30474a8a40df853e198411f82831fe2099c14782ad0d321a6c07c80ff24a2037c0c181dd0c4d13d60bf91c72ac5099e08f823f1fe2455413387f1051e0ab407c80ff08a21a6434d84f50306077409880330dd91cf608f951485bf0b7c413473ba16649020ffc09d0b12076c10e81ff0e761cf43ae8797188246d26fdc66d27ca4faa6fbd4a907e11166865909908b137be1df845f08da1b126f6d20515c1) (ReplayFast.packedGroup 6 0x5d6042866d0da2040c30882eb03be041493e85b90b8256ac33682d3108205d20efc66d0206184423e811f142228544f782232a2e0b6c0ef869504ba370a175c66d0206184417595ab0dde0b4c15e8edd19be4eda175c61108fa337c4fe8a0105d6108a38ec5c124f9184632480f10c2247da38bd3d70d151b46531866d0fe2192407891f70206184671193da8b33021400343c581b636fa184c87510e22f04258844907820f1451c830914a5151e3e5845913d90f3e2438a71079e29aa273c47d09871a5cb0c910e852b16d414a8c62843f0b640bf821f0ed2361c42943cf87a612c43e590990f26432c1e7434792920d1c4ae4471841a3c4a234c20d1db9108e08f8dab1b790f3e2a3861d0b0a1ac48eb91c905fa418a1e5d0791122448a1dcc16727510e8e320912e848b036c30e912683bf122470340bb888a0f0c78e4085817602140ef824513fd077e04281df0176119488241df83be094405d8085136e040c0a986970e1e299c869932714da290c1d189d108d21b9c5d443a3810a120c8ed8113146a036c38e9336873f532c1b3c2ff1f550bd624d9294848b1a5c0718483221e1c4c3ae8ff921321dac87291e705b2107c12b8824844b118c89e41df81761e1c0428a60829f047434b9451220a45c415982050da2080c416872725d102ee0a78a6f010b0f2c0ef8245010a02ec5e98225023a0bd4a21893f197a1e0c5048a8b140d0bd61128bd305ea49241f1878307ee27d44f989f70d2e1d9217ac22505ea27ba1b1c3e307710bd67f98729105e4534500422597a6269417a8224861f0e8c36a42f58f06047c2738b2b15162ca2112c9a5134e0e7c4dc40bb810a09140ef83cb029e120c05d92e7017604741128231945e1c4c817875d21ca4b341e4869708560acc10886d4844b02ec24182d317ba3fcc842902f01b61da411291ab16dd08960ac9292817702ec11290ef05460a7458a4225963e139c59640bb81762bd43cb8af281770b4c944925f0c3a056494880db21762c7c59682971c7102160a783cb03be091404282d3044a02ec5e9850708020b2c11882f5061e1a3c95d8362861f10042a2830f06c7285414e8c211f150bd685791571d0a18740d9819b0d1e33bca168ee08463053c1e581df048a02141698225017608c4169822517a6285417a817c846309140a783cb03be0214169822506ce02ea112c53b0c8647d494784c281770b4c16580bb1f2a0a744d340bb890626e44d0928924be197405d4085848a077c1e5814f0906100416982cb06c60f3c04289d70c86480c8fa8c9d046219ac2a785450b320c3c2118471044a3f047dd840529ed11c69738b7a884704747f98721205e42643b4952908e24b9c5c04085848a0f2c2e98084879f0d8c0ef82450796064494789d7048a0d9e349878486c7077c0a782d3059609141e5848306c6275c321920323ea4a3c64e82310cba19ac2a785450b320f3c8fa854f251e0d9a1e7cb2d16522cac34b844329490d9e1b3829d1f290d9e57e8af715f20f3c4c0436383be32d412242f5823a3fcc39092fd148902ee30e90b4810b047424e848307ee47f485791570d2618acb0b909b123a24842118827105a426486587b70e4e04b4ac880850aca0f2407080dd03f60d9c2c880bb05ea1f9a122c1df029e1dbc0a783cb03be0b4c1b18643240647d49478c9d046219ac2a785450596166412284c3a492123c1f185ff0c0a451c0a582151a490916169928f0462130c08e82452a521c4c84c902f0f963fcc60f91fb181d091660982451709166624a89590b3a166400e800f02c6059c0548bda89870b4c9478231119a233c5b08b4b166a2c0c6b2829d044a2d3c1e784c286c7053c1e581df0c2226ec16982cb14e2047424f8bd309060fdc34a8717142e3fcc39090990f6e04bc5238c9f06c62754529829d07c63e3238bcbd30a0e120c92f861d139a2e2c99287130e2e40bc3d68ff31c8e303a4e6cc1327e22ef2308c14f139a184408e84831fd2204416d92f50f92309c817875d0d2a5342308cc73183e0b4c15f8610939b053c0ef8b6b16c2120c0a786951fd21f2c86586b121324c94221885303f62c4a122cff3211a11c20efc14f079609140ef4819947a2dec1518bdc848b09148e582d304920b2440c9341141e27ec14b8f6090333fa43e487cb21ca426440c486f813a28fa18ec1fd1a15091624182d3251e08c48e58245063a110c41cc21b10a50c7650789cd147e047c14e831c848b4a3c4ac859d1aca0074007816302ce210441c80a9053a2f0a0efc3cb0802077c12288218206054c25d8463028e28341f190d91a6604449498f32848b040c0a984bb08c6051c86c8aaf24da015ca0e925f04f239320efc3cb029e208450f85d31a62110c0ef950b0f921f2c872886f229a091250fca6314ca24fc4fd482190421e1c50f4ba985b609143b54a1f94c6208424185f1941e4534413909905a6480486a88270c3a45c42f84821943e110c0a784831042214a50fc14f14c921be53881df1405208610d89ec90131a4c5e546e78d26287a372c09d13b10c7604e822505a9091608f8693093a120c1fb909922e2432c3db9325217243e45d48367048903fe37286e701fe0c743c745f1857e202222dd48b1e750f2e0a783cb08b621bc1e5845b029e32fcb1285f1044620822f8c4830be132fe22d91cb0795)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38743b6842b2731059604281df010e05943c1868682cb077c16780850d0e021c09a82d3091612dc250869d0a6a0b1c34e955b0dbe05940b185f50bf217f40e88214859f077c08e81350c8a291c1678a3929de294ca0780bd06061c92322c1df026a1912343d35d1421077e2459639134e0a0c3b4876d0ea21ee40ef467f897626d20efc085054a077c7f780db248a4942322c08717a610544fe82cf936a0b3c535463d8b36291a209c41329fd189e2728a7a8c4b00bc3d2461b83f63452136c08104d917c60d295d68b3746140424599a2b202122cac02d124d15a61b789468a0f2f4c283454d805e1df22a3d46d0109151627589748a5b1f5c042450da4fe16e42de95cf0296427227ecccf23e5139e3208fe6886712149504423887210ca185c44911a90a0eb10808481f7143c3e24087a1be02140a980fb010e189c4dc40fb81f629c40a980fb050626ea09bd07904f2448a07dc08701f60c2ca938bd302a604dc04243038f3e0c0a09bc9b9142a29145288a372ad2198407e831b089a04dc18140878846054c24591a90c3a094404284012ba2550440380868847108c042946d293a27ba211c0fb0616054c04289a7134a26ac312844d0cfe2014407902f22ce2412167c085054a39147fa8e1d01b61db421090690f72153207dc0fb14d203ec0a989b50507047c34a82cf2ba103ee0a98283010a26e450a952f1c4d021e2598877006240bc24489a7107e210c864946125d209c407b80fb010e18f2209c29f054a27ba1d2c0851fea53c43b5861d213245ec83442cfa05e1d74a6882ce86630cc41d24085810a16620bad0b114dd021604281750a1a284a1e7c489023a42bc349861d20d2036c84043c581b6550a167cffd05b50a8eaa08720810b58e41678085000e0f1420a817505450f1608f817514da36ac4f4430386a20c0a186c11f1b2a499a184c5950c06256a167c17514c10a8e4ff8cdf14250a3e34b959d2401087e33683cf0c9218dc186417f942227f48588a6a82eb02140ba817f043e001c14786410c3a0bac1678309023a42bc1e282a31402274c333829723b90f16147864124260f8c16985511b260324ab48d9a86130a3c32286370c82484c1f1814b05d60f12167c28f0c820c2490983e305d603241698413059e285c5018a53052e02f46c7428fa4be0a3a184d21307c6052c1758309051e18dc32283c48827041493e85f925050f162f88835061b19b408294e4861356ac4dd428fa37635d43474271891215a210fc17f0b3205d4042828f043e284413892ef0612122cad9830d12120a4c4bc430d891656cc9528bfb052631e2184ca11023a122cad983a317f654bc9f14271843e28447f98729105e122cad9914d04e229245fe421f91ba087c151ca1510822114952421f91ba0a8c24595b3142e27bc244811d215e3a1410f955e8547047424595b30cda04148118413225e1b6c27e863710824b5434c428f936a0a3c45888b305464a9459942a384e21d3c59a428f84e2122cad9828f117a0a8c32092a502d2058c60688ac854721cc5b5428f84e2122cad986a90be109c624595b30619087e296915682ff05d40bf85450b3246dc06d821f054646dc06d8641082a497c1d1828f04e20c24466962911610c262df82f7255d0a3e1d191b701b62c9c58a8af30cce0a74a82421fa36e036c320841524be0e8c40c828f043e16fc17b91b701b619048dd8493228e307c4b890850b36121c8cb8ceb18d10a3e2df82f7117e4aba10fc11d1cee54120bfc175010a139c2a2821f02fe0b4c0ac828f061229243434309940647f4500428f88fa0474ad58d81284217040648e15102235dc10382da843f05fc184821f194e108a10fd5ab1b0220642e0828e82ff05fc003847d0be256ac6c085b90b7a14f410f417f96aa23041e295ab02fe36022a2c17509ce151c2a2861a8d0f285c8fe8a148a8b11f408e854508fa0b4c7f98a490d96421481789fd137e036c3e48dbf129e27ca30dc4e702ea151c5078d8b2b5d17c64d389bb1372566c4d24547934e151c66f89a48a8f0b4c0ac8b1f165a0a5c7204545aa362842273c17505a60564042800708db19240788e2323ee046494887168847307c5248bf8879f19142a28686878b2c7c5968b5f2b362d82181c3c3246d0a3e08e909105b230542368768843f087c13882d90ed21dc43a89115178211241478b5d0c6e191427088b10e7a22a2147cb290e7a2bda10fcb1515e60a7410f417f965a2bf445f8819235605fc3b48751051e08f4181861a861b0b4c22b40ef81de0c32184cbf714923072175c649212a0c22151d29f1a0e42642108d3a82eb05d4042815321be001a141cffd21a105d6042817505060a8c00391b701b6139a151c6a924ae001c42e91b701b64abc1e7428382ea0214175828308fa0f1408180cf1402047c27386f12282036c1518bc1022a274c224807b146d0a0e1418006878b0f1466f8a00878b11f4169869325e21b9cacd9619089226fc85c83c513e50bae0428175000e283c1758e2312c617c453143cf91d2297a175ca632b3627ea141c103061105d60428175000e0e8c1418a17082a337c5014283800e0e8c53241df8506551c35941758b3205d450b859902ea077c08182ea8613192407891f71c4604549eb868e85d711f45388cdf1406388c52383cf0a8e0c220efc59914ca) (ReplayFast.packedGroup 6 0x35aa161c157097a0b0c16085a70c060bba139c2c10c7508c66cf946504e608c2161c1572046118c08190a92b8a051c1608d1711ae51bc8164273878e174c2d3800701c618b42c38df51fba3e7c9a48273172a3aea118cd9f28ca001c0ab823105860dc45b28b4d21b202740578e5516910dc641088628587001c32a82c106e218a47dc4231a8ca24fc00340bb84a634fa03cc645022201e416180bb010a08c2198c085144502ee05d80af0d320aec6af40bb817602144f88007023a10aa05dc2c3017602145118085144a123c209833124910b0e08e8085058627c42958a2685ab034c9d842c3810a0f3c51340798c8a044404283a505aa1a1c04282c30d662c5c5a18b3d09121a4c983862d061a038c20f8445102a207c59b90e50f621b5420685ad05fa1b4459f85af167653a486790072aca01e446f823b2466169c68e46b38586021436886b3015e1a642d38d5b0dc2161c2c48c368dc3311c2c58c328d670b0c36881532a221aca368cbd3015e1a646af46cb810a26a2359c085144e28745118693259e375a34cc0850d650e961d28687010a0b0c5f386550d32392a359c09d14351a660428153162e2d045a1946b16791a1e86f808502a626a2322c1110c8a2992340c64111a6092460646458a5a280c0ab9265272a19142d38680886702749d6858b08651a0653890eb148e02bc33fc58b1ae1191625e83c121be001c93290d914e243ac5238a390c5a18f62c5922e8b570de486943a999620ea2088c11113c90f9e5f28a648607513c40a411182220f9c9ca8302885702149dc8a24860714b4042842b046308c48e18bd68463047404283030b3242c41188c048b333b34952442b810a10ac5eb8bed01fa4742215c52d010a10aa1f3c1110b3216ac1f383c714010f9e0ab90df000e24fc1f3463b8caa30fc7dc45ab940604442cc8a7128ca001caff8475023a18b4b0f8a168b3316642cdc08513e11666042852d144e0f3c08e852b8a56001a2a3c085144d14b60428a288a5718b48c78a2e87cb080c6cc433187820f941ed8a190662287227acedd040e08041048d991e26490c7db43e78d26437c003926513de27d408f818d240227f44138da5193e27da1e3d0b114290dc68588c2484cf0f1c1b8411184ce0f9c088443d8c761b8a215d0b114090f9e9ca83a5810a0b568e589a884cf099c088cbcf023e0442133c9eb010a276c1b9815728ca367c6fc83a504ce001c16a85a7088a0b047da9307173e2e921d2cb05162620245854373858227ac1b9865517423ee216ac2d517650dce042946513b50c3631687da8607021448990b111fd0b5e0428a2085ab280c538848905aa001c316811f2c3d0b5634a91550eba5742167c2c90dd90a0e2678ab284cf054c86f8820842b055c72641d19f6e208c6cc40878c3a188c8d48006810b021c0e8920f0109074604381d1051a0212088cbaf24d22e8a06fc289104d021e1338111042a099c06f828305a608dc043821b010a283c14f8f388507021c10d80850506283c14f811f061a114416a4283810e0a0c08f8dab14c50a0e04382d310de21742be40df84ce021c10d885b10be27ec50795a50ed21dac3b687510eba42643a687b901bd099e0e8859913b108560438a6483a3021c4f2414f8d262152088cdb30a59037e06f8084810f021c0a781108277120c00340f987c6492205dc3e72491021e05d82230222151c09d8a09010e001c24186e501f104ee08880bb0a8e04749da8698817704ec08880bb2492021c0038085088e0fdc08e849f0d52074450886611fe603f439087230f1e426410a8a412a5205f210ad00307b628cc18d8a4c83a3044409a80bb05a649241e08087000e1aa43c1952707ce53ec32e817d023a07445058267147507462418085088e0fdc08e81d12a5202741a887130e3240bc3ca8ff306e60bfc50341d1893e28245158ff301fa4d9209dc087000e021422383f7022202ec5358783249228e41f18a530636127c09a808526722a9c4688a16822304ecb128110827707444da811103a202ec5e9924907c6021c00383f70906127404289af135a0d4409d41d1a39602ea09dc11f0ff1044605d848f0222472c08f813b0cfe269c0428087000e120c22380bb23961a74330829f05060b3c3b5876d134242643dc910f22a61a0406d89ab0a4e10f4801807b24ea49dc62c81d28277021c0038483017649241e086a90f06549c5e989ab135e26b40be82ff06a254a404e925a822302ec8e589ba8177044405d859b010a0a7c50a41118176021c70d80848177085405d81112a5e56bc50a4111842a02ec538811d2a4e2f4cab48a4502761c8484c859f02f902ee04381d1010a111c2418215017626e4534952f0206054c50a8661053e0b5c3b4876d0ea21ee427a915313a6476c51b40bb94e226e4a938bd30206054c52884bb141a291486c846307820d4451b8c21028e02d491b80bb0f36019c29c956102210b3e330852b0456305a10ac1d1042a0474042862309061a548bc95172a06205210ac1d1010a0854a9589a6842b02140efc10302a61d547e241d1810e001a0b2c78b0975021e0b28087082a07442a389ee83a3021c20a81652c7226920b2c08523f202141528087082a0b4c0ef811d02ca1b842d54165810a077c1528165074a53c4243861d224618f20b2c08502ca077c1528a391fea)) (q (ReplayFast.packedGroup 6 0xc5e8218fab06d60cac56740419e82010400189870f8e31fa179c50502c632ac2d440419e82234405793cb130d000e7da80af1abe1f1448980af1abe3ed433484a9000623a47d884e500823ab40e3803f062e3eac01a836f111a2a1417983270ad222a43bf81f50fc638dc7898509207e3ee43618edd15ae144c31485830a5e187c3df42f380fa01640d1cedd02b7068c7c440418cd212a4489800311d23ec40578d5f1f6a07f402083270fe20cfc4548faa808312a44748fb107820fd42e985fd1f6e23fc287856103fa056c272806713c64e1c81a95f30e561cd42248fab0fde1f0c9d18041244a163c29887cd1f720cd430f833305e61312001c003015e357c67689131f6a0e7419386331b3226441b78fab067a3ec40dc84e50052576c4c286f903761c0476e905d0b12339a319cced10323ec431981b983723e22319c9130cd212a43198fb710323ec42878fb509ca0e74193800319da02bc6af88cd0fba1f7c3f187370ef21bf42b48fab0a1601340bd817703763b747c4805302ba00ac1438deb04de3dba1cec913015e357c7da866909520e741fa4819800633b448980af1abe3ed433481c90c0a41ac40c8edd067a3eac1b781a11509000e0578d5f12263ed43348003073a2062001c913015e357c7da83270006208c7d54915840e36623e0c5f90f811f163e28fae922702bc6af8fb51e8207ec4c348d1a7aa2342295c3e5052214ac7a0490984023b72482c5251f6d23fe0d78f8891d318141a183f491c33d0401d921511a33c4c46883e491bf00eca1148dd86d2246246ac4c70315225644a8a4091a3011491948cd8baa5002427c2030402366476e81bd0521027e6af8ced0a060c9c04f858d9d5a33b40f8806d1e263edc2b89027269a138c6cc85d31f6206c4275850f2bb64dcc299409f9abe20847568029013e1c0c39786fb0b2a3ec42c68d9920d6245476e458d9d5a357c42e95da800733b401483271d5a07f42c68f410352213c39987050dfa027c001806a8b1b3ab40fe8ced00520c9c33484a90b1a3ebc19e8fb103621654399870520ba36643198fb70baa4e1a2c6cead03fa13c4676802906da16340538fb70e061cbc2d78fe0917b21dc7894873864e21ca458c5051c6d22a62b4877f0fda13bc33484a91122189c0408fb70c663662448c03522a20c0243bc2011dba080c28d81bf209a3662439c03503f60dbc2b4903b014d218e41082fd064e3ebc1a6885b0c02072452c84f30b4e52443218fb890bf208404f87030e5e4fec42ec1ad1f11216e1b593fc90473ab4676803506de15a40fe89190f0206c40cb87071dba41748358d98834f0ca4180416d9d5a05b40d38f88902306f4a0447c18a2a072c5e841339abe00a47a08ead279606a427b8133014d1dde0db82051e2615c419684e928061f8c37e95db19a516de40883d3294511e619484788b1b029c81e960688f30dac27493fc873b174c67686690952208c7d786050bfa3edc23c839d07d911e62b08fb10a1e139467686690b1a3eac8218ead036207f442790350e561cd423c87c10f8616dc6c485308b1b158428784e500520dbc19695b912761ddc3bf87bf0f821fb43f185b70b1a14cc297865f08f606e430f933090470db44118a2a834306847c4482386da174c014832f06563ec47d585fb20863edc756856103fa13c47734821810602043cb8f12903312a41fa8faf06da204652083d51455203e1058fb690130db41b58fb51c5e3eaa403c6011f6120162958f128ff329547d345b5932616d44cf47f186da0dbc7d787db867e3eaa3e2c36d13211e967db8a7f1b311e6e1068d988f2f409c6cc47938766407a3c5cc3118760bfc61646698cd215d44cb478784123b723c2cedd0efb084c7db476f891e52d2392c22313191b962d8872482cb040c0b243d198a6315c1e88c608d0f0f4451f46698cd21b9434386e51a951d961028f128d0f1d94343476d935202f450e476b84223c4a3b2c9832a4e03246cc8751817a264a3a7c7591b311d364d589b70a5226d239ec2111b311c9657685b315b11c5e0f88d5e8de3502c76e46ef9ba207461008203040a0742334cfd90cd24e544cb46e78f8e3c4a334c6690dcb08544cb4669933226744c884850cd22632371cb4905fe2d62370c4852b211b4630e94f48d67070c76e4687859a3e9a322c5b1133d18ee31d8aa115aa162c575463b8c5205f42c48ad68c53161c96e45af9f123ab475981ad281633b2295c2051f6d10ce0028e4e88570274522441f84ee09d48924413810a121c2448c3686070c0ca38440da40249045d842df85be480206fc0df24010c76724831d1c010f9e0fb88e0879f048c16043a591be05cc024811886e3132cb2142f5842e580a161cdd11c9909ce14d8f8880f301e41f3423182a226ca088c61d01b6450a03cc645022201e49ca823102ae49941398a0113ea27bc349914d21664d4a139c157097a0f0486f8007204611d493280e3023a02bc13985a705860bd4522830d813a16246b842f5815e161c69791931ae10b0e520843314d109ce0578da521b21bac1398a4518423352139c3f70d264c1c1868445102a28ac17a8a2c84634e54a328d9f046209cc2e98b9f0b4e0dc41618b1b013a02bc6b8437184e6001c32a85d30b4e2e7c1608fb31b962f8a139c15704e60b0c5908b1b21b2027458e80af0dd6) (ReplayFast.packedGroup 6 0x6a47a08787007e01640de807c835301047a088730fb503ee1af80fb1e8220440d440fb9f623d047db8787007e3ed47a08059037a01f419380fb1236364207dc0fb036a3e220c9c051026750c402040e586861f02066c033216e1512028cead1e8201bc028860f1f6a3ebc2f281f9154101be7a080a109e901467da8f411d5a07e4001835f00a2357c019806f1dba02847d885e30356151481a87330ac2159c3828fb7014f3c4c052807f0b9d01be0198f4103f213c4020800306be064c48b87330e6a1c143f7820100dd0286a16804080df4174b0487a51e2501467da8f411d5a07e4278804100060d7c6618cc7070a3eac01c80511f62178c0d58917060a1cc439a84010e1a1fbc3e184c10b26164429886a90902158c2b286770c4653647dc8815103e19543b387b104a2461c06680e480a33ab401c8fb51e8207e427880511dba064c48b87350fde58247db806b813229fc48a405180b2071446f40419e82000c1af8ced0082014403781331f5e01ac6af8c7f0ae2029c7d881b7065e334c01480812bb61a0c05040a799da000c7a0804100a201bc0998faf00d631fc0538edd036708240cecfb724862452035c35f071a4f147d58191065601ac6338fb080d700bc0c881bf1f123b74029806b0dee1be439b8779060212fc279815d1f720a1c3ec8f6e8267000c1af838307123eac6af8c7f005e04cc7db92431b3202040508703207227e47d883170a3104ce00183891abe0e0c7d587771f621e1c053c51b037e57340f4406f80a201046768f4100060d7c0ce8faf0266357c01480a70e061bec0d98fb1036e0cbc03741b380823d040d988bc862f17cc28a856b110a06fc80b90090b9506ce028800300823d04676819d036617cc921832083673d047db87651f6e3ebc8138d992aea0e844f0413399da06747d78003071a4f147d5832b02660d3454b4133837e3b7410481331f6d0676001835f07060e247d58d5f005e029c381903913f23ec40ce8edd04123edc19d88bc833b17fc1c18fab02c60d7c28d81bf1d3a41d419383d90602052c27988771f723c4c2b890ff276501460208ced1e82000c1af8fb500a2357c01481fb014e1c0c38387e10df61fbc1a48f13062e3ebc1ca85e50a1613040d9819d1f6213940db9404833b357c0fd802900060d7c05387070fde1c0c37d83491e260d2c76e8053033a01a21a5c5770a2a06fcae681e483673ebc7da8f411f6e182cb0382090c4e13b476e8fb11f72146c0df94c90ab63e246f583270366202c015434983f6159c43b8fb10bc63b4a18bc35f03f60c5c7db833b1f6206dc9218bb71b310cee2fc85150f260c866cc85190a2a13fc8c081bf2012156a18bd6090412189c27784ed1dba3ec47d58fb90a3606fc026833d0aba52e4324928c80a33ed40208f4100a236442928ced06763ebc001835f1f6e0c8481b8191062e3ec4272832f119a1f8c3d383d7067f51bc6cc433b80060e1448283219f5613bc676800306be0c847d881b7066757e44fc956711990c8680e8317837e1e1a028cfb51e8201447d785e51542182c3078041062e3d02028cfb5008233b47a0800306be0e147d584ef00a23ec42f181b72bf23afc4fc40519e823ed40288fb7062f40740df81a99dba04ce292809984023c4a028c3851f5613bc1af96090fd640e410489f91dba3ec40df901c808333b47a0800306be3ab4016804100a2357c9e581331f56029c28187030e5e15147d881a91f6e039c04c81d11e2502666629243013217420d4c2051e26082c3cb40519e823ab40d4802d06be0e241c68faf1f5613dc195891906024ea43c086ff00a21e5a020cced1e823ab40d4802d00060d7c7da81f9122e1ccc3828041014e357a020c00306be3d047da8ead09e207e4676802d0352245c39a87ef00823ebc2f285910abe159c0f18f128083000c1af8f411f6a3ab427881f919da00b40d489170e6a1fbcb048fb70082366410185251e2501067a09243192a00de4848f128007000c01b80411162010400180af1abe208475683171f5e0c841998fb1130e07c478990271b3211e47d5850300da3edc1de83a113250cce18b8faf06420c9c7568041000600dc0578d5f1042180427c93d7269a3eac78981f109ee0dac4484321800600dc02080af1abe19a471788091f562b3c1ea8329100e2b5218bcead000600dc02080af1abe085c33484a90782180c1fa83f10676169c4cc8991130e07c47899027269a1404208800725f21f3c3fa85ed0b5a37ba179c177037a1e1a04fcf130ff2393201bc00319da010404f850500da3edc1998d5f006e3ebc1db831710c63eac93b9037039206ec1a58edd0642083c17985711e2500de0018041013e141430185a70b4a15b401b927722c2483201bc0410006180c04f85050cd212a419f85a712060d2435481c9118629642ac8177206e0c9c12886770c8601247d58fb9006e37aa199c50500da4f5402293c51e264ab40dd8edb1b31027e02080030cd23ab41ce8faf015e357c41083331f621314193809f1f5613dc42d433399da0e747d780af1abe010400188211d5a0cbc23c83331f56140c2c644c58c0216da1cecced1d5a00b40208003015e357c19f8327013e3eac27b885f03e21634789850109f2409c7dc81b11b32576c37c872d12ce3e2219fc0410006180c33484a907e90cce01694130b29))) (q (q (ReplayFast.packedGroup 6 0x12940e781d718b2413a02ec521297d0166022804d073100e6062803900c10146218846b0db501060a9816480730174062403386522372001c0410072000c2fb8217058608da001c039008201447d8800300660162027c4711b3100ce001805103723ec2001c0330006010401c8fb500a23ec4000804f19da071c0529037072902960e385fd0469013e001804100723ed40288fb10002357c2728029009e3b740528faf0bc23812052c04f1dba00e40528d99041a029e7088f12814b010401c85fd00063ed40288fb10002357c014835f198a33248bf953124863c4c0528703207227e47d58fa706f60e040a186d908e5013e0018041007201447d8803306be013a019c0511f6200e40208ead006606c40cc86f08067000c02080391f6a01447d880011abe00cc0fe835f13c61ccc38280cd014d000600081b900b333b4a0581a280031494789800119da502c76e820d00b100060008ead008a0d7c0278edd0a4a3c4c1068133a55a3662063c0530a2617c419787dd0fbe1f8c39b87790dfa05744fc802b050e3eac6f58f6f04de4832027c0670a4206ec0c59037009e3eacafc89f9005e4fd2000c5251e26159c1af81f3018e33b4a058edd0332502c76e85130a4a3c4c0f9856709ca08346cc805727120ecc7d785e10b221f9c3f587370e5e1f8448b816b0a6200041398184818f13941af85950e661cd43bf87ef13f216447d585e1070a3eba028c0390082000c2fd851500a23b7405080c70266230c0d0819c8267031c02085af0071031e00180410072014476e80a11abe14542fd8fb5018e3ab427f81c91186064c7898133033b33b40728341072904ce001835f00a600a409987030149064e2bb8cac814b020c0fa80a482670c9c37d95d8818f000c020803900a23b740508d5f1f6a0d7c0fe8033216e278a050c5251e261e6c72687591f4d014601c80410386508201ccfb700a200e476e82131b32409c9a2406b8a1e33b41af8389071a3ebc7d595f90bb613a475489f8807302847d8804100a200e445881bb278a40dc6af8fab2bf22084274885b1f5e180c11a403980a23edc0018ead00d602847d880c71dba04cc6cc90271e2607c46af8389071a00e47d78fab0efe176c19487e31d4104ce0638784807313ac1af8389071a3ebc7d58039034d031e7db80a11f62143c75684eb00d60144020800306be04cc78981f11abe0e241c68faf1f56176c01c832906021dfc3f182110a66366406381b082671f4c02840a180a201040509345008201440508edd1f6e409c0da40a19f6e41ac6cc807f8fa61daa035cead00a2000c1af806b1f6213ac03f8f1302663b740cc80a11abe03349aa93f681430d7c1c4838d01423eba099c051026633b402081c111fe26f2099c00306be165439987050efe03344fc813280ff01ac03f805082673eac1c68d5e80ff3ab47d884eb00060d7c83881e91abe01fc01980a50e061cbc47f8fe080d701ac7899345008201bc7db406b808201447db90271b3201ac7368fd480d701447568041204e36647db8ced00d6065c3e98edc80d726f410986b280a33edc0208fb500a201ac0998f1303e63ab40e38e37098e506c9a24133826638dc81f84c91dba41940da41339f6a3ab40fe891b1abd01ae0288fb71f6a0104001835f19da04cc0358f1303ea357ca228fb109ca064c0dc809e832740dc0dd933280d7010481f806a82673ed40288ead03e63c4c0fe8de0813f33b41998faa80a33ed402080511f62027c0998ced02da3b740e3815b137905b60e394188267027c7db800306be189c3f5903913f23eac0998edd04260cfc9a24133808206ec81b409f9f6e000c1af86270fda1c143f5872f00823ab42ca8ced013e3c4c1088d99019a357c0639332819b00cc83040c78382015c9c495652911027e001835f0c4e1fac3978ead0b2a33b42ea8561013e3b740cc89e3042601646af409f9d5a1654676804100060d7c0e0907703ce357c47f903480a3010402884ff013e38dc676409f80823edc04f81c9207e3b740d089bc80a33edc020809f000601047db805119da39b476e81b5039a015c04a94d3018e5594a0e807d24961814854823880a33ab47db804100a2027e789934500df41ac39e405180a201ae76e8213067d014602081c310ba26f2020cf4100de01ac0288041013e141401f92430325027e4278f1280df01446a18ead1e8201bc7d881ab013e3ebc028800306be0332035c05100823d047db806b1a8600fc28282f280d7027c7db806b026618347d78f410bbe2a82035c09f1f5e01447a0800306be3ab40358fb1035603360668d5f071a02866b78faa80d73d040358d9901421462035cf411f6e1e1c0358040813f01440208f4100060e2404f803f0a0a06a463f8177037a3b740b6819c836b084c6cc41a980a2027c02080030712357c1c18fab070e3d041af816d1f6e17d40728fb109d206a4789808311220c9c4088edd040e36641d983f3097645fa0d4c041013e05b47db80510a0a00fc7a08a7f032705dc6cc81bd0a3105b6028809f0a0a010401f82f31e81027e028800307124f2c6af83831f5600d40208f4106be05b4399870520ba02946cc8083013d01ae0e2961080a33d047da81931f62178c028860f1331016649e8d9880a33d04028804100b23edc408806b1db901667da8003008201440c980fb1abe) (ReplayFast.packedGroup 6 0xe6c789802d02e606740c7402d805a00040c38d5f03e24fdc39987050dfa01a2053cf411b32203c0538d9904063d020cdc03303363d040009287033e3eda0cdcf411b32203c7a08d990066080c0cd419fa04e1d920cdc39b1e25061e1c480ae82db0004035c06b015d00ce019816d1dba3d040008201204e3c4a0b9cfaf19da000403680af0a06357c7d5834d1b5905b676e8d9900021f1c238416b8376061a093c4c7024d056e5368a13136e1a546ec4133912a297a093c4d10b5100ae015889681af31140428ae8818f315462e8c65078631aa051c943024d028613e90fe81333c2c6e084051e21017625286d92415011e06b8246807731441e8402b810a24ba014c5510a9e01f2000c0011c2200a40158001207e3d047db803b05de0ba410580a11b3100ee014802b007606fc7d88fb5000240fc3048f410bc60cc4001403b8056000476f802b005200047db803b1b3241342689064807740fc1058f4080530004708802900023d047db820b067d00a67568001005600a41cd802b03863ec40c880011f6a3edc2ea803b008e05b201dc02b03863ec47da80010322000c042803b033d00a60008ead1f6a01740148fb1137a011e01d8012805300ac7da8047137a004e0fe8d5e80033ed40158013005200047a085e31f6201be0df9434800300a40098f131f6a00ac0dd806f1f6e1484a058ced286a062c7d88001037226f2037c1bb0baa50d47d8402980263ed401580291e82178c7d8813320b23662014cead0026174c7da802b005206440e181c11f6233b42ea8fb70132357c0b992871b31017e04289da80533c4c7da8ead03e600a44de405d9d5a05ac0154029805216bc7db40299e263ed4009802b0baa01bc7d840139e26000c0428fb50056031c009819100ba06ec0de8f411b2233b417782e9026636640a0805f1abe020c0148205045a3edc3a0870101460db48bf8fae80bb004c0638fb51e2600ac75681f302da3d041028fb700ba000c0428f1303223ed40f984f11e8207140ad8cec82db08bc4f3401380263c4c015852b1e81004e0cd8f131f6a004c015400183ea357c0008ce88027159c81b92db02da004c7d58fb119da357cadc84ef03ea0dbc3bd419b9e263ab47da81f3005626f40b5cf89035a06bc0cd40c780060214015816b018e06ec6c889da82d73c4c015816b1e82068414883e4834305ac4028f4083373ec4a0b8cec82d700aca108f131f6e3934108874f1f4d031e7da8f13000602140d08eac80bf017c0a094c481430504355409f810a286a009d30b1996004c46a40478386505401bc00919b500ae76e802b1e8206cc01580371e8100ae019802a8077139429280af20423edc1af80470076027a04cc001015d00ce10b82c2805700ac7a08edd03660262015cfb50006021401980a11abe00ac0e3819a805702846af8edd00563ec47da8033034605ac7c48ced000602140c881a71e26276c04e80c71f5e013419f85fd0ef9069e10681971b31068e0508d5f000602147da819b83363ab2050c02b000602147da80330142071c01d90211d5a3c4c0d0c1f313b5028676e81d3008a4ab40504133996e3d02015c003010a3ed40158f410266357c0fd89da826700ac76e81330341026604c8f4083433ed47a08003010a3ab40fc89da8057000c0428fb500660724756802b033f357c0cdc1fd13b5065e7d38eeb1c9905ce4f187330dfa1c140fe802d04da01a47d7402b805605ae2e98236814302846cc402b9dba00cc0e68ced00a605ac6cc804d0116073467681c9000602147da81910c0a276c956924728de011c015416b9dba0286050877c81f7023c985408185fe2862034c0812bb6028c193835f07e900ae0b5817303460cac2a693f3005501361988998806700cc76e8069009a3ec47a0819f1f6a178c4e7404d8066013476e40699e823ed40268fb1033e01a40cb80fb1abe07ec4de40fb81f623820cbcf41033e3ed475681f9137901a62e9804d1f623d040cf819719da014c7da8003010a04cc6af802903f608b43a186fb00d104ce0228f41040e04ca0cbcced1f6a13947a08003010a3ab40fc815b805a412a026c04d1f6a3d044de81fb03f2357c80e8eac809b3d040cd8f88806701340ad8033032d01360d3815b0066357c7da81a11d5a066402641a782b600cc0d381978356357c7da8003137a40dc04e89cf138e161c0cb91b313a506ae0ad80331abe3ed40d08eac834f3ed40198d5f02b6068475689d1009a069c7c48a5b0a1238da026c5d31abe3b747da8ced005201347d884e5206e57e467341a9810a270a026cd5f0c0a06a47d7804d1f560e542a941a989fe05da0d0c1fd1379056e7598edd034233b40d3815b1f61069e27f8e36833338dca1885090d1d065e230925c809f0fb43034033846a00cc76e85251f6e3ed404780af261602a41af8ead008e00ec2788fab19da065c04f8fb10c0a3ebc312833e806700cc02292ad009e3b72019d3450bf617f47da8edd1e263ab47d88faf03e606640008033041a3eac9cf8d98834737046d881f31bd106761aa93f882e705cc7d4416b82d63eb20c3c189030e131c00481768327365c67a81fd1af106162bc86de82e73a940f98f0a82d73c340f98ea682cb15dc931410d821a11020aec7251331050e31b8688819b07bc5b940c5a03a05cc0bb86470d1d029626986f480c3)) (q (ReplayFast.packedGroup 6 0x73e2d5819682e7060403f80a702e6073c8698991131e437c00382ff0422169c31d8fc8839f05cc035819703020de44ce899113060c0c4cc4173814e1274035807f032e06044c78991130651940ab8007097a36944c583f7088a0f044c9866701fa430418d87b50c3a084a053c07f0952029c0a481cf0979029e0538197030226444cc93952bfe267423a858502e5073e03c95b704f21a3c344834324e105260ab8196814f141c03f406b83fe029c0cb815500fe437c003962f078258b4250806b039e0524ae286ed008242a401e8057283a0b841d88be10cde19ac1148a388293065c0e7815500fe3694035822703fe029c86f80072c5e0f048548279218205220e7c06b032e055486f962f11fa073c035820900fd089e053899e80d7065c03f90a90082055486f962f07be01ac69941ff814e06b60c08a468293317c0ff8df8814f12a405380790292029c0cb815500fe437c003962f078206b4113823b218209e485441ad830201fc053814913be08240d6423b93ba07fc519422780fe08240a4c19702aa436419380a72c5a060405785a71bf205243a381ad9b8e29020a4c327032e05546fc962d21b20604053962f078229a40ff8a44814f065c0aa90df000e58b40a481ad044e26244ce80a7131d08a686086850e8a1962113c149032e055486f962f07be073a0d6c149032e0554811847521be001cb16818115ae2aec3178aac8293065c03f815521be001cb168181035a089c10881490b4e18ec964898e8293060403f819702aa437c0d682270d2e408c23180072c5e36940a482e1131e0bfc1149645062238442da8e5684530a5454d4227835a01fc0cb962d0d2e0554811847503022aec1048ad70c761b3a0d6c181032e58b40aa90d90409065e113807f032e06040d685990c820a0a0d6c23b035a08a4113822d010a069c4f8800703460474545423b80fe06b40cb8229044e08b40428181035e47d41658007015e276c89686991ac20bfc0d1422d810a060450d4227835a12a403c81ad0452065c3c1808500fe06048fa82cb015e276c2aa8699044e08ec6a24229a396065e0d68085145206b4254807900fe06b416782290302065a114c1af0302141c003809f0d96151c349811d07ee127404282290cce03f47f981a30e421c8c2228c9f29061e3c50e834f06320d8a114c0851409065e0428a27032e0132106c48f094233346b38f4b03f607b47df8a771e3108162d3863b1cc506b64cf820d040a472c0d6420d841a589402642138f5211fa106c99f00fe081492483e30296123c4c688312396358c0d389890526262a102c20d042626744cf85eb009901ae506806b040a2aba109c20d00fe267c10989931b4a054c0d391c31315084e4ce869304260fa414a81a28427484c50681a70a0e001c1fb81a30636111495f898a84234aec896868e814f1214053420d83022642104c041155e01ac02b827924be5072102c27906861a3a0e6c09d0c7906f69b091b480ff081403f84a9037a073453681cd14de1a4c0c08a4300fe20344f44205839a01fc0f3c0851449073603f8085095201e40e682b9145201fc0e686a903cd073603f8181039a29c44f68bc7148d07360e6842500fe205c03f81e78cbe55240be41cd895201fc03c8085030228a450d8a270cbe073400392130916079c026826702d6287440d83df0f72068c2268529010e19ea0f3d21307821a4c32f818114360f8c1f48a1d22ca068a0e6c085080201a203fc07f1335029e17f84450c5a4cd4203407f80fe4e5403f946500fe001c4cf81cd133901fe053807e83a7472c15e407f931a2624152807e814f266c0c080a7057226744c8899f130e1ceca5640a7814e06040e9848b1322267c2428e1722e9074e0f380a7814e10544ce40a783a606044ce817d1322260c4cf8007131a048434b9451014e327c02680f91325074e0d981d303cf386c4cf41d3a39626720e7c1570082040c6998112839b188caff847522e90716087909e8387192c5594181a00612346cf84bb17a64ed40e180850346013450e81a70eda0602065c49f01fa198406591208387070c6cf898c83874ed45e98d9f038601344c981212a49070e24684bb1b3e069a0e0cc47010a2baa0c0c18124aa4ba20dec2b900f106ee34b82b28373122c36891a8836f14a455c41b5940a558c4e141b38206054c76a41b1834e067450241af891656ca0d6ca7923862ada0d5c92d010a223a0d3c9a9010a260a0d1ca19010a263a0d0c3c10f21067e090871483370d949614129825e04a4241819a833b44844a5902f0c465744003419b878a001a0cbca29143606345024191810a266a0c3d471234a58820b9c99f02db34bc4c5416b8b0a1b82053c229220901fe0429185133d01ae0a9926c80d3386c513403389025362016c3d31435000e0018001046d000e0538197000333b400080330336000c2fb8603045e18047db8faf1f620cbc03489bd005a409c0b58f131d5a07c40358d5e805b3edc6cc83a1005901a60cd8001000618047d881b919d900b64e291ad1391000e0cd82350336000401690271e2602d401981bb1d5a070c7d88191000601a47db816d1abe07c44f389e50bb616c44f68fa70cea0b144d14069805a4a1c019402d9b3200cc000802d00fe3eda016cd99033600cc0e18fb103763ab4275819119da00042b585210b96) (q (ReplayFast.packedGroup 6 0x23943e580070c3a42640789127232604ba053c69500a63764507409f8fae1f2c22c90cb091223ac472956f000e18748938a4080d712146d740678b0e0186ab9952280bf1a5408f84892a461f243e5875d2132432c99286b103ea0aca029c06b00a6017c1bc909680bf014c035809f0cda017c0538181094237ec09481050a6e49f417182e121be408c25e912f0d1a25ec09d800708ba0f0430e95dd0a4e429432c84d90b960f7c1d787fd0882018408c806723c2042c52b8a37146616144f980e31b69042e2a489f480c304040858ca500c104a604f818100be01ac6fd8053014e4a0c83f912f0a4e04ec003861d04ee09e4aff8157097a0464230934f078202bc033927d05c238445478df9066e0bfc4ef409f80a616ac04f40cb93fe435c509409f80a6055c25e83c1014e5194003805f0302169c057809f07be1bac065812913d2169c04e81350b16162463a4135815e35a417f823a825304a40be8df90f12279a094c30d14d228cc31181cc81970604521806b00a6498402f80a7030204a40658a40825305f4584819d1759032e0358053014e519400381810276498452289ad0c460474540409f8302014c057805f0b4e055c25e83ef064e37e404f9649148634442c58a6c813f014c0ab805f030212f41f783271bf2029c05785a7013e02746b8858b0b1229a204fc05302ae017c0c084bd07de0c9c6fc80a700d651940039261148a26b4504862327e1014e0358053013e074c22b409f814e021404f80cb03ce4d7450240cb814e014c0e986ca813f029c2cd805380a604a47c3806a80a7032c02f80a700d606040b981e70cda4a0c83f912f0c7209dc13c809f026a338c003912f0c3a01344bd8413010a014c4238849144e286496a858508fe49f43d686912659014e4bd8dfb0cda12841f79029097a12dc4ca845d08c249f485287fd25320c940868547243a16147718f991d6a37c4678805302dd04d68978135009a14fc0cb93052016170c72d95a121fd065e336811d010a052c4238a1d0ffe10a20b9c06b025244bc13c8aaf034d04a606581e7014d032e0658007082a029c0b98135010a06c42a340cb814e05cc08e805f010a060424180cb0d52123c924817d07821a6409487190f2a286c026858906ea0ddc1a88a1d0f5e2862065c0cb014e151c3118447014e120c0b9805f009a16143568815103e1c6c3d8840709060fdc08e819b025d05ce0b980070366069a0b9c1a7014e472c04281df144d05264d28269134d020684183c880bf017c0a4805f084a020402f81810802277c0ab8e211bf1017e040805f014d032e11680a68103032c9ca80810581032e15d8081810206f405381ab032e02040b9800707ee0ae4065809d00d6549c0ab84bd078229b42c581ad149d06ae04081ab037b055c0e741ab832e02040538173000e0fdc15c806b24c2032c04e84872a4e047c5b4814916a22d1c34a858b078638620cbc081014e05cc00383f70572032c04e806b2a4e06040a4819702ae12f405783c10356162c311922f145a06b608e8487035906ae035952724c2032415c956919e5065e00383f724c20274243952702ae12f437580af0782065c2c58623245e2d1424d835103b63c020cbc6e31a1905ce04082b9032e01aa0a4c15721b102060358181057e1a743c18149000e029c15f806b0f06032c04e84872a4e02140b9811d24920f0409787130e3240bc3ca81ab01021e820d5d121180505ce8e581a6819706040658a43109a05ca065c1ab014e07fc00383f7019601ac0c08447040a1a5424f95271476055c86c8a091456198407e831b037908160d5806b24c206044d641ff835601ac06586a9032f060490990df0916107c05782e705c6065a0d5c0cb0d520afa0b9c06b2a4e052c5e240cb8196060415c8a44819701aca93814b014e02140c081ab186e30bc3d1869d0f0630d40a48c29089a001c18d83f71802032c8e58b38814f029c0b99395058105ce15d80a780d605cc84b8181014e05cc10241cf80d6408c94184bd08c217e493e40a780d6549c0b980a7026a1d44a70417382e61aa40be82b9014e04d40c080af039e08dc163820c839f05cc0c080af014e04d415c92490d5205f40359527058e03243a8921919ee38442fe85f52782360a0e1c2a7053a0a7c54641859c2206120cbc1970dbe061449486a50b522a3a0cbc5f51c222a3a0b9c157057d029e05390d3130601ac93082be8293193c0e140a782a6260a03fc121150101ae03f806b0292437c00384bd078205cc05381cf032e29c40ff89ec835b1a5470c406b829237e486f800707ee06040b9813b097a0f0405381cf00d643ac0cb89bb14e228e408e858b1c261a5470c8a52832f029c0d64173933e029e254817300f2065c0b980a7039e01fc0c081af0422001c1fb814904124d9c08e84bd0782121c6fc809d0426169c057867f146d084e6d28a37145a1a4c2c58e18841301ac0b981970292029c4d589a3013a08220cbc173032e073c0c08a450d2629044ef8a09296621520cbc173014e073c0358197030228ac4d68a45023a084c4fa815721be460c00342138302073c0cb807f148a1a4c0b9848900d626b408e80a7145612740d7800707ee11140ab8da5141228ec33380fd063610b43c787bd0e5220a418793a6841301fc86f800705fe029c0c08211015e35aa0ffc5970399) (ReplayFast.packedGroup 6 0xd417580070902014c0498a9f157e52ccab7409380a6024c586909b175d024e0a7881521ca4804a278b2c811305ac5dc406980a600d452f805300d200d4902882f22ce43445104069806a42a406d81510302001c2408053240a209c84c90cb2ade42e454f403580be01a401a8089189e0214578408980d200d40e0803500d2151c34b870f159901a601a805f011201a45384089806a29a2034c03500d1020e32f871508a6439a034c9eb240a16c40ed821d1b8e209c41583ab158645c439f81dc80cf29cc002403580be00d40338069142248044169115010a0b4c42b80d705d63fa456e4069806a017c0338085051e262a033c085133d00d60338069021600d45089201105a44541758fe9000d00d601a82eb000e020c07b819c8107110c2a1869508f6199c90093df267e209c41683c1079a432c3939571010629d454c8a9715364e9c18f915a8107480441390cb2ae247fc4d1403588f600d45089201104e20b484c91710a72432c88a95910afe040c0a895c521520bac06d800708864be420483c105fa0da40418ad505160e52041c57f023e06ec098809b03ea0e545dd4035a1520bac06d8007006a020c4c540358886150c34a847b0932199c900933f104e0f3486595712b2216044c39201104e14e420482f122e242644148667081618ac31083f70d2a047c16f8093026205840dd8241011200d407f878c8217017c09b810b16ce284409092f505d6001a085c2eb000e110c085818d037a2a920c6c11f037a4bd4589413780be267c0a8846d01071444003406980be019c51480691422480441682eb222a3fa461e4069945226345028251006311ec90088272196564408f91710376159c41691152132063416f869509324bc44c0812f025a3fa420d83cd010600c4b0287b70e161e32033c06900be11ec033813703561fcc50841aba6a2067439d9570833b2a548ff8b06826f043409b9201104e20b486587272ae22ba47f98b62826f2cc48ff8ac0821b2c448ff8aa280cf29bc225810b00ce43cc5b340678896019c085cac5176606ac59a40678d2a11ec0338087a1e62c4a034c05f00d2021a07bc4272ae1021e5088695142e284c32f844b0a86021caa4898a810f112c0438bac80d3017c23d806901ee042c0868b9918ee040c0a88c2305423b5490b80068217042c90088271052432c3dc9571137a27a4225956282171a54537844b0a86042cab8881b2bda275207bc47b01ee29ac086c7f314cd03de23d80f72402209c86590872ae251c44f480a713bd03de34a8a6f0896150c085847b01ee12ac6448a388217042c5de406988f6017c03480d70fe63122034c05f021a4804413882d21964454a38806908f612b42258a2480d355f45128a1b026e01a2086cc4d0896150c61c844b0d2a021e0d988eb000e124404340f78d2a1f243e5875d21ca432c9009571236a2bb207ac45308a25282073c47b16ea25040908695223e08ac817875d21924484158842101ee0aac87d407f8886001a02fc053057e017c89780e705d6001c30e912b01ea01fc29e8bc5123e225c45f93f112d901fe029912b225e187407a810d15ce29f4571848100fd0436029848314c6047c0298a8114bd03d64f58b0d153e252c5d740e7857e017c1758007225e09dc13c912b0886039c0ff853d178a373433690e9251244bc30e928325624f3c17382e301ea074cb0940e7857e017c89782eb000e187407390bf133903d687d89ea81cf0afc02f9283225e09e413b82eb000e110c0ce861d225619b407a810d2c26061436e93cf01ce1a4454781b313d50676173890f0469043615f805f225e09dc175800704f225ec89592830cda129407a96130e22061417680e70032007c17c83fb002202a40868a8f03ae33fa07ac2e3022603d408f8477033a27ac4dc81390e424264097809b040b340c3e387f683ff003c0088bc483d709e413b81191c163904a1681951c29077e2218c2a83a7039c54741cf80a628820e6c68b0c3a43ea0ded0bd2ae106ce23d840280cb0fe403241b1879a16cc2f741ad85c60b840f541abab4e1f243e5902f21964484ab88a10833b3fa414487ca83370a7c8774197810a262a0c0c1031da905cea9187c9205e28140b7d1210d9629e20adc69522422dcc39081d918b5024e1fb84810f6d017e02f89eb01262a8c43e887f00a62a7ca428a7521e62a52085d0a3014f1874311810a8127029c04988f511e652145884093814e056c04989a282b7029c029815b0d2a122447288eb00c2021c003846309221fec587415b91da23bca428b0c814f27a405390f313b1029e02989e480bf017c53680a700be2672053c05f014e04ec4dc886d10d6521209dc44b25d6569a053c05f00a6298a02fc0a700be024c0ad413581b603c494f80cda18a001a053c0a700be04d4066886710d226dc16287fb020648fa09ac151136e03365338a13261e55c2053c05f013f014c530405f80be029c04f8093026a260c4c5847b0d2a580c0668060826b0b8c0c293568253036c07888f1000d029e34a805f014e11ec85180610c3a188c2c58587000e1bcc56a40a780be027e029899680bf027c049805f014d042e3798006814f029c02989b2813f042c3af80f1013d042e0538053046204a40038ed50206042a094c69509121934a6c410b9b9e2d6a053c11d0912029c87987d711d6))))) (q (q (q (ReplayFast.packedGroup 6 0x88e4df89c12162275210dc4432755019e106810302a2019c8ed81bd006a29cc10c93a913d9086623e8dc713d2277434b933927bd019e0a88067046a457a109c5b10b6621c434d8a52841b29ac5088dcb13cd070e87281c2841317547a941bda1520544ae28067037a444406d8103094e325c72080871c6a11f4a538e15050e130c50b41eb841220ea033d0a900ce444406d820d03d642a406d81511c8238d412b84b2841b11f45018a010d2e090a033d0a901b605440818ed5000e3fa43e490e5088612bc0338a68841321c4858884083d70f1c53841dd90ea42c442241bda2be480c47b86430cd622c40de41d594064eac4f7418fa4be154411794bf0a1205ec46b8009031e5132067d0b1019d01ae035841b0a85074e32481430d1e50c40de41cf94b63e220e1ca6f2402284a030c47b00c1028e04680a2818b011406240fd81fa438a06ac46701a9027e0fd809e837b00d49e440c7806a51f201dc03b018d06ee2458416836700d41e741ab806a01e20d2c41511a5050e3358142833f00d4455419d806a092a0cac03522c1063601a8280831300d41424181806a09fa0b5c0350581058601a82ba82b700d415e414d806a3972098c0351cd504be01a938e8253014c885410d84a233ea085c21716ad040612885d881fb256419140f587fe0eea06fc1a519cd03561ff80d4814f10dc591409f99f2186a043c66f23b1020e04281c280cf28549868a7080af393401ac05300ae00d44cb405f892a40cc3e3805e806b00d415c808500ae073a02fc1e303c2324404b83990992002c5d5831480af00d402b8067082a3e1c04280830896017c5e088530faa459cb10821b1529017e02f803500ae021415c847715a2224c2be4083810a2a8c56f844308ee20e2033c06700ae021401a841501061194aa580850d2e4904873882708a611dc8b894a11539020e01a841500ce015c04282db0ee244547f48ae118222b7a033c03500ae021402f928f082a47d4041813105b6085c6588a91150e44fc541405f806a105402b808500be2b74221847700ce214a02fc05f006a105402b90d100ae02143b487710eba44547f48adf153a112c07a8bc080bf00d47c3841500ae0214033805f05b5020e3b4877121ca44547f48ae124022af2033c0850436088c550405f8ed21dc487291151fd237b456e4057806a015c15c898c80af015c01a82b90d52069cabb8fe90f9240bc8908a0480af015c01a84150572276c0038fe90f9642642cf88471436017c2be8a2880bf00d415c89db082a001c0338fe880af047c0818035082a11f415c89db000e3fa43e59099025e04b4026809b01b6015c7c38a25140a387c11b89c301ee087493a82772082240202bc035057201347f487c921ca4814514403580ae014c531803500ae017c5384035806a015c4f5869703b626e45b98a1480cf1f243ae8697236900d601a805713d6019c08f95491396197c6124035806a021c15f406781062bba02bc06700a6017c532805300ce265c02b805300ce0b5a02bc06700a6279404f805700ce014c530865f014e067c53e40a780a6047c34995330cbe28fc0539320813f015c033805302a20604003809f153e205c5e6409f80ce015c0a88181000e1a4c029809f02d62b9204fc06700ae0a3404f405780ae019c029899700a60b5a06bc899010a24c2044cc07010a2afa02bc13100ce014c02b8a9f01be2eba02bc067006a0bac003848107ee1a4c24e8053132e283c08f91b503b6199c3b0876322e23c0438d8727104e0d3c91e86d5149616b41f08a31088a015c4d980fd274e07543c7405780a6265c0a890a900ae036c98093ad147d021e08181512b8a04c402b815b0516053417080f680cf019c15f4075a4022812033c06700be01d44f6815108f64b9c4d1407580ce00d402f816100ea2a9458981352522021c5ea80d725121a240f589bc810f021c5d940758d2a11ec044810d089604a408c840d104e20b486591152af600cc256861d014e001c6878ed51c6649e403a8341020240dc4de85bb049e134c0c5877505c2042a0b5c73b0065022606b808902621544170810b13790586033803500be0604003816102b623ac5ea41618302001c221815b02c24bc45d841618302001c34a8033102a439490089d882b7040c06b8057026215440a682e119fd019e03382be829f188c87d410b9f2a13f40ca8eb080cf017c033810b02a2053c4dd8a6f21e6285a0a7c10b05ce00d429d81310d5e14ec0a882e700a6015409bc1891a4504c613b82750d1e4254772410b80ce11ec02f8131021503b60f088d880af571485480d700ae03b40144131820629cc9dd410b9376056c50b40ffa77e19945be86628113014c04480d70aa250c4a168d2300a9035e346868f04f24a42044d27128660462033c0670d2a11ec01a80d705ce0b8c07f88572c3202247a5957b2b2218740fd925f264a266a07fc2e305ce014c10c805481ef024c3e3866516fe4efa06bc06700be0b4417a82ec81272e0c5c38ab080cf11ec08181510302001c7f487cb2196019cac84089902a306c40f40699a7a07f473f403580a600d40348ae713d631bc02f8dc718e501a602f8053006a2994034803500a6297a034c03500d2014c0448a9f15ca161c9208827219605ac35680a715a502260298dc7179a49049918827014e432c044406980d2) (ReplayFast.packedGroup 6 0x44844f7402d802a26d40328007002a00b40a489b6805b00b40328105000e0054897897b250649f4124861d0a4e429486380c10c6a269441b8835134e427496a823f0aee26bc0648eff0362080c6c640c1802a26e2032c00700ca1ecc00a89b480cb001c0608fe90f9240bc890883f1086019206ec8eb142503060608035005a005425480dd134e26dc34e80011f120a844d0807b0e9a3ec4984855681bb0304066c007002a26dc47589b880cb00d40328e4c818300b4003912f1f0e187405c8fe9218e4baa05cd12f0c3a4a0c7c38035023e005423e84a91372269c0008f89257250b466b40b784c2367203ec015136d00b6003802d00d747fc7f487c9205e448450b402d802a26ec016806a80eb4eac4d3406b802a47944db40659fd21f2c84c87c9205e021494f80e101ba448401a825125d202dc05c8dd11f121ba4110875b055100b6016800700ca019e8ff865b14050196016805b800e00c600a865b134900b60038443002a047c01692030cba00c44dd92f5142d00c63218147002a11f48ff8837136a145c4d683d3270900b60038015005a29c44dd90c71fd204d430e87c9031a1d7411e8802805b001c00a91ff1fd21f248729205136900560338085108e00540188065005a019c042884913e203ac502402d80ca00b40789079082a00d420080310896005408f806708fa02145138a1b0d2a0334502861d0cc246a422f805b0fd22874661961480b7289c34a84991452016c6618827270a432c1b087b680cb0194060803080cb0194018801500ce11f4042806b14361f5c3e590990b3e276a035ca05006a55743f98a2880cb00c4033808500d6001a018c01500ce040c2538085108e28940188007140a019403a95770c9203c4514818d047a0b7a018c067010a211c00a847d0886281432d93ab13e201d4514402d80ce0214423807d006200540338085109227c4502802d01d742c44bb8a29144e05841c5402d8896047c04289f10346001c5b894af1f0a038c04d8a1b144e48b424a859d2ad600b203ec031002a019c08184a700fa019604289f1144a28148588a292b560e8c33680651386056c5e4407d80ce02140c0803180ce0214423807d0062019c20080850346286cabb926b13b501f6018806701e201f40f38401224e1874066c067010a2394abb407d81e219248fb8e2320860622018c06700fa00c401a80850346001c50d839f010a068c0038a1b2462289a018c067010a005403a803080fb019c0428035002a001c018955d00d60054033808500eb21245e28a2480d723ac513403180ce02140ef847d024a2f02016d57f1431005603380851446019c08f801500fa00c423e844b010a19dc01684ad0f9642643e687b900ea432c8c68a05144e01ac955403180620054060c00700ce02144f88269140901d60428067006227c2016c02d20f203bc0758074817f056c001407d88fa0054225808500ce55f425687cd066a1ee43e590cb0a724264018810313e246348e28007017e14a48bd808500fa124c51340bf810a019c50c407d8226045495181c480d70444096403180ce0214511811f006210540bf806a80eb211c1e6802d00ea2874060900880d7040c0359275002a112c03380850fae1f343dc81b480eb0f041e6802d068a287401280bf201100c600a8067010a1f5c3e590cb006101ae03580db002a11f4225808500ce55f4b15406b80ce0214511801500ce01ac30e847d010a068c30b8a0480d701ac20a8007010a019c01a81892082276c11b821d1e7d01ae23e801508960214033957d095a1f2c8658a2300ce0214018c9db010a55c4513401580ce021451280310cda005403a807d00ce047c081808513e2288c513865b000e0f2c8128a1b00d6287203ac01500ea01f603380150746063a03ac47d010a019cabe84b10f921d7404289f1140a289c11f8802802b040c336811f0c2205fc00a8f870cda040c308800724ea045401a8067010a08e42218a23144e270c0e690fb04420d0422d4015820619b4308811f02fe040c33686111f0e129c00a861d00ce021423e957d03be12b43e590cb00e9005608a81890d16072c00a4075a0ae289a018c11f00ce11f4042807d006201d48db80db019a04b203ac11f08fa021403a80070886038c5f893ab17ad063e0428181823e01d400380e313e100c603384a9010a056c0018e4d021e3e241248cfd17d62fc45f7803117ad0336066871282ff036c03a414782d2058c0c041258f920336872805a80fb11f409282eb000e110c7f493ab0f92481c508407588fa0334096405b80ea28a200ac1150312063401f807d002a093c1fe866b00b50496033852c810f008c17b85bf01e5019eaf481511c82051c23e80670896439c043829b142d021e23e81d480cf019c0a38087024a27fa043c151192e040c25395c5010e235c539828b031e394ca538e4d05c208ca0bac16b1c99051e01a81511c99049653790b1142501ce7208e35050e3852033c151020611f40de806702fe07ac11191db03ba089c11495c500e601dc08980db222205d400380eb004a049496881470b9a084c0e182e1038e3aaa0bac47d088605d20e1c2191d7208744f6417583860f540ba8a06838712b491681c30f9108a650189ff2bbe27ca113c06703ba07ac95941dd83ba20f2111c23500ce088c0bf8151044238b20bac26902e9)) (q (ReplayFast.packedGroup 6 0x16c9f380008183261c2448031020e018c03c8bcf023e2ebc90082df104e08f4060405b85ee4f342734031930e02144ed8061006200a41fc80b905ee016c3208493020200d490188f7279a08940a384370ade44e2080c987010a276c01480610062016c00a81070d022a4a018c029074600c205cc061130e02144ed80b900c600a42df803080c7018c01a8987010a276c03081071f0e27ac000869520fe001c241811f11da23bc5d7912f0c3a43e440a902f0eba52149418b0d285a049423482b280c7041c0308987010a276c3368105174614dc93e8baf1c2208fc65c9283049203f47b78eff00c605ac0658c0b1da2040410082ac8173041c4c3808513b604340148bcf0172054408e8b0c8173261c04289db021a00a405c411da3862eba086c06105d6261c086801513da268c4c3811d00c216fc4f5913713b1041e02981bc80c304e409b898706e601840838139026e2ebc5d18bcd26f227aa09cc10700c204dc4c3808513b61aa40be8bcd17462ebc14d8269047e1d5c3a9800704060eac21e410d80f2261a083c061026e261c03c8107160e01844c3808513b649845d7410780c204dc4c3808513b601e408381d31799041e0868987010a276c09b806100f204e413481ad161a0b140e2810702d6091c880413997464984582410d80c204dc4c3808513b61aa40be81c31619018609b8987010a276c00a802900c204345838b05053604e45828b07010a276c11f843d07563d9c7068201237e3c1a09cc987002a2c1c4bb89ea821b01844c3808513b604dc0868065010a276c0148b9d0896569c3e590990f9240bc08e847d034a443c06d91432bba04e4afd83792a7d04364c3843f00c3261c04289db00c2261c04289db176204dc5d38029034a06c47c483791c0604320d8c987010a276c0ea8449176a00a45d88137174e06942548299137a01ec5d38bb1010a276c70181b10219075600a8b11023a2ec438f95a6826f07544c3808513b6279409b806483ab00d40dec987010a06f472641d3a4c22c420e6c45308a20ac20e2c987010a05444ed41c3ac0201e20d6c00721be06b40dec15713b5062610b8189031906d6618808515a506c61bc8000835b02144c3418f831e3d3c7aa85d71ead063e0c785e10bb63d620c7c2091ea106366f285df0bca3f5a0c4c5dd0bce3f4a0c0c2e1121606b205bc0b71b4505fe172960282f307d477941499c16398c0fe8d1282773af47ee81fd1ae504de20a8028826b22b44578024825b124488b4125823a5102088c5b714621a1c52f40fd8cde379a077c8a7005225ca075c98b002a283a070c99b002a298206ec5412b31033e682868c819b055c17740cb806a0b8c29b40c1a132432c82b861d2312063205cc1ab1c9901f602982ee80d70f344c940679cb62582032c02d002a26e4016813b00c300b40188a6c805b0184016801500ca4d6c4d240618d2a047c016801500ca112c47280612a4612bc30e87c90f96036c3ae9099264a063411e82b503ea268a032c02d006201f2016c02d006200a420080cb2a4643cc3a4402d806200b425480350d2a000403288e50c3a171c9eb81ce80cb393450986ef16e500c6016802907f2005402d907f020a14dc336927d0b5a01940338b4d1192232c5998b25250625ec12480310286429496a8b6500c62d4caea8b0125be0c2c5a4406780ca00a402d907f020a49f42d6866d005a0054033853d252e00c4874834712ad019e032802d148a29a423e83d325d612c2032c05b005a1a5408f802920fe041493e85ad0a6e19b41fc801500ca44bc941861d0a4e429482b8063102a1d743cc82b303b2019c29e9297006243a42fd88b911760e9c45a4067a0ae20743fa8271002a1f942f489ac80cb419c82b90fb0cfa205202dc05b00ca47fc53840658182016e02d91ff00520bac50190d7142d016e00a805b134a26ec00a807480b700a4254803503a6000202acdfd04aa37fa018c21f225d00b6014802d08960154ad3803125d5015600a89b9005200b42258030805b12a400a8029005a015402d907f1b0203bc89792832b5652e42fd83a880ab00b402a805b94da00a41e58031089228d202ac02907f241fc29b81050cda4a0c8528063225e18741248143002a1244252853524fa257c02a805b140221ac50a92d5047e55a40648d8c80b700a44a590fb0796112450340558c3a00a4077895f002a26e408f801508fa12a495c90570fca207c88a84ab00b64b7c02a81791d660b8409b405b9632587c594402d805a29bc016801523fe26da016c02d14e200a41e58a39089200c6257824521f500b68ff8015137200a424895b30802005406789a48053001c01480e100b600a60168007006200a403280352aba047c7f492f50f96282484c859f13b1019601680290062001c01a8fe923fe1f243e58871205e426497480bd14a603f4523859f13d900a60188029000e3fa43e4902f224228547f487c9205e448406e4031806a00a40168015006226dc8f289bb2aba00d44d689b1134500c60668029805a001c2218031005201943368d81225e43a42e0861d104a27bc4f986a713ed0196014803100ce001a014c031005a001c00a84a9006a01ac94181ff0a7a2f1400b8029000100c60038065006101d685889a680cb001c05c8443002a11f403a89ba805b001c032802d01c3196c7f487c9205e) (ReplayFast.packedGroup 6 0x3ca40fb8d4c801b003400bc1b30061003603c8017004200d40b5800d0496093430c86c10926345c46d4079804201b200bc0210062005c05780c1151d005e2bc903300fa02ec0188021015a51bc70880c701860b9c03c805303c2078c04b816b0d7a11cc21795f71bee005c64940c7956a377a061c021086a00c205dd03300a651bc70894a91bee005c75b407d80f2008401882e102d61af435b80ad017601f46488031010f34240438db880fb00c417080ad20662ad45c7807d016502ee8198c99193602ca056c0ad156a030c06381fd01763502063cf2904a63cd2061c1f7172502b65cb8258810f095447c407d9932328463d4079804205ac03c84930af21b0203cc41d006a2cbc0f04073977e042c5b683e71aaa096c68d40218b4e0de401881230d7601cc60685a706f201cc35d8031089e048c01a802080e700d4440956d267900867f188da802f04cca438017079a28fa00bd4871475003e010800f003a005ca3f40679c52382c0f88d1280cb021444f40238046021441840238046211a02bc60300c500b6253847280530d4c0184023804600a4018812302c605a4016821705c221ea016c029004600c4091816302d2303435d816711c63ae46ee825317362f62014c16b00470ee4018401f99ca00c200cc031240208fc41381db2bc500460a584a300ae00a403284930202125c00880191af621e200cc011020201949ca8899110e00a42498497114e48240164011805201942498101092e00b417b80730896105488b861d0022569c03c87cd125654ec48840118052019424982f7222e187420a807308fa0054080849700ce00b402b80110046007c00c88cf1166231409a865f0536216499888b707820d1203cc073005a112ca39884480e700b401480650926040424b939512e6197caa4803080cf019c03280730d6e00a424980570296128c0b08535092e35ea039c02900ca124c17b911680cf019c26d801f03c9019e008801f00ca2564055803100e6019c67240738022007c0328959015600a40d2806280cb040403980650062136c26685a91f4601e44b7889912a2162c04e8d7080f300a417b8053081e030a039c011003e02a4039406580ca20ca039c02902960bdc17d84db099a1244063406d806203fc1738148805b015c036897d1142021c039802d12d501ce036802905ee004426d801f099a014c20780a9021a01e2036c05700da25ac9ca808680db00a424980571142021c00a847d092e2494463897f22d61b4c1e085ad076d019e266806d00e500a6056802900ce136c26685a30ee6239c03e40ad80ce052c1f18a0d12a5021e02b88a1010a24d2033c087015a019c0148057010a001c49c8623126902b601480570022008c00f8019114a22843119480810f015c033802909be1334328815b1f7101ce30183b680cf03bc44c80ef0062019c03980870b0e2272043c4db099a00a403985a300fb137c02b84cd005219447ee890d006a3ed2039c06701de00c426f8057099a00a4328814b0022136c01182f9003e006406b92f712b602b42d4943900e608bc0bb807d010e04ea06bc007114e46544434087806a2432033c0ef114a00a606b80290022136c00f80a9010e019a06bc0d71066005443040d781ae00c40a5801109b6008c00f84cd0032123c0aa932b097250e41ed85a51289035e08291cb01ad041601480110046007c00c8015114e520423b8057002a439c45040298202212cb0080290022008c00f80192902221c43c9229113100a626d84cd020200c424b810511f6078c08380290b4a3e8c247807312d208740bf4109891e1eba083d6010a79021e0f2814b05f60be404340ff81fe00c2082c495092d021e4a98e5b010e0efa060c2e711b1021e2fa85fd00e501f600f934b0c06030a03cc5a9018501ce0188011099a02c4547803502f5015e08380790202015c0a584db09aa1334029951100fa369486985a91c26030c0cc88c324e21a3202bc07900ae040417b80c10b7e01e400884df0046092c043929102321a34a16807301df00a443040738022008c00f801900e651fa060c07902e902e6082871c80f30044011801f003201e497f815302a2253406b801528fe222445380b9043648d205cc011003e0064011801528fe4bfc45382f725e2566c22180b923ee520203cc1070022136c011801f099a0064a1c8079018205ac941853d2236030ca1e80b080f301e40ab886105ee16fc00380110046007c00c802928fe48a443c40c180f2055c08380ef01820422077c94d05ee0044011801f003247dc00380ef023a00a4221947f17e621e208ec8c11246226484d896e8213133426d85a9006200440bd80c305ce03fa03cc07902b1031eac9839307ba168a061c4db003e07940314079820e052c17d84db05f2007c26a84cd0032014c08680c312a60efc80283e3096a172403c8f830cda0424346811d1f0e168406388c303ca02c2063c023018d04760088023003e00640828d1902360474a3f888910f24f8c441411d810a2122058c0b1006104360a582f705f658c2083c011003e02a2080c849010a20ca05cc0b9120d03060a5806707ba254a05cc015110501e6018821d10c9018e816803080c308fc16c87690ee21d7488a81cd1781016e876950a8063041c0188987010a276c03080b911da018c0d5807900b603044f5405ba3ea))) (q (q (ReplayFast.packedGroup 6 0xb9422a409d8eda02143a8407580a62f4c085809d00ea057a04ec16702c600240f44075a4c220c404288468033005c029809d00ea0064075409d813a005c09091ff24d2262a03ac075130502b60c88a24813b014c36681ab132d024e6688c83190e0da4642406daa5e289a017c1c90d19007e1e98990801303a405787c700120b9c0ab8031000222c49d74009801203a401880f900a6005c1bc802f015a007c04e8015232626b484d897721d6032cb24401f8062002407c8053005e03a41bc80ad05c6001400b801f0046024c282806d02a259248cf8977158903e60f3803080db4ecc005925e805f21bc4cb401f815e1f1c01a801e80131f1c07480af006205540ef80090bee15ac2d4837919c9002607480bb006202bc3e38ce5015e1f1c07c81df01d20b9c172822f02aa01b40bb8009024e062c30090371162174c694802f041e3572017cd3919ba00bc69a41e78f8e02bc67241df806200143e380e9015e077c1728ce483bf02bc6b340f98f8e03a4057803101f2024e05787c7012600c20aac5050f8e02bc0188093006214143e380e9015e03e617381e681d31f1c01880af01d2344a05ec501272e184c1bf837080d701ac4cb4013815e004c0188053279502b6215899c80e312841fc848b016500360068c912c35004e10b80570cee00c402980ad0b4e240c0ef815505ca23ec0f5852729ba444c27193050ae2032405781e7015e01c404e8a3b135a004c05e8d7e80e3048c07c89911306264c3a8807083d702b4057805700a607c415b81ea83e34ebc01841eb80a6073a0efc0ad00ae434c2d340ad8062014c05641bb80a6123c34f405782ae014c1778bd3006202bc02b81bb2ca2180418e41bb80ae055c02982ef03761804b2841bb82ae014c177805717a600c405790d9045e19dcb28948f09fe32b4329405782ae014c1778bd3006202bc11790d921be19dc02b806d0376077c329405782ae014c5e98031015e437c33b805703be00320f4c0af00c5077e1b894b680af2f4c0299221015e077c02b801e837714240dd94c11959079e0098d3c83bf123c02986c6816740cc2bc80b28373063c55440f7a75200c2010c18f13e200c400b81db1f4e3c4c5c48c91004203da08ec4c90239037e0f18028805f00bc06f40a182ce02820d7ca8f006105a60b4861501ad029628e80a4802300d400840f98dca048a04fc2d301f20fa40d1808517a6264404f8053037226240d7800704220d9a0dcc08500a63e2414b898a81f32f4c0428991013e1b341699213000e03e40d182ff141a08440dc40f98a0e027e07c808505a6069c4cd91cb0976040c0a9899d0916027c00341b9859a3eea07cc191010a2f4c4c886970242513ca2891f9102a262407c899d0372077a07ccbd3010a264420a80f9000e327c4c941df810a386c4ce41dd9a3a00c20ecca4f017a26da0e9cca9195e07bc66041c381624c2c01440ad815e003204fc7550f55002e0b5809f2c7a002c01a8afb002e4d2435d87d903c202b204fc1d30afe070c01a8afb002e4d2428487d9013d075656580151885074eb1e800b12ca070c01a8afb2692005c0ea81fb03a5075675c801683a7353c12a8d00839b34f40f78d708387070c0e2c6bb02d5070eb1e800b03c200d457d8aaa8143145405041bd82fa2d720d9cc07002a2ada0d8ca21002a26320d6c6c12372124c68b41a5800e286417f8a1a8333303400b418d81de11ca00bc035031a005c4f8418f810a26220c6c085006a2622001c0031c6e3d020c4c18f0312178c0c6411d89a20d5c08e40df89d20cb406f41819a9e340412e8d72824708344cc40ed809a00c452f815724ca1ce40298d5f016f367c057409982ba0b72036c06d0a1250bc02a9395000101b6036850502ee002c0f490370092106402a80070062076c04c406d8d86015601a837900aa01b401893b317ea222c5ff406d86f200c41768123006a08140c080af1286324435c86bb0d7e06b464680b72b1e2f7a02ac0ed03320154018812300da3032076c19906f200c4091803501da185488880b681db066402a83790062048c01a824b1fc6006c05b86bb01d9015601a8bf506f200c40918943034a010c05b824d00a906b601a86bb071a107488693b0834b08d45c88943006e2de41708379086600c20ccc379006a0e92050c57701ad004600880a082ff0044659417d8022087a0bac0112271056e0088c70814f0044053415180221d2a0a5c01119b105260088710828f00441c5413b802253f209cc01129e504de0088c8a826b004421141338022152a092c01125c1047e00886b4823b0044929410d80224b52085c0111789041e00886a0820b004487f41018022427207fc01122d903be008912881af0044270402580220092034c7bb2b0207cc034406d8d7601b2063cca3006102de05b80c704be312a063ce3f04ca37fa02ac0c72bfa0152063cda11b46094c6ce40b7816e369a061cfe318190306008902b0b4613742b58cb280430b84018800d0dce004e38b8eac801b3ab40098fb4800b003401a8b89017600c40028020813f03040618255013e36ea061cc7d1a59030654481ef03ea095469f40ad9556030412a80ac80fb01f40618f6304ba3e72061c07d04c609547bd40c19e5235340f68efa804302ec0108e6281770de40b540ad9512371203ecdf31bb6095c6f140799a12) (ReplayFast.packedGroup 6 0x18fc33c8081004a11bc06880d920b603cc1cc8049007a214401d92890d1a00140218db70031010e35e86bb004a11bc3208081006a034482d83990cf203cc024803d00764a2442880530221006601a8023010e49b409e8149003100ee06e86852875009635e86410d6e020435d80dd006a008c080802506ae0e64157804b25be57848614025805a1af432086b7010200d435d80dd0046040430e80db00a62004428802503921544002803b09460d6c2398db7012606d40038111243d00ee428805307d600ec3ce8030804b214435e86410d6e020431f86bb01ba00d4011810100a61a342188437014e11cc2bd835b00860fac01d80312b2a0092021c053009d00b6016816b0cda010c93883790031010e0b5802d0cd600d47f180dd002e01ec03b80430d1e072c60640438cda10dc21880350046014c34286410d7a040435d80f301a2405408e860907ea01ba016c16b25be1a24157928901ba00d401185bf0d7a040435d86b7165e00b49d88131008604d406880a5022e0de4a03811d1fbd02969b7810f23360d5c47e8390805b1a2435b86bb01ba00d401181010d7a4b7c15785bf2512014c0528077011636dcac195e101e606bc002811101a2034c2bd802d010d029696f8689055e16fc01a86790062002c0eb40a3886e10c401a8023019e05d4083835c81432354665407d825a2cba038c07d00e207bc5bb4095806a445c16a405580aa05aa023d16721f900a6023811280330064042802880e301c468f407580ea0962043c01700a605642b94081806a2cbc923402f8cca020410b81fb03da3ed4790801700163f74043804904d600ba043c1fb1f6a00d410b800b1fba005c0f68f2102f6132cae48f7d04ae3e7a040c665042e07346af8035002e002c6b9808102f6132cae48d4f04ae355a040c017009209ac0c04079813e267a03ac08703ee07e46a9825300f101c6038826304aa3caa038cdd304ae3722012c89b00e207f401240719a4235b40f98d3680df0624091406d810a0c4a00cc019133d017602e80170072352a02eca0500ba289c01c90d71351017601c89a9140a01749ae8a2480c715ac07f405d808228140088a210746001c4c6803901c63d944d44041940a00e44d491c3145100e642381b100720b2409d40398362472c0d88011144a00ce5028a270d2a26340208039000e3f1401980db102a2abc817816e808328840d881728073289c4c690df02a626a41519120805f3df412e8df48053006451440259cf607d46904013805202dc0088031004a19c4009803901fa014c058802f21be0b946ac403980a606ec6488071005d004e01c8025087610c493080310022014c25280c7008240cca3780b3192238441df848d0326004c0ec404180a6018c7d380af05ca499201cc02500721234811843100a61294059804105ca1b5c0588fe50385010601c802524c24ed40648bd30ce6004402982e90ab2073c0ec8d988073055c012805305de00e40e39270807300c40578053191e194a017d4c10ca2078c28480628053367c004402580a603346cf80090062014c01282e5015e06146ac4025a046118436d80af00a600c470880090ca50046029866d00ea00440128029024a08d46e6802f12f6047c06082e500c6499405740298cda00440128075047200a493e803912f604340a193b50d1a1554671912f0b86171408280eb01fa05a401780e900a657ec5978fdf010226344c58991052e354201cc0750022009411c8029211219b401c875900820b1a01cc4bd25be23f2014c66d0d461a94099868c804b44bc008807500a603140128461091a49f401486390c8e043406f866d0d1a059403780cb016100a6897802923da19b401480250916123493b80c501fa118493e80a521121174051807500a6129401c80b1203e01b4805805d010302140408a26811747843464081810a013450d81a50b0a3ea202ec0c501fa0094230927d0916014c01c80750052028c897815d00b901b61da8095028901760dc80b12116173c5978c80807319b43468029037e00942468029008a02ac045805301f632ea014c0c5004a1184090927c804b0314029802501be0314029802500520774047927d0d4a0792012c66d0d1a44bc2848127204612dc06280fd0146004403a866d00a612940a480a10a8206fc2aa817f01de0174058809b008a3f9406b83ef06fa11cc08d813d01aa00e4012929901b601b4042815d0e1101b63b68d8500da05744d48489010204aa06bd3b5015501760b283ad00b9028605091ed225d028689780110a1218e402980a3018a12dc093827b0142035c0a484a501f1028626886a502fe039405080b1008a04d408a4127818a44bc02983fd00a24a0c27d80a103a600c2090c05301bd03f6029876e818b0314075c66d27ca44bc0088075276a37ec31a814a818b031433693e501460044252868d023e03ac07780f9a08a4d0a075c66d0d1a01d493e90a51d110316897801100a203f476440a3802201d4336812501464f9406040a3806200446e69261225e19b402984a5018e02c40e981c30a12031405780a301221a342a0848d0319037e06f85770ad600a2074c18f13e1032e8008cba8023008c7c3807500a6004200ec8a3010a24da008c02309ba059c0b1801d09ae133c89780c10022491c031407597a6014c03a8537067200246e680af0162)) (q (ReplayFast.packedGroup 6 0x40c005844b001e02144ce964b01e249d4041805a8007003c042899710620014001815b1316066c0054003801e02144cb899d001e110c042883100ea053c0054001810a004c00b8003133a054c0008183001626440c3898a8007004c04288310036122c25383f9000600b407e869d212e104409e813f0ade04240048042805f01e40174025804a00b607e81290a02458c031921880030004016401b8002006a015c0010065009e00080408043000402e401d800202fa00cc001034d005e000804c802b0004423400b832200045124003832e000c00e4005800a01f4005800f003a000410b80150006022200ac085089a544c4ce400b802a014c0058141002d005601e80690416081c025804f073600ea007c001007100360008076800b000400291cb0d3a01f400783a309260654010804900e20064042801d001a00540374019800206cc00c81d5047e14a47bc400f80021aa4013800f0071009e00291cb00fa00ac04280350a52009c003819b14bd00d633b8021001900ae00286770042472c34e84a500fa0064294802b0062017c0ed8f1e805701f402b80511f8e0bfc00340218d3a01542ab4015847e009a002d1cb00021a743548015001e075401f81b324fa00c4010850d1c22076c94780050c62019200ac0590046015c03e802b006e001c00a805905fe01440cd8aba80471a740ca802300cd00ae000807d00b200ac0338057006a1e2c01b4035800200ac0338059036a021401a8ada803b0644008800f010a265c23d807d106201d44cc91990955003e042800f003a2bbc8e58ae4803b02140088996801f003c00e4061a3aa018200ec4a901c1003e03e801d08920214007807501020e8c55e8a1108ee3102040c00100ea54bc0e087d1129d0076000866d0102008403a92030039020603e8449010a2674022cf87008a0a5c0c7404580021a7404280610372190c022847517821f548b3809880fb00040d14079800208da03bc239007901d6085802080cb00040d48984806b0bfc01b4003853e000a00cc0010031008603a80230cda00442528021017236042de85b921d24a0c34485510be605f4344803501ea01dc2a493b100c901de0008f91011631b203ac0230cda04dc346407380020b24029405180022b1c00a81b48087129402886db0ade03fa01fc00100463e1c01f4025858e00060218000800b00140124071800a4dea037c005087901a600281d080cf00140a34065800a077202cc0052ab9015e00294ca80ab00149844045800a1b1201bc0051f5500a600286c8801b00147d8400b800a3662001c0051f1100060028055006200046c88c910051000602a800d00060014018800b008a4ab40008d991e26071c01b80a108d1000e002800d1712085c6478171045e000a006c00500aa003401840558f8e001407b4053800a3e9a027c0051f6d012e0028f12809306e40c7801517d100fe03289328027004c01f8043800a085201fc03f002202b2009c057002600fe020808500f100f60028f408077001476e4013802600142ba4013800a549c00980c91b3202740d3403589f605a2017c00503b6087477687c71e7900b604290d3133a00444cf809f095203b400d81a7005a26442428585010a05b2016c08521a62674349848d2a22441c25c89930342068a00dc085133e027c25480ed02a600b4017882b0f3e00d44c8801b016a56fa01ac15321a602144cf809f095203b40a9802f104e432ca38899c805f021489890d31339006e2469511220e12e44c985230345005e0028e4c80170014695400981fe147a002c00501760582002c0050012005c01a816b0062251403386bb298e390473282631b5100260b080bb015e002401a800b15f64834985807d0231002e05789430016002400b8035005e491c9d88091011a124408b843923c6303400d803a805f00c40028017006a25149c593e88013058401e8005006a005c01880091aae00bc693826104be094c6b98d011832034c126402f805e00260188005002e00d40048afb025e4e2c972920d09964c2c4a180af00fa092c0384009801200ee002803100760b9c4a2400980120e3c1c681c5002e236c04a8c0c8077001457f803b181100f6018809b007a00140348017006a05ac35d88db22223032017c12f005d00f6097809b005f00fc0188035267a00ba01dc00515fe2e6c6be402f800a00bc7ad81791a91006e01a86bb029a02f200cca5f002a2b22002c0310f8e00648198e1128de058400d81e303c232442bc8097000a08bc02a400585ce00140cf8359072e255447e84d1099200d4183833d0cae028c346401b8076078c0f084d90036067201dc0351712066200cc7c7001605ac01a803b092a00f464881e1003600641268b8d0d81006600b803500e6006403a403da066483402c8399011e525201dc03d02d600d40f191bf0af22e2432b803a807b05ac0578017006a0fe424991bf17122e3c059403b802e107401a81ad00e500b602080850c8900a60178f40804f06dc508402586121b0a005c1610016015200cc01b165e416c6a3400b802e0064005868f212a04540e588da8017058400c800b05ce243c013400b8062006400b8035001605ac35d86b706f200a40898119291a01d421c807714ba02a200cc025003205aa012c02d002e00d4344868f0cd607240614019806a014c32086bd0d76) (q (ReplayFast.packedGroup 3 0x3c00a8025005500060018001010a267c34b80130e1e005a000c0851316000c008800b010a198414f8005212e267403692170032000400340058006054ca8c8018800701cc0108003003202144188997000a01d4005881313150016042899700060064042898b002e0214409800b01ce48a44ce83a3000d000e00780851316002434e8003002e265c41880050036002c006844b00d6007c03095650b8a170c24a818f027200a4018857f005d006e00783a300fe0112006c00f010a262c00595d3008e1f52004c00f0006005c002801d00f6525c0064003801e02144cb8831000a000c0038023037a2674005844b21f6) (ReplayFast.packedGroup 0 0x2000c01380110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31172 : (runProg 6 (evenMask 217) (s31172,get4 s31172 0) p31172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h31 h64 h72 h76 h78 h86 h87 h91 h92 h93 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1149 23),(R (R Z4836 u8 8) u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2155,(R Z5664 u91 91),Z2155,Z2155⟩,⟨Z2879,(R (R Z7298 u16 16) u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z195 1),(R Z4138 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1356 u92 92),(R Z5075 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2335 45),(R Z6072 u31 31),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),Z7423,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4440,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1754,Z5206,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,(R (R Z7589 u31 31) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u23 Z953 23),Z4732,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1980,Z5392,Z1980,Z1980⟩,⟨Z2736,(R Z7109 u30 30),Z2736,Z2736⟩,⟨Z3641,(R (R (R Z7733 u30 30) u31 31) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1208 23),(R (R Z4863 u8 8) u72 72),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2214 43),(R Z5703 u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2952,(R Z7325 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z269 u8 8),(R Z4180 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1422,(R (R Z5098 u78 78) u86 86),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6334,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),(R Z7451 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4495 u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u107 Z1818 107),Z5243,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z6940,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R (R Z7629 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z997,(R (R Z4768 u8 8) u72 72),Z997,Z997⟩,⟨Z2006,(R Z5437 u86 86),Z2006,Z2006⟩,⟨Z2781,(R Z7177 u16 16),Z2781,Z2781⟩,⟨Z3686,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4002 u8 8) u72 72) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1266 29),(R (R Z4879 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u107 Z2241 107) u108 108),Z5777,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2984,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z344,Z4236,Z344,Z344⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5135 u78 78) u91 91),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2495 49),(R Z6586 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3205 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z758,Z4600,Z758,Z758⟩,⟨Z1879,Z5274,Z1879,Z1879⟩,⟨Z2663,(R Z6972 u92 92),Z2663,Z2663⟩,⟨Z3546,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z1021,(R (R (R Z4787 u8 8) u72 72) u91 91),Z1021,Z1021⟩,⟨Z2049,(R Z5491 u86 86),Z2049,Z2049⟩,⟨Z2821,(R Z7218 u30 30),Z2821,Z2821⟩,⟨Z3737,(R (R (R Z7817 u31 31) u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4032 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R (R Z4895 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z5818,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3009 43),(R Z7393 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z477,Z4310,Z477,Z477⟩,⟨Z1653,(R Z5182 u78 78),Z1653,Z1653⟩,⟨(R u113 Z2521 113),(R Z6775 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7545 u31 31) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4680,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1946,Z5306,Z1946,Z1946⟩,⟨(R u49 Z2682 49),(R Z7009 u31 31),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3593,(R (R Z7689 u31 31) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z4806 u8 8) u72 72) u86 86),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2081,(R Z5595 u91 91),Z2081,Z2081⟩,⟨Z2852,(R (R Z7249 u31 31) u92 92),Z2852,Z2852⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1155 23),(R (R (R Z4841 u8 8) u72 72) u91 91),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2177,(R Z5669 u91 91),Z2177,Z2177⟩,⟨(R Z2888 u128 128),(R Z7305 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4152 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,(R Z5083 u78 78),Z1363,Z1363⟩,⟨(R u45 Z2339 45),(R (R Z6097 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z7429,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4454,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1771,(R Z5214 u86 86),Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z6920 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3412,(R (R Z7597 u30 30) u31 31),Z3412,Z3412⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R (R Z4755 u8 8) u72 72) u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1985,Z5403,Z1985,Z1985⟩,⟨Z2750,(R Z7120 u31 31),Z2750,Z2750⟩,⟨Z3656,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1216,(R (R Z4867 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u43 Z2223 43),Z5753,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2962,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4190,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1434 u12 12),(R Z5117 u78 78),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2435,(R (R Z6446 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3158,(R Z7457 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4508 u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1849,(R Z5249 u91 91),Z1849,Z1849⟩,⟨Z2645,(R Z6951 u31 31),Z2645,Z2645⟩,⟨Z3467,Z7639,Z3467,Z3467⟩⟩,⟨⟨Z1001,(R (R Z4774 u8 8) u72 72),Z1001,Z1001⟩,⟨Z2020,(R Z5441 u86 86),Z2020,Z2020⟩,⟨(R Z2785 u86 86),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3707,(R Z7778 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4012 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R Z4883 u8 8) u72 72),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2247 43),Z5785,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2988,(R (R Z7366 u16 16) u30 30),Z2988,Z2988⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4246,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),(R Z5153 u78 78),(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,Z7507,Z3209,Z3209⟩⟩,⟨⟨Z773,Z4614,Z773,Z773⟩,⟨(R Z1887 u108 108),Z5283,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2668,(R (R Z6981 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3561,(R Z7665 u31 31),Z3561,Z3561⟩⟩,⟨⟨Z1028,(R (R Z4792 u8 8) u72 72),Z1028,Z1028⟩,⟨Z2054,(R Z5498 u86 86),Z2054,Z2054⟩,⟨(R Z2835 u87 87),Z7227,(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3758,(R (R Z7829 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4040 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1330 u30 30),(R (R Z4899 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2322 109),Z5831,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3019 43),(R Z7401 u92 92),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z484,(R Z4344 u86 86),Z484,Z484⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5187 u78 78),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,Z7567,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4696,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1955,Z5310,Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z7018,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3614,(R (R Z7697 u30 30) u31 31),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z4810 u8 8) u72 72) u86 86),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2092,Z5612,Z2092,Z2092⟩,⟨(R Z2861 u64 64),(R Z7261 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1164 23),(R (R (R Z4845 u8 8) u72 72) u91 91),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2202 u108 108),(R Z5685 u91 91),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u49 Z2902 49),(R (R Z7312 u16 16) u31 31),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4160 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1382 u31 31),(R Z5087 u78 78),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2360 109),(R Z6248 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,(R Z7434 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4468,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1779,(R Z5219 u86 86),Z1779,Z1779⟩,⟨(R u49 Z2578 49),(R Z6928 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3420,(R Z7603 u30 30),Z3420,Z3420⟩⟩,⟨⟨Z989,(R (R (R Z4760 u8 8) u72 72) u78 78),Z989,Z989⟩,⟨Z1990,Z5409,Z1990,Z1990⟩,⟨Z2757,(R Z7133 u92 92),Z2757,Z2757⟩,⟨Z3671,(R (R Z7745 u31 31) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z4871 u8 8) u72 72),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2233 107),Z5763,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,(R Z7347 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4206 u91 91),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),(R Z5122 u78 78),(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6462 u31 31),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7467 u31 31) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z696 u30 30),Z4572,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1858,(R Z5255 u91 91),Z1858,Z1858⟩,⟨Z2650,(R Z6962 u30 30),Z2650,Z2650⟩,⟨Z3493,(R (R Z7644 u31 31) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z1005,(R (R Z4778 u8 8) u72 72),Z1005,Z1005⟩,⟨Z2029,(R (R Z5451 u86 86) u91 91),Z2029,Z2029⟩,⟨(R u23 Z2796 23),(R Z7193 u30 30),(R u23 Z2796 23),(R u23 Z2796 23)⟩,⟨Z3713,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4024 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,(R (R Z4887 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u45 Z2300 45),Z5789,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R (R Z7374 u16 16) u31 31),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z437 65),(R Z4266 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R Z5166 u78 78),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7521 u64 64) u128 128),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u76 Z809 76),Z4632,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u45 Z1892 45),Z5295,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,(R (R Z6992 u30 30) u92 92),Z2672,Z2672⟩,⟨Z3572,Z7674,Z3572,Z3572⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4796 u8 8) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2061,(R Z5503 u86 86),Z2061,Z2061⟩,⟨(R Z2839 u87 87),Z7234,(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3762,(R (R Z7836 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4046 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1342,(R (R Z4903 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u109 Z2327 109),Z5866,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),Z7411,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4356 u86 86),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z6870,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,Z7574,Z3327,Z3327⟩⟩,⟨⟨Z924,Z4706,Z924,Z924⟩,⟨Z1964,Z5350,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3618,(R Z7706 u31 31),Z3618,Z3618⟩⟩,⟨⟨Z1101,(R (R Z4828 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z2099 u72 72),Z5616,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2866 u64 64),Z7279,(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1202 23),(R (R Z4859 u8 8) u72 72),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2206,(R Z5696 u91 91),Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R Z7321 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4172 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1415,(R (R Z5094 u78 78) u86 86),Z1415,Z1415⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6302,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7443 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4484 u91 91),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1784,Z5238,Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z6935,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R (R (R Z7611 u31 31) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z993,(R (R (R Z4764 u8 8) u72 72) u78 78),Z993,Z993⟩,⟨Z1994,Z5414,Z1994,Z1994⟩,⟨Z2768,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2768,Z2768⟩,⟨Z3680,(R Z7755 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z4875 u8 8) u72 72),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2237 107),Z5767,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2976,(R (R (R Z7354 u16 16) u31 31) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u23 Z317 23),Z4222,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1558,(R (R Z5129 u78 78) u91 91),Z1558,Z1558⟩,⟨(R Z2483 u108 108),(R (R Z6530 u64 64) u128 128),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3193,Z7484,Z3193,Z3193⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4584,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1869,Z5269,Z1869,Z1869⟩,⟨Z2654,Z6966,Z2654,Z2654⟩,⟨Z3506,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z1009,(R (R Z4782 u8 8) u72 72),Z1009,Z1009⟩,⟨Z2044,(R Z5483 u86 86),Z2044,Z2044⟩,⟨Z2815,(R (R Z7201 u64 64) u128 128),Z2815,Z2815⟩,⟨Z3722,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4028 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R (R Z4891 u8 8) u72 72),Z1315,Z1315⟩,⟨(R u45 Z2311 45),Z5798,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2997,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),Z4294,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z5177 u78 78),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3252,(R (R Z7531 u30 30) u31 31),Z3252,Z3252⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4644,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u109 Z1925 109),Z5301,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2676,(R (R Z7001 u30 30) u31 31),Z2676,Z2676⟩,⟨Z3581,Z7682,Z3581,Z3581⟩⟩,⟨⟨Z1042,(R (R (R (R Z4801 u8 8) u72 72) u86 86) u91 91),Z1042,Z1042⟩,⟨Z2076,(R Z5591 u91 91),Z2076,Z2076⟩,⟨Z2844,(R Z7240 u31 31),Z2844,Z2844⟩,⟨Z3769,(R (R Z7847 u64 64) u128 128),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4124 u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1352,(R Z5063 u78 78),Z1352,Z1352⟩,⟨(R u45 Z2331 45),Z5871,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,(R Z7415 u31 31),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z528 43),(R Z4368 u86 86),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5200,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6904,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R Z7580 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z933,Z4718,Z933,Z933⟩,⟨Z1969,(R Z5357 u91 91),Z1969,Z1969⟩,⟨(R u113 Z2725 113),(R Z7073 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3633,(R (R Z7726 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z1108,(R (R Z4832 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5646,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z7294 u16 16),Z2872,Z2872⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u23 Z1151 23),(R (R Z4837 u8 8) u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2171,(R Z5665 u91 91),Z2171,Z2171⟩,⟨Z2882,(R (R Z7299 u16 16) u31 31),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z200 1),(R Z4140 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1357 u92 92),(R (R Z5076 u78 78) u91 91),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2336 45),Z6074,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3078 u64 64),(R Z7424 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4448,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1755,Z5207,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6917 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3375,(R Z7593 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u23 Z954 23),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1981,Z5394,Z1981,Z1981⟩,⟨Z2743,(R Z7110 u31 31),Z2743,Z2743⟩,⟨Z3652,(R (R Z7734 u30 30) u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1210 23),(R (R Z4864 u8 8) u72 72),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2217 43),(R Z5704 u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2958,(R Z7327 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R Z270 u8 8),(R Z4182 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1424,(R (R Z5099 u78 78) u86 86),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6336,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4496 u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),Z5244,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),Z6942,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R Z7633 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z998,(R (R (R Z4769 u8 8) u72 72) u86 86),Z998,Z998⟩,⟨Z2012,(R Z5438 u86 86),Z2012,Z2012⟩,⟨(R Z2782 u86 86),(R (R Z7178 u16 16) u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3688,(R (R Z7772 u30 30) u31 31),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4003 u8 8) u72 72) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1267 29),(R (R Z4880 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u43 Z2243 43),Z5780,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2985,(R (R (R Z7362 u16 16) u30 30) u31 31),Z2985,Z2985⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4238,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5136 u78 78) u91 91),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u49 Z2496 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3206 u128 128),(R Z7502 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨Z1882,Z5275,Z1882,Z1882⟩,⟨Z2664,(R Z6973 u30 30),Z2664,Z2664⟩,⟨Z3547,(R Z7660 u31 31),Z3547,Z3547⟩⟩,⟨⟨Z1022,(R (R Z4789 u8 8) u72 72),Z1022,Z1022⟩,⟨Z2050,(R Z5494 u86 86),Z2050,Z2050⟩,⟨Z2827,(R Z7219 u31 31),Z2827,Z2827⟩,⟨Z3739,Z7818,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4034 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R (R Z4896 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u109 Z2317 109),Z5819,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3011 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z478,Z4312,Z478,Z478⟩,⟨Z1654,(R Z5183 u78 78),Z1654,Z1654⟩,⟨Z2522,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2522,Z2522⟩,⟨Z3317,Z7553,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4684,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1947,Z5307,Z1947,Z1947⟩,⟨(R u49 Z2686 49),(R Z7012 u31 31),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3595,(R Z7693 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z4807 u8 8) u72 72) u86 86),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2083,(R Z5596 u91 91),Z2083,Z2083⟩,⟨Z2853,(R Z7253 u92 92),Z2853,Z2853⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1158 23),(R (R (R Z4842 u8 8) u72 72) u91 91),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2178,(R Z5670 u91 91),Z2178,Z2178⟩,⟨(R Z2890 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4156 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R Z5084 u78 78),Z1364,Z1364⟩,⟨(R u109 Z2356 109),(R (R Z6099 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7430,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z593 76),Z4456,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1774,(R Z5216 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3415,(R Z7598 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R (R Z4756 u8 8) u72 72) u78 78) u91 91),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1987,Z5405,Z1987,Z1987⟩,⟨Z2754,Z7125,Z2754,Z2754⟩,⟨Z3661,(R (R Z7741 u31 31) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1219,(R (R Z4868 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u43 Z2224 43),Z5755,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2963,(R Z7339 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4196 u86 86),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1437 u12 12),(R Z5118 u78 78),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2456 u64 64),Z6452,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3179 u64 64),(R Z7458 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4512 u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1850,(R Z5250 u91 91),Z1850,Z1850⟩,⟨Z2646,Z6959,Z2646,Z2646⟩,⟨Z3488,Z7641,Z3488,Z3488⟩⟩,⟨⟨Z1002,(R (R Z4775 u8 8) u72 72),Z1002,Z1002⟩,⟨Z2021,(R Z5442 u86 86),Z2021,Z2021⟩,⟨(R Z2786 u86 86),Z7190,(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3708,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4016 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1304 u91 91),(R (R Z4884 u8 8) u72 72),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2248 43),Z5786,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R (R Z7368 u16 16) u30 30),Z2989,Z2989⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4248,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5154 u78 78),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2508 113),(R Z6616 u31 31),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z774,Z4616,Z774,Z774⟩,⟨(R Z1888 u108 108),Z5284,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2669,(R Z6984 u31 31),Z2669,Z2669⟩,⟨Z3563,(R (R (R Z7666 u31 31) u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z1031,(R (R Z4793 u8 8) u72 72),Z1031,Z1031⟩,⟨Z2055,(R Z5499 u86 86),Z2055,Z2055⟩,⟨(R Z2836 u87 87),(R Z7228 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3759,(R (R Z7832 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4042 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1338,(R (R Z4900 u8 8) u72 72),Z1338,Z1338⟩,⟨(R u109 Z2323 109),Z5843,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3028 107),(R Z7403 u31 31),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4346 u86 86),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5188 u78 78),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,(R Z7568 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z905,Z4700,Z905,Z905⟩,⟨Z1956,Z5312,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,(R Z7702 u30 30),Z3615,Z3615⟩⟩,⟨⟨Z1096,(R (R (R Z4811 u8 8) u72 72) u86 86),Z1096,Z1096⟩,⟨Z2096,Z5613,Z2096,Z2096⟩,⟨(R Z2862 u64 64),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1167 23),(R (R (R Z4846 u8 8) u72 72) u91 91),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2203 u108 108),(R Z5686 u91 91),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u113 Z2924 113),(R Z7316 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4166 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1383 u31 31),(R (R Z5089 u78 78) u86 86),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2361 109),(R Z6270 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3108 45),(R Z7436 u31 31),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z4474 u91 91),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1780,(R Z5221 u86 86),Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z990,(R (R (R Z4761 u8 8) u72 72) u78 78),Z990,Z990⟩,⟨Z1991,Z5410,Z1991,Z1991⟩,⟨Z2760,(R Z7134 u92 92),Z2760,Z2760⟩,⟨Z3672,(R (R Z7746 u31 31) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R Z4872 u8 8) u72 72),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u107 Z2234 107),Z5764,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2972,(R Z7349 u16 16),Z2972,Z2972⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4208 u91 91),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),(R Z5123 u78 78),(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6490 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3183 u30 30),Z7468,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4578,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1859,(R Z5256 u91 91),Z1859,Z1859⟩,⟨Z2651,(R Z6963 u31 31),Z2651,Z2651⟩,⟨Z3495,(R Z7647 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z1006,(R (R Z4779 u8 8) u72 72),Z1006,Z1006⟩,⟨Z2032,(R (R Z5453 u86 86) u91 91),Z2032,Z2032⟩,⟨(R u23 Z2797 23),(R Z7194 u31 31),(R u23 Z2797 23),(R u23 Z2797 23)⟩,⟨Z3715,(R Z7792 u30 30),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4025 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1309,(R (R Z4888 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u45 Z2301 45),Z5791,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),(R Z4268 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1625,(R Z5167 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z6638,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3236 u31 31) u64 64),(R (R Z7523 u31 31) u92 92),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨(R u76 Z810 76),Z4636,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1913,Z5296,Z1913,Z1913⟩,⟨Z2673,(R Z6997 u92 92),Z2673,Z2673⟩,⟨Z3574,Z7675,Z3574,Z3574⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4797 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2063,(R Z5505 u86 86),Z2063,Z2063⟩,⟨Z2840,Z7236,Z2840,Z2840⟩,⟨Z3763,Z7837,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4047 u8 8) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1343,(R Z5057 u78 78),Z1343,Z1343⟩,⟨(R u109 Z2328 109),Z5868,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3042 107),Z7412,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4358 u86 86),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5195,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6885 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R (R Z7577 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z930 u86 86),Z4708,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1965,Z5351,Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3619,(R Z7708 u31 31),Z3619,Z3619⟩⟩,⟨⟨Z1102,(R (R Z4829 u8 8) u72 72),Z1102,Z1102⟩,⟨(R Z2100 u72 72),Z5630,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2867,Z7288,Z2867,Z2867⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1203 23),(R (R Z4860 u8 8) u72 72),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2210 43),(R Z5699 u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2942,(R (R Z7322 u16 16) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z247,(R Z4174 u78 78),Z247,Z247⟩,⟨Z1417,(R (R Z5095 u78 78) u86 86),Z1417,Z1417⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6304,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7445 u31 31) u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z618,(R Z4492 u91 91),Z618,Z618⟩,⟨(R u43 Z1789 43),Z5239,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z6936 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,Z7619,Z3456,Z3456⟩⟩,⟨⟨Z994,(R (R (R Z4765 u8 8) u72 72) u78 78),Z994,Z994⟩,⟨Z1995,Z5417,Z1995,Z1995⟩,⟨Z2771,(R (R (R Z7151 u31 31) u64 64) u128 128),Z2771,Z2771⟩,⟨Z3682,(R Z7763 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3998 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4876 u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2238 107),Z5774,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R (R Z7356 u16 16) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z318,Z4226,Z318,Z318⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5130 u78 78) u91 91),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z6556 u92 92),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3202,(R (R Z7485 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4589,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1870,Z5270,Z1870,Z1870⟩,⟨Z2659,Z6967,Z2659,Z2659⟩,⟨Z3527,(R Z7653 u30 30),Z3527,Z3527⟩⟩,⟨⟨Z1016,(R (R Z4783 u8 8) u72 72),Z1016,Z1016⟩,⟨Z2046,(R Z5484 u86 86),Z2046,Z2046⟩,⟨Z2816,Z7215,Z2816,Z2816⟩,⟨Z3724,(R (R (R Z7802 u31 31) u64 64) u128 128),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4029 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R (R Z4892 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u45 Z2312 45),Z5802,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2998,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z459,Z4295,Z459,Z459⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z5178 u78 78),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6715 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3258 u128 128),(R Z7536 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1930 109),Z5303,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,(R Z7005 u30 30),Z2677,Z2677⟩,⟨Z3585,(R (R Z7684 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R (R Z4803 u8 8) u72 72) u86 86),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z2077,(R Z5592 u91 91),Z2077,Z2077⟩,⟨Z2846,Z7244,Z2846,Z2846⟩,⟨Z3773,(R (R Z7848 u64 64) u128 128),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4126 u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1353,(R Z5064 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2332 45),Z6042,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3073 u64 64),Z7417,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4422 u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5202,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6905,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,Z7584,Z3353,Z3353⟩⟩,⟨⟨(R Z934 u86 86),Z4720,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1970,(R Z5358 u91 91),Z1970,Z1970⟩,⟨(R u113 Z2726 113),Z7091,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3635,Z7728,Z3635,Z3635⟩⟩,⟨⟨Z1111,(R (R Z4833 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5648,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R Z7295 u16 16),Z2873,Z2873⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z1152 23),(R (R (R Z4839 u8 8) u72 72) u91 91),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2175,(R Z5666 u91 91),Z2175,Z2175⟩,⟨Z2885,(R Z7301 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4142 u78 78) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1359 u92 92),(R Z5080 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2337 45),Z6078,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,(R Z7425 u30 30),Z3080,Z3080⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4450,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1756,(R Z5209 u86 86),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R Z6918 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3378,(R Z7595 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z960,(R (R (R Z4752 u8 8) u72 72) u78 78),Z960,Z960⟩,⟨Z1982,Z5396,Z1982,Z1982⟩,⟨Z2748,(R (R Z7117 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3653,(R (R Z7737 u30 30) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,(R (R Z4865 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u43 Z2218 43),(R Z5705 u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2959,(R Z7328 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z272,(R Z4184 u78 78),Z272,Z272⟩,⟨Z1426,(R (R Z5101 u78 78) u86 86),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6397 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7454 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4504 u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1833,Z5245,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6944,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R Z7634 u30 30),Z3464,Z3464⟩⟩,⟨⟨Z999,(R (R Z4771 u8 8) u72 72),Z999,Z999⟩,⟨Z2017,(R Z5439 u86 86),Z2017,Z2017⟩,⟨(R Z2783 u86 86),(R Z7184 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3691,(R (R Z7773 u30 30) u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4004 u8 8) u72 72) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1278,(R (R Z4881 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u43 Z2244 43),Z5783,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2986,(R (R Z7363 u16 16) u30 30),Z2986,Z2986⟩⟩,⟨⟨(R Z348 u72 72),Z4240,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1608,(R (R Z5137 u78 78) u91 91),Z1608,Z1608⟩,⟨(R u49 Z2505 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),(R Z7503 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z767,Z4608,Z767,Z767⟩,⟨(R Z1884 u108 108),Z5278,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2665,(R Z6974 u31 31),Z2665,Z2665⟩,⟨Z3553,(R Z7662 u31 31),Z3553,Z3553⟩⟩,⟨⟨Z1025,(R (R Z4790 u8 8) u72 72),Z1025,Z1025⟩,⟨Z2051,(R Z5495 u86 86),Z2051,Z2051⟩,⟨Z2830,Z7223,Z2830,Z2830⟩,⟨Z3741,Z7819,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4036 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,(R (R Z4897 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u109 Z2320 109),Z5828,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3016 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4318 u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1659,(R Z5184 u78 78),Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,Z7554,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4688,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1950,Z5308,Z1950,Z1950⟩,⟨(R u49 Z2687 49),(R Z7014 u31 31),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3596,(R Z7695 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z4808 u8 8) u72 72) u86 86),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2086,(R Z5597 u91 91),Z2086,Z2086⟩,⟨Z2856,(R Z7255 u92 92),Z2856,Z2856⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1160 23),(R (R (R Z4843 u8 8) u72 72) u91 91),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2180,(R Z5678 u91 91),Z2180,Z2180⟩,⟨(R Z2891 u128 128),(R Z7307 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4157 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1369,(R Z5085 u78 78),Z1369,Z1369⟩,⟨(R u109 Z2357 109),(R Z6236 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7432,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4460,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1775,(R Z5217 u86 86),Z1775,Z1775⟩,⟨Z2575,(R Z6925 u16 16),Z2575,Z2575⟩,⟨Z3417,(R Z7599 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4758 u8 8) u72 72) u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1988,Z5406,Z1988,Z1988⟩,⟨Z2755,(R (R Z7127 u64 64) u128 128),Z2755,Z2755⟩,⟨Z3665,(R (R Z7742 u31 31) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1227 u8 8),(R (R Z4869 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2225 43),Z5756,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2965,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4202,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),(R Z5119 u78 78),(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,⟨(R Z2457 u16 16),(R Z6456 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4558,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1853,(R Z5253 u91 91),Z1853,Z1853⟩,⟨Z2648,Z6960,Z2648,Z2648⟩,⟨Z3489,(R (R Z7642 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1003,(R (R Z4776 u8 8) u72 72),Z1003,Z1003⟩,⟨Z2025,(R (R Z5446 u86 86) u91 91),Z2025,Z2025⟩,⟨Z2787,Z7191,Z2787,Z2787⟩,⟨Z3710,(R Z7783 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4018 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1305 u93 93),(R (R Z4885 u8 8) u72 72),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2250 43),Z5787,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2990,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z411 1),Z4250,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5155 u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R Z7512 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z775,Z4624,Z775,Z775⟩,⟨(R Z1889 u108 108),Z5290,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2670,Z6988,Z2670,Z2670⟩,⟨Z3564,(R (R Z7672 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1034,(R (R Z4794 u8 8) u72 72),Z1034,Z1034⟩,⟨Z2057,(R Z5500 u86 86),Z2057,Z2057⟩,⟨(R Z2837 u87 87),(R Z7229 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3760,Z7833,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4044 u8 8) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1340,(R (R Z4901 u8 8) u72 72),Z1340,Z1340⟩,⟨(R u109 Z2325 109),Z5860,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3031 107),Z7406,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4350 u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5189 u78 78),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2527 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R Z7569 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z906,Z4702,Z906,Z906⟩,⟨Z1959,(R Z5340 u91 91),Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7023,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3616,(R Z7703 u30 30),Z3616,Z3616⟩⟩,⟨⟨Z1098,(R (R (R Z4812 u8 8) u72 72) u86 86),Z1098,Z1098⟩,⟨(R Z2097 u72 72),Z5614,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2864 u64 64),(R Z7268 u31 31),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u23 Z1170 23) u31 31),(R (R (R Z4847 u8 8) u72 72) u91 91),(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨(R Z2204 u108 108),(R Z5688 u91 91),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u113 Z2928 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4168 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1385 u31 31),(R (R (R Z5090 u78 78) u86 86) u91 91),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2363 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7440,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4476 u91 91),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1781,(R Z5235 u91 91),Z1781,Z1781⟩,⟨(R u113 Z2602 113),Z6933,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,(R Z7608 u31 31),Z3452,Z3452⟩⟩,⟨⟨Z991,(R (R (R Z4762 u8 8) u72 72) u78 78),Z991,Z991⟩,⟨Z1992,Z5411,Z1992,Z1992⟩,⟨Z2762,(R (R Z7137 u30 30) u31 31),Z2762,Z2762⟩,⟨Z3675,(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3982 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z4873 u8 8) u72 72),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2235 107),Z5765,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2973,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z300,Z4218,Z300,Z300⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5124 u78 78),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨Z2476,(R (R Z6492 u64 64) u128 128),Z2476,Z2476⟩,⟨(R (R Z3184 u30 30) u64 64),Z7475,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z724,Z4580,Z724,Z724⟩,⟨Z1862,(R Z5257 u91 91),Z1862,Z1862⟩,⟨Z2652,Z6964,Z2652,Z2652⟩,⟨Z3496,(R Z7648 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z1007,(R (R Z4780 u8 8) u72 72),Z1007,Z1007⟩,⟨Z2041,(R Z5478 u86 86),Z2041,Z2041⟩,⟨(R u23 Z2807 23),Z7198,(R u23 Z2807 23),(R u23 Z2807 23)⟩,⟨Z3716,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4026 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1310,(R (R Z4889 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u45 Z2308 45),Z5792,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2995,(R Z7379 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z443 65),Z4292,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z5168 u78 78),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2513 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3237 u31 31),(R Z7526 u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z813,Z4640,Z813,Z813⟩,⟨(R u109 Z1918 109),Z5298,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2674,(R Z6999 u92 92),Z2674,Z2674⟩,⟨Z3575,Z7678,Z3575,Z3575⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z4798 u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2066,(R Z5507 u86 86),Z2066,Z2066⟩,⟨Z2841,(R (R Z7237 u64 64) u128 128),Z2841,Z2841⟩,⟨Z3764,(R (R Z7839 u64 64) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4048 u8 8) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1350,(R (R Z5058 u78 78) u86 86),Z1350,Z1350⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨(R Z3047 u91 91),(R Z7413 u92 92),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z512,(R Z4360 u86 86),Z512,Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5196 u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6892 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,(R Z7578 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z931 u86 86),Z4712,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1966,(R Z5353 u91 91),Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z7055 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3620,(R Z7709 u31 31),Z3620,Z3620⟩⟩,⟨⟨Z1105,(R (R Z4830 u8 8) u72 72),Z1105,Z1105⟩,⟨(R Z2101 u72 72),Z5644,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2869,(R (R Z7289 u64 64) u128 128),Z2869,Z2869⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1205 23),(R (R Z4861 u8 8) u72 72),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2212 43),(R Z5700 u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R (R Z7323 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨Z267,(R Z4176 u78 78),Z267,Z267⟩,⟨Z1418,(R (R Z5096 u78 78) u86 86),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6318 u31 31),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3134 109),(R Z7448 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4493 u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z1804 43),Z5241,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2612 113),(R Z6937 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,Z7620,Z3458,Z3458⟩⟩,⟨⟨Z995,(R (R (R Z4766 u8 8) u72 72) u78 78),Z995,Z995⟩,⟨Z1996,(R (R Z5431 u86 86) u91 91),Z1996,Z1996⟩,⟨Z2774,(R Z7173 u16 16),Z2774,Z2774⟩,⟨Z3683,(R Z7764 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4000 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,(R (R Z4877 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u107 Z2239 107),Z5775,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2979,(R (R Z7358 u16 16) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u23 Z320 23),Z4232,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5132 u78 78) u91 91),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2486 u108 108) u128 128),(R (R Z6570 u30 30) u31 31),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨Z3203,(R (R Z7488 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z753,Z4592,Z753,Z753⟩,⟨Z1875,Z5271,Z1875,Z1875⟩,⟨Z2661,(R (R Z6970 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3533,(R Z7656 u30 30),Z3533,Z3533⟩⟩,⟨⟨Z1018,(R (R (R Z4784 u8 8) u72 72) u86 86),Z1018,Z1018⟩,⟨Z2047,(R Z5487 u86 86),Z2047,Z2047⟩,⟨Z2818,Z7216,Z2818,Z2818⟩,⟨Z3733,(R Z7813 u31 31),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4030 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,(R (R Z4893 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u109 Z2314 109),Z5807,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R Z7388 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z466,Z4306,Z466,Z466⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5179 u78 78),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),Z6718,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3260 u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4666,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1936 109),Z5304,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2678,(R Z7006 u30 30),Z2678,Z2678⟩,⟨Z3589,(R (R Z7687 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R (R (R Z4804 u8 8) u72 72) u86 86),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z2078,(R Z5593 u91 91),Z2078,Z2078⟩,⟨Z2847,Z7246,Z2847,Z2847⟩,⟨Z3793,(R (R Z7851 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4130 u78 78) u86 86),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1354 u92 92),(R Z5068 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2333 45),Z6044,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3074 u64 64),Z7419,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4424 u91 91),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1731,Z5203,Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6909 u31 31),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩,⟨⟨Z936,Z4724,Z936,Z936⟩,⟨Z1973,(R Z5361 u91 91),Z1973,Z1973⟩,⟨Z2731,Z7092,Z2731,Z2731⟩,⟨Z3637,(R (R Z7729 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z1114,(R (R Z4834 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5649,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,(R Z7296 u16 16),Z2876,Z2876⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1154 23),(R (R (R Z4840 u8 8) u72 72) u91 91),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2176,(R Z5667 u91 91),Z2176,Z2176⟩,⟨(R Z2887 u128 128),(R Z7303 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4144 u78 78) u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1362,(R Z5082 u78 78),Z1362,Z1362⟩,⟨(R u45 Z2338 45),Z6086,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7426 u31 31),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4452,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,(R (R Z5210 u86 86) u91 91),Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R Z6919 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3380,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R (R (R Z4753 u8 8) u72 72) u78 78) u86 86),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1983,Z5401,Z1983,Z1983⟩,⟨Z2749,(R Z7119 u30 30),Z2749,Z2749⟩,⟨Z3654,(R (R Z7738 u30 30) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1214,(R (R Z4866 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u43 Z2222 43),(R Z5707 u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2961,(R Z7330 u16 16),Z2961,Z2961⟩⟩,⟨⟨(R Z273 u8 8),(R Z4188 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1431,(R (R Z5115 u78 78) u91 91),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6399 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3153 u93 93),(R Z7455 u30 30),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4506 u91 91),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1837,Z5246,Z1837,Z1837⟩,⟨Z2628,(R (R Z6945 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3465,(R Z7635 u31 31),Z3465,Z3465⟩⟩,⟨⟨Z1000,(R (R (R Z4772 u8 8) u72 72) u91 91),Z1000,Z1000⟩,⟨Z2018,(R Z5440 u86 86),Z2018,Z2018⟩,⟨(R Z2784 u86 86),(R Z7186 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3694,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R Z4882 u8 8) u72 72),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u43 Z2245 43),Z5784,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2987,(R (R Z7365 u16 16) u30 30),Z2987,Z2987⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4244,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),(R Z5149 u78 78),(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),(R Z7504 u31 31),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z772,Z4612,Z772,Z772⟩,⟨(R Z1885 u108 108),Z5282,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2667,Z6978,Z2667,Z2667⟩,⟨Z3560,(R Z7663 u31 31),Z3560,Z3560⟩⟩,⟨⟨Z1027,(R (R Z4791 u8 8) u72 72),Z1027,Z1027⟩,⟨Z2052,(R Z5496 u86 86),Z2052,Z2052⟩,⟨Z2834,Z7225,Z2834,Z2834⟩,⟨Z3756,(R (R Z7826 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4038 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1328 u30 30),(R (R Z4898 u8 8) u72 72),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2321 109),Z5830,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3018 43),Z7399,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4340 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1665,(R Z5185 u78 78),Z1665,Z1665⟩,⟨(R u49 Z2524 49),(R Z6821 u31 31),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,Z7561,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1953,Z5309,Z1953,Z1953⟩,⟨(R u49 Z2688 49),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3613,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R (R Z4809 u8 8) u72 72) u86 86),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2089,Z5611,Z2089,Z2089⟩,⟨Z2859,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2859,Z2859⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1161 23),(R (R (R Z4844 u8 8) u72 72) u91 91),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2201,(R Z5679 u91 91),Z2201,Z2201⟩,⟨(R Z2892 u128 128),(R (R Z7311 u16 16) u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4158 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1381 u31 31),(R Z5086 u78 78),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2358 109),(R Z6244 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7433 u64 64) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z602 76),Z4464,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1778,(R Z5218 u86 86),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z6927 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3418,(R Z7601 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R (R Z4759 u8 8) u72 72) u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1989,Z5407,Z1989,Z1989⟩,⟨Z2756,(R (R Z7129 u31 31) u92 92),Z2756,Z2756⟩,⟨Z3670,(R (R Z7744 u31 31) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1245,(R (R Z4870 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u107 Z2232 107),Z5761,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2970,(R (R Z7344 u16 16) u30 30),Z2970,Z2970⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z4204,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),(R Z5120 u78 78),(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6458 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7464 u31 31),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4570,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1856,(R Z5254 u91 91),Z1856,Z1856⟩,⟨Z2649,(R Z6961 u92 92),Z2649,Z2649⟩,⟨Z3491,(R (R Z7643 u30 30) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z1004,(R (R Z4777 u8 8) u72 72),Z1004,Z1004⟩,⟨Z2028,(R (R Z5449 u86 86) u91 91),Z2028,Z2028⟩,⟨Z2795,(R Z7192 u92 92),Z2795,Z2795⟩,⟨Z3712,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4020 u8 8) u72 72),Z88,Z88⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z4886 u8 8) u72 72),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u45 Z2299 45),Z5788,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,(R (R Z7373 u16 16) u31 31),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5157 u78 78),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2510 113),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7513 u30 30),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z776,Z4628,Z776,Z776⟩,⟨Z1890,Z5291,Z1890,Z1890⟩,⟨Z2671,(R (R Z6991 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3570,Z7673,Z3570,Z3570⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4795 u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2060,(R Z5502 u86 86),Z2060,Z2060⟩,⟨(R Z2838 u87 87),(R Z7230 u31 31),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3761,Z7834,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4045 u8 8) u72 72),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1341,(R (R Z4902 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u109 Z2326 109),Z5864,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3033 107),(R (R Z7410 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4352 u86 86),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5190 u78 78),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,(R Z7570 u31 31),Z3326,Z3326⟩⟩,⟨⟨Z907,Z4704,Z907,Z907⟩,⟨Z1962,Z5347,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3617,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨Z1099,(R (R (R Z4826 u8 8) u72 72) u91 91),Z1099,Z1099⟩,⟨(R Z2098 u72 72),Z5615,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2865 u64 64),(R (R (R Z7271 u31 31) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R (R (R Z4848 u8 8) u72 72) u91 91),Z1201,Z1201⟩,⟨(R Z2205 u108 108),(R Z5691 u91 91),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7320 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4170 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1414,(R (R Z5093 u78 78) u86 86),Z1414,Z1414⟩,⟨(R Z2381 u78 78),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7442,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z4480 u91 91),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1782,Z5237,Z1782,Z1782⟩,⟨(R u113 Z2603 113),Z6934,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R Z7610 u31 31),Z3454,Z3454⟩⟩,⟨⟨Z992,(R (R (R Z4763 u8 8) u72 72) u78 78),Z992,Z992⟩,⟨Z1993,Z5413,Z1993,Z1993⟩,⟨Z2763,(R Z7141 u30 30),Z2763,Z2763⟩,⟨Z3677,(R Z7748 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3984 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z4874 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2236 107),Z5766,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2975,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u23 Z314 23),Z4220,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R u29 Z1492 29) u31 31),(R (R Z5128 u78 78) u91 91),(R (R u29 Z1492 29) u31 31),(R (R u29 Z1492 29) u31 31)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6520,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3191,(R (R Z7478 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R Z746 u16 16),Z4582,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1863,Z5268,Z1863,Z1863⟩,⟨Z2653,Z6965,Z2653,Z2653⟩,⟨Z3498,(R Z7650 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1008,(R (R Z4781 u8 8) u72 72),Z1008,Z1008⟩,⟨Z2043,(R Z5480 u86 86),Z2043,Z2043⟩,⟨Z2808,Z7200,Z2808,Z2808⟩,⟨Z3719,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4027 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1311,(R (R Z4890 u8 8) u72 72),Z1311,Z1311⟩,⟨(R u45 Z2309 45),Z5797,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2996,(R Z7380 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z446 65),Z4293,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z5170 u78 78),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3250,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3250,Z3250⟩⟩,⟨⟨(R u76 Z822 76),Z4642,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u109 Z1924 109),Z5300,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2675,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2675,Z2675⟩,⟨Z3578,Z7679,Z3578,Z3578⟩⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z4800 u8 8) u72 72) u86 86),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2072 u8 8),(R Z5588 u91 91),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2843,(R Z7238 u92 92),Z2843,Z2843⟩,⟨Z3765,Z7843,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4122 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1351,(R Z5060 u78 78),Z1351,Z1351⟩,⟨(R u45 Z2330 45),Z5870,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,(R Z7414 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z525 43),(R Z4364 u86 86),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5199,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6893 u31 31),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R Z7579 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R Z932 u86 86),Z4716,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1967,(R Z5356 u91 91),Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3632,(R (R (R Z7711 u31 31) u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z1107,(R (R Z4831 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5645,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R (R Z7292 u64 64) u128 128),Z2870,Z2870⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1206 23),(R (R Z4862 u8 8) u72 72),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2213 43),(R Z5701 u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,(R (R Z7324 u16 16) u31 31),Z2947,Z2947⟩⟩,⟨⟨(R Z268 u8 8),(R Z4178 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1420,(R (R Z5097 u78 78) u86 86),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6320 u31 31),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7449 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4494 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u107 Z1815 107),Z5242,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z6938 u31 31),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R (R Z7626 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z996,(R (R (R Z4767 u8 8) u72 72) u78 78),Z996,Z996⟩,⟨Z2000,(R Z5435 u86 86),Z2000,Z2000⟩,⟨Z2777,(R Z7175 u16 16),Z2777,Z2777⟩,⟨Z3684,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4001 u8 8) u72 72) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),(R (R Z4878 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2240 107),Z5776,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2983,(R (R Z7360 u16 16) u92 92),Z2983,Z2983⟩⟩,⟨⟨Z341,Z4234,Z341,Z341⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5133 u78 78) u91 91),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2490 49),(R (R Z6571 u30 30) u31 31),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3204,Z7489,Z3204,Z3204⟩⟩,⟨⟨Z756,Z4596,Z756,Z756⟩,⟨Z1876,Z5273,Z1876,Z1876⟩,⟨Z2662,Z6971,Z2662,Z2662⟩,⟨Z3540,(R Z7658 u30 30),Z3540,Z3540⟩⟩,⟨⟨Z1019,(R (R Z4786 u8 8) u72 72),Z1019,Z1019⟩,⟨Z2048,(R Z5489 u86 86),Z2048,Z2048⟩,⟨Z2819,(R Z7217 u92 92),Z2819,Z2819⟩,⟨Z3735,(R (R (R Z7814 u31 31) u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4031 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R (R Z4894 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u109 Z2315 109),Z5813,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z476,Z4308,Z476,Z476⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5180 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6766 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3261 u128 128),(R Z7543 u31 31),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,Z5305,Z1943,Z1943⟩,⟨Z2681,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2681,Z2681⟩,⟨Z3591,(R (R Z7688 u30 30) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R (R (R Z4805 u8 8) u72 72) u86 86),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2080,(R Z5594 u91 91),Z2080,Z2080⟩,⟨Z2850,(R (R Z7247 u64 64) u128 128),Z2850,Z2850⟩,Z3794⟩⟩,⟨⟨⟨Z194,(R (R Z4132 u78 78) u86 86),Z194,Z194⟩,⟨(R Z1355 u92 92),(R Z5070 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2334 45),(R Z6070 u31 31),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3075 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u43 Z532 43),Z4430,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1742,Z5205,Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z6913,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R (R Z7587 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u23 Z941 23),Z4728,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1979,(R Z5362 u91 91),Z1979,Z1979⟩,⟨Z2734,(R (R Z7106 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3639,(R (R Z7732 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R Z1119 u30 30),(R (R Z4835 u8 8) u72 72),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5663 u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R (R Z7297 u16 16) u92 92),Z2878,Z2878⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31172 ok31172)
