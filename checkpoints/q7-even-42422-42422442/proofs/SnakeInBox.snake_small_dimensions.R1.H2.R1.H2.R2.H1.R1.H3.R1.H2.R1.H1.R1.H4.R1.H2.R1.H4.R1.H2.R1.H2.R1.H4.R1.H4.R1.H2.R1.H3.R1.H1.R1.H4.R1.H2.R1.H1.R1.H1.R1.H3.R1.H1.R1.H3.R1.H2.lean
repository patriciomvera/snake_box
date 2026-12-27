import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 107764488110140) (lf 57349)) (node (lf 97318121808009) (lf 7379535378184181071888) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 8265069181109560524844) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388457) (lf 12349243412) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261111943) (lf 89620398833688) (lf 1153051260938453072) (lf 110512261111943)) (node (lf 855780697633505422) (lf 774702706844860440) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192781) (lf 1080966173204283450) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 114361155321906) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114910844559497) (lf 1008900885470511148) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957927) (lf 6863008537417445982238) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002143725928598) (lf 14161412144) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 208914457788476) (lf 7674638258362913259556) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1810581) (lf 954876381639639118) (lf 1810581) (lf 1810581)) (node (lf 106115691405495) (lf 8855274917277769089064) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564909264) (lf 8560036922513145774088) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 1153018273038991402) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3506553) (lf 140753059119208) (lf 1335443)) (node (lf 10994736873683535806474) (lf 8265042144118633463824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769480) (lf 7379562420672666271798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 91270471270436) (lf 15906726059) (lf 15906726059))) (node (node (lf 1400971) (lf 878301993499017246) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 7379562404179991855128) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 8855392024062220468288) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 13959299132) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954846693886673028) (lf 1080963977066709046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 864777994974527518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 1999071) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 936838887815741476) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 6346364587667236257808) (lf 352291) (lf 352291)) (node (lf 175926223028272) (lf 954855485617045544) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 855785093397463048) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1153035865225297962) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3539327) (lf 1062963868517138492) (lf 1613957)) (node (lf 59926672416805) (lf 1008885489422041104) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285802504260) (lf 100063611813942) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057823917) (lf 11140562982) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431691) (lf 107212987891742) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833321) (lf 1080947480969445400) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544200349672429731908) (lf 954873080219074632) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846315699) (lf 127557308317776) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261021641035644936) (lf 900825489529700416) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11584834534455804051482) (lf 86869472280606) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1728715) (lf 17181376595) (lf 1728715) (lf 1728715)) (node (lf 3473689) (lf 1153051257985663012) (lf 3473689) (lf 3473689))) (node (node (lf 10847144912192706764834) (lf 711647911062257680) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1613893) (lf 7379517379178834346028) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1153035862943596552) (lf 15906676901) (lf 15906676901)) (node (lf 3457359) (lf 1071953475719888944) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 1080953530431176720) (lf 1099005865178759230) (lf 7305658333200028598407)) (node (lf 12819243175) (lf 7084306412609045069848) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125265038) (lf 7822320309438543102010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 16375955498) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 819749701120606252) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 756691603917439006) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974919) (lf 1080977168320561230) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 828753601907441700) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850667656) (lf 927851487487967304) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094124077) (lf 7600833269868454576168) (lf 4094124077) (lf 4094124077)) (node (lf 1810645) (lf 114358336749576) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 882796790993616934) (lf 3227943) (lf 3227943))) (node (node (lf 57727112241189) (lf 6862963493724590800912) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 7600923344060025405484) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 16375726094) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 8781713125362212110384) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 130854232637500) (lf 1106053)) (node (lf 128104447385737) (lf 8855274904083629555728) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 8855392013067104190508) (lf 119311039013061) (lf 119311039013061)) (node (lf 8855486620552901755048) (lf 17181081620) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261177481) (lf 1008889885857439768) (lf 1153051262549065832) (lf 110512261177481)) (node (lf 1071961176731336846) (lf 7822239225953552613400) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750363153) (lf 8265042170506912530496) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 17181327410) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 94568939716652) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 8264961087021922041886) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 1728696) (lf 8120901717) (lf 8120901717)) (node (lf 25636487230) (lf 1153018272636338212) (lf 25636487230) (lf 25636487230))) (node (node (lf 1288063580369010710) (lf 1008922875703066708) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115691372703) (lf 7600923341861002149928) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 7674611221371986198536) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 101166478753834) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 140753461772398) (lf 1409359877)) (node (lf 129205167038635) (lf 954842291477512208) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181279307) (lf 8265006136212335362102) (lf 7181279307) (lf 7181279307)) (node (lf 16846250155) (lf 12349374500) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187979) (lf 878307491057238046) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645356941328) (lf 8265006119719660945432) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1080978823360086160) (lf 1080969471739166784) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419117745) (lf 1998908) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691241495) (lf 864793393975787578) (lf 3691241495) (lf 3691241495)) (node (lf 106115288604825) (lf 8855301933377975222302) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 1004399484933111844) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 134151424933924) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 684626313297985552) (lf 1400995) (lf 1400995)) (node (lf 141300197744817) (lf 7822347321140702724136) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315726437) (lf 855758700152324104) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 1098976177424842800) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 819744752043212816) (lf 1071984262045827132) (lf 1006706695)) (node (lf 11611234469) (lf 6715326495137909162008) (lf 11611234469) (lf 11611234469)) (node (lf 12322785372643846045710) (lf 954863184614424630) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 131957302050988) (lf 16375922726) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10671497359) (lf 837761893560287267) (lf 10671497359) (lf 10671497359)) (node (lf 132503030800529) (lf 927825094175735832) (lf 132503030800529) (lf 132503030800529)) (node (lf 134704738771093) (lf 954876376337989708) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443654356) (lf 17181573200) (lf 16443654356) (lf 16443654356))) (node (node (lf 1261056275853262856) (lf 927847081589604387) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 138001528610987) (lf 927828392710619166) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 78074452492296) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 7231916401692590342182) (lf 3408159) (lf 3408159))) (node (node (lf 12282306727) (lf 711647914015047696) (lf 12282306727) (lf 12282306727)) (node (lf 125908377215173) (lf 8264961094718503436332) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 140753864032264) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391829) (lf 8707718983484380266544) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13745036271621) (lf 734173610880778264) (lf 1153051259730493502) (lf 13745036271621)) (node (lf 16040583345) (lf 8264898033328603856920) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412365) (lf 954865381221695546) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 11811651632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851336) (lf 864785690750451747) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3422855189) (lf 8855193846986918133790) (lf 3422855189) (lf 3422855189)) (node (lf 1777875) (lf 1080987063925211232) (lf 1777875) (lf 1777875)) (node (lf 206716307161192) (lf 8707610890496253411364) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2080595979) (lf 1080973872671359048) (lf 2080595979) (lf 2080595979)) (node (lf 499757) (lf 774711502937882664) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 17180983304) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 140748628918310) (lf 3195179) (lf 3195179))) (node (node (lf 26940786647049) (lf 7600833256674315042832) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 864785694508711980) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 792711603769704462) (lf 1908841) (lf 1908841)) (node (lf 3473761) (lf 101167015624754) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1062953978012991550) (lf 1597573)) (node (lf 128105521160329) (lf 7600923328666862616592) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668971721) (lf 1080958476622889004) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 1153014973027663892) (lf 1925227) (lf 1925227))) (node (node (lf 7379454313395251101828) (lf 1080953530968047640) (lf 140753864851564) (lf 7379454313395251101828)) (node (lf 26941055115281) (lf 7084387477402337886232) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573321) (lf 954868679756578880) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363537) (lf 13960151120) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704458261) (lf 864791194952532022) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841239) (lf 7379535385880762466334) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 1826876) (lf 6510288921) (lf 6510288921)) (node (lf 17248944352) (lf 101166076100644) (lf 17248944352) (lf 17248944352))) (node (node (lf 105014032031887) (lf 116561319755860) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 864783495485456424) (lf 12819325087) (lf 12819325087)) (node (lf 1925351) (lf 792708305234821128) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 1044928579018129450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 1062953972912341052) (lf 4630683653)) (node (lf 1417261) (lf 7822347307946563190800) (lf 1417261) (lf 1417261)) (node (lf 1053955576127045770) (lf 7822320307239519846454) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742797) (lf 114360215797796) (lf 7315742797) (lf 7315742797))) (node (node (lf 11611021445) (lf 954870333990141982) (lf 11611021445) (lf 11611021445)) (node (lf 16174686381) (lf 7600959361861928157208) (lf 16174686381) (lf 16174686381)) (node (lf 696403) (lf 1080973869248512072) (lf 696403) (lf 696403)) (node (lf 9445818464107209818288) (lf 127556100358206) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282175639) (lf 927848738104918074) (lf 12282175639) (lf 12282175639)) (node (lf 101717040758936) (lf 7822320294045380313118) (lf 101717040758936) (lf 101717040758936)) (node (lf 1558296054108602394) (lf 950356289538883622) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3375377) (lf 7674728330355460833316) (lf 3375377) (lf 3375377))) (node (node (lf 95119098552453) (lf 8855121781696298680336) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922744) (lf 8265096200508301541416) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 1062924286098374664) (lf 7315693605) (lf 7315693605)) (node (lf 3457353) (lf 1044936280431722544) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 134156257165372) (lf 10134560903)) (node (lf 130304007577765) (lf 711652309108768792) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967755) (lf 7379562422871689527354) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 12349423658) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124955787) (lf 900827139132686376) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959873587) (lf 8855446045267516456984) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 1008922871206674508) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 17181769832) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 954870336271843392) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 8855446048566051340318) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 1153018272770555942) (lf 3522847) (lf 3522847))) (node (node (lf 127005875314855) (lf 7379454313390888255504) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 837764093791649836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 96766553096206) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 8560172052492199690288) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 878296495538143256) (lf 8707908145663846449220) (lf 40134926082057)) (node (lf 16040419495) (lf 6862963498122637312024) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434569) (lf 7822347331036307374138) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 127555160834096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956873) (lf 900814494413422636) (lf 9731956873) (lf 9731956873)) (node (lf 169328817504276) (lf 7084324430306089467934) (lf 169328817504276) (lf 169328817504276)) (node (lf 1777815) (lf 1004399483054063624) (lf 1777815) (lf 1777815)) (node (lf 206716307046488) (lf 765702100633337892) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269899) (lf 113262784528460) (lf 1269899) (lf 1269899)) (node (lf 4362592315) (lf 7822239234749645635624) (lf 4362592315) (lf 4362592315)) (node (lf 193520556802128) (lf 828752500516749320) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211569) (lf 1099005863568146470) (lf 3211569) (lf 3211569))) (node (node (lf 97318121824421) (lf 774698308798349328) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 8855337969871575646252) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 1153025967741452302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162467) (lf 140749434224690) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1062963873617641552) (lf 1597575)) (node (lf 8560118009301034123400) (lf 864770301345923088) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 7822257256844736544822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 134152767832084) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 83570937323544) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672337) (lf 7822257240352062128152) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573265) (lf 7822347334334842257472) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856721) (lf 1999032) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876933) (lf 927848737836482614) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 8264979101420431556638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 14966980688) (lf 15101272277) (lf 15101272277)) (node (lf 141303352131776) (lf 1062950678135930916) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552427150) (lf 131952335061104) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356260913) (lf 8265042157312772997160) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990891) (lf 8707655911099364409352) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 1153025969620500522) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 1044942872669356092) (lf 11074084997)) (node (lf 33538124898341) (lf 8265096187314162008080) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 927841584031563830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 16375906340) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 12953460881) (lf 900803496411463704) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 114362363281476) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 1008913531397734458) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 927828389892030494) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 950367285326413872) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 1153035864822644772) (lf 3522833) (lf 3522833))) (node (node (lf 8412490009117514285188) (lf 6715326490739862650896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 1008898683561574440) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153025967338799112) (lf 15638241477) (lf 15638241477)) (node (lf 3490125) (lf 882802288551755824) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 107212048007184) (lf 8707800055974254477374) (lf 11208351879)) (node (lf 11879669927) (lf 8855148807692109463576) (lf 11879669927) (lf 11879669927)) (node (lf 131405532684431) (lf 8265006138411358617658) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 114360618450986) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13892706439) (lf 954870334661230632) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 6715371534432717832222) (lf 133602945163411) (lf 133602945163411)) (node (lf 729111) (lf 131949449314380) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 16376512622) (lf 8121147447) (lf 8121147447))) (node (node (lf 828746454143238280) (lf 1080971125838446656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026797) (lf 6862963506918730334248) (lf 35738222026797) (lf 35738222026797)) (node (lf 761941) (lf 12349145096) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 936849888703545382) (lf 3309861) (lf 3309861))) (node (node (lf 8486322021408760414342) (lf 8264898028930557345808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 8855274919476792344620) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 104463134605326) (lf 15638257863) (lf 15638257863)) (node (lf 3490135) (lf 1153035865627951152) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92918464454791) (lf 878304192119652376) (lf 8707908152260916215888) (lf 92918464454791)) (node (lf 12819161231) (lf 7600833261072361553944) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434513) (lf 8855392020763685584954) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 17181311024) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559503) (lf 927836092177694764) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544503578646) (lf 7822194193255813709854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826967) (lf 14966620196) (lf 1826967) (lf 1826967)) (node (lf 25502253148) (lf 1153014974101405732) (lf 25502253148) (lf 25502253148))) (node (node (lf 12550660251) (lf 123158389325900) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 7379535391378320605224) (lf 34638576148511) (lf 34638576148511)) (node (lf 9445746397716005191888) (lf 8707601867903835865096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391797) (lf 792726996932493354) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335497) (lf 8264961079325340647440) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 1008900880974053420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 90169885884436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211625) (lf 1153035865762168882) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3162479) (lf 114361557975100) (lf 90117)) (node (lf 128104984289445) (lf 837748700628860944) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 8855364991469339918380) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 9932603412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 84122371432581) (lf 107212584878104) (lf 140753864622160) (lf 84122371432581)) (node (lf 1071961176731369638) (lf 6863008534118911098904) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395921) (lf 900825483691229248) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312604388730732592) (lf 127555295051826) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936845489248256136) (lf 1008913530458210348) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107957911) (lf 7084369466302363254814) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 14966718512) (lf 1777753) (lf 1777753)) (node (lf 7986864191) (lf 8560081973902582349860) (lf 7986864191) (lf 7986864191))) (node (node (lf 14765211796) (lf 954876383787122766) (lf 14765211796) (lf 14765211796)) (node (lf 12953575611) (lf 837761897721184296) (lf 12953575611) (lf 12953575611)) (node (lf 876647) (lf 6494019600652427411464) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 801734196187250730) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1071986466035187820) (lf 1597587)) (node (lf 12550774955) (lf 8855337954478412857360) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443753096) (lf 864791189114060854) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 93469494558756) (lf 16846282987) (lf 16846282987))) (node (node (lf 1663115) (lf 837759151492251678) (lf 1663115) (lf 1663115)) (node (lf 11215908654132547092496) (lf 864774696439644184) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132506252353681) (lf 954868682172563520) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 15570108476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237015) (lf 1080971125167358006) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 7600923336363444011038) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564270233) (lf 2097235) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 1044925280483246116) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 6715299469142098378768) (lf 417827) (lf 417827)) (node (lf 175926223011888) (lf 1008898681950797864) (lf 175926223011888) (lf 175926223011888)) (node (lf 1597603) (lf 1044936277747367944) (lf 1597603) (lf 1597603)) (node (lf 3178821) (lf 1153049059365027882) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 878288798419763216) (lf 1071971067906097212) (lf 11074183301)) (node (lf 59927477755949) (lf 1080943083460100112) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 927841586850152502) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 114360350015526) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 87420906365063) (lf 774711505823563816) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 83570937397272) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762089264516544363790356) (lf 8855446071655795523656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 129756331606096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 900827140743299136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11584834534455803985946) (lf 7822347315643144585246) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 2056403) (lf 17181597880) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 140753864261668) (lf 3490073) (lf 3490073))) (node (node (lf 10847144904496058220550) (lf 7822131135164449013776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734412161093) (lf 819749695282135084) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 3539279) (lf 134152230240304) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1153049060707205182) (lf 1122313)) (node (lf 11879637135) (lf 756688305382555672) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092016033906830) (lf 8265042167208377647162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 17181261866) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361898505) (lf 878301994438541356) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 7600815249972386922526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 8855446078252865290324) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 747687702123823140) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684850651272) (lf 954873083104755784) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 7822194198753371848744) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 127552476479496) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 1044926379994873894) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663433) (lf 7084324422609508073488) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 7822284272944942678060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 17181032462) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 1153051258790969392) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 16376070204) (lf 1138821)) (node (lf 101716705222793) (lf 837748703581650960) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035269) (lf 954857687056285740) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 828752501322055700) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261243017) (lf 1008895936929988632) (lf 1153052362060709992) (lf 110512261243017)) (node (lf 1071961176328683662) (lf 8264961083723387158552) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843385361) (lf 8855337980866691924032) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107185) (lf 1507388) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 107213927415852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8855256897381701435422) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1827000) (lf 5973385241) (lf 5973385241)) (node (lf 210014640652350) (lf 828760198977306660) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1288063580369010702) (lf 1008922877850550356) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 8560054936911655288840) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 1062950678538584106) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 17181868216) (lf 2483101701)) (node (lf 12550758539) (lf 1008885487811264528) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 8855301946572114755638) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 11006345252) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611021451) (lf 900827138461597726) (lf 11611021451) (lf 11611021451)) (node (lf 11879686313) (lf 8855301930079440338968) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898670224) (lf 927851479636213832) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 2097212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893331) (lf 878307492936286266) (lf 10268893331) (lf 10268893331)) (node (lf 864792845495894168) (lf 864777997927317534) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680011) (lf 1044957720103157796) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 140748494700580) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 7600743184681767469072) (lf 1466531) (lf 1466531)) (node (lf 141300197695665) (lf 8265069178910537269288) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 882780298319200264) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 101166881407024) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 134155988697148) (lf 2617319431)) (node (lf 130303739125925) (lf 6862900447727854010392) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920481182758551566) (lf 8855446061760190873654) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 130307833233580) (lf 17181229094) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113810124972175) (lf 837761900606865448) (lf 113810124972175) (lf 113810124972175)) (node (lf 132504104607889) (lf 8265096191712208519192) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704470204565) (lf 1008919572671742028) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 129757942218856) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261056275853246472) (lf 927847087293972544) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 138001260109995) (lf 8265096195010743402526) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 6493893499862860808200) (lf 2056347) (lf 2056347)) (node (lf 3440927) (lf 7674638259462424887334) (lf 3440927) (lf 3440927))) (node (node (lf 11342766215) (lf 6346436645261274316816) (lf 11342766215) (lf 11342766215)) (node (lf 117111478853765) (lf 819749698234925100) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 8781505959779352690736) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 878288798956634136) (lf 1153052359242137662) (lf 22541666230281)) (node (lf 16040468623) (lf 8855193843688383250456) (lf 16040468623) (lf 16040468623)) (node (lf 62127843434573) (lf 1008908577555447866) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 104465416306736) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023082331250702) (lf 864785697394393132) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 4093943829) (lf 756691606870229022) (lf 4093943829) (lf 4093943829)) (node (lf 1827033) (lf 1004392885984198664) (lf 1827033) (lf 1827033)) (node (lf 206716307161176) (lf 1153012775078117412) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3959676955) (lf 1080973874818842696) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 6863008542915004121128) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 6125057697579801018376) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 8707718977986822127654) (lf 3244331) (lf 3244331))) (node (node (lf 57727649128485) (lf 7822194185559232315408) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 900814488574951468) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 936826793187835918) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490145) (lf 134152768077874) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 134153170780222) (lf 1138823)) (node (lf 6789194545579406164104) (lf 7822284257551779889168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119311039013001) (lf 7084387493895012302902) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 828760197903564820) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399558) (lf 1080971123154092056) (lf 140753864867950) (lf 7379454317793767399558)) (node (lf 62125695672361) (lf 7379535382582227583000) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595529) (lf 1008911876090331200) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363505) (lf 15570763880) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5704425477) (lf 878307492667850806) (lf 5704425477) (lf 5704425477)) (node (lf 135802505322675) (lf 837756397210255390) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901705) (lf 13154017348) (lf 8120901705) (lf 8120901705)) (node (lf 17248944320) (lf 855785095276511268) (lf 17248944320) (lf 17248944320))) (node (node (lf 999886538786652302) (lf 1080987068958376032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 900812289551695912) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 7231916385199915925512) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1062942977796046890) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 134153169780796) (lf 4630814725)) (node (lf 26941055131685) (lf 8265069165716397735952) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 8265042165009354391606) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 127554355527716) (lf 7584194637) (lf 7584194637))) (node (node (lf 1417361) (lf 1008893184392323102) (lf 1417361) (lf 1417361)) (node (lf 12953460905) (lf 7822320290746845429784) (lf 12953460905) (lf 12953460905)) (node (lf 680003) (lf 109959216463944) (lf 680003) (lf 680003)) (node (lf 9445818464106941382832) (lf 129755123646526) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671546515) (lf 954865386523361338) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 8265042151815214858270) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827037) (lf 1004399485067329574) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 8560172045895129923620) (lf 3408145) (lf 3408145))) (node (node (lf 125905692598437) (lf 684626316250775568) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441922736) (lf 8855392010868080934952) (lf 140750441922736) (lf 140750441922736)) (node (lf 6778560549) (lf 134149545885704) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 1062950678941237296) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 878307490117713936) (lf 140753326932028) (lf 11208302727)) (node (lf 15906250925) (lf 7600770210677578252312) (lf 15906250925) (lf 15906250925)) (node (lf 114912858300559) (lf 864793388137316410) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960527) (lf 11408998442) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706443) (lf 107213658619944) (lf 13892706443) (lf 13892706443)) (node (lf 7717969971) (lf 1008889887468552216) (lf 7717969971) (lf 7717969971)) (node (lf 9003002017000365523092) (lf 1080980466318344268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147507) (lf 130857722298476) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094446217) (lf 1008911880586788928) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 1008893186003435550) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 93467615510536) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 1098976176753754150) (lf 3178789) (lf 3178789))) (node (node (lf 12282290311) (lf 756683907336044560) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276495052932) (lf 7600896322462261133356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 97866064740366) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 8560226095687728234544) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 819744752580083736) (lf 1153049061109858372) (lf 79791760533807327459983364)) (node (lf 12819193999) (lf 7084324427007554584600) (lf 12819193999) (lf 12819193999)) (node (lf 44535523123217) (lf 8855364999165921312826) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856716849) (lf 129754184122416) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456911) (lf 900827139401121836) (lf 11879456911) (lf 11879456911)) (node (lf 1499191) (lf 7379472335485979164702) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 1044957718224109576) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 7674611236765148987428) (lf 16846315707) (lf 16846315707))) (node (node (lf 1532059) (lf 116559171977292) (lf 1532059) (lf 1532059)) (node (lf 35738356211743) (lf 8264961092519480180776) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556769360) (lf 738665109706276872) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244337) (lf 1153051258119880742) (lf 3244337) (lf 3244337))) (node (node (lf 101716168335525) (lf 6863008529720864587792) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 900814491527741484) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1153049057485979662) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309923) (lf 8707718984583891894322) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 140751448506448) (lf 1204363)) (node (lf 8560118009301034107016) (lf 900799095412162576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 8264979114614571089974) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 134150351192084) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033287691) (lf 107212585238552) (lf 5033287691) (lf 5033287691)) (node (lf 35737416572945) (lf 8264979098121896673304) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595473) (lf 8265069192104676802624) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 2097336) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295441557) (lf 954870335600754742) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 8855274911780210950174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 15570985064) (lf 14564368585) (lf 14564368585)) (node (lf 141303352131776) (lf 134152767963172) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 8191210140077751713934) (lf 131954482544752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 8855337967672552390696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 1153018270757289992) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 7674728333653995716650) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 1062957271447273532) (lf 13221568645)) (node (lf 59926403964965) (lf 8855391997673941401616) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052440094493458500) (lf 954863182198439990) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315497005) (lf 17181212708) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789811215) (lf 1080953531370700830) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174817457) (lf 927825091357147160) (lf 16174817457) (lf 16174817457)) (node (lf 1990867) (lf 927851482454802504) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 129755526299716) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 1080971125435793466) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 954849988058906654) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 1071972721602969648) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 8707908128071660404772) (lf 3375385) (lf 3375385))) (node (node (lf 1026913085091496068) (lf 6862900443329807499280) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1614019) (lf 1080956277599633448) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 936845484885508144) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 954852740864573456) (lf 1153035866567475262) (lf 13355835527)) (node (lf 12819243179) (lf 711652312061558808) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297862) (lf 8855301948771138011194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 127554758180906) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892837519) (lf 1008913530189774888) (lf 13892837519) (lf 13892837519)) (node (lf 133603213598867) (lf 6862945487022662680606) (lf 133603213598867) (lf 133603213598867)) (node (lf 680007) (lf 8855392031758801862734) (lf 680007) (lf 680007)) (node (lf 7986896951) (lf 17181818990) (lf 7986896951) (lf 7986896951))) (node (node (lf 972861642219094152) (lf 105564055994432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575931) (lf 7084324435803647606824) (lf 4362575931) (lf 4362575931)) (node (lf 761933) (lf 9127297032) (lf 761933) (lf 761933)) (node (lf 3326245) (lf 1044936279760633894) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 8855193839290336739344) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 837764096744439852) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 114358739402766) (lf 15638257831) (lf 15638257831)) (node (lf 3359067) (lf 8707908134668730171440) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110510650499207) (lf 864780748853870616) (lf 8781695128555888640080) (lf 110510650499207)) (node (lf 16040583335) (lf 7822194189957278826520) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 954865383637680186) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 12349489202) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 927848737165393964) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 8264916051025648255006) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023623) (lf 14161362986) (lf 2023623) (lf 2023623)) (node (lf 25502253116) (lf 828759099465662500) (lf 25502253116) (lf 25502253116))) (node (node (lf 12550627475) (lf 131952334995532) (lf 12550627475) (lf 12550627475)) (node (lf 4228341815) (lf 837761894768394280) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714764496) (lf 1153011673687425032) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 7674638261661448142890) (lf 3424565) (lf 3424565))) (node (node (lf 128105521160359) (lf 8855256889685120040976) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527523827993837576) (lf 1080958476085723180) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404873) (lf 91269397528596) (lf 132506789404873) (lf 132506789404873)) (node (lf 3228009) (lf 1153051258925187122) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3244399) (lf 127555697705020) (lf 90119)) (node (lf 101716168319113) (lf 7822257235954015617040) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 927836089292013612) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 114359142055956) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 92919001391241) (lf 927848735823216664) (lf 8781713156148537688168) (lf 92919001391241)) (node (lf 1071953479747289230) (lf 7084369463003828371480) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418129) (lf 7600959383852160712768) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 130853829984306) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 1080958479508570156) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 819741998700740638) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 14161428530) (lf 6510288981) (lf 6510288981)) (node (lf 25636552814) (lf 8707655926492527198244) (lf 25636552814) (lf 25636552814))) (node (node (lf 1302559) (lf 1008919579315667022) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 7379562412976084877352) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 765686707470549000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 8707664936990316838954) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 134156257788012) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 900799098364952592) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 7600923349557583544374) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 96768029491236) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 878304192522305566) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661736) (lf 7600923333064909127704) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670280) (lf 8855446067257749012544) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419314353) (lf 15838576700) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080579607) (lf 100066497855542) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719513) (lf 7822284265248361283614) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 1004393987374891044) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 1062939679261163556) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 6862873421732043227152) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 1080956277062467624) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 1062950676256882696) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 1153051258388316202) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 140751447654460) (lf 13221666949)) (node (lf 59927477723173) (lf 6198817661073102192664) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 8265096208204882935862) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 127554489745446) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956871) (lf 878296496611885096) (lf 9731956871) (lf 9731956871)) (node (lf 132504104607917) (lf 8265069170114444247064) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544200349672429731860) (lf 1008916275747618888) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 134706416615636) (lf 130855843250256) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261056275853262868) (lf 105564055633984) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11584825526706189451290) (lf 8265069173412979130398) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1728667) (lf 17181597756) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 1153014974235623462) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120682653817520134) (lf 8264852992934283558928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 7600878308063751618604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1153049057083326472) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 140749300006960) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13745036271623) (lf 89619862323216) (lf 8781713133058793504830) (lf 13745036271623)) (node (lf 16040468647) (lf 7600815246673852039192) (lf 16040468647) (lf 16040468647)) (node (lf 1712209) (lf 8855337977568157040698) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 97868346441776) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398543) (lf 837764099630121004) (lf 44533509398543) (lf 44533509398543)) (node (lf 4094058533) (lf 7822176178857304195102) (lf 4094058533) (lf 4094058533)) (node (lf 974871) (lf 1008922872817385556) (lf 974871) (lf 974871)) (node (lf 135805928259766) (lf 7674593222366639472676) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269787) (lf 1008916278633300040) (lf 1269787) (lf 1269787)) (node (lf 532541) (lf 8264916056523206393896) (lf 532541) (lf 532541)) (node (lf 1827023) (lf 129751499767816) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 1062940778772791334) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128487) (lf 7379472327789397770256) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 8265006130714777223212) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1153011674090078222) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 1153052358302613552) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 17181376572) (lf 1204357)) (node (lf 128105521225897) (lf 7379562399781945344016) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455598217) (lf 8855446056262632734764) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110232232) (lf 1098968478964285460) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6198790635083801870468) (lf 1008889885857701912) (lf 140753864818792) (lf 6198790635083801870468)) (node (lf 1450033) (lf 8855256894083166552088) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 900825486644019264) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 12752191550) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 837769597188259894) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 819742001653530654) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 679996) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652350) (lf 801730897652367396) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1288063580368977934) (lf 1080980469741125716) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819325111) (lf 8265006128515753967656) (lf 12819325111) (lf 12819325111)) (node (lf 1876163) (lf 8707628889501600137224) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 140749837778986) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 882809985133166652) (lf 4630585349)) (node (lf 15772115115) (lf 1080943082922934288) (lf 15772115115) (lf 15772115115)) (node (lf 15772278987) (lf 864791192066850870) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 104464611000356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1417355) (lf 107212987531294) (lf 1417355) (lf 1417355)) (node (lf 12953460909) (lf 864774699392434200) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906933904) (lf 954873077803089992) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014896) (lf 107764890763326) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671562903) (lf 900827140340645946) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897448) (lf 900806791993557022) (lf 105565532897448) (lf 105565532897448)) (node (lf 679963) (lf 140751649669156) (lf 679963) (lf 679963)) (node (lf 3293449) (lf 8707718976887310499876) (lf 3293449) (lf 3293449))) (node (node (lf 3020234789) (lf 7822104113566684741648) (lf 3020234789) (lf 3020234789)) (node (lf 106115624272048) (lf 8855364989270316662824) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258149) (lf 936823494652952584) (lf 7047258149) (lf 7047258149)) (node (lf 3408201) (lf 855785096081817648) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 837759150552727568) (lf 140753058463804) (lf 2617368583)) (node (lf 15906218155) (lf 7084261376612771282968) (lf 15906218155) (lf 15906218155)) (node (lf 12322920481182758518798) (lf 1008906380142968886) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 131957302001836) (lf 96768432144426) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 13892722831) (lf 864783498371137576) (lf 13892722831) (lf 13892722831)) (node (lf 8855301943827363070096) (lf 8855392002071987912728) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9003002018649834406084) (lf 1080977167783411788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706416615636) (lf 130857453863016) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 84122774184073) (lf 927848738507571264) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 8855392005370522796062) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 639585917903945736) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 8560081975002093977638) (lf 3473695) (lf 3473695))) (node (node (lf 15503532199) (lf 6715371526736136437776) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276696404162) (lf 7084387488397454164012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 91268994875406) (lf 7449944167) (lf 7449944167)) (node (lf 3473749) (lf 1098982774494707760) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 878294296514854936) (lf 8707800059272789360708) (lf 40133852274697)) (node (lf 12819194023) (lf 756688308335345688) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 1080966172667117626) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 107763951239216) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389090457605750792) (lf 864785690951942188) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 169328817618980) (lf 6715389548831227346974) (lf 169328817618980) (lf 169328817618980)) (node (lf 1777863) (lf 1004393985495842824) (lf 1777863) (lf 1777863)) (node (lf 1693419988264484952) (lf 6494019616045590200356) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302683) (lf 109962102505544) (lf 1302683) (lf 1302683)) (node (lf 35738356244535) (lf 7084369471799921393704) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401323098192) (lf 6272631650169745866760) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326251) (lf 1153025969352065062) (lf 3326251) (lf 3326251))) (node (node (lf 57727112224777) (lf 8264916043329066860560) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 7822320301741961707564) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 140747018305550) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 1062947375842558002) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 134153573433412) (lf 1204359)) (node (lf 8560118009301034123428) (lf 8265006115321614434320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 7379535399074901999670) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742795) (lf 1098976175545794580) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379454317793767399556) (lf 83570937061400) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416605713) (lf 837753098675372056) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858284177) (lf 1080969471202000960) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507191877809) (lf 15839199340) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876947) (lf 900827140072210486) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 7600896314765679738910) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 14161576004) (lf 5973286937) (lf 5973286937)) (node (lf 17248813248) (lf 936849888569327652) (lf 17248813248) (lf 17248813248))) (node (node (lf 999903581552459926) (lf 123156242038880) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864796144299327646) (lf 7600959370658021179432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 7674638242969750470664) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 140748897353770) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122437) (lf 3359103) (lf 140750239547452) (lf 1122437)) (node (lf 33538393350187) (lf 8855364976076177129488) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551710789) (lf 8855337975369133785142) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194605) (lf 129753378816036) (lf 7584194605) (lf 7584194605))) (node (node (lf 1417349) (lf 1008895937332641822) (lf 1417349) (lf 1417349)) (node (lf 11879653521) (lf 8265042148516679974936) (lf 11879653521) (lf 11879653521)) (node (lf 942163) (lf 7822347338732888768584) (lf 942163) (lf 942163)) (node (lf 9445818463007429755056) (lf 16376119358) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 105565532782744) (lf 8855337962174994251806) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810643) (lf 1044957720237375526) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 1153029267752779812) (lf 3457297) (lf 3457297))) (node (node (lf 774711505958748292) (lf 6198817656675055681552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1153027620231119024) (lf 954855488033030184) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 140746615652360) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 134152768061488) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 900809545336029200) (lf 140753461166140) (lf 13355786375)) (node (lf 15906218149) (lf 7822131139562495524888) (lf 15906218149) (lf 15906218149)) (node (lf 131405666967695) (lf 7600923351756606799930) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 104465013653546) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671480967) (lf 927848736896958504) (lf 10671480967) (lf 10671480967)) (node (lf 102816619585683) (lf 1080947481506611224) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 116556286296140) (lf 729159) (lf 729159)) (node (lf 991351) (lf 16376496236) (lf 991351) (lf 991351))) (node (node (lf 119309428007061) (lf 1008913531800387648) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126002723126591642) (lf 1080950780041494558) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794717) (lf 96766150443016) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 101166210318374) (lf 3195173) (lf 3195173))) (node (node (lf 15503646887) (lf 7600815242275805528080) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 7822257251347178405932) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 12349194254) (lf 16040927463) (lf 16040927463)) (node (lf 3408215) (lf 8707800048277673082928) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605864921497911300) (lf 878301993096364056) (lf 1153051260133146692) (lf 79791760605864921497911300)) (node (lf 16040583339) (lf 7379472332187444281368) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192783) (lf 927843785873408058) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 130853695766576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940559) (lf 94568939356204) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680295) (lf 774706002426953758) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 140752454746120) (lf 1728663) (lf 1728663)) (node (lf 16846250171) (lf 8560054952304818077732) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579283) (lf 116561319460940) (lf 10671579283) (lf 10671579283)) (node (lf 4362592311) (lf 819747499211669544) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 7231862342004387381256) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326257) (lf 140753864278054) (lf 3326257) (lf 3326257))) (node (node (lf 128104447402149) (lf 7084369458605781860368) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 927836086473424940) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 1099008060980822030) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342691) (lf 1098982774628925490) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1062977067757174888) (lf 1335435)) (node (lf 1400875) (lf 7600959357463881646096) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 8855274924974350483510) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 1153025968144105492) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171595) (lf 774708756708950046) (lf 1171595) (lf 1171595)) (node (lf 62126769446953) (lf 8855274908481676066840) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 927847084408291392) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 12751192124) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117108257235077) (lf 1008906383028650038) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 837756400163045406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 15571083368) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 140749837729828) (lf 3227907) (lf 3227907))) (node (node (lf 303139) (lf 5829855753602429288464) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 900812292504485928) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 8707664918298619166728) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 8560172049193664806954) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1220741) (lf 3473791) (lf 140750642249788) (lf 1220741)) (node (lf 59927477723179) (lf 954842293893496848) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124497688531386436) (lf 1008906378532192310) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110016382146554406048989228) (lf 96768163708966) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 1080971123556745246) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686353) (lf 954846689524023320) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 8265096218100487585864) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 16376168516) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 102265521111098) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 1008893184392658974) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056415) (lf 16376070227) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 1153049058962374692) (lf 3408153) (lf 3408153))) (node (node (lf 1026915284114751620) (lf 7084261372214724771856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 6863008545114027376684) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 1044931877553012784) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 954870333050617872) (lf 8707908142365311565886) (lf 11208417415)) (node (lf 11879669903) (lf 6346436649659320827928) (lf 11879669903) (lf 11879669903)) (node (lf 8191291231262545068174) (lf 864793391090106426) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 129753781469226) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600770206283894702214) (lf 1080971124227833896) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 837769598262853778) (lf 7084306415907579953182) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974931) (lf 954876378753957966) (lf 974931) (lf 974931)) (node (lf 974903) (lf 2097396) (lf 974903) (lf 974903))) (node (node (lf 972878684850667668) (lf 107215269593152) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094124077) (lf 7379472340983537303592) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 104462731952136) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 1062950678270148646) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 756683910288834576) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 7379562415175108132908) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 127552879132686) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 8781695110963702595632) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92919001325703) (lf 878307490654584856) (lf 1153049061915164752) (lf 92919001325703)) (node (lf 16040386703) (lf 8264916047727113371672) (lf 16040386703) (lf 16040386703)) (node (lf 62127843418185) (lf 8855446063959214129210) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 11945869362) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940553) (lf 954857689941966892) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503480342) (lf 8855211861385427648542) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1630359) (lf 14966669354) (lf 1630359) (lf 1630359)) (node (lf 25502122044) (lf 792723698397610020) (lf 25502122044) (lf 25502122044))) (node (node (lf 12550627467) (lf 131954482479180) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 7822257249148155150376) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564942040) (lf 6494001586253917896712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506485) (lf 8560081977201117233194) (lf 3506485) (lf 3506485))) (node (node (lf 128104447402121) (lf 819734305072136208) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 94566053675052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 96766955749396) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309929) (lf 140753864376370) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 129754720993340) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 8264979093723850162192) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 8265096202707324796972) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461608) (lf 16375775252) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110511187435657) (lf 954870333587488792) (lf 1099008067020619880) (lf 110511187435657)) (node (lf 1071961176731369614) (lf 819738700165857304) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192777) (lf 7822320312737077985344) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 16376021042) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 1080971124496269356) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 7822239229252087496734) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 14966734898) (lf 5973385289) (lf 5973385289)) (node (lf 25636552766) (lf 8781442902787499622436) (lf 25636552766) (lf 25636552766))) (node (node (lf 1288046537603203086) (lf 113262784872526) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953575607) (lf 864783492532666408) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 7231889363602151653384) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 1153019372550635562) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3219847) (lf 140753327554668) (lf 1089541)) (node (lf 15772000427) (lf 927820693310636048) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 7822284278442500816950) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 97867541135396) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 864780749256523806) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333661712) (lf 7822284261949826400280) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1008921229322158224) (lf 1008911877701107776) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132506789224625) (lf 15972810812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691192343) (lf 107214598504502) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 8265006123018195828766) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 950356289404665892) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 1071946878650122276) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 92367030419496) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 140749837500424) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 801737494722134064) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 878296495001272336) (lf 1062977062656868412) (lf 13221798021)) (node (lf 11879686315) (lf 6346391613663047041048) (lf 11879686315) (lf 11879686315)) (node (lf 12322920481182758551622) (lf 8855392018564662329398) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1080994218402152620) (lf 129753513033766) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113809185431687) (lf 878301994170105896) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751733905) (lf 8855364980474223640600) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544182333624451366932) (lf 1080973869785677896) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443654372) (lf 16376266832) (lf 16443654372) (lf 16443654372))) (node (node (lf 10330573011789929414664) (lf 107215269232704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911211163) (lf 8855364983772758523934) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 140753327775852) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 792724797909237798) (lf 3359007) (lf 3359007))) (node (node (lf 10847144912192639614982) (lf 8855148803294062952464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 7822239236948668891180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1153051256106614792) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 8560145030894435418160) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852209159) (lf 107212048367632) (lf 1099008064202047550) (lf 40133852209159)) (node (lf 12819243151) (lf 7822176175558769311768) (lf 12819243151) (lf 12819243151)) (node (lf 44535523156041) (lf 900822188109135930) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 12349472816) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 878304193461829676) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094058517) (lf 8264898036627138740254) (lf 4094058517) (lf 4094058517)) (node (lf 12618104419557378146326) (lf 1080980466855444564) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1693419988264484952) (lf 8560036937906308562980) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2080595987) (lf 1008916280780783688) (lf 2080595987) (lf 2080595987)) (node (lf 4362575917) (lf 8855211866882985787432) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 16375676936) (lf 1826975) (lf 1826975)) (node (lf 3162411) (lf 134151559151654) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241161) (lf 774698305845559312) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 8855301941074556616748) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1153014972625010702) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 140753864359984) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 936853188446388286) (lf 1335429)) (node (lf 128104984289417) (lf 864770298393133072) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 1008900882584829996) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 1153011674492731412) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7379382255801213173892) (lf 1008913529116033048) (lf 1153052362329145452) (lf 7379382255801213173892)) (node (lf 35737416605737) (lf 819738703118647320) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553901283135817486237712) (lf 927847081589702720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 13154844740) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704425491) (lf 878304194132918326) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841255) (lf 7084387480700872769566) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 1728572) (lf 8120967257) (lf 8120967257)) (node (lf 141303419248833) (lf 1098976176619536420) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551816850382935736334) (lf 116559172272212) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911309471) (lf 8855301938875533361192) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 1153014972222357512) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 936842186350624810) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 1044939574134423612) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 79172890886160) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 900819986133090358) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 107763145932836) (lf 1941613) (lf 1941613))) (node (node (lf 1187973) (lf 927848736225869854) (lf 1187973) (lf 1187973)) (node (lf 11879686289) (lf 900803493458673688) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898621072) (lf 1008916274136842312) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8892402629997261095088) (lf 114361960628286) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893319) (lf 107214866579514) (lf 10268893319) (lf 10268893319)) (node (lf 105565532897432) (lf 7600959365160463040542) (lf 105565532897432) (lf 105565532897432)) (node (lf 614427) (lf 140752454975524) (lf 614427) (lf 614427)) (node (lf 3326217) (lf 1153025969217847332) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 8264825971336519286800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 927833890268758056) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 1044909887320457224) (lf 7315693637) (lf 7315693637)) (node (lf 3424585) (lf 936849889374634032) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 1071986461069115452) (lf 9597689991)) (node (lf 11879686309) (lf 7379409281792660979736) (lf 11879686309) (lf 11879686309)) (node (lf 12322920480632667160590) (lf 1080963974181027894) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 97867943788586) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 900812295390167080) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 954846691940007960) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 113257751363660) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443539668) (lf 16376463464) (lf 16443539668) (lf 16443539668))) (node (node (lf 101715094462613) (lf 954868685058244672) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998078634) (lf 954849990474891294) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 90169080578056) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 8707655927592038826022) (lf 3490079) (lf 3490079))) (node (node (lf 100616656707719) (lf 7084306408210998558736) (lf 100616656707719) (lf 100616656707719)) (node (lf 954873085387358340) (lf 7379535393577343860780) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 93468018163726) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 7674728336952530599984) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 774708756306296856) (lf 1153035866970128452) (lf 40134926016521)) (node (lf 11476983951) (lf 6715389545532692463640) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 102262635069498) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 114361021104176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023082331250696) (lf 878307491996762156) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 169328817618964) (lf 6862963501421172195358) (lf 169328817618964) (lf 169328817618964)) (node (lf 2023641) (lf 950356287525617672) (lf 2023641) (lf 2023641)) (node (lf 1693419988264484952) (lf 828755800930730020) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269907) (lf 109964249989192) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 819747496258879528) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556802136) (lf 6493992579054663139336) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178801) (lf 8560226090190170095654) (lf 3178801) (lf 3178801))) (node (node (lf 57727649128457) (lf 8855211853688846254096) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 8265042159511796252716) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 8707718964792682594318) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539297) (lf 134152364458034) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 140750643200068) (lf 1335431)) (node (lf 8560081976655523119240) (lf 8855301925681393827856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906121) (lf 837769591349788726) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 101165002358804) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 89620399194136) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 7600896311467144855576) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 105561169952832) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347177) (lf 15973417070) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408787) (lf 107214598144054) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 7822257243650597011486) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901657) (lf 14161674320) (lf 8120901657) (lf 8120901657)) (node (lf 141303352131776) (lf 1044936279626416164) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552459918) (lf 123158389522528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 7822320299542938452008) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8560081958509419560968) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 8707718980185845383210) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 936856480001851452) (lf 10000343173)) (node (lf 59926672416811) (lf 927820696129224720) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 900819989085880374) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 130852890460196) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 94567664795780) (lf 1008893184392585246) (lf 94567664795780) (lf 94567664795780)) (node (lf 16174686377) (lf 8855337958876459368472) (lf 16174686377) (lf 16174686377)) (node (lf 1745107) (lf 8265069196502723313736) (lf 1745107) (lf 1745107)) (node (lf 1666396741031313458) (lf 17181425726) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 10671546503) (lf 1008908582051905594) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 900806794946347038) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 140752454991910) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 8560226089090658467876) (lf 3490065) (lf 3490065))) (node (node (lf 1026915284316102818) (lf 6346391609265000529936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140750441873584) (lf 8855446054063609479208) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443580645) (lf 8707718961494147710984) (lf 16443580645) (lf 16443580645)) (node (lf 3457357) (lf 855780690384879664) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 900827137522073616) (lf 17181868092) (lf 10134610055)) (node (lf 1062946280693907620) (lf 8264852997332330070040) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 113813078204559) (lf 7822284280641524072506) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503521126143666995278) (lf 107763548586026) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113810124955783) (lf 954855490918711336) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213631667) (lf 6346436652957855711262) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 1080987063388209228) (lf 974937) (lf 974937)) (node (lf 8121147495) (lf 17181802604) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428007049) (lf 1080969474624847936) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575931) (lf 6715389554328785485864) (lf 4362575931) (lf 4362575931)) (node (lf 6241820749) (lf 97865662087176) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 855785095410728998) (lf 3227941) (lf 3227941))) (node (node (lf 15503515783) (lf 7822176171160722800656) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 8264979109117012951084) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 9529950222) (lf 16577798375) (lf 16577798375)) (node (lf 3424599) (lf 8781587024572645507120) (lf 3424599) (lf 3424599)))) (node (node (node (lf 84122371432583) (lf 837759151089598488) (lf 140753864523844) (lf 84122371432583)) (node (lf 16040419471) (lf 774702703892070424) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412305) (lf 8265096210403906191418) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 16376004656) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059465) (lf 107213927055404) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437260579116744491030) (lf 7600833264370896437278) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827015) (lf 14161313828) (lf 1827015) (lf 1827015)) (node (lf 138004951548090) (lf 8707628904894762926116) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 10671579275) (lf 123156241842252) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 7084387486198430908456) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 8560027915313891016712) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 828759099868315690) (lf 3375413) (lf 3375413))) (node (node (lf 97318121824393) (lf 7822239221555506102288) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 954857684640301100) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820872) (lf 1153051256509267982) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178857) (lf 1153025970157371442) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 134155989352552) (lf 1597579)) (node (lf 10994736881380184383522) (lf 7822320286348798918672) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262138234951729288) (lf 837769594302578742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1099008061383475220) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269899) (lf 878296495940796446) (lf 1269899) (lf 1269899)) (node (lf 62125695639569) (lf 837753101628162072) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085524113) (lf 8265096213702441074752) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347121) (lf 13153894460) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 1999059) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 855774093315112996) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 6198790635077291409424) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 927833887450169384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 101164197052424) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 8560226092389193351210) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 3506559) (lf 1044949469739221052) (lf 1351813)) (node (lf 33538393350181) (lf 8855446040869469945872) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124504285802504266) (lf 1080963973643862070) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873069) (lf 12349390886) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 89620801847326) (lf 9731956875) (lf 9731956875)) (node (lf 106114751766697) (lf 1008889885857775640) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 8855392028460266979400) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 17181474884) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 107214866939962) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115755) (lf 1080950779504328734) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 16376291512) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 1099008062457217060) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933)) (node (lf 3440975) (lf 1062946276330930224) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 1008913528579162128) (lf 8781695118660283990078) (lf 13356032135)) (node (lf 16040468651) (lf 6862945483724127797272) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092566125297806) (lf 900822185156345914) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 130853293113386) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 107213658980392) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 7379454321087469649950) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 679959) (lf 8855446074954330406990) (lf 679959) (lf 679959)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822186296669536392) (lf 109964249628744) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499771) (lf 774711499985092648) (lf 499771) (lf 499771)) (node (lf 1843421) (lf 107761266884616) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 855775192826740774) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 6715389541134645952528) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 864785691555921964) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 129751902421006) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 1153049059767681072) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110511187370119) (lf 900827138058944536) (lf 8781713142954398154832) (lf 110511187370119)) (node (lf 16040583311) (lf 8855211858086892765208) (lf 16040583311) (lf 16040583311)) (node (lf 44535388905489) (lf 1008908579166224442) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510795824) (lf 104465550524466) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 954870334929666092) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 774706005379743774) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 11811840048) (lf 2023575) (lf 2023575)) (node (lf 208914457788476) (lf 7010555471708161441828) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1269909) (lf 13087211596) (lf 1269909) (lf 1269909)) (node (lf 4228309023) (lf 8264979106917989695528) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 747672308961034248) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 8707655929791062081578) (lf 3522869) (lf 3522869))) (node (node (lf 101716705222821) (lf 7084387473004291375120) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485861384) (lf 7822347323339725979692) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 97866467393556) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342697) (lf 104465953177660) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p33530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ae912922986661c5474d479f8f421e7a913c73b23420512912c56716b62d5c09690dd017248942af85210afa15ec9118712a44b1c541968e9aa447119424b849d16c22d7c5ae83d7084e468c2249221907a1f0640887c0a43f01b40a4521d86fe478290dc9cb01762d8290cc6d92161485e3839215a34e15ba909c4a30afd48465b486d90e0d483e289920d8bde1bba905c56323fd465e86c9196a4130e041d6520782da0e22902c50d090e15aa901c4bb0a99465e1c6835106a60b5c8cb5201891201b46b051ff82720e4c85451fd819e00928fdc49b08c147e627083fca3ef01b40a151f58ace1b74383870506d60dec3288b5916c205e406d8196a3e70f0c75c50b38ace42ca8f0d1e1214d47c628684890ad942ce1c290b2a3df20dc41a91a2a3db463c09287ef03121d463d08750a3d70be43c2c81d0f0947a63f391e7903a1cfa8f2c6332121478e2af84d0a3730e740b591b90f29464615080bb232147860b19198a2b345640c451df905a20ac37f51d7a3ae47763ca879d106e1fb43a387eb0312476e294856ea3170dd48c591a2a2ab455441a51d98f2a0e6a8ebc365073947562b38391216547062b39151872245428d7d1c10e8d42f685e81888e9f1d3c8d7839ea3a7032c22e44d1896e13428e8c12922f5133625b84cca39f1fb43f551cd8c361a148a251cb820e0b7285ed0bd02894726092917a812b0f7428040938126002404a51c7822213128e2c35b0df945ce1b29172a387058404e804f2305470641b87e28713159c1c491bf827206528dec35f0df946ee2b787e3237320dc3a3883522c5438e09b90e2a36f05dc05e8192a36b157c0c151678a1612c48b351b3a15646c61ce87eb235f1fb43ce51ad86ca1bf28b4d1690f9146ae85591a9a332469e3f191a5906e20d28d1c6dd06ea1c1a8d0c10d0305467e0bc856721660d44099813905bd46763f190aaa337046c0c151998dba0dfc3835197845a16928cac38f027242ca8c9c5290df946465b0849716cd463e288856ea31b1c1c8c5c835231320dc3ca839ca30f0ddc2aa86fd22da20ac26b882d0fca15ba8c2c16b02520b441bc83410f1620b43a48188a307046408a8024a3030f64210517f905a20aa8bec50b096215640889166a2f3142c258855122f145ee1b7816b031145e6088916ea2ef0b4417751758f9e1fb441886fc8f5b1f2441687aca2e71bf486590aa8f9720743e55171896214148b7c4c5219e42aa8b6c6fd0e0e45ae4159169905a20e28b3c4c5028a45963e4882d0e79458e8628188a2c31bf42b790cba19620aa8afc7ed0e9d4576375915b8fd61fb44105159873a455e3a39155906e1e528a9c3731d19454609690b2a29f158c32641af806606ba8a6c51b0ac2133a2f2c5e50bc6140202fc1a70bca017a8a5c82122931fb43a151478b6a181a8a2c5b50c8d450e31080a1049a08ba3fac7f50ea945062de864a8ec306ac3b0513f8b861b1a89ec6192277026411051398ece1d4a89bc1ab0d7a0b7a89ac1ab0d820b7a3d4c7e10f5144ce3ae8752a26316f4363512f848e08ba896c3dd004944ae0d5801505bd44a63338606a24f146c280405f80be076286bc04521ad1fee40a87fa82fb05f40bd8024a24b0e0c1a65123906e205a3a2c1490e571cac3a241bb834a16ec0dd51218b82447e0d281baa23b016c28043d387760f4a88dc05f0a011fd64138770836f06940db4761820e43f23aec8250eb91c960d280470b8e06ea38fc71f0ec1177e2c287250fe911661de805b08b2177c1f151198c86445e30e861f0a99445615291138eba20943b751118d7a1b1a3b4c8270ed1443e34f8644a21b05cc1a8510b8b8a44260d29108837b06940de5109807e06f2883c2b705762d6a882c3bb008e171c1e841c1833e07023b3c8250ecd440e278831ea203146c87fc56109a11e9e40a87a6a1fb1af417041b5834a06d287dc1a5008e171c0dc4757902a1d5a87cc62b014e08ba326c55d0a3215ea324c6490b12193287bc1a1009a070a87ac73121e320dc3a350ef96aa290c05d8ce099571af43654a1d943a43c4877847d08ce28d250eccab21de288c2358a1c995732ac658846d197132ae2428479195543ce0d5816f02e60b82878c48b08fe11cc6665093a1264232877ca27145a11c450d50ed8096173c0e150eb96d217cc5f95093a12219a484947298b6e1b12393c81f10421c9c39487b10e860ff42718146a1d3207c873c8110f6143962b1851f093e15ea871c0c321b9183e351860d8c1e161c30650e18ac612dc28c8500a1bf07940ee8d76a1bb05b40c950c38aca430a311c6230cc9436e1aa90d98dea1bcc2d2442382ee009220ec42309da107286bc3bb0996170c1e950d5834a171c0de46238c4a188c2a650d382de05c401250d18a460582867c7e5219b20b43e450cb905a1f92864c4270875431e2178462a18b139438350c387b21182860c3d90ac6124422e50bf829242f63a388370e7542ee0b5818b069f1c1c0b1c74f0fda20fa0acc16309e205621a6c34f0a960d3285cc5cd0c32195a85bc5b70c0942d61ab839ca16705e40ca50b185a20be2857c08b083d42b628b86eaa15714142a8856ea15305b40ca50a782520622852c48d214714442b950a18aa6120c84fc5110ad5427604f909b8146153284cc59d0b12010c0de5097820e0b7a84ac19d035d) (ReplayFast.packedGroup 6 0xfea3a1cbdd17d229cc3a3874321554af60548024a57715941ec8500a36f159c8db52b98782106a958c74717ba2f9c2f98be311de2f7c31983c30c923b2c9588ebaa56f20c43dcc7ed0f714ad63e78830a513463c3a1c7eb0fce1fb440e88210e7e4a221fdc0710a2e0fec272814901871d0c3f688210de102f605e80c300494ace25089e2a513145c03885f525114ac62dc83cca55f1284043815b09fa1082956c50f25494aae18d86fca33704948cd43fb896e145c2fa92a90dde138c40f882110221fb43d8874307f605041e0810d099d4aa628b80710bea4a9e0a4914b0ddd4a9641586fca547206437352a1824a062294fd15507414a762f886d50ddd1ebe40e87aea53747a40a05289a512052294cc12d010e056a94bc0c902054a563778817106b20dc41a5293a2b61bba948c37b251f1b7438351bba376136426b834ea427158c909528d8a1e0df48dd51d38ace0f6424a91d2a5171b6437744c38962130a944c4e50ddd4a1e2f885f517e14a161eb83fca5070f645f052818d0649fe40d881d101949f62408bde8e43001c3f08720a4f704940a2527983ba399a93bc0870942040a93ac06b029149ce1bf90a6a4e3120c5ef526f8da21b642808131177d49b60ac815b02620cb2935c41b09fa056a3e7c7ed0f9d49a63068ed08e731e8439c414b8e8e024c0a58d9a8f7720dc3dd5267853a0a6c4f7414b80d601bc53a4141829613640a051518ac64542932d1a51011498e0a29261a3ce1e6292fc5f50a2601bc1eb847307f9494e3f7924d8f3e0e8a407c811101d490675b83991d5548fe3ca83a0a42f124c861519b8daa2d8a415c6eb06370c6c4154b69a16a46f45b3d17f0f2d2d8e1be834e96bf145c91f4b5b8ace04e40bc819a96b30d6c8804ad78a1e45748554a5d8aaa485a41ac8350e0d230e1af8eaa8e8f2d7c52e8b590e8e230c9038ad706fa0d7c74e4a5d8e8e230c9038ad716b6157c5b4838102e6060c08686d524820ec43878b6723f22d8c8cd8a5ca3f315648fc52418e8e230c9038ad716d20c9452eca5d245b145c092923ea453452c375431b905a206218cc31909fe0c6a8fcc6d5096214249204b65824a459a5adcb6916ca143c5ad8b59232b15542b791898fca3ace416882b23792d868fc86e6869f0d3c0c44b5d82362d725afc747070e230a5adc7471186481c56b8b5b14ba04945b28b690a1e15542b787e7103a1cfc0b98145021a04440c1856116c52d6e3a388c307020c945af8b5b0ac20b5c3648e9896bf05cc0c1922916c92d76098851d02b92d6e29c853b06a1131625884c48f37159c8ca474796b6494c56b879b14ba04943a38b5906de46248bd49cb818a040a3a3d25315ae1e6c52e8125245a1d1c28c917d16c51d1e5ad925315ae0ddc926922d0ac615ec5ae89cb02e6494c56b879b14ba04945b485171186489c41b8747031a02ec5b0838d092e2d7c3248b670c663aca908c4d923231394375479b96b6494c56b836524b2493491685630a4215ec5ae89cb08ca230c098925315ae2d6c3cb879b105a20443e487352422056c03180e9232203ba908cb69021a046c9085253a45a158c8ff88c2a45b49345ad8b6916ca143c2aa856f0fc61f9c41b881d0e8e20d439f922d14ba494c56b812522f605145ac925d821a496e0b98182a4b30ddc1ce5253918604e4929522d96d2143c2aa856f0fc620dc41a88c30262494c56b922d24b22d62916c1732459494e2b39253215149665ad836f16d2143c85a879923ba2074272881b0dd548b6926922ca4af1b541b8918ca2af06248ab83a096bb2da487284a316ba18345b38b5f0c9217bc3198ecaa4ab45541cf525396d249461b5924f8daa1c1a926c55f0ac22d945b18b69249742ac924c50f248f1fac3f68821237f1b5437545338a7614cc8df5245810e4342921c5630e1e484a920c4c50f921f3c41687ed103220e4418923d8dce1c1433486f8a46f433440c5225810601dc01251618ace05b40c990e3017a03dc8c1815aa203143c2aa916096af12dc88048c396ae230c56b8129246e2d942af923d14ba49049128182a4832d5c5b485170db2043491fc145229642b291ed23716ca157c4618ad716ae2da490e81650a5214b48cc8183233620d40868b63106e14243e384c4a477143c2aa92398ade1fac3f688212469230e91b88c316c948de5b4850f0aaa15bc3f587ed10422d5c91ac6d90dd51e0e17c83410f061e2e416878aa46712c41e184c0a46300d405b521196c647d625885090ab213123c0c8370f01454e3e4882d118b206437548c3918a230c8a991c314ba0e5c5b48b570db242b440b8837106a48448fa836b16ce1c3c88383b2a387157c0b68567025a148485490dd0afa0e9c8e18182a45f15848cd522d830648a60868b690a1e466c5b1916f896215448b7522596ae47861bf816523c1448e37591230f01488e8d28816a4370f5c3e9c8370fa6139a8e8c3732312474287fc4b721fd475e2b1849d0a3e15e28a9cb5716d22d6c9128ad70252475c52e83330a2e454c90d855f072a05cc8f7521ba3ae48a28c4c74706b646228ebd1d716ca158c290855f0afa2d5c5ad922515ae15ec38992230946125c90d51d796ae2d6c9128ad706e604a45b4850f23ad48ae1728e28a2e315448b8522596ae2da45ad816d244a297409385172456157c8f7d1ef244d)) (q (ReplayFast.packedGroup 6 0x23b62b084cf09a223a62e183d08d9f48dc26046c987862f7a2f6c6cf0b161b22033c5ed00ce29cc8a78be317d2231628585590feb13148b390cd09ca23123edc55f0af517b6033914f23350aa61bc834e80cf2f9403388e915e223ac4778e911c0a1f6c4768be280cf019c5f4814b01be076c7488d610422081410580891d8238c47378bdd0bda00bc2f790950fea0aa2033cbe500ce23a457890df17c623ac4778e911c0a23b6871811f022e00941978139236d23a65398511024a4abc0a2406780c6052c0338af11d921c6c164929680cf437c0338be28e3b02e40c3413f8b5a4252033c02914e604fc0318be50a22037c0a581db11da23a42aa856d1d921f8c38d90f10cce0b249708e6f02062f7415480b900ce1dcc0c3816702d21c7286fcbe521be1f6e2a88a730a221f6a976c5510fb715b486784c48e431c843ed52eb87da1f4a974c5b907a14b9e8b28142a5cb072414452e383920c7a970c7e50f6a146c30192c3083a2f845ef83c121914b6e3f092daa5bf072410c52dd8c4e08ba957ca7317d2145c8f392aea5b717bc37852af8fce15ca956d0f10fc615ca946c3f709c21bba933c5170ae547ee2138446a337437c5f14045808a0f428b9c0c916b544ee0e48318a25f194422350ed8222130a86fc11114e5435601b803b099d42ee09d883780aa1402416c55d0af1209e09a8024904b1eec3d9481d8aaa4ab240dc55522e51c9e28a8726902b148c957481382d6466a408c16b2519201e01f90d490070df485d47ff851e499a3f9c56523f506be2d981ae8fe306a489747ed833e44ea3d0c1e321bd08860f390ec8387067c0e141c7833e071a0d0c1a10441087e0d0821e878b0ee41e243c787720f1a263c4b1098d130625884c08f231e843c8477f8f421dfa298c7ed0a611f563f687d48e6f1fb439b471d902a1c723d2c8270f491d5641387548f6f20443db473590221cd2273c81d09cd1f8640e881a8ef720743bd47d7905a1f5a3dac82d0f691de641687788d6f20dc35b47d9906e1f623c4c8370f111e4e3c988068fbf1e4c3ff47ab8f261eaa396c7e10e59161641285848fbb209440146b790261ada2c2c7f10b091f6e3f985848a631f7c29847d98fb614c23ebc7dd0a61139e3eb84e68fab1f6427347238faa139a003c723000d1c7638e8006a5b31b545b1c16b16c507160cf81c4a56316dc363529982da49f60968194a4bf1b6485651cb8a464a628a6c1ab2395450e25b914ca27b068489e50e38ace438a86ec56721b943f60d590fca18f159486343cd87760f32361c4bb0d85042e25e810a837306940dc41d9834e07622bfc5630afd15f62b1857c8af7158c2bd45798ac615e2269c4b709a5133e25b84ce88630efc21843cf87760f3a1e8c3bb07a111762b2845c8b03158c2c043e3877a0f8a117c1a9045d117e2b2845e88b7159422d44618aca1182231c56508c50b860d582e085c706ac17142df83560b7a16ec1ab05b9425e0d590968333159c0cc41938ace064a0cac56703292d6e1c78b5aa1f306a48a14d43835243e23d8c0af0152193601291830256056a2b5d27d17cd052e0a5856a87f7157c909414b94e61d1c5f4814b07f6278c8398bdd0bea145c2b186d50dde206440f882d10221ec492f8be1092e19345f184b10ab2350a839c55f0ac6147c24e857a901b1b5491443fb8a2e157c2b190e509462f7432685f517c612c42ac86f1103220b46a1414b97d2157c2b18a730e8e2f9c2f883fb101a278c166806b053e052c6cd8fdf0a3e10542bc480d97d21d1c5f385f10abe158c477857d21ca14645ee860d17c601c46e28bdf07864ac483943fb97d21d1c5f385f114e60fec4f182cd00d60a7c40680930c1a365a406c5170abe158c28f86f110362074406857b17be11943198682a56300ec1e743fb8e8e157c8728bdd0c1a2fa45f385f107f615dc760847d17bd0fee8728bdd0e8e2f9c2f88a7307f64ac296bc16d25ab04e41c9819b8ace066a969c55122cd47fe2b391fea153159c85452cf824a4b3a968c6331d294b3e0888144a59b0f6c28052cb8ace438c05480f1004a04cc86e52c9890218cc84052c7830e4b162978448a5870f6424a8420a56718cc76b5283802a04828e3c127205314440a491e9213d1d163a287ee9a8303243f5c1790722065e2b381968ad70cd42b547c9a4461baa3a1c1d50bcd1cfe01a808c8ad71d1c5398be917ca15ac39f8bdd0aaa4a2239fc74714e62fa45f2851b17c61cfc3e491c68e7f146c5f18be917ca29cc3a387c90e3515ae3a38a7317d22f943a1856b0e3615543e48be30ac212dc3a385110ade1fac3f387ed103a208439f86eb0de213942f4814502920434031806b03da133c4f18bdf21f6128478a842108d24a0a3e4c4b10aaa144485587e50fd61f9c41687ed103a1f24410873f256515ae3a38be90a2215546a08be70be2408481586f10b6e206c303881d0b2217543f38645205215ac3359026a38f2fa43a38be70be2408481585b70d8a164c3034d438f92471a6a0c7471a82350c2aa85110ade1f943f587e7105a1fb440e87c910421cfc9598be30ac21bac37884e5028a052408681ed099e43ec78e52b389821bac37883c109ca17a40a4806300d64acc20e52c18222459a3a1c74714e62fa45f28bdd0bea1d0c5f1856107f54af62b08183023e045c95e52bf8bea) (ReplayFast.packedGroup 6 0xf0c81b534383a60092987c6d5261d4cae3c2883b233146ee0b5837d23754ca60e58212a47b01ac94e8821238f45240a44be98daa48f25f3c0bb2686112a116c22d06a52f8e05d80e897bf06fc17d4af182d64caa477c6d9024e4c3a475c06b238d100e3d5875a829716fc1e8406780ce052c08d8402904b05dc06881928807019c201814b0aba148426784d10b8612dc2b1932921ca0f2c05b926d21390f8e1f18500855304a4154414b80ce2094578812d17c62f7c2ab84030a4223ac477855f21ba15ec8b08be9021a2f9c033882515e24a640a587c697d3056c01a90de94e729cc2624be7898a14245f44be1a6822f7641486f893c702ec2b5482597c62f7c2ab8067080614842af857b13c613542838bdd092220945f049e380ce100c290855f0af611945f18bdf0aae278c5f08491092e2f745f383c30c6637d626092e10881278e03384030a42157c2bd846517c606145ef84430bda4cd41e18bdd21ca12744f18be70c9202ec3198df5013a02dc00480dca66b155c86492e10981209621384650806439424e89e317ce02ec3198449104a10fa957c7b9107d49be3f086ee8fab1bc43ea88208f230d043c88832a3cb19248f2440380ce49bc5f28403255e019c99a926ea6cb473c2b753358116180c28e811b0ac2450c268881502b6170c27c933524db1aec3634403880649bc0338be58a3a046c5f248ed823614744764be58ac2134426785c32651100e93780670ac2147408d84cf11d623bc1e5840302b201fc869922e880749bc033851d02362f7c2b084cf07962f9447588ef24da021c03f840d080605444f190d3090602dc051809d032611745788be10176376a936d26f00ce147408d926ca6c71f843755361826205829afc3d908b54d763f087af25194d6e31986f8a6b3473c2b85357810e05629aac041079d4d4e27f815ca6a302ec0c5534f87ae47ea9a6c19b2697033c06a8024a69317d4945526fa4de2f745f28be30aa214145ef90cf88f60f0c867856c96c301bc2fa8b608fe7197c3f9533b810a056299cc12d236e438c8c153378b8e0f4a990c12d21b949be0338be524de021c4f18be30aa214145ef848326414b0e3e087e8a4df2f8c2a8850517be49bc99b90cd10322fa403385230a0a4ce424184690de2278c5f085e9258549be033852324de119499d526f8aa214145f480670a46056c27a84f909fa49bc20d86eb07821b3a853c37902d6429a9a3c12f0c994d16328844d0896138c9a1c52f030d4d068d287bb267f194499ec70509c2113299dd33917d148661bc9218a2c304b48b053398aa21414033856d25da1f9c08687e102b613d427c84fd24de1baa99bc10d09894cd625b84cf2667010498953318f8220f4385532fa2a61312996c64f0e094cae1be92a0a653133c993c04107a14c963609096a4e31304539d2b50df11c8609386dd0faa20fc38240678e4229cc5f3806713c649c45f2907317ba11fc5ef527180ce49c44f14bcd8cbe116a539c46500ce278c246848b17ca4c945ee472194e61c8428b8be8977f111c91087048e431c845f48bdf0ab61b543758819104245fc8a486fd14e64be45df814906be04945e6879b15e11c86390806713c629cc0368bdd20e62f942aa93218ada1f9c3f091bf17d11c86390855b17bd4b9e09280bb02864b1e8f392c68e431c845f18561264214649735321a64229cc5f28be90ada1f9c3f086eb09ca40a2990c72117c64abc539806713c601b45ee851b0ac24b9e389857ca1bf027405b472180ce278c539855926421c8408892ff25ce1f3486f8735017203a2390c55900ce278c539806d17ba41cc39053258abe147c2bd532382720e4c0ca52e7a5ce131298fc11125ce4bfa390d31f17c9185630a8720a6432f9c5ef86330c9212fc2f68ed4a63f15b43f290cd25ff156408884c48bcf0f0408684ce87f34bfc1fc41d183a21b8c2f342a982d60aa298ec04f011d4c6636a9318a6371f043a6409580ae02528c8d19102894c663288704a62f14bc21d5315a2ca0502989d09d016d4c468d29198a61f04445af482d8a3220b2986c5a5085a196422d530b8daa1c12984d1992446497a8a5d2f922964a2a983c17903354c161ff87ad8f5a1302963c74b0f7e4b1a981d2f92296497a95cd2b909814c061bf90ed23314bfe2718148a5fb00d405b8013011d4bee1e192f4a5f3049c0a4414ba34a052a364c6d514b915ae1eb8448859300ec1e7414b87260e445df92911799019e5ef80670296119497c8a730ad6453c5f185570592453c5f18be90a16157c87286c917b94be62b5806717be2f9c23e8bdd25ef157c872471da1e21c72413c13b104d1b2636486d50f8e43343e591a5103220bc38286e70df2193c2f4862f0d5d43b641f915f03191b262ac86c9098115ae0338be517be11ec5ee8465029602242b5860308d22f845398511083a0f04961851b17c62f7c2a9856f0fca433487652f58aa242ac867d0cf09814bce3f190f1030d15ae5f2856b00cd4bc61e184c3087310e4970c7b70f99499e87180f5015202bc970406780ce499c2518be7093e2f7c324863317ce2f745f485ef1d963b5485bc5b7216e4bbe2c986c6a55f4abc5ef52e1a1ba4ace0998024a4cf2f945398be924ce1f9c3f08511237d4abe5f386490e364aca94bc6330cfd466e27890dca1bf048c09290dd15e1))) (q (q (ReplayFast.packedGroup 6 0x2d3c1bf89898dba29723e8c35f2309026e191832927361dfc04d87d1151e17b492d8539131246ac52d49899586225c44d817321660e149e8919f026e065c2c58599013a009405a93c515011f469cd941081371dfc9cd8329064617b404d81110fa24b4c60f47d186be386a04dca8f153e026c1af87d1074e415a3e8ca9f151e0b441bd8ff48eff044c9cd8329064626246268ad30efe3394088938e8eff33942858111132a265c0b685ed25fe1f443bf940121660e149e88e1b026e065c1b4809d181e507605a8024a78b192c9e2440388060f127d3c2331f4d3fd68548ff502660b729e8c13321652626089939b06520c8c4c48a8b27a2295c2988a9b0652044c9cd85ed02e6496c754853906d2506e9db8a7ca7a3223c44593d128362a6a9e8c16d070a42cc2f68197026e04cc7038ea9013a0094175803f1c712626089939b27a25074a08898913162d2c0b98385216617b40cb8137026602740128ea9016a507e1b48c06a83b504463b941b8bda503aa0cc1332151504608885ed1c0d4f460c2811306520c8c8b393d08ffb01d439687fca7f7115425553e388d24f0e213844a8a63226429890a6a783088c1a65381824e4f0a959c137256544be23e842707ae44ba90cc0c9032d2ace2848513156547861c580c90331454e28f849f0b012a2631986fe912b147c24e85808f1f036c0cb461587863afa089c32927362a240898615112a1e3a701d153098122660949218912b1b64284855910551e3ea0a855f24b6142436c878714961e3636f86ea8f0f04449e04701a5161b7e98888168c2b0ca49cd94150c2a157c92d8a890226295428b8b170db71b649fd461595124e6c2af91e1030514c68af87868227044c194939b0abe5054544925b18f62d3c1bc816b05a22b3c9fb86dd05f21e1c8af92a082270ca49cd811315110bde9c0818e822717b42af925b282a504404d410f82de060a04dc4b127ee226444a8a9f14b60b440b583790ab20d7c1a0878d0f1e1e243bd878522be14c4414917705da0bdc17c818f0e02044c08786db0dbe026c02685b10c292a261918a8918920ca45478111273650549f14a89a73650542af925b0646380c60c8b0715120e9c2f6837d278f0d7c8194a8986460ca49cd94151c06157c92d8c19278e0dac583816b0daa2a245838125069d505e2ad882aa82b157ca09c16d0305380e9cd855f24b6504a6fac557078637d26fcce0305ca37e2a09d39b0bda0ca4191940f150650460888e06a81f0d7c75451678222459aa06c5551055459e092855922cd502e2f68edca5cf0f5c97354098ab2501e8ba84c4a80b1b649d853af8a16156497f87cb275d4f4e31d86fe8efb1df48bb539ba7a60ca4191939aa807180c250841ca80345dc63f53ff89e215f29fec35f22014fee1bd93cea7eb08cc120823f1f254a0e11c823b1f7d42f60049282a053010c5b2c5c50379002e005801b02411bb62a88b6487db143c9fa43e989620fa43e387d1219a1f4c3958819028e0fb437644c7824a42f21f5c06d20510fa625884c707d6051c39d872b0fa6208c1f443eb87d60fcc3ea52e780da4b9a9fcd1a70ad94fde094812714b54fd62848517159510462ab84c4880b10442028500a7e717642eb8500a7e3199414253ef8aa213129f6cacf0a2233929f5c239047e3e027fecf431ffa415a9c9d3930ad94fa62e0825503794b4e09392d2a7a70e0c9e953b38fce049c9d953e1824e05129e9d3e10652043401e8121020a041c859834d04464f4a9dfcea9277e3a1a9e9c5ed06520c8c9ed8ea906d22f1c9e98af8a7cf15649f2c6d5265d4f861918329021a4f842f693e507063ad29f2d3e306fe296c9c78b4ea7c72a3c9c78c48a7c30ca40b98385032a04cc9da53df9d3a4f761d38eaaa7b71b549d853d98a124f5e2ab932ea7a74c241bf93d314f54f561e184c2a7a70da481953d1959631149848b4aa79f1f2438353cda39e15b29e5c6eb2793456c2b646bf8d7e425a9e3c2b307654f161b4863b20a14e3e2ac938f22ce4f0e0928b0ca78315649c7533587864cd29dfc2e51c714ef624b857ea77714a41a74ffd85ca3ff29dcc55f0af94ede1c193ad84460d4a9d3c22306a94e869d68830a7374e848a685ed273604349d3850b0ab24bfc3e5882f237a4e3c60f53b5807a04829d0c10d0daa4e849d8c5090ab24cba9d0c6d506520c8c9d88a891832145c3758817103246948bf93a0a767479c0a253b18daa043419487771532049c5af4777a2ee4a448d28776a75f20bc8de477d8f9e1df28bbc35f22ed4eb68a48144a757147c2be53a9a4464a428f5d2910dba0dec8f5539b953e0d7c9cd482b905646f29d3cc7b18924e96948837b024e0b449d1c6dd23d54e868de92910ab630ea9cfc127273b1b64948837b05a247ae8f5883aa7372a3c1688fee8ed31da43b85399891a15c29cbc08b064e04c486853958796047c8a1537ba6f610629c9c8350fc54e460358140a71f049c8b3538d8016023a978c50725e14e2e8bf86fca5bf0acc96f40078f56001a9c4c0a500494e1e06d8462a70b18cc21f47a38b0a1e8a9c1c4970cbe1aca9c0d31b08994dfe29b8578a6fb42fc578537b80760f4a9bcc3bf0a994dde2aa93758daa4dce8ae856e87d30fa43765371a4be456c855536fa3762ef29b6c2bb07060eba9b5c5510ad94da6276845aa6cf) (ReplayFast.packedGroup 6 0x18ec812548d8b1a00440de948ca9fb16542c6860b1b02181aa7dd4fb0022163405981bca9f7167c01182e1277d53e62ad86f8a9ef53dc319863b120d53de4be863511ed53d631993c588d64f1278bc5611e2d53ce28c855d099953c61df83bd0932033422e54ef87760ef42ca858d0a3e127ca76c4190836022430354eb8776167c2c6851d29d31b1c26654e78dee153283dd18928f141e683c8fd30cda41eaa72c6d52725519e1bf90609e5b154ca334f039e5a264a6c0c4a129b91e866be8f030f423b9c0f48d80a9c70eec1de8523083d53861be9162868f0d1c2a64df588fe37d2a6fc38707653e9e7d38f0ca15f148c1dd83bd0c0642ba9a8c37d26a12586a6f846908f62582a6fc97108de257a78bc51d1e2d53761dd83bd010e148c20d536788ce4d9a40ac52310293c0e6be8d971e06077c7a654db84065342a6cc561099d1fc64a383c312a110be05087f081830304217845ca9af12642bf4a738ab229ca94bc485252d53562ae84cea90f0a6431a867ea753157ca4752ed8a1e4bb2956d2ad031934de28794869a6b145c697d3a9251534ae1bf837d177934960048013016d33d656e837f16d933ce020865d8b7e0f4a32dc65d0cb61692676c5650ac612aa110c1ab03520d520cfc19f044133ae67586a51a6e34bc0ef8cf499d733b46928d2b03ce33aa676cd3519da07846794d3583be07b469a54d38aa646eaa30c03f28c133f667c8d03046633f2a68c5bb036d533e0b592a0a97b16ec1048039037107f60fe94bca99b0ddc1b88b12a99701d439687588a7f14fc29e93aca95f089c11281d7295e0762a64c5db2989531e2f081d8a98b1a5c8a354c384920a12a60c4f709f2074c062806083af16540eb8024a97f014c0278284a68708949a154b38ace52cca5694b30ace2c0c609c37d182552f62ed94bb80a60762953c551102134ce09292a69a5352ec6998cf103be34a2a5dd4bb03ba078c67554bb99da07a4692463d8c2618f2a5cc44521711da601b8090854f1da415354b787ca1292a5ac50d190d52ce2b394b186ee0dd41b88b00a74f14fc29e8567274e0e52a57c0190b4952862b394a10ace0dc41be8adca95b0dfc1bd8b0ea93f012ca4f4099813206820e2c04b038952462b28567013a5242a55c619034152460789490a95319c4a53c5cd0bf15296026949ea9470b1438854a196ee0ddc56d549f8ba2070aa4ec66728f9526e04e80dca93315c42b9852709aa11229b5c50526d5525e8d28708a92b070ca49c5f90fbe1d92a48c04f01b944e689c81a0a91f14842be548d9e36407c0f58fb4a91700ac84a4f0b8b82092c3254e13881a4412705ce0b1c260bac7854e0b85ce0b94705548987164862a43c0bb08ee4ab40c5548587ae11bc22454838a420572a40c0db16b551fe15c83aca8fb186c3214be388da2f8a40ac087102a056c2ff84fd07a6106a6fac5071be951ee286846f0ad951e62868572a8ef11d432894750e0a135c270856d2586111aa3ac83d107e1f048e7844709aa15b2a39c651225e1b74998411d8a3a020c08e815aa8e3046c2b0851d099e13442e180af01520f44043934702b551be01d85b9081e0f42a2aced31cea19dc7664f5b8daa508278bc11b099d368e78b8da303be3d6a7c8c80f0fd13df61f286049afb35f40f581e503de35aa6becf7d03da07846be4f7da8aa35ba77acef51f223c8c1198fbc9deb3df411a823f1de93df678182391ef951b65da8ba128ce2ec2943cd631c8a077c71950eb8e8e4a1c8758c10a8d7041c171546981e603fc22e54678a1e12049e55465a09a3e8c11c8f3ca8c71a148a34f2d932e17bc4b34eff9dfe518c79682431e3d518e11f824120613bfe77f8fc9048a3edaa30c5c103713e6619e8f98a8bf0ab412b545d807e06d2a2dc09b066151669e486eea8af0acc1da545583ce3b7a949c50f0be24a4c2b7545398fe0b4462654518aba14642be544f8896149c2b6544d89e20e2c854544b8aa615b2a24c553090215b2a23c0d701a20092a22c0e11bc5510e288848900da15cc8f492f8800f001c1e35441834e069410b543f8bd23fd2a1ec043008e133aa1dc561099950e609486d90a1e0dfc9ddd3bb235346a42b754378fc2497a0d1c19f03460beaa1ac10d2867158492d54318a2e0512a17c3c107fd50b60cc854909fa118aa15c839285345fc37c53c5884e194421f92af0e0947f6a0c93c5215205b40cb811f026e47f2a13c6c70b86133aa12c5390a760d4aa11c22304ad508637592230e0950462178024a807438c95e54018a3610829f4c03d0082133a05ed41901794c961a993250699108e86992bc817b02f4a0c8199032e04dc21140bf817e031401253c58ac242a4a0c816d09e204dc0cb84cf013a0104012539b807e4fa29c2c48527090fae24483ea8f4710fc22084290f460f1a965c0cb020602bc965538f8fbe1d6a969ce651cd20cf4726518582f2065a7fac4f109fa107a6ffc5ad212a44cc0e147f582221fd26fcc08928051dfe3bf8df905d20b9c715477f9bfe39f41758e2682270dac9e7409b8652044c04d83ed26ee1dfa04dc09b06464e6c6248ff5230a31ec1af82d127ba506416e8e7ca30b05b44c7899124b642cc1c293d10a7204dc1a8819706a60b7c66a80a50b16166401280b51816192c1b4863b1d493fd604d83230652044c9f68c490efe)) (q (ReplayFast.packedGroup 6 0x288e903929906d6312c49089230aa6143c36a939308f6120c61a89fb12d34ce48e543db875e0f6cac58ca49023143c1b594e487b70f6c8bb881124921b64287816d27921bac41091cf289611ec241896912d6500c51153c98a1e154c9e44811ab3a49242878553240e311c61a811f08f615b43f2917f240e248c49091bd10223072aced2492b3a143c2a994130ac24f265668cbf24be11ec9e4559da40e311c9aec561282549262878553219e481c9249371156d492625f850f0aa656721edc3db22ef2b449038c4b24be205c40c91a522fe156c388924f0df20dac31d83b3055a3032408c385020b05b408290a887b7143c2a9920707b62044a09810d24921b64375881910421de48e7944b090605b4a7d803d021a2184431917714120e148598105832e02740825249a40e2a348e9c50f0ade1f9c3f091e72321204628785370ac22b34623925f1042473ca2590a108d228ec8e98cda87b712fc90385ed28b63a621d7d249075e329428785531652567c615813107b6322c23d90cf0ada32843f38f170ac2147408d88ed078243549ae815f0bea0c9c5c743db8aa6148c9258ca11e2e54842e186d50a1e25644ab856f10221f8c3f38c5b234a1f840b987050dce465c32785e90dc60f6c3a155a38fc248d2acfc6d9075e3294287855326e549261d78aab075e32949249570875f567c1d755a189064bb2acfc7112816566e08d959aab3b311c8678c34ab373c5c2b0851d2a4253ac91780410b8623b436395250b42434aaccc035075a0c7c07d81f700a6024221ad17f219a156c28484c1086a54c21d7c55b075e29645a893758a2e4dd2acbc3d92576030441355958b8a1b1a1d7c55b2b162b4428b930918961c4436a93cf1eb64a94415836b0c9e0da463e8c0d055a088c1d79593869a0c04141559188be118c1ec84aeab1f20a41be958da34a493aac5c55b0a1e4dd297ac63b0df51f662ad850f0ade12c497a87e522fe1f8c2ad816b0fb210d621a86f8ab1345fcac3c55b2b0b18ec37c5583a4da1b1c16b8350ab034414269557f810e148ca9287b0aafb1194a9b557b986a14c463255798daa4f62abbc47b144555d628e9520a8ff0e1ca3f52df86464b7aab9c3dd2a6d55c62a9918eaadf0c8c1639208aadb49ecab5d1e9231d55a608d88ed21aa056a18dc31b0dd1559e1ab9256aacb0a5c1d05563824a2d8aab0c365073a1e5caafd17f23594b06a8684e52581460628f8491230155763ff82950e8d4c6e21380bb030e4c6c2245281a5021bba14ec29d052e1d1aaa9c35b15122d9c1d1554f8daa554c8d2954eaab70d8c14a83a2aab30ddc8c65557824e0514988873aa2af05ac1b79156a583155c9605555822e047c01255538a2e205c37555518daa0ddc1d088350f29553e1bb924ea53f0dc494f9506aa9b145c3774d338a2e34caaa5c6d50ab618ccaa4c6e727e30c6c37c53b5884e0f5ca8c53ad835202840124ff3892e197c2bd84ed08c13fb69da81829eff3c149418f7e9f2f05cc9d64f938b2e06a42ce93f09f0b3e147cb8ff3067a40c27c2cfed1f260ce47c24fed867e0cec7f65547845e16240de5545877a12e428046cf8a121b3a9a3c4f1268d12961f084a4aa8703140e994fcaa8316242c8860aaa7f04ac085553d89d213d40ae535389de4d4aa9dc1d703b154e636a9522a9fb0f7403054e3810e53f4a7155378842106c2dc83d29ff3013c01a80909f433e847fc833d208954d628486ea94671214240846b14650d0641c878b068154ce2be857b093a1c4aa98c4b10aae1f5a9ebc5130ab60f0c3d6c7ad07ed4ae628493d70dd6043440c815b219a13f495c46e98dd2135c378552f8daa156c1b2916c8e17194438592212785448e2ab8509224554b6618853118c1448e2f783c30d9f1b3c37848998db2448c44c552b826202141938160a87f142426086f1078250faa94c50914e5549e06990c6aa4b04bc03f815a845708ac11180b6aa47144ca875521823643faa8bc37106b6545a9ffc197033214ec9ff551f8daa0ddc8b6551d8ab6143c2b687e529f345fca7c4a5388f6293c232848108d2296452980cd2a37197c86155198daa19445df435986b20a5c1cd55178daa155c8b655158a3e12442bd55138c6618ec57e551186ca4a92a87c55b0786380aa86c51702224f5a874d4d507821bc487483f6a7ab12642bd84ed09e211742a481929a53155c9ea4105826e04140124ceb99d634a2544c55b15114c7e285931eaa17145c93a53038a2e4c0a97dc50d25f5535e28b929ca297145c8a5530182524c020ebc1a703ad52b61ba94ac9e171884785528384664a0a9f6c3ed27d94bd628292f4a5f3145c94546b78a2e4be225ac4b50d6d518e2af94d6a5ff1754a314ab38a2e2aca0d7c50b25fd06760ce81aeaa1304b485954d58a325352a83c371249d541619281312905540e3288708a8231d3c0c5480f88c2117c1f094108d07481424387e9101e1a0a893c4b7224d4a9636a92a4a44b04b40b091b7244953a61dd859f0b1a1584a74550186b62a22746ce8d0732399a90cc16d243153ee0b69488a9db0eec1de85950b1a146ca76548d87763c5c2cf858d0d9a523416194faa91b0eec78b859f0b1a1b34a4682c729f753eca7fc383075952361dd8f1729fa16342cd864b0b3e1b34a4682cb29ee4092a46c58d0b36192ca46874711a6) (q (ReplayFast.packedGroup 6 0x158c28c9451229e478ca6a85c306260eac1d3818327d24c9ca8a840129d212dc91c86c70b2616842cc86b921a6199404a850100ba0a22189c51923c653542e1914f29d250cc2b18561096e48e4189818327d24c9c206840108165782957c55b158e4324957924ea56f156c22092b70df157860b880b702de170c91c86c721fa168435c90d30a02017496895e1049e1dfaaf1d4e51539578610c87250f4229ac4098b808627170caea86c686230c4c188850089d70e5c0c285850c66565c91c84eb1dad577ea15924eabaf094c32444eb8ac212dcaea95d70c861b1c30f861d21fe2d5c26984eb220a15348798ffcabbb0b843bf55db83920a02aecc6bd2b29575e2de85bf09a557562c585990c85574e15683acaba3574428c91e329aa4bdc2e180af07a1574691c80b30c920e5c0c285850c66565c76b55a186be2a6aacbd2390e214e863248e94a4730e5c0c286670e4e45de3878b45a8a2502a562c5090a2632f2529c37f13b31424a0d488d82ba140c9524889835a3c6a393c3af13b21614393850f0aa604344448a530daa22344ce84832795294e28785531496294c4ce84832b41294e2878553237a20c48e78a532895223636a93b10daa143c8808f5b0dd60da43278821239e512c232847b08d222340598af8911b05cc0598af315ee227c44e90c3018e4af2444c10d0aa6474a393ca570e4e1b6417985170ab620ac92f8b19102e20640b991a522fe493cac3836b2b162bea393cb0914ae2224086888d138a1b542ad85172a1a572c3758f5b169618bc31d8afb058a20848a488170f76045c08f864f070205cc28b88b9116a043490480ad064655544138ae700d6051c2718ac50e4e2ccc91c8b45084e45dc22452398aca0f84893849326be0c142a383508e4f17d43934ac5917222d4232846d08fe1abc5a28b330bf615941ec935f085a17fc89386e10b492236ab78ae705e202cc57d488994ae043458c855b0a2e20ac8de84e52741161656292390b0918c6234944a8b0b2b144ec83af02521b64179855b2ba22224446959706fe466441c883b22fe1f843c293cf2b0e1ba417c82fd0df2144c53e82d30b9e18e431882c50b0a1fdc2fc81db03ca0cc41c18facaba30434ae7c1292b9b1b645af558b84464c92562d58b1589572e9f886eaab8b028405b42f186d2561c0d6882f0ef60bc2562c9d9075e571454595c91536572c1c089af0daa043415d95cd27b22b2c08f8ac50456564a562c6d50c9e197c7ad8ac509aa109c2368bbeab9b0aec90455cb8daa0434ae48a9b02e60e04ab78a6927b22b2c08f80b314fa06d431d8369035a3c9479485bd2b0557262ad94e4ab8b57144ec55c78b8a447a5efc51717bd5716092810d2b6b1b545af541f8a2e506e36a93cea82f0d7ca0f4bdfa37a20c48a4927a93b30ebcac589d92836295c2ad9417024e145c36c93cf24be4a94a10836b102e20841b4864f0f02452457d82bb2862088c1738bdf0505505e58c85170db2505aa0dc9d92b16506cada55c38ac256065ab9580ab8316f4362541ba612156c0b986d906fe46649e788390a060fb48bf856121fe133c37c85c30c7649b4a0d55bf8bda40aa3c6c6d90f1956f67ca8f81047e3be2addc74b23ce542aadcc3e108c556d698495978a622a6a4ecd58b13b2565aacfc5610a99565e52b922916321b54a869433169550761118286a453145c2ad959e93b3562c4ec92291515500e16583aca453156c1d794e5153648a428983ed28062ad2914d4e515360e04445888f254a3d6c1b4864f14fa0aec111834d05060a1c16a81d3013a50724ecd58b075e56d491489d8a27f12dc28d8b5722864e54acb913ea45302cc2ad851724525394952941f86d22f5a914c0b30ab6145ca1986d5254a5434a0f513b9c0e38e41758ea893b344ec4ec81250a2e1b544098c63140e01b491449d9870244ec2ad81250a2e1b5415d95b914424aa47ad92a513b2193c1b481c92b5e27b2adcc2bb0daa0e042ad81250a2e3d6c95286eb0c9e0da441091490292542c0368b9917de0724ad7c223050548a69148148a84f15848e3d42721fd44ee8e38813024a145c9608c7716ae450c1e486c72b5e1af436a93cf16fe0dac191913aa38f500c36a81250a2e1bac41091492b72542c8e355b9aa1a28e28e3c6d50a2e4b045d886030dd64b7c4108063238d500e5ab91430792500aadac55b0a2e56d40598bc906d24a92adac1250a2e27e4ada8c332b6f01b44068148ab6b4b046228b5722860f2493686c70d7a049428b95b525b2306aadac1732b670d44089c6d502251b3e2fa855707861b3aad8c6d5255156be28b8a07101a542aad6c65f08c156ae06c8024a473143c2a99238937f01ac4df55a984ae02daad3d2470ad956960e48282ab4346242b653cda79a46f2acfc6d510554f3641884692799565e37085a12b2d5676ac68828aa3710d441c924ea9cb563c8de540382e60e04ac153d38926546a9e4c1a904ad4d0e31f85a4a20713bc8815177817245da99cc37d249d49261c383aca2ef0a249a1828699170d849e94c35890611a45184a238c765472408c2bb07650f6e31d843e875f0ebc1ed8a2312ae32944ac8811021a046c99c8ca12b42285a408c5532532204423d84831916472c50b4a2394461b64a84929906d630d463e939d09b24f3a61aca2325320dac36c850f279d) (ReplayFast.packedGroup 6 0x3cfe79f95cb0d3a20545625417ac2e002c44685ed064a5784afb443582d610d2446c7112c2e17b4005888d0706500c1d682c50d3e505c08690250daa18ec9ec8c06a82f0eb40ac95d12bc92236b0b85ed111a0dac809d01313b231da809c35f20152236b0b85ed075a0b14a0b855b0016404c446810d2b9231dc2849406911b04c42ad888ca5c704c497181150392586618f83190dc20b82971c13126a64b8a809d5e12025585eacd800aac2b046c78b832902b2022c01d88ec876f026c15f83b69a6717c46995337808e4cdab09c37f1dfd58461e783cd220a00ec2dc821aac1f01b46b4560d8daa0df494a560b8086447ab04c5f100d634cab03c4150c190b8e0b782e2ac0b16242c586f6ac07041c17056019e3a3e3411c900cabff40a488294f2abfb1ae436385870dc923a628c91e311d25352afdc40d21aa0f42afcd0251f6a19dc80f54ff857253faafbc3a71d6957be1ee9126abd708fc7a0444185ca3c6a21ec43d0a4e1102af0c37d06fe306a70ece1d05d63cbaae7c1cb05094e86115834ca5d30df41bf8c18a29701ac2f8914aa5a317c45cb4ffb8e220eda125cffb0b7e153437a8642812b102c974400b812a002c319855b04964b4408695290df220bc36a87e12b961ba428b85f114cd4b4604d92b78bda3a6291cc50909891ea615983b68eb3026c3ac44538b6a1c9ca62424b812a002c319824b28a21ea41d583a7256e4e8476a8331229e1464a748117023e158425b95c708a648e4059822b04ad48e623286330ab61be4418882f0f721f8421f86e9084e17bc2f892392b8a02dc1a6809d06020a0291cd2f709322e52229d5c72bce158c91c92d1015a095c0d4817f004a074c2a6843108a6114414453a180164adc31993a11da9565e229854ca7431ea4191800b28a20e9c8a78117023e12dc89b93a12b2e4f04319855b0daa577c1be837f2b96145c5415597a5a257141a653a18166045c191913728a20e9c1d5851929d2453c08f84b720524b440b9834d06a206a407e926d084616dcafc52d1abce48e4af752b78ac2158c25b92b68f531ea425b85610ac6002c95bc6672bba53cc2df8ffb0c861874957c17f0a9944869db80b69ff716fc30f864297bf1714124926d06a91ea6968800a8eb30acc1d6424b812a045c08f84bf001618cc333855b0f52565c125833117be05cc1c087592122575c1d947598cce435caee95c72b0641d48298f410b6e42242f785f10eb12f7e3338bdf0cce4244aea82e122423ff25efd5dd2b8e1d848298ffb05ca3d02125c117021a0c8c5ef92af02e6092c1b595de84974c9495b90910c92575412582df1ff94adeaee913720a63fec1a882e524da17147a052af9836573c54d4bdf864614c45ef8a8a8f533a6404a800b0cce18cc9574759806616cc1e387a90eb20da40ce52afabba3a52535c5b725de181a393c5910c85002e5358edd274257f4957800b072e061439392b70abe04341d395e102e63fb401e8107278202da9d0c397030a1c9c97b95fd255e4adc04d810d016657dc9d055e39ad25116a228e78ab6b1c3c16283b6a56f29ac1cb81850e4e1c3c76e52af94d60e5c0c287270abe0434a28914f29e61c3c23283c12bfa0eacaf195e12b6a4adcaf58323255d57ae3929422a56f18bc95b55e3872e0614393945114d653cc1e0914f08ca1c3caf18a7f0c764adaaf1c397030a1c9c8a78a6b29e61464afe94510e1e0e9caf18173023e12dc2b1810d2bd657141a6932506060c141918501080257daaf5c397030a1c9c53594f32bfa201c08f92f707a2163c2dc95faabc7156caf185172bd54abe546837f28364abc2899515156d57f674c8a6b94d617b2af9c2ad2491546e2ad95f30c762f640b5951aabe754a463c837d2bbd4e865668a7f0c7654a2535d0d7072e0614393810d022e1464a2894e90e1e57749d083ab074e57cc0b98a6b015a56d444895552bfe57f419855ff864644dc546835106fe49b4a0d85b70a262adc1ee8081083d57f6ac185c5284529ae1cb81850e4e4e84af981732bce51441d383ab0e1e453c08f84b7021a40a4af7926d0b1e16dcafd80b72b8a004c1a6932506020c8c04686d50f4248b453555fb872e0614393851928a20eac38794e9229e047c08692f701fa108cafc95f714fe0bc453555f7824a57daafcc1cb042d57de28b855b0daa1bacae588210c7645245f887472beb01c40a355f3872e061439394510e1e0434af055ef8abe158c0bf909d0a9a02dc24c8430abcf16242cc86c6a7430e5c0c28727229e1194a28870f021a4e84af095b5072e0614393855f016626c4af38a8d06fe4664a0d883d09aa144c3e08ab72a2a2b1c21380bb0891579e1569208abc3156cada95e2abbb575489853a1872e061439394510e1e04349d0863b14fe56d609295b4a4731aec37b858924d90256af395e1012a157c0c1816f0c66496c91c95ef2bba3b52af8c04f01195776aea82552bb957be91c86492bdb18cc76a4095abce02542af925b2472156caf186d52b92543463c55eb8ab657a431d94e517b157a636a95caaa370df4a8d8c08a0471b54a87425184a219227d9cfb3203a19c481155e7872e06142c28633012a48e42f68ed50bda192412a913aabcb509492d4f3f836a387e70f905105d63cfaaf0c0950bd9574601a84eb848e5712189c04107a502562b095d109d6))))) (q (q (q (ReplayFast.packedGroup 6 0x439603385132a3d200e36a88028dcf1cf42ad92f715421b9c55586330bde4392a73c42708fa20c43dc843ea1cb4bdc55085130daa5522373c73d25ee2a84289855b0946439436a8aa7078613043e390cd0f96469440c882f0e0a1b9c37c95850c9e17a42fa862f00ce1abc1558a60a8cf0c0c28052f58a32478a977c51f07b2124420d473daaf61cf2896c3bd2259233e14b836307451cf639e88cea5830d9c97a473d8e7a27fe2f683651d511cf68f2810d024a50c439e917f0ab646b2467c9ff2582233c97b855f25dd4eb6a9b804108354bbe333851f0e2615e49d6846509224bbca33480d8a2e2032977c0bb29cd4b0646789ff2582049497b8a130daa32842ad85170dd63d6cae588210c9e18bcabc914925de542c5c549ff919e56dc4ff53a1871a4e82adbc1250daa56dc0868b5eab6f4e5497b817329aa2d5c1e4926d0d8e1af41158354a3cb157c47448cf919e479428b855b0c6656dc96095d4ab6f28342f7954aa3cb199c38990e5016617b48f248cf93fe145cae8955900ce233c96081250a2e57a4adb8c86abd3157c36a922d021a23a2aeac1250a2e157caea8149286201b40868c8711d314649f488e8abab50a439e48cf90a2214c5068a170ab6506c36a8f5b06d60dfca8795cb0c9e27d4509862f04460ac47cb8257050602b446781d32aa957460599578aaf7147ca99c55f2a6555e603395598daa145c37595891031547e2ad863b2bd1546e36a9558a9cf19449e187c1107a4c2a9bdc49107b2147c9bd9180a8cf4b0464c53ada582284a7f9c0cd1fe54c6e0568826a3bf156c28b951093ff553c4ff50f58cbe1aba833d0f501d5136e21380bb08da4c6c0c384db0fae1d22811cc57204631424ffd1df024a145c960906721ca4ba431786332b9227fc36a94210dd6193c41091490292542c0368b7718a2316c977c2b1093a180c35752e98ab6145caf4527f8222501a924c2331e55477e033863b0ab6477c28c806706d21bfc4189149024a145c0a2810d29aa478caf385c30c963a928efd067022254a2872d451229e128c3895067ab92315a645c55b191541868ef87969c17382c0124fe9815202bc4134315862a4184545800b1fd22aa2830c3152a9e41827f4c3731fd1418628b800b0f1a30a218ac00b062a2aa47fac55b06ca547a18ad54f06293fa62ad9560862b145c18a83af0ab618ccaf44315862a193278dc38d05110c5e15e8289018a02bc01243158a2e506c005836b0ab6145c38a86d51eb64a94ae5950d0c9e0da43178c9f00ce088c25b853f05620d3414195930d5a1ac418b81c903aa0c5481585b7080a182a70fc1c9056a0a0270bc4952185382e41381cf00f2031c1f08060972f1ba493f867c8c9b002c32648d78b1e168436348cfab861714936464d8c9a0d942ad951f0c99223601f95c68f23161c977464dab9231622eed00b05d63c6a229ce0b1e223fa41748e1683ef1e448de41018b1a167c3634055a9d24fa4869400b801622349d4870f0abe04048338329074e566c02a817324b64c94086811903ee439411541f7972e1b5430685ed27b2575465f8c470bea519a02ad3a920ce566c2f683a7065204043878055021a539cabc81f708a657dc97485f120c101569d4906707560ca408085210e1e46d40b782dd119e0154a9285dd2ba25514869803f0efd17762909525236a05c40b7854b0a8a4ea4387864d006a01042ee464d8abe158c9249313004a4eb42c781a52af517767fa815a80ab4ea438781012b36235c2f68055016a00fc3248e1e80ab4ea408090672b3617b48da816f05ba1c3c19488d7119e157c290857b0952152c2a485450756158c92493130c9a05440488ff900aa118c28085dd2a361b942c5911f1c3f18cc70f464da36a05c40b7852102b604bc9a3864d275a163cabdc59d0c86095a46bc6d52af6548cb0b48cfa752419c8da81712b360eac194870f0abe14842bd92f7016603f4057860d036a056c9249347034e1e8436a88cf2a46235aaead3b1176556662f281d8aa8b16342ca8606aa37575437287278b0e1c9a326c1a5223e163432654e78daa586aa2fd3ad21a6163c0d2859d0c86517a924c58d223e1dfa833d59b256d3e4e2ca859f0dca55123b4c1a71f25188e2cf859b077e539a107c58d0b2a18120fbd2e90c66419a080d3a90e1e157c290857b0ac60c940988b5d2a0a05842f6811903ee05cc1c092090202575c275834d06a6150c10787692a2a101c28086e3062e188c27582ad21be0a2a3b4c1010ed2004c15680b6841f0e04192920909d60d340d5817306a62d740989397057e080410793552b3202dc2e486e3003e43620fbd50502320454086832516ba17b4098852102c2157c2bd93a90e1e07dc92483a9020258640298091082a0ab4b0e951aa4930c94924561dac3a14243198a72ac3b57dc2f8901eac374f64b0bd5c918f107de29093a92a0a0454098832502c249241d481f72c3157deae48b7c972f17b43068ecf0bde17c48fc8b9698c3572463055d18b1e165c30354178a124cba446d6170bda223476e4f3f88c61a4422e488d8e22505c0b99617001622341d3832506521b5479f810d264a4ec45d882f10446301a79fd417111a0e9c92d85391f2e22341d3800b282e57940d486d52c2e17b41948f3f2b8a00fc89d4f3f8ab602bc79f863b1206301ca91957f17dd) (ReplayFast.packedGroup 6 0x317c2988c2e8107155428790cf0fb230540598bcf2b0e20c43e791f5021a056499d808316f206d44444c15864a30542989235103245fc0599587179d31863fa855501823184acd92a529ca31a2acdc3252b3650a661d853118d131863fa85550a1e0304a1492a518c215b43f187e5234a45fc8de958717aa54b61619251a4a20eb2630c47b18c150a62aa850f064a566ca96847b26eb15b496687e50db245fc8de8c18a57b1b549664815894202bc40a481d944612041d747f591d202cc40e80668c9b1b640949235259a380c1f3c81707ce1f4a18dc5f506350c5e36c92cc818323a406082f9157e23a406082f90a2e0c5c66885590fe90c5e06088e905f219340b9897912ee50cc08b92bd01662fe41b4831719ae1924a144317802625e44bb85172612506c7ad8c3d06d6193c0e983168b0b0be464940c191d24dd4060858501661924b0e8ac114ee0da4a14c6350e22414a89fd4290fc9161605985849c17493c8b491f48b0b0614333858514ee207636a8369103903069ba88e9018120d641882f1a39e539a060c835154604340608aa723ea1f2c41795872c350306086887d10f6155428780af022e02cc0339587106220bc8e787e10ada48d4232847b08d22a145508aa507b2030470582f114c120d643e85550a1e02cc0338aa306d2561c418882f239e1f3c3f0856d08ca120423d8469075e2a845529235150a44fc2f68aa7106a0f046fc833520151936b1196270c9a2afab13d6230c9a1554a728a94ac474dd43269622ac4b14c448f56238a2e31ac1be941aac43049485f8186a6eb15549ba55c98a2e46fa3a7c3690e9d49fe2ac927e8c9b572432688e92c3b0614b0e8584ac3f0dac1d6561d8a1e156c240856d0fca45fc9ad55c991d25874ae48a90ac3b193447495710fca5624b0dc0b300cd47b62aa91ecabef1b54afb5619987a501466855f79c064b34ae5c4372b9555b62aa956cab67013c012535b8ab64d6a9a4c5132691558629b90c0a0cf419c0c5555d8b1a0092aa4cc3b0fa231a23ffc7ff2aba0a744ed535182d64d42a99c367052a0e7aa90d09d0861546e08693b08e9f18d437d41898e9e0622a87ca9708ce2a4a9a7c467269d476e3f191db069d539e287932ea85f17d4374471d8e3a0a02a10c38d065d48e637485590a26206440f90cd21ce48e4942810d00c6056a3eace0307ce1f52a08c5311529502e306901ea79f4f3c65885f517494f3e2f885ef17254f2e15080bb28214d8e24f914ea65f15542b752d18aaa4b3628793caa49b493441151e38222231284dc365073a1e643f092111feb5584294915891d30d94a8d47858bde5522208c7151db90c5636c953480170c543c2800b0236157c474852102363c5c2af857b23c6170cafd83bb096e4e54290815b025e157c2b1909a8017002c7fa8411062a1e14290855f0af6156c966849f0932128c0598c8719323284033863329ce561a966cff50822002c50983150f0a14842af857b27524aec6438713092e326436a9362a5771484a99509ba4da1b1c2d090d321364d1a952cf1711da046c01d8158a51b17bc96850238e264ea2609c51328352d861bf8c1288231b5418a8b610f0a14842af857b2752002c38985570a1212fc2af849d0dd62064415841120453d0e1e1883496c314245b04e0f8aae2f962849510882305cc28490cd2342104241ac5090aae13023e3c8350f8d2f7e1c681c9056e0a223c2cff505f11bc637192cc8d9f0924ae242f980161bc4614853118b205cc09486d9062a1b3c291855b0e2a0dfc8cc93cf2bbe20e441d85090c7645fc3c28c9f00ce1bf417c811b2a420b3c17382e517be383a378c00b0de2327c28485ed2b9231642ad87150daa40ac997941b28424a94175836b0c9e0da47a18067049e0924ac946f18016502c36783150a4604c4ae48c59096e3c5ca9085c324da1b1c35e86b92576326c05d846d084e05ccad984d508921ef4ac495d500cd1b3ea05800b1912144c18a86cf171a4a3461486d92a1e2f9464f46cf88fe144c03785f50d9e1bc464f881f1e2e439ca17528d8016502c644847f0a26156c18a83272bee327c2f683c309824a343e585ef105e3294ac380670582584438a9076abef158428e811b11da4354afb56178b7e0f32946c513251957de098832702bd57a678b83bb28e145561ec84952a6d0d668aa8358abab0e347cb51c58ab64712a05cff52815574678b85610a3a5484a7585c30d8e1684a38540b80161c5418a895312aa2854a38940a96c30ddca0d4425884a1f5a18ac00b16c20c52adbc51f092215e2ad2c2570c5e10fa9b1c51326c54a3626087cd219a439c40c928cab0b17c4374462b8c5610c2abcc2a10745552e23690c889b702ec213855b02d60dbc0c584db0e92137c3eb55498fc2144c378551f8a262f862ad951096d30dbc5b44b619fea1cf42ad86e7134e2d8455584850c66547c55280bb17c1547e2af8b612a3e147c24887130af1547e39e8b6115562a84872c5ef0a26552a5b0d0730e7a1b9cae48a91134e156c550851308fe1b5487282230562547c55383c309821f1c3e690cd234a439c40c924f23321c145b0836b150a193cad28a60aa3f1cf437389a70daa2a84289887b10fa4794a8f8aa526c7278c9b187beaa3f045c08f84970cbe203c06c80d32aa9439639e90e51541278e23f842713c5)) (q (ReplayFast.packedGroup 6 0x586e289926ea95f069ca5743e98a2a0fa291ec5172479464628b9190884702bc21153058a0e4c128cfc3e7233d54062ad9500a65b138438643d5853e17cc07683fd01720f54270932d08c544fe2aa913ea9c305ac8d290f129c158668c787e5219a06baae8c651292d030e26c80c2889714a42b840c38176030c225557fa62255faa27c477289d572e862818cab570ddc3ca91dd234a4312acdc36523151a0e2f98682aa3b0da4a8e557f8fc615c2abec023002204820a1d1e90285550e4ee806d173954b639d91e721e21f9ca965537a39e457ca96d18f0a524a829ddc511024a0dfc36e93baaa3b18d437f54e58a2255b29acd359107d513e3dd90f101764b160c6818b09c64b12a1fc125031950be288932ea853143c9f75245871a49148cb51db824a143c36a958d23b51b3e01f86cea847143c93d541d89e20c82a05c55523594de625c9378a6eb04948ab53738aaa1bfa9b2c48d0ae54d5e506847719092846244846f14214d262c6859f0d954b6e16a953ea57315549979295a1961bfa946c6d52517143c2aa93728833180c20c5027a01a409c11e8f8ca4ef0434a134b718a1e2dc496d87e681a7034cad5526b848a3c72922c1d5051148e62fc83c50f4a1fe25f3c0bb17cd1e8e319843d07721e8a5f3cbe709c61132901c5730fca45fc8fac5552379459e2d290d92405061e0c38be70a521eec3f1909ea2b71d3487887c10fc6513a376c1110dd945562fd841ca25b0b5408550eba6d6456ca1750e9a58651ea6dfcdbf1e6e077c7b749cb856a272a867c2af2845421e2fa86eea03f058c0c750158ada3fee8ad95849e5b0cf472d4f1b8be24a2a69ec0b925c931c62a8811123a508860b9822098c308ec7294c1988d23b2260ace3b03ba392a5dbc1c91e35073e0e7806096f31c647554b71890e15ca5b7c219042618040de4a2389da1172263c4c724f614a4ab549818f261d92499c00b174523163278899871a507240ed3650f39205636a92948feb010c0da47f384460a023eac50911311a067c886808e03002c55746e78ce63a4236fc1e3293d0a7614e828f176d193603d813b2a850f9e0d581a906990c6e02195c6818303343f94083810623a406083e706362a8c648850925ee320c2c28c950bde19343808c228c9b32542f7852102621f6c2908465093248e464745858a42128c3ed43e78182020c474914f08ca127c2518499063632545518c83191e17bc28983d7023643a218dc0c10ad2002a18bc28705e301640ec41138b7e16f426640c38f861d440c3408391d2020c18b80c10226126424f846511d2020c178831b0a2e049439e8c83191e17bc1eb90e9021a030c0a24317a2ce0c5a18dc00b19290c5e0058c9085f3043446242f18182128c089c8e90182453c092811322fa3242089c13d0dcd020e2b48082818f07b471d40c1818e23a404182f9018225dc08995e905e24d5c922810d02625862178c9772bd225e41929619021a55fa089c0c711d2020c17c80c1195e0bc495285ed0226335c2f78ffb058e502a089ccaf0a26044a178c0c711d2020c17c80c1064a0ca461e8ba30dbe4d22063c8e90b0a020e0608083018e021c36a87d4818f030404180870a4657443fa855511d2031c4ba89732afe046418d924509fa04c4a9b8c3b08ca0c5a063d5d10aaa4af4043852308ca120423483af102a046408a80a92a6e45544c0912c8107030404195d10bda1fd42aa850f11d2031c1f382f1103a193461789330ada4bb43f3810d0fc24ceca178b6e8c9b1934805836901662faa499c50f185e121c61f81138226500a40ec3812ade500c30693cf203d0bc6192832905e20ca43268b9301662fac0578369035a06d479442f1985e2dbca1782f110410f9eae885ed0aaa143c8678933103a0f9c2b68a230fce1f840599235178120761c0956f2412500c161881d075e183487586490c66421a499c5550a1e433c19283e714464b3436c80b317810f9e2aa850f0daa572c70140c78182020cae887f526aa17b42aa850f018e32b418d893318761b640949235259a34f41f39014926732b42aa83812ade4824a01828d0586334c9e786830c6a2fda18dc50f064a1e3461d40c78182020cae885ed0fea155428788e9063624cc063856d0fc61f943f391a522fe1f84ac392352a5a2f1a499c3812ade4824a0182c3075e18343248633251a421a18dc5550a1e0c9419480c70ada4b343f386d90fc230c4a178b70818f143c23d878d1861020e3fa80c111d2020c29180872ba2031c18d893326ae4914086811909fa55f497649338a46155428783250faa1b6460b835f237a501c418882f021a1f3c3f0943f02b51f5629185550a1e4ec470192cd021a0f04232926a8637031c2aa831b25da54740868633102a0eba18dc0870a46119436a92b8818f0c6c19280c728510c6e04385230aaa143c9ab9245023213f4098953708ca4dd2063c55529ca0ca4a718325010e148c4998c190db23cb496683af08d20b2c93b8c71018e1ec2041c7f50aaa030463084bf0bda020c18d8b790fa9193625885550a1e19325bcc55529ca15542878b790ada4bb43f3810d0fc24ceca178b7a96f3121c63682cb1113143c3ecd61f28351f56a728c5e8637155419283290fb20c6c60b87d5062d0c6e29891bd06362dba3eac4b10aaa143c60b8b7b0db204a42fa87d48fb3) (q (ReplayFast.packedGroup 6 0x5823f6c7ed0ad20e5c1d78c4e8fdb002c62743198356069c18c40058ba2186400245838eba1d9c87b85830fd936267cd83f31b114c162fa86d528b14a767268e690472389294dc5b50c8549561b39255249d022e04590d0a5074d2c1399418a4474a6c2b751fba72e48d4576515786b60d9c5ed50bf8252455a815c5570c663f2e9f895349f9317cc7674fc7825a064a7bcc66d0df53bc60869408945328a44f84d7d992a2ca40058ca88fff290c47489c685271ffc0338293171e0a644e7429385220a4c50b47f1937a002c50747ab9f8e3f2c3348fc88e5f1fc44a140738f561cbc0394c35825e20da51ec00b279d28eea90854c9473069c0d4828494631b54a9a4a2991d226da0c8c1912b2d287e290952a9427284c9fa92831ef1284e77e8f25046e3bc2502c06b0a1642fca6745dd8bba38624fbc47f07864c120e2c02b038a44cc84a49eb8ca211e494b8809089f1eec8d2844f23f5275e31d86331811270e2af89ad8306217601e81048a9f21742a7855f1471217642e8a390a9f28f4287854f140a488c50985ed13ae26b4a8489c3283640ac1bf832513ed275e2aa967e90bb21742a7948f140a05cc0c18fed007a041c9d0485d8a9e523c9f795be8a9f488c5098a050a9e54244e189eb13ee28f44eb8a3906fe21746098a1e93af28f428789eb13ee488c5098a050a9e54243c689c28a9f153c51e89eb13ee26b409395cc90bb488c509870f147628f44f589f70db2157ca8a8a311452216e2ad94f48a9f043450292231426217442d8173253a270c1c2819727a2065492d809d145213f409b85370a9e157ca128025147200fc01a826f04ee1c444eb825d0759275e51e89eb13ee1b649118a1301360eac4eb8d7d0f425164351845b18694a76502810d147a27ac4fb925b0abe50e451c49eb947a28149118a132d1a1e6c4e189eb24b6157c51c961d145127ae5029223142627ac3cd89c30136275cb4689ad021a4a724f5ca05244627ac509568d940a488c509832513d717b4b2589eb06d2402ab45c32524114a7651e85172446284cab6927b14721cac3878823253a28eab44c4810ae15a16387889490230e2c408567987160eb28f5d0cb289528168f589c3140a28f49fe8a3d001628a28f5d1eb2446481c509434186f60d028f5d1eb2cf2270c911966f142559e64fb8a050a6228f28f5c9f7135a049c50282d123d50d06168834125211b2628786c8a4470d94b3c89c32446461c51c5679a44628e42aa9679135a59fe288856f0fce1f848df8a3cacf34a641c8967f1409488e91196791385488eb429223143d5a16b42855f27565a1e1cb8712a44728f490589f72d0a28ec36c9223241d5a1651e920b13ee41cc50f85132d070dd4a0d568187220412b3fd567147920762aa8511103a42d2b13c6d92c4d59f629087daacf74a843f1567991d228f2b3bc50f242a541aad5c7952b564694383c4d70e0d59d61c79298ace704e4854567186c6599ab2cc3932cb10d661ac9290acdf0e2c94c566d825e01fc868566b8daa4632b34d0531e5608ec7ca566786ee5996a4b91d89d1b3a347455663870608ba04cc6170131598621b83f10789191e1188646891f19ac222848eac5713c41858e1485d30ba471c4f299c363a7419c833f1ca538267048e3a9cab58ac88f4e1b86720cf472a4e1580be076402e8500881f103cb2f4e0d9cd2077472047659c1a1d9470d82e51c2938367068f2905ce3c3a70dce1b0ecb0bac1748fee8c7b19ac31e41a18eca1db4002c1c3000a0682b2fc5b90c15597628a921ea77b1c3c9de478f87161e3ab2dc37f28e55906251870f0b0148963da964081ef04b40b0922501ee05d60ba8192acb304e406d81989abf12fc1e193551abd4c560889315035d112e24c844aabf755d478b85c30236158428e81592bf6453ab2bc39325313a2608d94328e1711ac3854e099c120ba474456559b6a0fcc81e5653803e004405b5651803a003c05b564f8b864c9ab26c6710cee423ab25c3832ba5592649c891f132e14c445c54598a1e5162b23c6d925a15036573940d15b55086a108e28ac8b007c00e80130845590e41891cf26d555760d2955d223d59061e1843a8ebf16ac0cf83c50f4a1d7ab14c5b30f4a58a2b1fce2b0466394ab1ec47728b50ff626c84e307f958ee037847f1ac158e6314822e88833fac220900aac6f345c68c854cac6b159c0b69378a67b143c2b952a18f76469499e416386ee1c240b192a096bb0c945ae56338abe1382b18c16d21be064ab17c6210c3a0d4ab16c0390375065e0b68196a843399c0f58e9287c717941f153d587065082998c019002e005400480d9017e129a17ec6dd05f9457e2a984830ae113860b6838527a2496c7f6811f0209113e27087048897032c9ea85370a76117427e8192831f16d4305418d8e0e20ec41f84e722be14b40c740c388ee587c3f1844b0185062e0c6818b09c613942979331089d58ae006800905be164c0ec562982220f1a85ac36d21694e663288ed2a4a70a849299398a2db501c26b916ca4b30d9492c56278a1e5032911d2232345588e0b5836f0315572e1bb91a521e2572ab0fc7bb21e22f9a8adc74d22b61f0426a844c818715c42b985270185516e2aa8570a7df516c19752db8a0a4fba0bdc17b25b52b162878ac49a53141c6944ff981e23fe2a92c5232a49) (ReplayFast.packedGroup 6 0x59f423288f917b227bc26d8c0291f323e44f094e11052540247cc2a123de47645e944d5836a59f4232855f2a2a4bdc2b48bc117d628a426a88f922f64d445e8800b17b523e647c8bf489ab4bdc5f58bc12cfa11942af951515ea2bdc57f84270ca227aca8c844f053e135440b91fb0e8d2fae2b48847108a2fac8e189b68de32fac4db41b582e6157c97b90732cfa14842b1943700ce496c74486490bda0464b299651016e571405181b507064c920dac32502624e5c1c090d1036a0d4c20684150a861bd42e486f122cd50de1cb92baa3df0ddc0c54beb93ce002c4f84bc18ad241cc6088bfb120a241c00591c315f923e62b488fb11f230148e1800b15ed28a609690dd2826046486f48f38192064a478cbf311e223cc47a85691452019c8e196ad15e528a65f988f50abe14842b48beb00162bcc096956923aa2fb4a8b8bce831719448bd80bb031523d62af88f500ce28a453a8bf30a2e15a45f5800b15e605b48f78bc10f36559c5e751ef824e47ba9a2c0db0fd528a69a288f514514f161358269032d28a697b86670c924f144f3863300ce28a48ff9436a78b4bdc2af9515278a019c15086670c9218cc73982cd03b650dc17981c91c8e3a5410681ff04163b2c71a8d650b9e16b40e25437865e3a529e2cbf500ce0a8432883652cce2bd4b32836b06ea42a409c8bc2a26744cc0cf534591ea41cc53f8bfb268a47fc57e873d18214d160338a7f0c4a3044a1b883b234523d6b579345240e4f145fe8bc314ee23dc47a812713864e745e853c5a68a157c83995150ab64f146088905120e1b5453f89c30a2e20ac5ec53c58ab6481c31995131796301436e93c4aa27156c36a951311f223ec53c89c30a2e20ac5e955138daa216a9a2d34515ea157c839855b2a2a2bfc57e951315ee50ac98c53458a3e5ac42af92f720e654542bd8bfd13ce2fec5fa846526895ac6b5a96b0a68b02ec98c917b107a1f049a256b58a3e15a42af92f720e6002ca8a857b13e230446028465017645ec4f5930115e20a3414f8bcb17b61d1cb59c32324115ac62b48a7700162a02b57ca7517e623c447996af15e6481c4e18bc1273e2f3ab57cbf30ad25ab60058bea8a5b14b427351f78a2a47da963c0bb08e60f5c09292c72cb92d96a1e8b64a2372bf457f85ef15e50f8e88d83e28f5b141c1e1846707ae1eb27d7c3c31d3d1e0e0948782898b156426243b5870e0ed27accfaf1eb2077478a522b9cf648ac745477d82221df40d744c58a0e1312b55ce2103d63912b54c1e91c415a9e25e84b70a8a3fb201bc03702415a9671296a385ca399293ac511024e49d2b50c38b23f91e0e168816b06be1e0a9afc49326bd5a462c9860aac6305b4b1889f7807a060a25ac55713ed0c2e185830d09695886035816b2c414dfea28809a840308049bf9690ad1b16e49934201a6fe0804b4b8e8ea6ff08049bf8237047a5a3431782312d1e3a7c73481ff21f55a7e280830d2b3158fe2e685f92c7e1fda039c049005a16bc1f8966101c601cab4ec51d09995a6e354871aa927079ca494203806a03ec86f4201a6fe08dc11e968d0c5e5a3c734969b03b6080410181f11ab63a8c72094938b9e0fcc01685af0ebe067c31b9492ad3718bcb46945d2d1d5a6611881b4a8bb08c4a2e56978462201a9bfc2312d1a4dfab4ac231007206d2a4ac05102a20232026c1e10b9e0134a4a569387ca4c9ab48ce2904763942b47ce231c6a08f47154b5780820f445ab83d2ad035a04b46c24518c15a0672e82391d4959fe1058153066958fe3ae819ea92f1664325529da92e3936726929d046a58fab3dcd01046633daae6c3e5011d3936a4b8e4d1c4608fc7295497a7364cfe118933f292e39741198e35007e2d9476a54978462090411b937f9c4600fc5b28e60a67f08c47268e730476389401f8b651ced12d60e983e287fb0ff4b2e42d38db20b4c25a44df8e264ee226ec377292d0d3e26f84dd069d45ee3a888410e9a1f0405d933ea18b147c248937f26bd1d2641c8749218a45ea962c7bd0e924b12adfc377292e48faacbc035011d548606492d6a9eb01b423980e8a8b34acc280525586ee49528ecc37729c20d6c8ec415f823614740af54098c7610f2a03c42707b54e86b3d936aa66b11bc99a94850f8220f492753358a1e1b542939392a37315848b0c11b2825313e2b391ff1f25312e09680db21b9311e9f480bc987f49840a04c2b8aba545260ec28d075903b614d80ec96170f941e1847f26aa3ae2546c5132669248e06490dc8fdb04b486e8267253118963f686250e3630ac490c3651d551cde2ac8507280d18962af86250e6e3074490892324b600f4b4046258fda189461547cf8b7a190a312c7cf161510c6312843093f70f0c31d8eba8f9f23a462747378fda30ac1ad8737189644046274737a3722c2c3f68c2b06b624844918737151a27ec41888330f9e1e7c0d7839d188e0dac8fe49fb8fda30ac8e28c3e8e6f1fb46158921124604b486e92992cfa148405c836b08ca45844fd80cf01aa460c0ad8063073a03a439b879ca3731fb4615835b06de46e28bcc16b23d91fb687b87ed161543de4918921071647f462390f7151a4e848bc8c4aa743248c49089c3183a43dc5468c4f0a2e1b54a0d882b06d615648fe8c46938705b41c289c2a1ef1fb4b378b0a8fdb1fb461f4f9ba68e)))) (q (q (ReplayFast.packedGroup 6 0x3a6a26ac71909aa53a238cc20f0e22026c1c5945689ab5134107436dacde083e26a8803110a083c1b680bb2c461d44420950686db0db45ac871923fe20ce45688bd0b36167c2c692a30d8a190caf6471986da20cc94f420f86da20cc5ac84d5041e22142cd859510c6224c45786650e324782457d4ef2416210a449c00b12f253bc42c436d90662d6426a820f100622141b68893001625e4a7791d11095224e44985310c49224e0b5836f06b64f2a1b6c83316b2083c401836d0c4a247ca77884b0542554c48b436d90662d6426a820f10061b641b688af117a264c0b6851f0abe4ec44498517024e489c3c08bea915f200c10784d516b220cc457836d0db2512c3cc87e12af64724a9a8503122522be43190b50f2e45fc45794ef2a0225e2431c86329de264aa25c2a107414ed6a25936b12e942fe23b847510c542be291952b29c52d6640184d516b242fc26a820f215e44bc44786d52ac64a7e8ff88b8a15f1354107880320e642bc6c088db10be0a6c94f50bf89aa083c4018833276a148c83990af1b02247c46d885f05364ec485f88b8a763159c9d853b5a25e247c4478517239342d4ad18798a25f4bdc20c483389aa2d64401441b8a3650ea20cc3bb00220ef400c851f0832127420d44d589aa265c442883308d225fa419c4d5132e083ca449351132113564428803041e20cc44d92f720e6219c4cd8c4f09aa2302419c803041e44bc414883321e21e7c8e488c123fe42d4493512f86b641cc4cd8a8912fd253645c8449801625e21a7d44925864d3a107c803069e112438d8885041e25ac4c9846f0aaa51e4aaf87e4841f2214107899712de11d4a3c87e522fe54044bf420f86b6083c080908d22023c0a224c563066e12e42af844908e305b431144498ad20d3c22488bd1336002c4be444990062214224896f129a20f43e0912f12fd11264428449115611c49da88ac8893166c1a785950cca083c22488850bde194476644498ad2544a1a7c803110a11241a79568aadb01b46e455698abe221419b859b0b3e4a8c37b96352ad225fc43384db118155a62af859f066e166c37b963511d255b4456434f8946158c19b84b92ad2109c2af8623229e05940b695d113220d3c46055d1810655b6a8b88b0aad30cdc2b184b90abe188c4bf808302da22b2a8cc3ef1d41544e005895e8893200c224896716b225ba391c13903311126442872308914cf67ca8fc5046e414a83dc0b926691c8e237855520f511264bc88851006265c22487c1107a541a224c99708ce109c1eb84490172002c45c90dd132e144c27881230272247c36c8723122753a44c5441b811a106a401c91312ba221440189550daa143c429898588ee457499e4803930a244c429895d110a22a405d8802a6b3145cb10491392ba244c4aa898526b1244e4ae88852a324d64a898912aa3311a44a355138aa6251a489c95d0daa143c9c9837b2a42244aa44c51b29d1480e2879202a76304b47c95359810622a2996d4d5205253ca951c51929d143de37e917f254510661dd83bd0a3e127420c4e7fa40e43da70dce9d1c3639fa226c0bb08f211321dac2b907693ace7598838a4ff07641454fa9a6b24a423a6c38b24f911363a888410e9a1f04328837d265a11321a7c557069d261619b89838b36167c37b855f2c6925361b89502869f0dc43a4834f0fad23563689562915f218ca808858910b23544a688af110a26147a989829b7b0f0c6de4f538a160d9493f49858776261408094f2930b23544a688af110a2614787c511265e261e3f2917f281524c60b98394915f23544a68987126223a4457493192622614627c52112e304b46274931930e23544a688e9115e23ee94c836b0d91235646a8987130623ec4c289711233155428795f691ab23ec4c289870a1e23541dd8f1729d250cc44284f1021a55b485988ae91f723544c383bb0b3e16342af925b021a1b1c36a94f32762260a46ac93111aa260c2cf858d0d8e261c1dd94f327fa261246ac0230b3e0b8449880110b2a163400c84bf2692522448c82d11fd6026c46a81d9223e3d4c78781dd035a3ea415688faa91324c41af9489097e4d24805548992620d7c4c38509064a49fc4425437841258b29d0d6812d1d4d0e23294dd12c114f62a1853d0a011e4e32093428edb1e4c3b65397840a571a9b0c53708c54d462aa964323794836283920ca657354c6ab833d1ab54bae383932ea4c31c3c1fd472388ce0f5c258855707861c8c3da90c8a3c3194476d4e159ae6078c771417787160bcc2b380c91a8252248f082b924c215140bb84f109fe38542c885e1045e0a1a930c0c91a82522415c8281051205dc96e523fa9f6019a907c651089d47ee23a8651274147be2f78814a3b34984b2e50bb85420dd4ae8923e904342ec86a808c87fb01b42f7848b241e207c41090e722920ff28cecc1100162fea868c1270db24be497586b6a163128c8a74beb824e42c218ec6e105ae0c725e0c2bb2d1528a6192936093df13748ce48f98a421c3c9dc42fd82524cac17e48f581964372478c375262248fa26ac47923dd06d647a88f109aa019c0da855f2a2a4bdc83988f913de2f045148afc9783019c2af951525ee28a44db8af7054227aa4f7c06717f6279c5fa8af505421944096929921ba099c13f8e7491f359f423288f917f6279c8f78bf491f3) (ReplayFast.packedGroup 6 0x20ca011c46f0fa613c400880230abe53a4090925a8fa74754419446f9066470441981b9041e313c49c43db90764c620dcc83308de59bc10783db037221e44969207121e510ca7d884e84c71b6409387d2837342cc27894e9070a46146a0879b07b60064008808f0ad2061c44285950b1a216415982bb04c60ab4305886d10c612b485f81b91b7d21b646c88c726e221b242cd3ef0759200e23b846910b10f6ea448187110a481c1ed88750aaa1b64441846925990f6e9038187110a0f6c48d86d90aaa200c96643db91a2061c90381790a1e22142a890ab22de1f943f3810d0f6a1f8492d925f0a722294213846907b64edc47148d1830e083c43c9489126a481c9b8890e88df20cc0c3820f110a2344469887908de061c287820f0aaa15bc3f387e10ace0ef491a90ad121e1b4409c912718e224d2237c879125a11bca3c87e723ce1f843f1850f077623744878139215243741b5907a91bb1adc97c90d107e6344a469c20f106623440c38885025a4a6486e836b0172234c99a892c91a720cc291897091a3061c44288d111a61b542aa850f29d2146c4a1915d28f5234e4688187110a53a428d839124321b54469885708de4b42469c50f08ee261c2b948d1830e1b5444288d1072248642a7847725a12346925818691731f9c3f08a30914b245c441937112e920ce4528885030e22e42aa850f1066569a458c55917c9229610788a5030e4a8c2af88b124b62316284810d27cd062e23c818a915f11e48bd48ad85622262449c553110f109ca3a844f0e0a1f8c26b856c90ff1fbc39c80e890970ac498884dd118a212a3ead1af28b514b632886dd0e0914362f99284869f1a7c7644187830e083c49f897f0faa21fc4cb93430aa64704460834f12de42bcabf8926869f21fc44287d5030e25fc107893f132e1434296899b0ca20d3a296c2bd0a1a0f5c1f284270c621f8c3f387ef21e21eec3cf9485269e02e43278887124e04a436e852d24e5221e00885950b1a2f7c44c88df0c16242c0dc9421064a25741bb828f074121fe3ea897f030e083c49f8885077616542c6887f238225bc4608467110e249c50f88df0c16224c251914f23e62642449c8850b3616544cd86650ca217cc766488790fe25bc1bf94730b0a266a43fcd8129dd1f5644281870faa265c4bf80b3121611a42a9889b0a22109c31887e50f6a0f6a3eac97f0776166c2c680b325ee4a8c485864b12de27ec4c8436d859e0bea0c3c20f127e061c951836d083305cc2af80231fd9061e107893f030e230420c80b90fd510660c388c106da2214107893f1136265c433847708320e442aa909f0fc61fbc8d2879f0e724d044cd87d512ba0aec1c88179071259e4854892709e223aca74809b11bd1f568d189270faa237c076c06b01d91f560e482b72b5e556c48544198c9e155484f87e30f764f0c4bf418786da2214107893f003e00640c280dd10ce226c4cb81870c9e02ec20c87198e2a378a0c3c125017611dc8ad81868833219c0618867113602ec328899b07060aec1438223121610645db93bb124d106644d88670022006446f808d00d60a446a5436d90ce083c49f888507760db44608419132e11dc78b899126d61f8cb0f944f0e320dfc49347198ca20ddc4cd8bc112b91066442886706da230405d8019003e03742cf858d25461b146f0436d841e24fc1b69151132d0db6107893f2a122574096856706da249c7c983750a0626221b6c20f2cea24fa107c36d041e221420c89970aaa1c644609207124e53ec43384771f511c661b68419132e11c62aa91ba8833083c23888f906da266c442859b0b2a16344bf86430c6619949cc43b787160eca1b6c20f110a167c2ca858d06da106438c87d50abe44bc951870f07f615fc36284652ca60b141db83b30c16224c1b58887115a21fc42b8125140922b62fa8ece910f153c44380bb26b1224e46888d9151a234a3ead3fd11251c663ea871927fa264a38cc8850e321f54449c44906d9218e43185ef0bea2372431c96b0be223423eac41908e3083c95183370022167c011858d05c24d24abe8e871c0e0ba474c809b223d10661b6820f077616542c68f17083211c4a4683290c0e538c9a487d50ad228f476747d587763c5c1078471291a0ca4a71832508320db40c28337110a59243ea962712351f563ea8625118e245423a90ea88e30db40c2820f110a007c00c80dd08e20c941dd8f170b3e16343628e9888e31f44238884a8db702ec6f0447181760eec78b93491bc1106610788f907763c5c1b6816b110a0df423884191a6e0df447c83bb1e2e05ac4c586db12f121061008dde8db702ec213846d2a624b12238c20f11f20eec78b836d1b02523456283252c4a4d0c99c91a72769106642f92a70a9d0db6107888508e20db420c88f911721b6c419c46911591b6e1dd8f17116223e49a888b889ab1c3ca47441988e20db44358517041e2214008859f0b1a006426a88430db622e420c92a30e1e22ac04786c52ad91b6e36a851713091356456855b24c24f3445c436d88e2083c1b684d5240e05b42b383370972188c2b083ed10661b6c48f4833a8360dec48d8919122d200e23489748ea33e3c7bd823f1de51356107870f289a4ee2238c337097213542b1855f08e220cc26ac88509aa22e445e871988ea480a26ac36d041e481c26a83310e22)) (q (ReplayFast.packedGroup 6 0x50f447595c72b0103de2c788d7008902f605e83a701ed3c0628c95dd02260112270c4e1070a0f9a77bc1a903564492779c2df0ec93aee01f81ba9cfb06ac0d287648ea3144491146e58ea21b9411c8e7c8dcb3aec79046b98d721b92776d4c705013b962c596909dc30ca499d47b1815e021c29187b12bd255ca76dcd910472360a76cc65b05053aee3a882351e0139f67c782331f75386eade8e1b24923f1270dd3eb046a3c225e6c3bd077e116c0114a1394262f3470d823504863bda70dcf05047a3bb25e6ca1327ea09147bf449b877a0efc011849b1799381eaf08b0906f62c62117c0a1045d231e2ab88c69c07380c7888f8904663eaa701ce031eee08fc7774e03847208d477d465b8cbe008c32d46c38b421b8436180249ba30b6419046c385b21b0a60acc151cf136fe1008e949b0311f41e1843c96cb2f541be8af8899b2d942664d4b884e212a6a4cecb1d760fbc7614d3782e60d4a691ce3f1d2607847144d139a9e07846a847d5891a1f52627c06d15bd2f9627893b8978351449d481208ec330645e08e990ec22f925e0cbc118333a2c73d922b05ce380418d8e9881a303448634beb869a44d41a94be59d1638a41758e0093b72f944ed848113a52f96246848317492f0674c90fd001a571a4c5ce1b1e52262c19d8e4e976f157c2bf470d8e2615fa22ec45b08ba193c05c901f0e192d86096815a90ff21fc9b54b59a14204949794ac58e0a499433e4a8d8ab21b54544d2ab2a6928f61cf87950f3a28e68d291cf25d528d633586731ce5287e09c839326990116a79804525e90fe628a87af23ce0fe2502ca0501ca039c6a44a059aaa038c6e849fb88aa12a24e5c5ad03da42524c9c5470a7226469b4857a87db4fb41f685050a162b4a4c5cf291cf9261681a89851fe1261e0d381a90505261619f8f94930712048f58a8892c325846bf497da52a15b24bcc5b90b6e13324b0c9611ec525c628c91c692cf0724190496183da3b8a49dcf5f1f6e07740f281e31e3e40bc6d48039125924e61c8934c85931034164460f85e60cca279c5512599105620a860e807712dc27984e90cba585c01d8420925f1a24a3e492d840e06ea495c69d0c85247e01d865c923716b40f085cf0bf11d7e1f28092806f054c01b472987e61d7a25dc4bb096e1ca248cc69d095d245e07389d0897300d425c84bd013a56ca247c0e3086e123a48ac5d1294a244e4c0865691d7441418d84cc91c7142c53948df8912123465848dd896e567a463c50724651f163e28485090228823e2ca1b091a32ba22bc53708b50d262b284f308ae15320e2c5d103890d1e1a48346891f231c1f887a70f8a123a46dc5550a1e4fe498548d98d2a4fea469c3772b55234627f962a8ebf00b43af402f805e58a242cc55910b1100e01984028383156c0e044e78a2a139a463c5af2cc1026611b8098914b0e9c9bf488f8d724ac2442d4f1004521e601c939690eb093ca6d462b84aa5182053c0a70c551e8e2ad87a290db28e4922485f871a564a42cc5091c05213e2899086898f1444263484b8aae4bc2419c5592379200e288927a8f5b01e44e5471986ee2d820eac325075904760ea831e817b04b408e80bc8db7081cae343d38ac20f4a201c5b3080606720a5c04119e650040a546318b624252311c1e71dc1112622486231e02079479b462383c207747e944499ede3d2c0f58ee4883311a451a420f8b62522a0e0c46d280d06e6a2a81b90cda19c476541b99ce619a47384105854a444c0e0404382da010c0d294190ace065493e84f1024204142b0858d07764de493684cc830f3b6c764866b1dad008e1078623083206e40118187089218c4a1994e9021a146c4b0850f072e15542b687e723ce508cb0e88828c63061c01184490c4610641cb86312c3a25d2318c3972c3a1bb444144498832008c22481868c4710640dc8187110a3a24311948d0136538c318898b12f2236c4b3855b0bea1eb2318c1b91d12061c20c8623291a026ca718ac52686491c9da462383723a2420c8173004606140c388850022007c00c80dd0c46217c2a7880325da043492d85392241188e2cf858d1d121b1436d44198046061c442859b0b3e16542c6856925461b1420c88f90cca002c76c865112f9106695184190371139e23992e6841f008c0c3820f09ce002c4a3420f89ce061c011820f0ae622142aa808310a6539c23b87e50f6a501c4a3420f830e15a4011859b0b1a083c38d84e712b2020c321894709564b222b9c8e900cd083e0c3850f0ad206e40118185110a007c00c808301ba200c2b987e30e3202ec42588528373083c0c381b90c461b54318870f251624e2318c59b041e06e4442859512761c4433286512546167c2c686c51db1188e107892b09cf008c4748186837306e4311820f106624e444284e7125a128460c892e89cf061c10788331272008c44284e710f20eec75f892f07863c5c49a44e7925e04941eb850f0c621f9c69186d509cd20ce2cf858d28a21b1476e47d38a3e4ee2311c59b0b1a06e4059864b29ee3b5a0dcc023030a083c442801f0032037442780bb1bc5008e1078023106606e44c1893888df12e43114023837220cc0c3802308de481c859891f09e21b64a74898b2a3620cc23783850b3e496c29c919e88df008c0dc818708de223c28b89550fa65a0c48f47d38f36) (q (ReplayFast.packedGroup 6 0x153c14c8abd0bda0f8c1568fc306be31a4b458c3b06fe3f341d38fb487c70a3414f83e317410f6e6698bf70c9218d42f6836920a106362718c9105322af4290964119a6335414c8abd0daa4bdcb3e8cad093217bc0c68cc8853333542718c910532153c93082990a9e0fdc8a98cad07b62e842fa926887ef0f6c5d084e319220a642a7870f19aa334c36a85170be22054b0686ef06fe31a440b8819187646948bf82b926164c643278cc90e9e033444c8bf687b704942718c9119aa4b6463485170532153c2af956f24b630ec08695568533138c64883db19a60fdc5d084b317ee192431a8299056639ca259c4b307ee2e82259c4e319220ab41f1c09b075a592c1f143f780d60f6c6698cd50daa34ca1f1c3872a910f6e2718c910e1e0f6c6568cd5024a204c36a8c6925522e8404d936c87b70f6c66484e319221c3c32f90c487b7138c648870f258e1f4c6564347868e12cc634434786ca0d1c55e852b19a24544293434787b6153c1f1834687b70f6c146838d05360a545d08bf703923354ad785170c9e3d6a1edc3db07ee153a295c63916760ddc2954639896631a48b983db0a9d14ae3648cd489670d6c25945279676138e4748cd48967495c66a43f7a2e62cecaa88cd487c70dc41bb8c6922e62cea1edc3e306d60dc41ba837707b631a461d8b3b199204e498380b92416334423b963d0fc64a8438192d119a90f8e1b2834687b70dc41ba837718d230eca408b3a868f59ac66a421d8a2246c499741a3814e0d1a0c6d61b07b502f610e93630aba490c07b8f01110a453ca288519034633640c680bd16aa58547908bbb07c60c94295862518221b741bf8783219e32021f1d363254a06362ae9243043a068c66c93631e0214640c68f21177602cc2958c10831b1574921821d031a1b7431282a3864651fa0c6c2c7043a157492193630346331c56a8515229e126467083d719b2109c07b888508ca2efc32796a116aa04941518c81274a0df4312818d070e34f2151c21d0aba490c0d1936301ee2214b508b55058e3c047948f4b2ade0e0c60896130c49068e10e936301ee15749218885229e126428c85690daa0f8c1fb855b034632e42899615105631cc00584e1168d068e9b1855d248608741f181a30a26145cb0a8ab683474d8c28c855d2486221407b821d07c60fdc2ad82c70daa068c27183d705461894191882b24123192151d39d283631941bf8e8909c22cd20d1d3630a321574921914f110a03dc10e83e307ee109c2ad82c703b61b54232839701be2efc3298655283646fc1b5881710321e048d2917f2b0e1be431c83ad06520c8c312919905a6149c0938263034612cc2ef8775054633fa293cc4714b10fde6588513058e506c1b58c47167e0dfc1be86252d6631b21f1c6d5043a4d8c2ae9243229e126423283e3174a32c466693cf0a260f5c427881f21ce4a141fb807107823c5c56043e3a6c6453c2ae92430932087436a855b0a4e0f8c65c85130bea43dc1b480b318050f8e29393630a321574921821d1e423c041f180b317e214ae1b4863b035a3c921f1c52726c614648a7855d2486126479086d5008a119425b85630a260f5c42785f52836207c1b590e7250a0fdc03183c129e61e4415c83ad0f4223441f1830d0d71149e9b185190aba490c44280f7043a15a45cd851328360dac62382f780162ba210ed3630a3215742938f210a56087492180451e02453c24c846528a21c849e78b97203a19441d58b9f01fa0bda390c55b089e1be441787e10f0a56145ca45278a56087436a93630aba490c0228f01229e12642329451058e149c19483a706461c842ad844f0df220bc3f08785215a2ac2390c6d50e42145c8568f5b102e19448d28c392432466459c452ba6c614648a784990aba490c022821d0c661e2c47586350a5617bc3348c2f036a3d6c26c8517273a2abc62f83292c9523ae163952b06461c8428b8f5b0cda19a47d847218daa2aec55785130bde1c823c5c633279e14aa390d26f07b514ae31986350dd2205c8d2931901662fd2293d5f91f66579c3c8866485ef17c47ed8dc303d23cea022c55d0a3242dc4bc8044843b4d8c07b855d24863c04442914f0932514428c821d017a0bdc65d8ccf1692156c319834318860c94514952b2c0e2ebc2f9901c868750ac8cc42f7a29e4d8c10e84650ca2113c65983d705ee310436e852d177e20e4293917f0dfa0d7c7448c6e85ef453c232844f26c614642ae9243043a0ae41929505145254ac475960728422e9a10ed14f08ca4d8c2958721089e32cc5618ac918de0d7c10e9521168108761eb8651024a0df40b58f7705ee20e441d80b9070e1e2c3d783431ede087470f8ba695931c849b1914f08ca113c29580f70aba490c4428f29057255bc3068ba7084603f40e987a08e43453c24c8ccf0c6614ac2ae924326c63c04a90838716921c8463a835f06fa40c2390c55d24864d8c7808f29219e453c24c8ac92a422d240928ccf0ab64d8c65d8515180a54748f288312ade04348a495f5175d14ae2ae924326c63c048a7849908ca14ac5648c43274a31d479482b91a820e0c5a4837f01663bfc602452b8ca2113c6208cb315861b741eb8515177e14ac390444f8ca2156c319844f17b93dde1be95029edf1454038850c9e973ca42ae924326c63c048674f29a6c64414059932c9e43) (ReplayFast.packedGroup 6 0x3ea42304fb19432323423f8c969f53117c2768f938a6e15ea7c8cf9100d601bc55c4f91944a01c44d94bf797ee26727c7d54314d93dfe2ac8f7b8a122e824eac9d1242e2752305c3e50c153dde24189d09de7003401e8ef282eb36ac0ba4efd8b0e3bf27b7c5c104aa192a788c419147d35fe6bf8c929dfb16443254d7f9afe11ec2348c849c2b02cc3244c9b88da120c64d4dad849a38320bad03f1b5a0fcc81b4133826605d2498c16d1261004e009938c9c1b02849184d7f9912119c64d4773801e0084090476f9c1a38aa3b6cf111afe3d1a3b3c483170d1d5e3b6865680070a943b9876f0eae1d9c0014de99c2a3bf46c881ed1f7923ce4798de91b2128a63b68a288b0708ec2c1420f841e012ca654f3b80da356a6f4cde91f75387e70f8e68906f0f9425745838b061d4c107405180a220da788cd7f1e763bf26d7cf89200e08ec78847c589161f124e9c9d3172601b45314dab9b5e40e41fa8daa9b5f0fbc1f88dae9b0b35cc6d8823b1b093c8e7aa81e11e2125864b08f2303c2079c6b94f239e4636bc0ef8f628cb3077c32c4f4b87e601324ebc9d703193cee0ef8d909bd3038c6f44f298ace5162790d2b321b935367158dd71d460134720419ba566066a479c8f31b5a03946a64e1f9c3e375a02bc0dd00ae4472780c125243d3bb69d487d30125015e02b80dc9d6f039c75040058ece0012744d1150dbd387e0708d5a8827014c01a80fd0825385670a8d7303de3c8a70ac1eb03d236ba6bfce1503d207746bf4deb8886357e1f284a89303090475243d187ca0f42489d38f295123ce07380e11bd51fde2e88913293d1e960d490d92c710f16309898083870fd447940018b9e17e43fb87f90eba1e940e18001078934f611891cc923707ac2d685cf12361fdc3fc875d0eaa070c0009094800752ac00190949a673e44a244413a92a024420384132d3d120624088df8906237a20cc419145933fe2e785f919ab1f7c0d049818dbe260446c4cd38cd2529a667d1390339120666784812aed33461188648999f28b42438a1a999316fc99349f793ee08aa656c49701b91c063808a4e894f0f94253450b8a164b3a648c6fd16ce4962639c06d166502de11880b698d300d4af842cd84620b32632d6552099317e23e8a2a8e031c0455c4c4f934e2a840378a60988f311c527806f1489311e0358c4e98772a7c0058a94926724cc5dc4c39987a002c62646b98d722c5a617caa300162ab25fbc9b3001626a25fac3af19d12f762ad86fe91d72f745fa8371162223ac4dd4bf5961629325eec37716160df45484bbf977e2ca41b88b1a977f0ddc1be8c5a9777002c5ce4baf957e295c0058ad28c5318a437b4ba18daa43da5cdc2011d492e5e2c59496823b1b8c08e4b63ab0e4ad47a14b47844a3bb41434b3ba7be3a2a59cd4a307612c2e58589cf00e22832585c06d00d62e12564c3ab1d55113e235844e957b0e2c3c780db28592aee1d383a91f5524e61d58fb68a031ab4312417982f224e2252c4b72bde12942804ab7ac22405a202c4050c0907360e68ed88dd71b6492686ea91d701b40378a5e912711a444942fd86fe0bf246cc5d10cad1386a8484e0901f4a8c475448f979a203a016c02d091d03e607c88d8945319bca5c49cb8a6a5a9a468c4f511a1196e1de865a92fb00ac4e54979808202524bac557244925ce25f8b0a922b0f946af48f383ce58fa0c8c565032123ae8dc963284c7145c131404d8b5a01323a4c37d0e9122560d49282909f0444a0b482191d2267240ac6e31029207e2f28ed8902b13ec370930c8cb3111448a442d900e4cb2114c659045210b23c5d0e90ad7109c2b5465b8b1a167c32d4347877a0efc1a34785890655fa18bc223062d1e0e09291588ad7119c2b54775ab3618923a6c4b710411c86234872127c5135e8c6839d09ca135c9314113896e044c88c4721a58615c229cc6330a711c0e0d381a9050102fe01180be8ddf0dc41bb8b1c8cb7196c1df9387004517562ea82848d732c441e18b128cff5584adb43ff8be60ffa18bc3172b5d14ce97d8c6685830b042994655a48239e2329ce3d1ce2079c6aa46399d76095a316c88d04ad14eea878a948a73120433f45338c82180435a442d885a18b2295c6330685149e1298ed682c304bc0b044e3ab2212aa22ec16b06fa1172259c66f1f790fde2aa835f12f90f8ea7087e326ca136426b8b6287b70dc41ad821c868f118c0114299a476302a133d50b09ca4a4a0c9c10d23ed06360c68cd1251a33520c6c18d167625d44b981931922470c90389c3157a30ec9d28c68832733541a38c3b234620ec3f0839703261c4c8398cad0a2648d20c9c29919a6064c55e82671922335428b834718761f4c1ba91ef1959099e0c98abd0532334c0c68b3b04ce16042bf8cd509e2147c29d90b3195a0e2463485ef1a6a30ea133c29919a6063459d846507164ffc05c80c901b6153c66484a9268219449d588090a7214ec299948718762fdc75b93b706f631a20c9c18d1676523c29d874d031a2ceca47853b025a064c064829919a632440c68b3b291e14ec09681950326153c15082671cf10a660c68b3b0532153c90984a30a76160427888f28533037c0c68b3b112a32b49d493b9157a13c403690dd1ad2013cacb418d89c6324414c8abd11f20a6455e93a919a60f6c2718c91031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x307c6408a891639294e2f68a531602002c60b4a538db2294c58d8b1720562c4a529ca5316fa153c63c8a89853e0dfc7e641f783ee02cc7e5437985a217b41af8fee83ef06fc8d38a89189a514c5a98ce506be05ac1bc855903ed2a2609e8a8914d2189462291af8be20d7c7bf4a898db20d7c2988a891695469e58c919f98fe46760058c6a9f9717b4a0785ed065206fc7e58a0b1706320414f8edd075639da7e5c329037e48ec4f98b6b0c4a15542468fcaa30b295c870ca8b0a622b4a7fbc8d71cf92dce750867b1d4529a6534832306522a2a534ca69064a2dca4e6c99f064a27327cccf991fed42be2fa960c9f2f0df459d49b1936226cc2f88f7e95e32bc409295ba9ee30d7c82b4ef786f64e7426c941a94d73f0c5358fbc8fe70d7c8ae462da3d24cba1f5d0af07d6353c0f78e32850350e431241bf8706088c1a69425055a3bdc31681bf02e602cc0c18f97020e02d42a193252ce60c94181830506023dc47f6828100b64382284c5091eb518b6316838507ce4f448c280b522b118b63168173037e0e0c77b853f04460ab47cb834d0a8602cc8ce832510be0c0c16a8301060a2ebc14080b52be23dc402d919f224e4cc446d83b30e221a343f989c5167a58ec59947f3824a1fcc00586d5255232ba8cfc38304460d348ce942502e60b541928fec937f27145a5893380d64c5246dc93315cd18b61c182231f2e0d34a1286f30c5a481c84b462d87060ab4111834d233a0c040df82d511b6217c1828303064a26fc3164f7184460a0404e94250a7e00948cf955d0b1a446412b462d8706088ca1280b3055a0a0432d809d0a7e05cc1d9925b1fda1c44343810d233e18b46b394e52bde311c4da49bf91b60e0c1568223069a467418081bf064a0c1416a830310be15541c182ad04460a04a12865b02e60274059853f0766496c7f687110d0e1a34086919f0c5a5394af78d670fe64a244df48db837e088c156919d10be193c19280b31ee2267c5318a6d0906236a7b8c1bf04460ab41c1919d069a0c0442f8325055a0e0c11182810766196c38886870d1a18b43298d6703c607bc7b8519f844656bc140865f01b946761c18223284a3e5c379834d212f425c92d50b3875e2e92401d56b10053f2e287901493131b547e548a582520dfc9d191988fe7024c7c886531ac613860f28d5087d742bc0f581e91ac50db62aa806b0e8906fe04d81bf114a0c8c0b9958b28650d0e56a8343158506fe0df809b05fb158485984e109e253a20dfc3290646026c0b9836d016606fc4e48b53161a296c2aa81270a2226241f5836b166e146c1118f97264a46720dfc2bf0646467c62682fd260206fc05c83830fe5467e04d80b306520c8c2aa8785286a53928cec6f3284d1e165478ac30f0a26ca1b6c32306520afc04d919d251a0db28ced19d00162afc28b878d187946760b980b3286604348ce84c706d6562a8cec6d524762a1c4d1919b89064b421a1c63306850db652b8b090daa145ca0d8127246a3d6c1b588170c9e1e04ad78223037e0db41a642df85be11023a2c511024a1d148c741438a2204940a1918ea2f748ec60b51758c3619928a4c56f0fc64524a709311183d452658e91491619334e8d48bca84cf2c6c58e826715b51a0614f868087ab01bc1ea4c71949631c458e4abb95764032114c7930452334a286c06f0a190ffe03783fea2df11eca3c4a1194224d5a340d205090e17cc340515d853e2b227ebc6691fad3a26403821a99a706cc2d24c69953e48ec5414ac9959239a248dca0b252227f2468c46b241d070e33781c28827078c74441f983f2104a436c23312350a76118829c8b07077c2c147c581be1f1237ac5a919a5073e09d81ce84531bd4114465b81e231a227cc4f911a1168e2d1865a80870e9c0214347868e21b28adc32725c51ec6a6e87b08e43154c39046c38b3e1b0a0e2c1df038925c62ae8970a2b3036c011934a845b1bd41165151a5ca072496e828085870b0c1638176a293485494851398c521532892c0c9015e449289ac65f157944be3e88c4ca24b02a4790512188ee323a51cc829147220c270bc0cd1c2d447628294b4a22b12242418c82a227080476b50f786ea1892875c55b0786141c8ba84c0a1d32acc868cff12a21213e36a884ea19f04949be4c3b9876292a5a3cb472ab52a262ac8a888e3352c438c50c7824a01b498f4ff18ab23fc2836c49920d943162b48bf6a00f04c4193815c968f401c3cb401380260064acb4013ab2e004c0048017009e3c82381c703168e009285fc10d23f142de5489291150942d62ac884e9d0f002c0c642e985d23a1a857cd551ce207b471250a195ba0df45bb43438ab60d0a3b4c0ff0ed11fc63f88a18a13f2c941be8c568e331c6484f4f799ef22062830d06114b53de68bf8f78a13f52b4581506186fa2a7a0c4c635052e55940c4852920c12d9e54f88e91495233e319863515ea23a45fe474f919e2d9c3a7507ba0f62b5284ad19d15f91bde2c885930ded2f768b58832873f18cc1cf879722fe2f72843c0cd09323ea283dca5900162b02828c8290df940e61b5941e9cdb355473683f31ce1407e7a98b4e8f070ddc3c192590a524e2c3cb501d817631d280bcd5924160cba803d17f25813fc62ad818c985f30bc5264fb78af613f422b4fb58abe42a4278857a9f67157c8cd857a9f53) (ReplayFast.packedGroup 6 0x14961af85252d0a1c3c7768c471b69149652b92291679106e20d870f1185106e5788bae876f076c5fb83b714825a143878eed06be3e446da43b78a2e1b54a0d882b06fa156c4e0434585f6076c19888f9068a31345a9945311490d1647c834506f33bdc584434580161f4461e42fb85f60c9429483418aaa4ff48dd8a5a85f7076c19893fd05f611c45868b4106be120c1a0935102ca48bc5a742fb93fa1f444e441f782364e541bc41a1834200a416281bf03b604f419881f7234e5a14387809328a20ecc2f683071fce37240f18f7483ef144499787e723ce1f842aa81f700d61d140a49211163907deae48a0a834300a40df81a10abe4ef4b4288f90e1e2a5c549853b153e514454a83d70bea4f5c54c41a1837e06841928a9f251a2a6a0d0c1bf234e15540d08c1f13e6305c24192bc83430bec0d0848303ee0c362aa957e85f7282ca1c89ba83ef591c58e41a1a47631ba014c029037e07dc0d082ad076e0ca494c91b917060e9c2f68f7083ef0ab40fb802905f6481c198834526fd07de01481f7061a0ab41dbc3b7068b00a490393ef0ac202d40b68183015a272c2b383a72152010c27884fd09fe53a408993c91e510c361cb8329253246e4859836b1fe21b544ec946c85f74a641d393a884cf481cb37833083ef00a40d0d2072cde076c19840298052068419181bf03ee2e0c17d8aea83ef07dc01481a1037e02cc1338c8116aa14947cb4267864a099c2d8841b06be51441d583250abe0c8c18689c900d60a7c54480931b210c368ae945107560e9c28c856306460c941be893b061a1d341a28da918563e4220dd14f28a20eac1d385190abe158c1918325141601ac14f8d5501261d3486a840d011a014c61586e32be2106c14495e70cc916c62d8835f275e45742a745b1941624cc63d4267953e2b544d9829f06be099ca289061074e24e2133c35f0bda099c7b841f7805206841918325037e07dc5c18bb914da14a628891948a4b0d7c64041f78052068419281bf016607da1b6c35f05a71c4475541f783ee0b4c2928a4316aa0db4674452586be2b2414f8a410a22260c51741f7953e2b543f989b2805302cc0fb8517005206841918325037e16c4a28914f0756174c29288130daa20ac2ad8ae08a4b145c29285df0a521b54415855b167d177e03585190abe158c092950b0e56208c1af90ad1ab61b443a645258a2e177c4e3835f0be256147ad8f790a49177e2b4800b0bbe17c451645df8a2e58322e9c5690ba6177c56d800b0daa294a2efc4650a2e177c58d85f1053e1b5494086331625177e092880d2a15174e2b489bb0016280a2d8c1f703420c8c0df85ed281e16c458b89bb12662b6a2d8c5d30b62478c5be45d3a3c631e22d8c125247a153ca6b9237035d07de01481a106460c940df81f7133a29645258a4506be14a42f883ab1efe514452a41f7805215a40d08323064a06fc00581f728a20eac54a90c50b6214a453145b18ad241ea294c5f1053e14961af8a6a83ef00a42b4800b03420c940df85ed03ee2a5483d856900160c8c1928a63053e0d7c82b826787563f0a0fbc323064a0bcc2a789cd134a0d7c4d8402983ee06842928397037e0c8c014826716322d444e287f315cd099e0df8323072e00a40058cd7001604941918a2b247a236a014c51700524ff42aa89bb0c5a099a014d3fd00520ebc63640298aaa463c3f387e1215a1b5c36986e90fca1ed43a294e5005212fc5b894d70bd623245bd89db0f4514960d0832505e606fc29289af14d22a6c3f98ad08a4b06fc0d0832506464ff42878a5f153a3fec99741f7837e0684192832303ee14949fe8529137e2b9a294d3af024a153c5d8923d19c514969fe832505e629a456591af15a107de0fb8525162e31c458c4525824a14945038c7d247a2dfa292c12529ca04442a78c79247a2df20fbc3ed1532269454d8a5f153a15442469014834302cc0d081bf03ee307c58682fb86fa098e1af8b3a83ef068462281f7037e098c17681bf27ee4e9417d4345945e113c51b42fb9416320458e837f2622062c39d8c752cba30ac63342ed953e1f4452d4263834206fc1318b5516a6272458e8555091a4624a2d4263837e07dc0d082630fa20b4e63f8c810a224cbc3f2917f26b631ba131ca9f14b62b544d98ad30faa429a0d0c0b303ee06fc0d0826305a6145c1768b010daa20ac2ad8b0485db15a40058813182d0b4e2b482d19492002c5434263834206fc1318b0927fa2c02131c1bf03ee068431282630a2e0b448ca8c3885a3306c4f990a50fca45fc9ad917a84c72a0c9fe8a8a834306fc0d082632612497c40c917f273e2c6c9ad8b1284c707dc0df82631dee292a131c56903ee06fc005941083431b640df82311f96049c28b923b1f9a2c6445988b716a227147f781db10560b441af92350a52149440b881904c61e043c482d30ef245fc17d834505da1bec2e98617034216c42ef4fefa2962b9a7e6d23b037e14c48ce4fcb83ee06fc91d9185153531160fb93ee9513157ca8a8b4113d62d22529ca0316f6582463641f783ee55d478b922f0236235c08085c3016a4c9c1bcd52521a507de19481bf03ee15a42af93a9074e0eac08780b30bda294c544837913fa2dd4312829f06be3f0a087d14d021e0b72544cef70c4a0d7c7e1903306fa26e414f8ad894a717b45298a0b1706)) (q (ReplayFast.packedGroup 6 0xd0c57c9321253202e41b5834500ce0de42a783b317fe11dc1db839d068a0d5c03343b78f2a1e743dd91cf29310ece1a18c4b15f10de61a18af9264202e447f88fd12d2032c5f6818d03421e2c5ff4345868659bc57c43439816143c36a8a5d030a2d94a1c8bc706ee019c2b494e70bda1f9c76e87e10e22572415d968b14f50cc67438c0a858b0a3416282d086534cf411a82431f490c56b3483151e8208f477c4315847209147d242ed86120c141a642dd85ba3f4c7ed866b1fb90b7616e86750cde3f8216ecfd71fa90b4683c86730cf24212162c6710cf641fa15fca111afd0ab61c3915a855300a4159915084cf099c11f82451ce5099e71282431c69098e73381ef1ab106fe40384cc83270df4194418b88d6234432888090cf902fe06680be805302cc0144165892a53b2096c7c71a51017602e84811442317c51f408b889a533a03ec51d0e4a50f4ae3969c80bb237c3e28cc308fe335a02bc0b52635010e8f387e1232100a6162812d00ba00a402195b500ae18942af807d270227f4586808b186e01b428a964b26fa307a045d5151882310c4f582a9031501f601482ad00bb00a402195b500ae18940568165124e249454780b50a42022c02e811b2cda01f42f68c3716ea18347e441658086015c01495b50c4a157c2b482d1016a57ec0b291f9021a520c92d808b0246243c96c88a082cb06340058b068117520c097826680af04b402b405da306099a02bc0430116015c2af8263057e06fc02e81272332487441d87d102ca479c633819303050afe15f805684c7010c04580292b6a157ca8a82630dba592c16e8b4116aa216c5a442dda6021f4480e42638086157ca8a8057005256d40df85170db242b49d2878d102e2c4c58d88d1162901769d28b1c80af010c01495b504c6015c1a18a5a80af010c2b4826300ae0174014855f24b6060c0b791e505d9015e021856904c6015c02ec10d037e1ddc54a800b1495015e021855f0a3e15eca8a80292b6a02b42b1925b030615140b7831525ea450c20080b500460b7446b87912bce57f4012866500ae449c229805d049e530a18ac55f030605bc92d802905db0b742f68feb20160b9c70c4263808602b401495b5016a1484afd8263037e0bb408a85ed1fe202d40148161034a0c54012807d0ec10c564bf899b0a562302176d483025e099c46087d1127d099e8da8ff721a5098e02180292bf615a40df8267021a098c1b58e0b031a002c77b8b1684cf00a402181bf2bf6520c091812f04ce098c1b5928f10761f849ce83151269099e01480b52b6a46d40b7945e8117010c2b481bf04ce2fdc04582bf80520ab628b82ad0fb1099e0df8029008656d4afd8ff10a9e0ab41d6836b251e20e48bf82670df218cc52189c7086a2822133c26713810aa61b58c1c8223044447141f783ee48ba133c7d11405010e096804281174e9450540438116099c02182a9189a2d4c3e883448553022c1338043055214442aa91488087099c0218c4d057e2d4a021c08b04ce010c2aa82ed0a224cbc0b98561227e18bc1568383276e088c379932504ae5654ac042ed8f0a296a154c2ed151d099e096826705522c240058c3c8553099c021833105522714a0f836b1c0e05cc9db82230de605cc99294272606146c63942a984ce022c36a82bf05520d12198c2670116295c0058abe84cf00a4364836b04cd04b6014812c857f0e0c9e082cf114904b6156967880870ab4014967900520eb41b583830086469c1bc912f16a5010e3648042811700a40df83b3057e0eb41b59615011604b46268ce518fe2f74947412d8bda404a045c029057e58541d6836b076e068420d8043025a022c2378471251e31241988c4088e320e441f917f239e20cc0c6916f198111be63d853318dd010e2f6940f0085106e48d8eb314150ede01482bf11110ece0df80290ec10de6927883b0fc20de40058b09062a2d2a1bccc3d062a06321a0c6751f790586220914d0bb901f603e8160865356748fa4323a2ca47da144cff905110b1601495f284cf2ce41d642638052574a0dfc0292c9506862a985510319010e63d85050aa24522014c1a129f600a40d081bf04ce010c0b6856701361584237818304c60ca41628811074e217446b93c7283e24f2162c16d0ac2060c9038323058a4f7442e42c5858a21ca191d5a106be0c8c4d2848315290b1643b888b2c4e225a021c1a104ce026c2b0816d00520b142b381bf08de060c903810f06d60ecc42e804311ae4efa198c48326a1099e13381a086472a7cb238a8284c71c3c9bf41a1834200a40df8263064a0c8c1988a4515d62b6c1af86d50a2e2a34a0682fb15c90cc60148263058a14a40df81a104c60c8c46d855523764a345c14263805206fc198809b0652098c1a082fb16a60de458c43418aaa0edc1a0851127fa45221dbcb0124762c72131c331013615841948029058a06fc1db82fb2bc2098c1a2c34518364c2463f43b7821e0edc086818302ca11c42aa8c690efe04948f6918f03e609241b5871d0fc50ede1db94e506810edea728c688663068401481bf066223e420d88db08e20eda20dcaeb15ce2b64b138ada876f2dac91d8b82834302cc0d04345a1c22a6a17dc70f28a106860d08029037e0bec1a28325076e0d7c7cb8a5b16a64ebc3879451169d0ede1db81db08361492294c70f29bd) (q (ReplayFast.packedGroup 6 0x1120dad4fb15fd06be0d78a468197032c0c9c0450aa258645404163a6de0112065c0cb02c6011419292fb17fa27641bf8bc28197032c0c9816329fe06d402292fb17f906d6022850522e2043497d8ee117a242bc3a3419382c601142828551032646ec8f884892afe1f8c3f391a50fc206d415d925119a648245ed41b5864a28c45e5419382c6064c4ef89f1008a14143c6419385760114b4589f1032627820b1d66f008a4bec57a40f7808a04348b840cb982201142b48397075e2fea022c0cb008a03dc46280cb02c6019c2af818302da496c02283b7036a0f9417d8aef05321354a82911b1a5e2bb214cc0cb0abe060c0b682fb008a03dc1db83b3036a0f94523806d0532446c25a8af485330edc1d980cb02c6019c0da855f030605b4523806d008a0a6407b80df07ca1c3c9aa92fd1b7a2bd217dc04500160bec53b80450daa032c85a80f685f7032c022816300ce157c92d80f72a0a34ac4ec40458196058c033855f05f62bfc1a18a81008a541492d8bcb0fa22f6a022c0cb02c6019c2af8343150213546088045028e0edc0868a730c662ff21a1c0cb05f62bfc0228147076e0ecc86381b485f701140a380cb02c6019c485890902da470c1c489c315022f2c3be8bda808b032c0b1806712120d0c540804515fe05b41c4880f17964e945ed4045808a0edc1d980cb02c6019c0da8343150201b41f280df219e2f6c1c183d6808b032c0b1806705f630448a7846506862a040da83e5096e242c48483b70766037c2af856306d647f457f812506fa0dfc5ed8bcb24b6043401e91f709ce4c4c39d8741180a151c8d290e70e6a0f5402292fd25be1d1a1dbc0cb036a141c2898515028e0d0c54043b38196058c03381b50abe0edc1b58447017a490c0a3844f0766106c84a800b0bde58348fc925d17a1113e7da80f5032d111e065855f108a211c378816d13590ede1db80cb02c6019c2af841b02da060c086844f2486111a227c0cb13e2382c07b44478196058c033855f02da060c08680bd0896051c7058bfd1822113c602441b8196058c03381b50abe2bfc4db8af501ee490c8918afc876f032c0b18067030a0edc93086f0876f06141d980cb036a47bc84a43b38196058c03381b507ca157c4f880bd248642545fe864926aa051c23e8633089e0f0c8368c0482c7032c2af83b302c6106c1f283b713e2128c8a78bfd26aa051c1e18eb908ce3fcc60243b78836058c1db837701960ecc2238a812cfa0d0c2328497028e2ff46028427017625d49624447876e106c09291d924b1106e0da80ca82c7032c0da83e5076e0ecc1cb80cb20462a0460887130abe15f4386846502c6301424c92fd0835058e1bb816287af4bf46ae41638ca20f5c3848163107a14bc3e08446889b0d9480643b786ca0eda20dc1b50aee2a04b0789f0876f032c1d9855f076e060c0b68afe876f0edc1d98aff019600f40da83e507660f6c009841b089a50648ac8196889b06d41f2801323fe0e445408f3b13be4e944f0441b90de3cec42243db8896032405480231f663c842518768876f032c0da83b30abe0d0c0a3850706ca2bfc77894128767032c45880f6835f4ebc57740cb981e0ecc1db81af13da032c53e8901120604e45e486d907b6051ca868bf8876f42a41b580cb283e29f2065c1af13da240448183b712d24c84a388bf917de02e40658147180215ac3de90cd118d0ece1d98afa86af0d5c8c541af8836019c0d78bd72ace303a20dc44d1792106c53e81af274a2f5a226d207076d106e0d78bd708362bec8dc9207028e2f2421acbdd2521106e0d78bd7181e14c45e48b5d028e563c41941af835e29f420d9509076f0edc57d441b981e106c2b98afa883706bc8e08a7c876f303c1d9c00b17f106be09e80df181e06bc03383b3076e2bea0d7cc0f0daa303c8568819219a06bc0a3943305fa04349168afa876f0edc4f68bc911de051c28b86d9024e04f417e832f246a019c411930316be0d943cf806300d601b408686eb2af21d1c5f79143051a30343018e88876f481c0338c0f0f36559c5eb43b386ee29f4a0f8c0e81ef051c1d983b70896008c0da83e501ee0f6e8718422876f0a642ae8845108e05b48b08183134240e442e43b3828e06d41f2914f053215a437884a3017a192484a804500ce17bc4678365208d0d0e08d81b507ca479214cc55d05320d0ca7583b3113a046c0fb91e487670d0c2ae916086870d0c0da437980260d946ad434385320d0c289837915fa0bec03395110ab62bd21bcc29907ca0d0c1bc85190766241448384df138639fc77b8bd887670bec03683e501be004c80b4379948e29fc1bc82fb00cd0de606f85190aba05b49dc8013229e060c354811f21be0d9470f434590e221bcb5043438cce514438983e501ee1464a7482992d42439457a42998ad223a4033800b036a0bec1f282990663046c8f2429997f629dc36a83fc828f051c14c8af906ee426c605429998160a64603855f02da060c47f88fd10ba0dac60981b4828f0a6460388ff11fa019c2af81b518160f94289833115f2270c8e1816d240e2f5453d8183178e4a441bd810d024e34d441d91ef0bea479c6048747028e1c3c883809b07e62ada198c33105330d141a18af90f360a621a2cbd5068a29ec1bc83db00cd0de61a28a7b06862be490393a5178d0a6614c8bc6868b) (ReplayFast.packedGroup 6 0x6d45404045a51a0112038c067008a15548dd806f028e15840c1817301ed019e0bb8aff008a1b54968817700ce26dc022848315e9019e0bb807115fe01140bb807100ce01bc0a3856124b64ff45774071808a01c42aa91bb01ef4a345ed407180ce01bca19814680cf01bc0a3811b021a05dc0228071024603dc2888067028a479c3f3856f0aa62bd2033c06f028e046c03880f7021a01140338193032e108c09d8d2b098d065e02288e729a623da0c9c04511ca0df48bc406780de051c08d807101ee01149dd85110246064c47083e706d60e048ee925900cd064e0378147023601c407b80452776064c2a98bc311ee3fa20c9c06f028e046c03880f7021a200c02240f782ee01bc0a38045148e21c443784230276064a038c07100de051c08d80f715021b24022419394de50e454040f781ee01c408684c7008903de038806f028e046c0bb8045148e144407b856f0fc646940bb924f15fd03de2aa804480e305dc0d781d500ce03dc03781470236291c44f836b0326065c0868561008a15a421181d30c9a2bd457985530ea2018c03894c100c21d1c27684fb056a1eb497281bf094a1a3c10b41d5808a05dc0378147023606bc5238511113e064c08681d508462bd42a9856f0fce479c15493e115d90aa6022817715ea154cab787470ea201c43268af283ab05dc0d78aef008a4ff457f41af86d6064c0cb806f028e046c1bb837d06fe019c0d78a71177a0494473806f028e591421182a90c9a1d1c5ed95b1179d06be0c9806f028e046c0d781b5808a0434a7241af80de051c022887114de29dc211864d2ade154c53a874708f64c14540419382ee06ac0d4889d03260df41b581b4832f05dc0d7836b032e06ac0d4889d06fa06d61a688e4835f01bc0a38117023e064c05f419780de051c08f8117017d064e0378147023605dc022886f113a476c48441778326248c0cb810d008a05dc288932f0fce479c0918144832f05b403781470ac2060a0bbc06f028e064c0578177032e472c4764197832621c4437912482ef01bc0a3819321c602bc08d811710e221bc01291b7027229bc0bb923e8327065c033819300de051c2b081b503aa45840d741d5836a065c033819307224a64acd8a6e836b064c02296572cb2268453c847715021b5496841af94de0d5c5384197832601bc0a391b90689064e0378147032e0bf40cb920700de051c0c9816d0f1e008cb50419780ce3c3c022419391ca4e944704177a34620e48bf940b0089058e28285512a2104761c6811d232d01be03780671036011207bc37706ea2bb2065d1e70a1501be065806f008a14142a8856f0fce1f845188bf28197032c0b183250262148c07b815c82c701149258192819712fc0cb86dd035e1f8c8d2816301964664947870506d6193c70b81b50ca20754a0188b9013605dc57f41d5a9f62bf20dad4fb15ed032e0cb80450a0a15448d480cb035e1f9c3f081970dba54d457f40cb819654240d781b511722a020dac197035e032c1c287e723ce1f8425f925f008a1d643a3927513e1058e0d787e723ce065c065806f097e01140da89e523562bcca84838514ea49d40b141b5835e1f8c8d2819700de53ec8cc8af2835f42ac0224197808a42ac45c8bca82c71d643a340ef8fce1f843f2917f0fc646945f440cb8196058c0778197086a1b7402285050aa206bc9c9846917a106be1bf94fb15dd065e03780450a0a15440cb856d0fc646949488bd9179e0b2c25081ae832f01bc0228551096211940da8905120e2fc45ec8c0325220f6441c819715fa0b0c96541978dba065a0dac46500de0b2c21a81af808a239c4728bcf17a64b2c57793bb0f6229c20b1c0cb008a058c0d78bd913c246ac57781b5226a2f4a0dac04508ee01142a885050ada22e45ed41af886a058a0cbc12902d6109422e4163977a277c022855123762bb40b6878f178a11dc9a840cb808a032c5de816313be0f8c576816d0716065a0b1c0cb01df03bca7d8aec81df01142a881628197011421a80cb13c253ec8d58aee819710d402285050aa212348d5856d15de1f8c0b691a50f1e14b45e9406f835e1d1c03780ef036a01142a880cb240a1f8c8d28505097e07549488759071646a457741d5808a277c5de83e315da0e2c3ac41af80de03bc0da80450aa2032c90287e70f5e121c28281af13be2ef4340850d07c6193c5e28abd15d906be0228551240a1f9c3f087e3234a141478d929117b501be0da80450aa2032c90287e3234a199c1f284bf0ad205cc1c187590e8e01bc8cc852d068654243c78093095a29e490089e880df12fc06580450aa248140778383036a1fbc39c87590e8e277c14f806e832f065c3c780b923f62f12077c1af070201142a880cb240a03bc14681d51172064a077c2ad0e8e01142a880cb240a06d43f787390d0618cc4f3806f808a121c03780ee855b06bc25f809b056648220d7d207036a032c17d83430e8e0ab40d74343936e01142a892050fce1ebc243850507fe0f0c57a42fb819601142a881b5237601142a892050fce479c3d784870a0a278417d874707fe0f0c5e842fb808a14141568f0114e106d617d80450aa2032c90287e3234a0d0c5e5919903690d0e02285690196199c38882fb03260c941da42fb808a154406592050fce1f8436a920c85331b5486688192a69032e06586d515ae)))) (q (q (ReplayFast.packedGroup 6 0x884014804505322abc31a81108533010ca7d92f7044200a402286370532044452742998ad2002c0148045008618dc97b822102222ae2021d4fb25ee49842b48043166a08ee663800b1961010e11d80bd25ee4d542af9261053233642338ce70052011432482a90c76010c8d08d4a853308eca7d92f724c202f42b4822100520114559829909623fc4157846715822cfc36a8125055a486c82842af805201142b480bd24c253ec14c823b04423fc4157884f15810abe21388c7078618ec21c42998532063212bc0f521b908ee930825704760ab6014836900890a660058b631699095e97b85691972331c658844b00162cd211dc0bd25ee4d54930823b0932336c7d78ccc8477095c05e92f726aa49841108029008a1f6c2788649055208ec47a941519b60be4563423b8052011405e926125ee4d5432482a90fb6140c2b48ff105560b1c04d83ad06d608ec0c6829917425464260423b801618ec11d8b4c85570bdc5d24257a5ee49840ed860d017a4d5401480450c92095c154ccd919ce0f0c31d903a84af19242fa90471fe23dec4eb423b8ab2577a111d29122d6322a110c0172bd200a402285ed06d23aa2107c2451b4a077c7ae4209a0423c740f68da6840308d46b6418f9dfa063a0eac223008906fe1f28608835f16f4655419380224acc85441658056077c107414782ca051c0c9846d08ee335a0c9cf1102cb28cc0b2847508f228aa0b2ca33144e1234665414799be10642418ccc80870d840b98c808043080476140178086005c4ad8017008606bc43d8021034a06ac46b855505d2474a080c5550a1e5442021cff70b4206942c781ab0086046c36693be808700840808ff7021a010c9fe8f0f112d010e43b8511265e1f9c021893c820300841f3836b035206941b28a390aaa1bfc51e862f051a02b2010c017004204040b28193114e051c4a24193802e064c0dac39107cd064e49487ed002e21ec9d2920b1221008608081650326008400b81b5037e21a4b3e93a90d521c4a0dfd41f117d06d60c98101051a06942c781ab036a06fc11083a1003e04349368764837f4dd4aa7893c836b06bc44b800b110106be2d081a50b1e06ac9df877f02361b2a0cbc2ab00890086010800f282a2f040cb914f0d52005c3894197804205b42af87ed1fd9064e0d481ab02ca0dac1a68017032624a41bd837d1222482c4534193835206ac1b5834d06ee0dd41b888a3241624320b2c01702c9040600b810102cb254c0c9801702ca254a0c9c37706ea0dc445a891d0f3624da0b2c9772a5e2652080c1a9034a04020a3c00b12b5040605685a10b1e157c05985210a321b1c3b98e7c816716742c7857b125615f2056c2571426011200bc029008a06a40d580ad06d216740d2858f028e005c0598101130a3c3411d910f1f0902b601480450b4206a40d281ab02ca284c05683a722621102056c029015a01120b2c029008a0ea4056c3690159051e01480450b3a06a40d2858f0c96284a056c029008a06a40d28f2b1f2a386c11983a51575005e05681a903560d340148045034a003c0d3801705720acc42688cb035a3c7c77182f5121a0c641928877011a01ac6b940ad835206ac1a68029008a06947c18f0d015a06b415988ca820302cc014804506ba0cfc7ff83ab206902ce014804506ba06a40d58f8907562612056c1a503563e9a037c0ad0089008e0598044803f1e648f38795234a1c1c93d4019802206a49c440118046168c0b2801f07763c5ca74851b254604040c985550022214c454894310fa01b43a24011803e0eec78b8165254601bc0c994e70fde1ce4008801929d2146c047802311d221ac4558843028e583a0b2c49b0047065c0b2810100de007c01194e9254613c447a8193010622ac5b888bc82cb007c0b28022832f007c1dd8f17003e4a8c080801f0e36065ca74801f077600442ca858d0032140c28d808f00ba1814257907d20de37045e68f0307e6193c42b895f12d60a840df419782021c6c2c6859b0c86007c4aa894712b24b24a4484ae8203040400f92a30369040603794e70fca45fc00f83bb1e2e040401480452b0e220a080c01f0ac201bc1dd81970fce0404269810d0085065ea73806f803e15841dd810109a6043495189970aaa53a428d896f09e23c5c44d802329ca1d44460806d11ea219a00fc023035e065ca3193a9002200642af95b7011e16342ca806f0c0a007c2cf86c5077642346e4907720ae0fcc4b5896f10ae218c1b382a1008a0aac7f34197803e0e5c389806f80de06ba00fc01f035e22140cb8946803f06bc0ea801f055200a44429652803f16342cd8643035e008c1dd8011077e007ca7792ef092243049bd8bcd04d609dcaa282092b510aa64ae89511286448c4ac41d5835e008c24b8bcd0c9e0754154870f12ba25444a1930b22d23d0a154c1d5004606bc24b859f0b1a1b141dd859b20ee420c21b90910c9600a439741d5a0e606be0d7859f0b1a1b1420841bf9a6614e20dac19729f6064a0d7c0290b3616340d786450e2253dc2cf858d0d8a42420d7c49b032f00a4b29406f8046125c0374193929a265a0bbc2af0089051e01183bf077a3cfc05c88ab00da12240744145848a3c22091c329267a3e0411e8fe281ef06842b84071872a1c64735406f8cbe2f32033c0e101ce4ab2022c06700de051c038811b008a) (ReplayFast.packedGroup 6 0x37420b2c3df02c9074618c818b0c021aba0b2c5fd03a105860ea825d04de09cc06c865f0352058427d81650cbe125c155834300520cd48818fb7063d13ee24b84fb0d5d14966a88d5503ba353a27dc1a9016a157c83982a30af63b940c1960309f5059624b967c82c300a40ea80db0e32147412e826f04e6033406c865f092e058487c86ae82c300a4196849721f214940b083e52cfa1cfc7ab8f131b4240447d6900f01ce05920b0c029065a3b9436381608a4b00a419685b702c1147606686ce8a1b027402c802482fb05f41aa450b99e233bc2a644fb89de5072273c2052d2910c6228843089bf173c66a44d5899217b2269c30105fe0a0a266c2ab103e0c62263c117076500b671b8e2f1b96353c0168e30896b1e543cb90f1234a45fc8c9916289630cd427784f112cd12be88b85bf055d12b631082ae86af042c01242dd823e12dc163834500b60d5a168c5a90b9e079c2fc42c585ba0b1433b82d0875f16ac1f785cd2471010e1d78a5900862a743e88625064a1564256404380862aac3ba804315560ebc52c837706ca0e3474e43a586ca0e92256c3af14b2010c5b48aaa894b0c9431243af9122129454e83af075208ee11d9414894b010c555956715a9010e2528042864b0c941d4804320462b341d8c51909bd0c962568acd064a595c5a643258ad21c4467388e919420c94364836b076112b61d7965716ba12b42b482310202461c5aa44ad8ad20d9411843af875e1296014836922022b521d7caab02022b52118cc95075e32a2117c231045d063e1188b9680af08c40c7404580ae011224dd3c1008908a61148044805300a402244958462437a1bdc37b0089121e1188d24890308c4706435d84620d72216c231085911ee4568044862f0c5c02244798a4e011223ac63900890b06160804488e308c4885446f84624512149c23105250c6618c804488d708c43fa446984624502101c231040511761189332889f08c4b18444b8462455a223d5a5008910e61189108886b08c4b31442584625942211c8990089106e1188b6e883308c4aff4411846257121ffc2312a8d0f6e11894bc87af08c4a6843d5a74e01121dfd4af00890ef629f8044877708c4814438b84624bf21c3c23121f50e161188d4286fb08c484c425584aa01120d8c1b1008906f611881bc84930924022424f849e0112129c253008909361268044816b02d40224247848e0112113c227008908961128044836f08c40db42fb8c7e0112158c2b100890abe118864a836706cc02242ab8c820112055c0ab008902c6058804484770e441744223815e0f6a088c04307521c4c088822325ee51449aa8cd9198e185467342238daa454c04182230476095e9dc8bb709e2095a11dcb352a462cfa111d451169a26341578bb682231c4c50b8a430daa290c3ff9451282a546c2a740438752010c08883a914862184516800b138e0e2ca0a41118752157c0888223047629644488e7f282a0bec54e810d0eed08ee1c2948e844700a4022823b13322d5466c82fb1cfe088c640423b808608ec59f80292ab2011211dc029282a59441c541118752157c088857b0a3e08ec1d4811106fa453c1558ce712e633621bec3a90abe04442bd8503229e59f4014804515aa2b341dd855924b604349f24111830a0ea41be800b070e04421ddcacd153a15641b0933922d61bf2088d07b12f607dc088818c870f0ea41be800b0abe010c0148045070e32c43248813092231b4666925b017600f486f95c510810e1e1d4837d0557049400581850752157c0218029008a1b5440992a918da0aac92d82b3007a571494e437d830a157c0218029008a0df4640925b021a00f41c38ad50776331c0368cd925fa192431d8d648777124466c864921be43bc31d8dde870f26640fb8ce706d2156439b86fd198e20c424887b919b20704670437d86fa05ac014804506c248741c38e9c876f00a402283b586d23aaa1d4ccd707520e5c5fa438b87160ba21c3c3870c490ece8ac834487531c5c4908ca4874f575402243a58ab20ddc8b64385870a59bc1c4d0230e350e16b4388bb165207dc5a68b55022300a4088804483ef55d478b81f72c9d0e0eb3d8cfa87033d7c6d4902d205e524c81840058eba0012133c181255d04761338ea51c5609047344011802204720fbc01103ed015e008805681a700440694229802208a21bfc011288d0dee008870286bb00443d2435780223ca21a2c0111e41066e008819a8687004440a433f8022287a194c011269905e60088178863300443c942fd80223e6a17dc01113850be600892b285ef004444a42f58022459a174c01110b90b2e0089346858f0044aaa42c38022209a0bec01102f90ae60088422855f004493342ad8022460a154c011232d0a8e00890d28533004486c42218022436a0c5c0110b490096008802482230da454640bd817a062c0c682990086088401480450c6a3fc4151811115850a8e36a93f12419062e021829903160f0c01480450c6e02f497b935524c200a4022864906d240ea0c5c043053211f401480450c6e53ec93080bd05522d3c324818b19ba12641b49040831700a402286370316596c2f98c4905462ed2154c043053217bc23e8029008a18dca7d80bd0ad21b540058ac50316193c8438b42853353ec97b80bd0ad20a64660818d00162cc214cc04325ee)) (q (ReplayFast.packedGroup 6 0x294060855b2a5e0d948d6951106d620bc28185171a6e0d343bd8a550de60b3c93b82ee83470b740d183650ab632420d9c2b10392073476c8319036602b20d1c2dd072e0294060816b139207041f2836521d62d3c28c83312b363a2c5a38b0d27aa0bb419a83a709360ac442f95db0606116429e416b8abe029405784a30fb613b40b98183229e008c2c28121020e05ac00c83550a8e264ca348687267d05ae2af80a502e6060c251914f015e161409081070fb613a40118563057a0e740d1816a873b0e5c74684b1065d05ae1a693d51c064e6c6df40c19a82004a052c223014a128c97b914f01820ddc1b886ef0d722c5c36a885881830b74a9780a509461f6c276914f25ee4d5416e816b163a2cdc5a7835b26ce03045a4416b85ba029425192f7229e4d541ce835b0ab605ac3a48e9f1a1a3a8421987d6873b31ec63383c31d3e112c01140a5898e029416e83a5098e54bc52d8b1d139207041ad918d073a13948ec44c7874a0b741bb83710dde477c52543a5a0e60cc44ff42dd85ba131c8398585002617b4290818d072e158c1d2810d236a05cca668eb5061315144988131200e056c0ae803501220c2461a43a5a7b60e945a044c7898e088e11180128a27163c0d2859d055e284a263c2dd031a131c7a98a50898f0b740c6837713b2131a16ed07305ba0cc42ae914f0a26147434884a30d520dac1ba94cd1d1a2c140b989f710bd0b7685882dc8a3b131c289941f14a1144e263856906ee553c6098700898f2b0c5a084c586ca1e0a0e0d07300262cdc06bc3770149004ea0a9073021a070406b82dd00263fc42628cc112da0ba41b5836522d9131600982dd0382035ca0a9073083206344b182e906d654ba20cc8c52829004e00982dd1fe2070406b9415021a13143e5882f23590de617b834480270b74009854e85bb113ca0a803d20e6453c34e86a9002e131c03780a1083202b2009c44f0382035c839816d05ba01bc04e83671f663f1c35480131c3d0b76a0a803d20e60b741bc851311da4c8408a898f22b1144ea0a803d159e225c26343798382035c839813d00da0de216ec1c101ae505428e8519002e0ba416e836b0da2493c28987c88a3b144c868444f8382248406b41c18abe00a43878be5089d035ea0a855f0382256c17480d719464584556920b072230b49d28c5c81af070464b855b20e632344ad8fb1096a505401e810d097e34a41e183cf0f9a1edca0490c900de32741a2849701ae59f4556959700da36ea0e0c4b5282a04340e08e0b06d613ee00b82e88383505401e907309f606344a78c8705d20dac9278839107a1ed43e081c11932125cb3e941f154d07060e0856b017204ca27dd415007a157c8a79161022e125c00b82e906d6493c41c87b509f60704a0f8aa289f7507c55241c1838201bc1d944b5a82a2144174836b143241cc6098a0c88bb20844d94449991a382c64343df9db635ba0e6c5930b0e0adc0e641d183a2364a1ccc69f176d09061208b8486bb0d8c1a5cb0b189d0d266d783491dde09147c54349847208f478c42a9869618a2109c5371445083e5028e6f1bb603846b040a586ca12d492c4019892e197c00c8fa880af071c14a824108fe2b8492a8ba68097368c791804b041e188a025c20f1ae1006624b826f04ba1474b3e804b00ae00640ed83351eb1015e2af93bc8033197c066825d0a3a00642af839909020f7c02584971ac259f406d826f04e602940d480570bfa1804109835d08920d2422d838505520cba224c55f0a92264202bc4972cfa15a44e98057136a002c4ee43df8ac64d7c97785410a8e117202bc4972cfa15a462380571dfe0ddc0058b908733012c24b967d04ba006428e80db04de03342b4938308921c3c24082172302358403a8c4713a6002c7c7404b892e59f432f825d0032147406d826f019a012c35793830c421c3c24082170f42460403a82af0b7e071c14a824106870d9c6d5424195be55445ce41c7970a11fc5c34075939e267c4da954f13b9012e1a18019019a197c24081c7073208fc12081dd02c236c482780e700961b7c01587630e5a01d41f283f12d1a40ea1ccc1c700320d0c0b0865f019a097400c848108860f7c1cc8d99048a36421efcfc1048a3f821ccc1df0cce1fdc30983691f7d071e32f80cd04ba147400c84810686125cb3e84430cce0e646b78f0700961744784870f0d2e3c1430986570fee20140ed871f1df6183c0e343998cbe033412e851d003212041a180db04e6110c33383991ae63c9c0f187f70c263c9434b8f2a8733090c24b856902c21ac477f8d790e1e0e6407387f08687006428e825d04de125c1a183df09f63b8c76f82431dd21a5c5db44fb89f63d1c1228f4f0d2e3d4227dc23f04823d9434b8f6887bf3d34773823f1ec50d0e24b865f04ba006428e80db04de03342b485e90d5e120410b87a1230213ec1ef834307de2eec56f44fb8bd2085c3d0918107be0d0c1f78b9287bf17a43d082171ad63b7c1fa891686870d0c6648f48868708fc6648f60842b08fc79941d1847e35d20b2c23f1e61058631085b5055d006600c81610a3a097413780cd0052125cb3e832f0426085430180b5263900660b0822704ba197c24b81a902ca07443708018863f13b424b87da80330364139826f0352125c32f825d044e05840b281d1016a02940d480190586) (q (ReplayFast.packedGroup 6 0x4c18a873f07aa1aa434f86a505be01ac11c8d6108220064020841d01ae071a035c56901ae30bc0358add170e1cf45c842df802615a416f43d5856e0af41588315090e1cfc2af82bb23ae2edc35083d5069608e66c2853f048a08e46c643d5976e1a9c35082b1057a157c8eb945126aa0adc18a84870e7e0aec12c864107aa0d2e06b834a87ab36d41228dc6873313bc2768742862b59f435493a885bf035c3f84241991e02ec59041c788ca024c0e382412c7611cc6474241990611b4642404b84820af4009804a848309041b482b08483090415d82b706561c5480642418fda012e02581c1856e51741584075865a01d2025c65705ea162c2c382bd05620adc025868b0b7a121c0ec83d50822125414540c1890217d2025c62d05ea162c02580758b2a0b7a025c2b100961aa418a86a905ea170c2db82bd0562199c12e82590902192202bcd451a5a09146a3404b85ea16dc02582b105761c542f886aa80970bd42c785890b0e0af415882bb056e158c120852d038259f4243843303b2157c1cc83490a82183c00c80a709d610bc01e81730bba03042db804b00ae01d22e4c36714310706120865703821a4c17a858f0b0e0af415882b7001a1b3c01f8495091e19d20e0c2b105ea170429682410382097c813452d84820aec15b967d0665090612086a90a59079e8258db303ce3d9a296c2bb056e4ea41954241892e127435486a70d420bd415e82b105760adc14685c90b8a19f412c848127525144025824100ea14b46d3863b13a5172624b86a70d2a1a8432b82f5057a0ac415b85870cea191c36785c88ceb121ca4d927e8caf096c31686570ce919f62e283488ceb0ac415b945d069119be22287568caf0bd4158869f0b825802316c2bb056e0cb217ac2f50c5a1aa4b3e86568ba725846d585d28caf0bd4326c2bb0e29192e716824520ca3dac6f78db70cb24162039c64b00e63d046e3908f1bee3dcc83a908101c60fc422281df13a901ce1228f351e7237940398d7a8c97414c822903d1bda01cc6da42f585ea0ac415b81b7062a18b415d82bd0c8e3c5c19685ed201a49ac81246498c8219141228dc71bee3dcc8448f4b20e9191e02084ea8c8b414c826903d1ed2524c6da46419e7a3cd47758d7b29263d0231fcf2f206a091483442f585760adc196863e83af069c0eb82f48c7f0ac434f8369201918b615d82b7066618b434f900d05620adc15d8333036e18b431c869f1f1a08e478e4639895a0ac2316c2b7056206dc1d54627862a0ac2311c1e71c41185615e82bb056e17fc4e74385870a44e20e3c1c7139d183e1c3804108220d2215fc2bf01260d2c6b044f38daa13ca304cf3d1dd6079c6bd45ff8ece2e322fcc2bb056e0cd22fac203051517ce2c5942689cb00a4243855f09c9163601f858c8be3097c18a45ef86be315c8be9315024a01b458f45eb86ca0d7c62845df8c4e186c05645d393a22b7c05d8b9488bb11744d3802906d211744d380290ba618ec4d445d38df620a42e989a5234a4a444d1845d134e5384903899c8ba71bec2e989ab136620d49a28bf68ba71bec41891cf105246942e989af29ce26ca2e9c45d134e177c021931913651176acd89a30ba611722efc0290e1e26a429d863b20a5174e0b5920b135d1696027802482d705ac2d245b180a20a8a2d2c3650202461c4e4416b8b4a05ac8dc881b0a9d16961cb85690e2a16942d88a0b0b9b0d6c75545b18aaa1694364967706d64a644d245a5acea04044d945a3940e559c52045a186ca1bfa2cfc2b32d35166e03780248b2b177408384408b1b06f40144571883a33cc0a583dd057114ee29d857087bf00f40148bc1017a0032100c3df047e08022b8c5710c4200a415785bd273600a42c2ce391cee08fc7544573860252ea2b8c02927363932100c2011add15be159929d005114ce2998ea28a97152c91785ec80bb11940a390c300b90ace29d82b2874b396475082391c610ace1d282b328ba00a22aece311d860914750455189da13c403043ab9c523a541228e8a874b0eac14680291c520e941228e948a83400c80c82451e2914fe6b6823d1af114ee01482bb19a114e62de8e988a67396c11c862b1c6514c617494148a5b14b46fa8a63173e4b1c570452d94ce2b949638ba88a5718842e082ae80371884176400d8036003405b450d8a1a386a294c0411e2d149e01a803d02b100b60168e348a3b354c11c8d4e8a1b4e6c09144e58546060a227c7e3089d136605c92d4898f14449d9942e89633aac76b82451c75032600b80a9015e03241a244679a524b846c04459830600f420844238c42191a0bbc1770845113e99792eb09b243b2225c5532d1110d661f83a08867121c39f43af8cde0eba1eac03f1de50e965648e8a873b119c6a543518ab22622181c02907a90aa636082a885df069c28642ed886a00a216ec3050d7d0b5e1c683e705320d4411682d703150b3e0d586bd031508ce0f28cfe83130d9c0c440038466000a0e6c7cd0f6e0f0c2ab954a838317042dd86aa83470d8c158416bab36268a06bc0d7014a0fec0b5844f2752296c80f80a528a105ae052855f23ae4ea4a2890e88183455420e85ff05e90296060816b014a05cc2af89f681830294060817305ba15a40d1800b0daa070483991b5066204349ec951f166107060d182dd1c1e068c2b482dd0016) (ReplayFast.packedGroup 6 0xa2c67e838308d2187430f82668517188423442898b7a3b72122c11d004508e638a8e1a84574e6c2388ea91daa090c73b420984fa392a101c035013a16920f9ca2922790266153809883cf09dc13a81988383070484590890cda3f7a0e0d64d1fc619a433b8fe4817b3eec2598fc08137163c2ce8643018100a60148074801b0fec006405580de0b1c02a40298052026c21c801b0a7612c204dc01b0052070421680bd08d6026c3d440bd8382005c05e803f09c9070600d94510abe162ca4781c10bda0f7c3b241c7a10241f433b8fd8838706a428941bd80361c6a0dbc589036d042e11a8d8c817f02fc33c8340817f40fc33b8fba80370acc014856f003614ec08e803f014202fc1d682ed0b1206f205fc03f005216342e295c301365a6200dc2b30052006c1dd81c68037070c2b782b30a76028400d83ad02fe00f40d48029023a5a5c23583ff013607cca1d8117058e154413b80bf0215006e014801b05da0df408e41c3856600a40e181c78a7604720e1c56f056600a4273802901420eb41768589006a06f20e0d0f30306041c7f6417b8f5605ec33b866d20bd05ee0bd905c835b185c11941a39936324a0bdc67120c9057e1b88ada82b30dfc1a2414f805a1c6a097c2f90651046625581471d9103be1618320814f00b41664075a75259f481192bb09460c5434e84970662030405380ef023217b436784411a7e01d208cc5210abe158c0c1953d26a6056429385b081df408c18a93a92cfa1a7406080a70a42157c2b1852701de060ca9e93530b620562077d2bb066217b47549023062a4aec19885ed1cee59f4811831527521a7406080a70d224aec19885ed0a4e148408c806f01de0bf208cc2431da903bea5f82ac818306940d480ac814f4aec19880c10bda029c0778115006e359a077d67d2046128c95d85210abe158c1848182814f018c060836b20464aec19893552cfa4ea435185210bda029c0ad810d023204bc0778ebc825f4aec19883650891046695d83310bda3aa2060d0232cfa4ea43488315094603040b991b502320454085c22b10be2faa077c3f31d9d030606092bb066217b4077810d022a00dc68f967d2046128c0098719064e4aec19885ed092e4ea435185210ac60c2c08590a1213e4f6c0f3835f18b9042e06b902281df59f481184a30026030438c832725760cc42f680a727521a4418a85210abe158c0c1815b0a8a07e414440c1a5760cc42f68eb4814f157c098812f029e060c0b982a3021e00fc3b240758abe158c056817f014e0aa42a6406b80ea153c42881f700d5027e8d0942880eb01d450a850521561f9c3f091bf143101d62b480c1204601aa004c5610012047c02a407381a656e4012406b88ba2864428806b02da01cc2a78561030640e4174406b9432027c03585690fe101ce50c8075143201cc16f9415217e285a039ca1523fe27d40398a0e8183285425a87f0813f0b7c9468a1480eb11744de8125261d01ce36e835110b210dc279406b942e28542aa850f01de5124507405580aa060a016c1c10059015e1998e8a809b034c247404b82da0cfa01dc03f092900b6158803b013e01d40398057005a04c402586a10d3601ac15e82b1056e0034060815f19e61074104901b009a0d0c30a40c1855e063caf38ffd05c243cc17f962e80eb01cc02b804b0d421a2c34d803b00d60af415882b70b4e16f42df94651ffa01d41808369210636d482a81c31ed101d620e820920360da4632804c80e7015c15d82b700e5012e02b82bb056e012c039c2f50b1616f403a404b80ae012c29c8073005a005c0bf82b70262012c008876080e7015c0168131009600d415e82b1002e17742de8453090e0034151801121f9012e158820300ae1a2c01d802d02a6012c3bf82ff06020a2a02bc627007700b409e82bd05620aec15b81a904be096c12e8259014200ec06081a30d4a1a9c025813100ae18fc03985b900820f4c0d682a3055a00940bd81c702160b641c241c799d652820d6d4fd00c21764b2f41a3818200ec12c825d057a0ac433381a30c8e19220d1c06b0c99030601682b1057a104429482b1057a096401d869b0d3e1a8403582b719e6107431c85bd2106030402683691b5503060d686088077096412d825f057a0304158402d856200b4258802d057601ac15e8eab05620adc34d868b0d4200ec12e90f9034610440b9804108b2107429b845f06c60afa0d1c2bd1b5900ee15b82b1057a01ac016869b0d42068c7558425090e10cc28e81c7083a00ec0a5804109ee0a8c1e984ae838f0af415882bb056e0d720d1c3a50a663aac2df84330a3a10741fa80c7009900b615d802d056e0ac434f8335069100b60168041057a13aa016c2bd005a13ac158809f8d3e4e82016c03d005901365cc8f77172500b6158869f013e060c29b93a104ba096415b82b1057a1a4c354869f0d4a068c031866708be00b48ff804a805b10742ae802d009a174c6eb404d809a09146a4409f813e068c03186a50d3e1aa434982bd05620aec15b866702e605b49d0825b04ba09641178611038e23ac3258e9c838f107402080b683470ac434f806b03461a94354855d2742185412c85f91a45068e352869f057a0ac415b86672742097412c81c701260f940d18d4c809b09146ef8e47009a3b2a0e3cd4f1ab609146b2406b857a0ac415d82b7090e))))) (q (q (q (ReplayFast.packedGroup 6 0xb6e00d8b2a859f006c59342bb80362ca2114c01b1605088600d8b248437006c587421380362932100c01b072907d600d8c2c8377006c65441498036329a066c01b18b5023e00d8c2880eb00b403a8497001a43d203ac5bb007e01d4301911e80eb006432f802d034a01d414281f5029101d600d80190cbe125c0d2803f009a16ec06d80cd092a0b648a7807502de023c0dd85fd040e07d410081a504420b6c11442018036197c016800d00ea019c22185690cce084c167801b00ea15a41b282008427006c7528da500da0d94617400d892e003434b8685043500360068212843716042bf84ed08ad084e01693828403006c2f78c2e801b1a1c34f800d2302125c6648213003208047b7861f0abe2642109c00d0d0e1a7c24b82550426027419f831f08b6151c05a914f0686086c1cc831901b217b4361421b801a008c34f8255003601d48c0832f04360aec6ac432f80360cba1a1c4970d0e0c7c7c9845a867f006c0d394410f42035c4664213892e1a1c7d4400d8036125c01a800d0d0e084c19f8075011d0cfe0068687067e0aac24b914f26f50cfe24b8213006a0cfc24a9216842703c47d4400d8426125c2c782ab001a080c33f9463067d023e047931d07c21182109c497068603c42c082130afd0d0e24b882d26f60cfc1299382867f59f41c54315a50e07b431141618d2e0582185c01b0e2907fe0c1877f02de05cc87e40558ac201520d7c56103024e6c3bf81af2275063e0c782e90036063c2af81ff08e200b418541ff9d32063c0ff802d0036157c185c71b096107fe0ff945c831f1584115818f273657042c2422b84560472174c02d19a10aee00d834a84af021c03342018402065620e806683273b4476483ef1d7d029600d80a48323319434e81748293550477285db0b76062a088c0b50325020e3198ea480cf006c03380830e262482033c1110106035c03341118036052415d871328a2157c2be84f1061605b40ca836b21ba1c3412b856309d227ec25481910dee58143029119062a0a3405c8465022203ac75587312b1a0ba218ac01b0e26070466389d9197d0c2e00d82bb02921c4ca28808306162cdc5888b2d2a2e2cc2185c08311d20ba4755411185760524500801b01060d6c42a85690222157c38684a9143618cc7528cd106150aee00d85eb05750ba6041835b18cd0aee00d8b790293006c04180d702921c542e68c66830b0e4c81a41778036035c15d4083803605dc0c280830ac2321c88e90ab0fce1f848df8c8c8107006c0bb8185010605b44a0818305d20dac3648c8c8107006c0bb83150106283458f8185190644548af830d0fce30843f0871500363aac64695c906d23b74550854b074d0c5600d8c5102ee06149fe8c8c8107006c58f8083191905de00d8c8302ee2c7c03a8aa10e7a32320bcc3611d4905de00d8075154205dc62893a523fe30820bbc01b128208ea033c067029304040c24067830a25b40bc8b3706ee019c0a48a252bd206846608505215627bc8d487e30c9e30dcae580b9071a05dc1b18e9c82930ddc46981490fc6572c26e93110172193c61b953308f505268af8cb280cf2cdc55c8377030a54dc41f87090c9e4eec61b952d024a144418a814900ce289465995710fc6572c05c817717be0a3c5ce4179830a0d9419f8ab9231630dc1c79173144a0d0c16a813912da50bc3f7879f02f2556c05a4343869a50bc3f7879f06ad0cfe0c291b9253233041b591b2830b006c6448185166623a46624185803606146628c89068630ccb2c833e8687006c644837506860d746624343998a0df459991b925320d0c65e437d803633144748c8886a302d42cd434186b63a8219fc341067e0404599433f86820d440808ab506ba0dac1b8837518c630cc39180cf01aa0cfc8f18cbc867f45cc510813912ca05b4163912d067e02d45a38cae86bb507c55a4357aab607521a8d29906d646e447d89d919790d2694c834386d62762097c041025d0d061a1834906822cc406b85090ca22cd21a4c01b068250540868349280a035c3898cbf04ae42ec2a743498832482c61840a5814a1c4a1a1c01b01ae0ec21a0c01b19760d0465b8075156232141a1954f165d0d0e00d8c85068232dc06b871319765054086945127b632d21a0d28d19750cc634b869906610b8e34e8cd084031b9477a83f5040205d2170c17305c50a2e170830705150cce180912b03b10cc681e8db507e241120d6ced51cc239dc72481ad1d9d0cae1268ff90509066e0b6819a86530a8c1ab42898a1a14ac144432182e608820d1c01b0346120c890431586ee234c1d0430b80de036c05a834480af006c5b6805715b223a45ba405780362db4196836500ae46e42f6900a80af006c5b6836500ad08761b2821c8613006c19542ff8ffa1bd217ec01b0e2a2482145c28b1d3108f61448145847a05144c08f2a828b0514af5423d9f8a05147f1422f8c564cfa00dc01b076d042e117810b1b3108be11e82431b0506de0db822e828b090c0a2415fa1420ddc0af42f5ac064efa170c307061e114a144c28905c10bb60098cac85c312b470d416182c2386a16fc0fd09010b668bb82de859f40247d58f55078a367a166c2ad2a7d0afe00d8712857b44cc4be42bb80ea010a15bc1ff014e093a000c5ab00010ace1eb8248856316dc16742a7872e0cbc226428b8776) (ReplayFast.packedGroup 6 0x180c1eb823c807708ac07d8cc9094200ea09fc5bf07a613dc1ee82a3095d04b620f806681f708ac09f8e15027e08ac09680670942455407d8df900d6531411e413f827e08ac01d8cd1045505ae34c8cd080771a7401d413f803e3a846ad80e71cd103ee0358df907ad03be01480428077007c7e28db5047a038401d8dec8027004c354869d01de04747158e411ab60af475140ef80260c2c24e8067220a356c75183f31d3d025611b80948027004c18540958b5208ca009c06b0026453c9aa4013805a4bdc28f842107ba007c479800d0026526a049c017012600f40128107003e025418d8e771ace03846f04095803e387cb52809501c2355c1728d4e812b374c1728dca81270284117806e810f09cc077403386163b72017c5cf03c237fa002c02f031218ac00f8e691c5600cc70f80fb1ab63adc015869d0526093472980051d4616b409f87530eb61d743ee87df033e390413e8ea70ce252a46f590b8800b00bc0c48e69003e00cc6ad8eb70d3a0a4c1268e53016a03ec3158e2b012a3a7c0ce875325fe532475380051c8100ce01781891cd2007c0198697010e375c07296071d41021e34b8035071257c2019c087005e00cc033809302ea00a448c4087805e00cc74f862b1c563a8c2d681891cd206141f28087033a1d6c3ef94a91d4e186c34387cf1d51021e0c48dad045d00ce75180350c5638ac0c48e69003e332448f8dad07ca10347298ea116e621b40728e411bae069c0fb95f0805f03cc0118245045e06a4147811d02d603cc0118245045e07b40d4828f023a38ac734818501fa2dcc75080c901e2018c74f817500ce4bdc043807b00660ae401783a0851f008c0579698845f08bc726424581e6008c1228e4d0c562e6a122c0f303da008c057828f2d320912147c1a900460b8c0358571199107b601183d71c9a047434b85b5084503ee315876d299237a2079c0ff1d4203cc6eb80fb1ab6008c01681ed10ea38ac70a8ea51736097c12c8ea71c82184c335865883db008c07d8d5b01e6375c02480ff1d42037c0358ea3070e38541fa93a11c563a9412f81ed00560bfc75341918c6610ba0c7d14f275906260538252830b38ac0f58ea28067021c03d862b1d5603ec07880fd00c6008c06492f7052e0a3c7508e2b1c9a06a415c8cf31d3e00bc574829d00861bb45d9402f806616cc6eb83e50d0e1a5c9e98ea71d4652a422283af0ff229945718bab1752155c017814282eb3a8474f83ef1d4505ae664891f00f60ae2096c3310321035606a8129831e060a06ac171007e05cc1ff40cb837a416a035c41d02ea019a00fc01f00d60d6406a80cb1371035603580cb025204b40b9816b0a9e158406a812906b227140c1810d098d05ae3c38128825b04a40358359137620740c489c4825301ac0b5845d06b200a44e2801f13f204a4035837306ca3fd2040c08100cd007e035801f030a04b403540d5803e478c06a854e86b301acacd91ff084a0d941b889f906b205aa1bfc36505a50dc68ff842506ca21240148531282a11741b5810d09ad0d6600f89f929ce1fbc3cf842507460a343f387e10fc64694287830b0daa4ae4985954d0c5e19dc32785e90a010b661ec8066830b06140c4c2d9057e2d120c2c8e9138a1e6c2d1412d8ad20bf206ac51905b20afc9dc40cb91d2007a03ac51f00cd007e06a82d914862194216812d052e032c00f89fd11e22724298835900e9007e06a920b01aa0b6452180cb003e28dc328842d025a0a5cb3889c881970354432842d06d60ddc29889c8803f032c96b842d01aa0b64521812d052e06141b1802908ba0e6c086801f1391032e43280cb030a045c08f80d2830b035416c8a43085a04b4014845d282a27240928188819702e406a802908ba153c0c294150195061601e818481972724a1f80cb0e95061624a812d830a272409686dd23fe27f2096c1851392035405a886500de0d1405c8a2f282a0434298836b05b2290c2af870b146e0dfca8a811700ce04b42a7418581aa00a40c2845c81ab10b4520816b01aa27240c2c4c508590356216836509e6219428689fd030a282c1c78b5b0936035416a8350830b14344fe842d06160dc40c2450da31610b2279c4f30a130c2c75540758722282a00cc02d032e0e82006c01900ea003401680ac856f00b487a401b80360ada11cc01b0471053e00d814e8a0b006c67a44f380361722120c01b048113be00d85fe80d7006c03544eb803635f21c4c01b071108c600d82308527006c1494071803601c2274c01b0e31057e00d815e89cf006c85b44e5803630ba25ac01b177d12ce00d870c8963006cb3f44ad80361cf224bc01b2965123e00d8948865b006c19644818036255a23dc01b129511a600d8b8c88bf006c45340a78036029a22dc01b10f5115e00d8b86889b006c647444980362c82220c01b192d10e600d8c228867006c649442f80362512216c01b1431109600d89f48833006c64e43fb80362a921f0c01b17110f7e00d8c5487ab006c59143c5803630921ddc01b18ad0ede00d8aa68763006c61343ad8036327a1d2c01b19450e8600d8b8e8733006c56e439780362e2a1cac01b17210e2e00d8aa2870b006c556438380362aa21bec01b15090d8600d8a6086bb006c62e435780362dda1a5c01b18a50d0e00d8a90867f006c62c4335803624a218fc01b0669)) (q (ReplayFast.packedGroup 6 0x1bc08b80090765033614a83630036018c21a40438462058c01480430376033490593a50c4906ee0b1879b03750b8e0648162837706ec312848102c608ec91d83a881bf037cae6409181be0242170c0df1abd0b5e06f84a685a7037c41b408d81be023205bc0df016d0b3606f84aa81bb037c06e410381be1d7a053c0df014d007e081801e8113022400f407b80f6007a12bc257003d008e011801e857b126400f40ff81fe007a15dc4a3003d03f607e801e80f301e400f42b5856a007a078c0f1003d0316062801e815f02bc00f40ab8156007a058c0b1003d02a6054801e80ef01dc00f40c98192007a0c4c1891d45051e0a38ea0827f06a409f40958cee025215cc063062908de0b782cc813308dc04c429d83f60cb2052c0a50615042e085801a836f06dc1244009801e0022048c3e501210a5e1f283cc85270f941e7428f87ca1832033c42100cd0a2e1e58066850b124c03342818816019a12ec40d00cd096e200806684b3180c03340898112019a122c5fb00cd08fe1e480668473105c03342338812019a03dc07b00cd01fe03f8066844f146c033421d87ba019a10acb6706850806108960682c70854100816300523d4c0214215842a058a100c163040208562b484ea840308040b18029098a010a100cb4d02c607c615f945082c70bf41d481630a224cbc3f387e12b9206ea0f6d5e9003d058e1d4816303e207b45aa832521ee1b220f8c16307520aec0dd83250501058e11883a903da058c5aa41ed87520ddc40d959b043a12920a0c1411b8104d609a912c83cf019c24f801e83a312740334085810a007a05fc0bf1d4907161829466835f36241f783f51b0d06067cf8f9d07e2362a071c41d00ce06040d780e31b2906be1f783f51b25060620e81af00cd059620e8067003605940c081c507e2365c11f8d76838b08547e84165883a019c00d81c503a20fd40b280e283a3074400d41c587de0fcc6b041af9fa6365c1f88fd0831f08fc71741899c6608fc73841819e6e08fc7e941479c6208fc7374141a0fa0fcc83741198922019a07ac2270075032e28a83230985024e8f383f90bce0502045c56901ae139202ec383274a023a02dce251a9e03846e5404b8a46019a022ce791d9219ec768403b8b3a177c01d808b015a187472694bf06a212f430f8045009616442cc83190046079c2b3856319da125ca48805d0402032a01dce4d004616742c88599015a0c642c4805b02fe060401d80f5097a024c2b3911881eb03d402d81810b3a16442cc80ad1c9a008c0bf80b500de0c6430e861f0bbe01cc0a384ab2c6d03d6056861f0c3a016c2b180291396099a01dc5990096011402d946b0b3a16440568e4d004605fc05a83190c3a187c2ef82870606099c46e84bd0076007c271820e80b7016c0d780ac8127005425e949b0aca446202dce4d00de16742c88599015a0c64022861f0bbe060c0b782e1012606f402d4093808a00a41978452811700d4a5f82a2809702b40d7804a80b702d401180730231012e2c8859d0b3216241909097008b16442c4804502e60b5a022c0ad011638542ef859d19a201bc05a804500960a1414381d303920c3c1a882a306520b34049404b8b3a022c0568cd1016a177c02594bf0972524415181af222d012e04580ad19a202d470a804b0b3a187430f85df23fe03d41a8804d00b6062468c8d171d4238c413382eb1c09062650e81470a3e063a07ac015097a05bca4d856503cd022e0568e4d05f5012e056804b05f61a7470d404b815a177c70a804b01160a1407a80d9095612a415f87d281eb3854676859d19a2187430f80b50546079a045c59d015a334405a806f1c2a33b430f85df039207b40c4404b8b3a02b466880b500de385400f80f505e6187430f85df097a12dc1a8804b00e633cc0e994bf095600a40e2808b046607c2045c1d305060daca5f82a1011608ce99484d3217a0afc70441c58a8a14d46988d271a7634e428585b30389022e1ab836107c2022c1cc41f1975a0e845d28b8109b62ba207ac1f1015a177c17d823901ea08ca11cc0ad050a0a2c1434233890e0274176823883e3076c056861f0bbe167470a8cd119da01bc05a818903da0a0c0f8832b297e1cfc25c8203080e148c1518311059907c60ed8591228e1e820f6c59d0c3a187c0e982ef054612f40f3c1af0a99062602280b5050a0a1c27181d3061e00a41948093811a024a0a7cec31d8a19b4737413f85f2079a090c1bd028903ee0b9835481e7370c1f8907081c73f3c1f98fd28037006c0a7403b8052048200dc13f0076038c43a806b01fe006c05381f101f603cc752414f8076038c09f887500d603fc00d8d9e8147028c21840f3a00a4004a498f5481c7038c01d82590465038e07182331ab603cc668803b1d56053c079803b027e01ac07f825b07023a9475581a90aea14c40c4845902e612d20c4c13f0c6e0622079c13f03da004c32240e3807603cc053820d1b3e00ec0798233014e083412e80e302d60eaa071c0e3003d03ce079803a846703ec7158c611d4907b609f803b0d421a6c03541899d3e3a8c3948e40829700b416940e39d42038c6eb413f808204fc20880fb173504fe01d802d008204fc1e78eab25ee06f209fc03b01fe453c16940f3856a03ca07dc2e9007708ac07d8cf3096e33240208cd1038604fc01d814b0d2e) (q (ReplayFast.packedGroup 6 0x76c75d403ba86e00c201cc0390076399a029c03502620b0c04680aa807700e473480310bb6076c27c803b04de012c1368e6b033202641808271062e01c201dc0310bb6076c05685b5007615cc18082f1003e1a64303403b806208c4183829c807300c401c805300fe007c0fe803b06020c1c118403b8062176c01c81db0076016c0f3407f806200e40ed85db04f20bc4118803b0602016e1588e9880a700c401c80ad03b6176c34c9146803f083c00f404b80620474310816108dd00e6018826f0072014c08e8d3d00fe012c0fe405383aa00e601c81db0ec100e60ed803104de176c01c80530602076400a913700fe008c02d81e91acd01fe018811d052205ac00f4053806209b42ed81a700a6443414c85b5023a0752029c03904da076c13790f9023a008c02d8e1f03d2025c6ae404b83aa05cc1a385b5023900e60ed80a10062176c0d380530ae600d40128237063d00c60ed80310072012c1f5818501625aac0d3805300fe02b408e803504da02840ad8025097a035418081d5092e03b206ac0ad023a026203fc039009602c4b5583eb0062076c03f822f01aa07ac67c8cf701db00d402981a700460d44151808d02a654fc0ab81510602566206ac04b03b608bc1f5803901625aac02981a7030a00c468e8d1b1cb607e476080d50462056c19d835100ee041caf240d5860e09eca5d8ecd04f2172c30c86731bba19bc89e40b183ca0774719407f80fe093204cc1d5012f01dc19c81b480ff012c01c83690309012e04b804b00fe00e401881db049202c204bc1db012311ac06a822e809700c4025803880ff00e401881db00be012e02588791c920794767405f8602017c72a404b809607bc270405f8b16161c199404b9c8a078c6b14039806239c401c86531c7a078471288791ced00e601881db00720c041964039807237f473482e71cc900e601881db00720fac0a9830903b600c401c8e251cd20c04b5140399cd211ac01c8301060e3994735849b01d900e6b0585870e4a017ca5d83091cda055409640319cce076ca10862b1d2a3a4c0f2867704c638fc018803904fa09ec1388dd51d1a0264728403981fa07fa018d42103b63a4c131803903ca38fc0298d091a163a5433b85a91d16090c060808d0122012c03f85870b26172c2f085e503fe3a5c098812b029a0974a9d83bf1c023a3c04b8e51006252ac101876b06f61fec3d3836b0bee27641e3407f83b63a4ca10826303ca38fc0298039011a024402581d902620574060807e8163079c11880b100ee0e3402f81a703e6014ca5d85e3006a05f4184815102ae14f20ffc2c5055907ce1f5803f2b8e359c0f78ece83cf08c40588077071a0a7460c40b184620cdc0588307183102c6118827903fe01dc0588dd7067a373a058c1ff046208bc181807725a607cc99580e103de07a405882cb1cb6388c0f38e5085970cf47458ea31c561b6c75441f380ee07f40f98f2d1d4507ce03b81eb03e6394419e8e8a83e707f413d822f00ee0b2c19e8d0f1d4e07e40f98ea08597388c67d8e5f0c5607e433882ad8d5e010a0ffc231045e01dc9698e4f04f207fc6e942319316086e1a6807683ff341c68281ff1aae014c0fe94c71d063a140f98e8103f239ea0ffc0e103de07a473d8e831c4e079e2ed85bb2c1613e4184860b046106d613781a7036a014c01a81b721f20284012811d046e023401141b59ba639946ab80e1036e43e408e802282b73ac471681eb1cd503b619c8076819b0014755401d8abe0332007c01d001e02da03bc077043606d4a1787e70fc257240ff815b043606d4acd830b03ce010c60f802d008605b426c80c90aaa01dca178c6f09061fbc39c87e522fe1f8c3dd80ed1706596463a82ad0c5e1682156c7210ad6193c12c86ac83ff079c0ad821b00860c2c0ff81b50d920dac01686548437056c0f3821581ae010a0adc1e700860d7410a85690446056c10d421586ba01dc28b9377036907fe58e84c500ed079e0f3835d00ee0d2c31992e883cf199c15f892082b7002c1a5411b8ab249c2066c075019904560f3914e80ef085403b8029036901de03b821480ff045415683510142029c94e407780ee005c0fb89fe80ef0cd40fb83bb069601dc077807f021a02d403782cb05c6056a03fc33503ee45c41dd4077866a07dc03b83ba80fb046c2b0807d03fd01de8b8810d069600d485587ef0e721f9403182ed04360cd403b848325f62f8c43f94f900fe0f7c05c863305460b6402181830cbe4d82176c077264246e405c83bb21561fbc39c834b09060bb403180e885db0d2c8dc83bb21561f9486692db021a4bec0258b60842b2a7c1a18215020206d210ac215008615a41118c3a842b0bb41a18365152a0d0c10a82a105f20e7a10ac0c904290be643b834306d60ddc2988a4a85db06d41a183650aaa494c03b80c916cd0b8e97d804a84770b6423081298cbe010a054c2d92b5901de00b8023015202bc1b4801b00ee0ab415181288463012c12b815a837700b402141b5836a2a6c63f8517067e54442ad8c6a836b467c58c91b918ee06d440b8a3118fd06d694c836b234a0e4c9478c1a800f10fc21d85af0772001a066c1e70af5010e066837f008503be1b4801a819b03340774163836a08ea066c0cd027a3a640b1920b065d03362f6801702c61464a0a82e3008614c41b5810d019a) (ReplayFast.packedGroup 6 0x2a4021802304aa02ec0608ea5016202647099080818319dc33c907d1be6384c0708dc4817702ac021824f00463f1404c8fd91c2651146cd40b19bee03846e340ab83e24cda054c5c7008e0f44140801e8133121424683650865008610e80810396008204bc285008502360468194812b0744021408d835e0602044c2d70d4604b203dc07b043501fe05e903f0ce2410a022c045032901ee7cc833b06723e1a02fc05f00ed01c60ea80ac80cf0034021405f8722126a029c1d500ed00160028e68809b035c22640458916050201bc043025a122c1698140804b07043568042802b000c00f847f091211cc665848b008602d400a865f009900060de80008043019c0ca8217044e4cda00fc03b0616000600180251cf20084000805301ce03946b48de3006a00dc768804500be010c126825505821acc7318e3b003e21b410440379cf2039c01b8d6880d711fc244843280a700940108022806f084474d4025804a009e01695d6804b009c0168043004a008a013c1bb076a0a345db8003091a12144bb8433004e061c327806f016a09ac1a295bf1679009e1da8252804b061c12f91128043001473c401f87a2064a001cec9057e007c71880211d7216cc0128e590cce00b40188e6f015a3b243438ec5014a000a010c01f1c623a841758ec721ae381200fc025003e009c010834f04a1009e127801f9cde001412a8e6f00023b0c01380251cb2185c01b8e6f000a00040d88ea1003e358413f827d1d5e390c19d821f0ed61c7c748819f125a3b0201bce6f000a00040d8825503fe24b47484027840a3a42012c07b1cde0014018824d1d8609247188037004e18c43aa8771004a09dc029806a806f01ec7378005049a00c401281d504ee09bc13982f71d8a014c7218eaf0ba201c408282f309d1009603d80a10352345c7508d191cde007c0028035049238c417282eb1d8e3a047028e91020e0b7401280370992014203dc25f1d8a091c1748ec30aba21d47608669037501ae002803103aa01c4152405f808a016e35a8042809f0964021400584560004002939b1c9a0474050862119a20abc12c85bf02ca00d405b8088800b000402780051c9a04743108cd1055e180402d40058456013c78585c1007e0f4402f82350009017e72b83ef07e2396c1ed8d52809f3a840a38243046a3b0c7858e58800b05d41ed801a800300040278e4d023a18841578001009e051c08e80050b6a016e2df818902ea0fbc0c7404f8062008c002804f00b60a84021805f01ae2e8a02fc03100460014027805b08fe0294764405b88d2115c8a78973072d013e2b48023000a12241858ec8800b0004018803b000a013c03780b500b60304056805f008601ac0ea807700e2039c1bc807b11b611dc2418b9f08062b84054836f04e638b203dc03b06f2236c23b8483173e2b8415b80a906de09141398d5d081e3ab2038c34100ed01ae018803b08d20004002804f08ae457c3f7873909de017c021805b015a030405a806f00d6376c07482771d8a09bc2098e4280d702e41a28399017602a41f0405f8002016c0568031009e02d4037800500760a8402981d509de09d409f815f1d5d016e018804f0002001401d862f049a016c02182a108d2115c277844b0aa638c472c87e50f6a111c21e84290856333a02dc031019a013c05a806f00020014155805b19e60f4c02f835f00ed017e11384b702e6496c9178017058e132c69093bf043a3a640e2830880b700ec02f84ef06b6016c03b405f9c623b2475c86970d0e06742d98ec112263b1202dc03b01ca13bc02d8ba308da2eac9a288da80b711dc2418b9f268a2b841bb95cb089d013e0008005006200ec0a3829509dd0016011811d047a0da4002403b8abe01d42bd40018002223474c40018c5600fcae3800100be3aec3929699223e09242d3803b1da9012e30b809480773b3c75e8ec70cee0fbc0d64001807e571c3158ed5007e571c0008ec7048601bc01181a501ce03946b3803b1bc1000675d80310c5600fc0d28d111a1e3a8c05f8ea10e4a5a640ba806b1d3e008c03780ed086e039401d80011b9900ee101865b009e08da018c03103b6012c1178475007601c40ed862a80a7053c51a8e750cf23b4a01dc031009600ec056943700fd00ee01d803103b60a3c01d805300fe00c4021829f04ae03f40ed92ff063e025a029c1db00fe00d401885b50076012c1178d031a02399c1008e6f00b608e430385d727e6014c02881510119014e12b807b0472165c9f980530611016e01885b500fe00ec02181db0096016c24581bf01e2175204bc6e71d2d01fe6aa803b00860a7c0ed804b045e008a01dc1db00b600c401d8ebb00fd00ee01d80310096076c117869708e900ee02d803b1829012e02d803103b6012c159807f8a4a01c603881df03c63892038c05b2d5238f2025c05b0062076c038804b00fe08e404c80971c7d0266018807f047201c402581db0132025e0ab8103004501fe038805b0ede076c03f8099012e3894175831f02a637f204bc1db0062025c038807f082a012c0ee8e310156010c34b868d1c6a38dc30987db28de38bc2d784370c7a20043ee88d9088611146e580f10536068a055c6730cf238dc97f8e34813349e4714409780e2016c60a407f80e2016c71f8e210ede076c18f815305d637ea038c03103b60aca02dc0310072)))) (q (q (ReplayFast.packedGroup 6 0x11240a382da818b04940628441031a1b541f440c5895a10641d2863b073901e60628079039d051e31d95290441041e08382ce823b070c011405787aa002c20c401b9e160a24b4b807b00ae006a083c43300160522041c22f0106041c08e413f8cce45d209dc66705a504d633394b68113199c17040438112010a095c667059904863338f7c806f199c01b404d809a010a07dc2bb008501de07d80768117022c02141138cce0482087c16300ed04260b08042820f0cdc0db409b8cce026a082c13500ed03e6111804281ef06cc02140f1a38201da076c66719a103ae92d807681cf0e9c03b40e5a68a01da008c01100ed038618e807681bf126c03b40d9866e139a06bc667080903563338112819b199c25940c78cce4a6a060c41b008502f61f380768177199c39340b1ab0601da055c6672bb902a63f580768147509403b408d96b601da041c33721f101fe379807680f71a7402140718cce1992030c6010085015e34b804280a305cc03b404985aa01da023c667057d00e61c68076805f0e4403b402d871e01da015c63502f1006e00d80e3046a0232012c05101bd00360008041001200348a78292801b0004004803a80030034016800900010036004800d2d26007a006c5bf0b7207fa004c00d004a00240e882be804b002411993b90019004e1ad8082801b00ac126805700120974140802b001a09bc13b81d500ee009400981bc801b0104015801500ae002412e8281001a085c138802f0cba0122006c0570046002412e8071059a00e4015805700e2008c166802f00120754020865d00ee0a0412e8025008e002412e802b00ae003401181d5008208940d4819b02be0182038c009050a015c011825d00e101867358d5d01c2376202bc247005500be015824700120974140801500f6085c0118057059a010c006802b03aa00bc126806104e6036c0af817a80c30024140801504660974011802b044a0754145802f0352015c166807b00e6158410b825b00c101ee004802300ae0974015826f00e306f4af14057801200ac011828104ba0754017802d049a01261858024808f09b4009c35f002500be12f8277005e00e634895e2805f0db403b402b807200540118049005e0024015823f00ae09a40234049805a012202bc4b7059a005c2b284510cc2198c0c581bd206a01ec36086bd04ce2d5a015c015004600e402b802f00120a0412e807f005a09941348071037a3db401590691be236e42c18f2e80ff33cc0564057817603e4024c689015900e6017800d004611941e08049051a065c0168057017200e403f80eb0e661cd43da87e901ee2e8c5738bb120ce155c98b407f8046012401682cd00ae03640048233002e015202bc0170012096c0118049005a0b3423185490a6e549c0cb825d0466015c03f831300c3018486b818280c31344aba82c700c204ec1848e9880ff0024024802d00860a042df85c30b3e424a02bc009009200b4021802f0502098402b85bf037a418c835866920d1015e004825b0046012401682cd08c6151c2a4826106a614dc1198313046201540e9810e8093012400a80ad0b7e03d4011800904ba24acaf14049802e002400a8233015a33cc011805501b20b3434e80150046002411980ad0b7e33cc140802f009209e402a80d9059a199c7318e4b1da238ec4368e788093027405680f50506261c02c82c71256387481a402f802a00bc02480f5015a16fc4958eaa8093052c017c01500ae00bc023c071015900be02b8047002a0024140825d005a09ac13281bd00573be46c78fa31bce3d140158049005d015e023836b00ae00b402180090502094c72d8e5d0cd2397a02bc01501ea02b41438283130e01bc2df8cf300b20b1c4958ef905d63842023c04706d60cec03b83e7284a0ef424d8015001208cc0b98d370a861bcc02b80ad050e0a0c125804105de0424266405786d634dc2a383e709360034011800904b6065c01682cd08c6036c06c835105aa015c1ba8504808f0cec03b836b002a01c4056802d037a002412e826b1a6e151c0b9822d284a0ef424d801524b601bc05a8107008e392c6b48e3b1bc6160c23c40718b7e24ba023c26503ae16fc056403981b60b32006c047001a00540168038808f0024140825d002a06f476880c71ad100360048281002a097494382b91a2500260118015001a01fc02380092d260aac038400980120b5c0068015009601bcb49858b0b1e010432f80730ac20bd40c140738a9205bc039407f805a00361698009801a16fc1e882970a320022025c5c32d250036006804780820a4a006c00d03e21aa4a28400d8abe158c00a80ad00820f4414985890b8612dc28c90ff02fe011c0068a3b05524efa023c01500820a4c28c83d10b8643fc0bf89790ac6010c2c580ad03aa18a446e80a30371008603f80bd0cf619cc82440158e4a076c02385c707a20954124824f0152199c12c80150d6a384c01280232bc609f40108e631dae3b440258e4a80433f8c7ef8f811b363d44168861709bd005639285c7008e0f44054824f04924cdc11381a5004202ac00a86912b9e015200ac227034a008c00a80548157074401d40218e4a171c02383d101520964037824f00460c2c11181d1001a008406e40a9815606f405580a90086093c0118255038202fc05d80b0817f02fc04c81c68177115416640b18156) (ReplayFast.packedGroup 6 0x82c02285c3222249b4284809900ed00ce04a8009006501de04d82471f4201da051c5630abe17b44b884b70a32133c35d909d008215ea03ec31f00fa17b204ec01703ee17b201fc23d004500c6071809d032a00c401f80f2813f029c10580ee8083002402080b6813b05040ca4001827e0002015c02b0001004e0098000813702fc00040998132000204bd3850001025609d8000812704d4000408981120002010c021000102460958000808b0114000408f8242000201bc037000102360c880008117044c00040858136000203fc467000101ee076800080f32344000407181ae0002035c0d5000101a61f1800080cf0334000406587fa0002031d31900010186063800080bf22bc000405b8176000202cc0ab0001015ea3b800080a74a5c000404f83720002026d49d0001012e15080008093194400040478c6a0002021c633000100fe33c8000807311f400040318cf60002016c4850001007e2468000803701c40004019a2520002008c0470001003e1b48ea4800f1d3c000400580021194245801e800300040078511232a00c42b0800f00021444002932f0fde1ce43f391e70aaa004402680510306005c08684c921ae474c9c88019000e11dca7a80e900c603bc02a821d025a013c1ca4007803200c40008005097e003c288932f0fde1ce43f287b50aaa013400d8483000603a4016806d00d201945ac80970a5e059c0b4848f000d006e0078555006215840008051030604348e9804d088100660078555006215840008051030604348e9804d088202e400780010a22001499787e723ce00c42b0801b00a2060c08693910022435c26480170fca155402684832b12000c02a802d024a050c8fb8063012e087400c80432bc500b6000802d006215840288183001e155408691d3009a0b6a019c22729b100b6026800f000a00cc24184410062006c035822702da0004008855523a64ff491d810d087217cc01680b0806700040078511009a428c3f387e1006646fc2204033801e154c00090a30fca45fc00891bd2b121be40dd805300be18bcaec80ac801f00cc026801b086600040a486d52a1a0eb48ff800e8067013400d8106801f023c00d804d0292000492f8817234a041c927836b001d00c62f68011803600ca007c4fb26b900060008011000a003c1c28ac30aaa46b4865915e801f1b540088001000a04048cd838a80030004007835f01e1004601880490072006c0088ad3111600040b6803f005a023427d809d29b2041409740318022006c1f680308093006c0088383014a0a9a01fc01b0022559c1c1403980360044281803195a62afc5f083828023000400891b913fd004600d81492372006c1a483ac800301ec0268000801f006c28440018036041c0078001000a1124241855305b6143c2b695890fc9000600780011e2e0884002844909064dac3f2917f1066001400784490906000478b822126d61f8c8d2801106d600e494782288023014c007845f0376037c0088129050e02d40698049045248ec16d401180a6003c22481bb000a0f54449864f00b1000600284490906154c00d805700020f543278886801f016c0078f17009655d2007c05b000a00fc8af87e5219a1f8c0078011037600c40309311000a457c3f290cd03ea3d0c1d8406180a6014400b803900ce028c1ca809f072d016e002803f0906016c04b800280b7001401f915f0fc6120c007801103760c3402d83c500620f8423d806680b7014c0dd80050186513c327836b00b30a0c143805900de037201fc00f002210bc0dd8441006250e422b803f08710046a69842f03ee06848dd400f800a003c8af87e522fe01e2007c0050aaa46ec007843926020c3405c824108ca122411d400f8376003c0188456801f07241938131000a003c0dd801b00a2004418580610512048c02d82df043101ee00d8005009a0e0c109838b08b6154c241915f23760c343f281bb06fa45fc018836100ce01e631d836926e5019e01c805301ce01fc07b4057803604a4000404d85fa006e2b480f90052006c0bb84e48037015c00d804d000a4b1c01d405781f2015c10a844880af006c026800508da000a026c0f900ce013410a83d4809b019c02682150831013603385690016013200dc215012a00a407c8067000a006c224844d258e0e2a00dc067003615a407c80568037025401480f9000a01e44f182130a2a006c411807a803703e4002809500f2278c39581bb0052084c0368515269e193c2b580b908ca157c16d801b0a321adc95f822907324b941b5924f012620ea03cc7bf0fc2025401480f900f2084c28a807ba37e0b6a03cc7c3005203e40458739000a01b45f1403f80a600e4098832701c203da00dc449000a08842ab83c3039a1302002c01b037600fc07d8005004500fe17e801a800b0d9c002401b804606ec048803f003601e201fc1bb010a01ec01f80fb229e0cbc95b409181fa06ec057407b8376008c048807b01fa02be1b4800480f706ec08e81ed19e64e6c11e810900f60592048c02300f306ec115403f804601e401481bb007e0216185823c807f06ec01f8091037607241938085018101e6011807903760c2c041c23d1d5639e411a82431cc63c2c76b40798376047406480fb0abe15ec276808b004602bc062818300a20a8c03c8082818b03ec01180c90076453c033810d018a)) (q (ReplayFast.packedGroup 5 0xc017837d006a00140088003005e036441c917f0062045c08f845b0766322c0374035805e004400187d1042500c62b0802f004a0044001818302e205b410980690706453c02094d4805f00a401b402b800a154c2138056804b03240018025005615a4272402b800a00940648003042600442ad91bb07050096014801106be1422007c003002a003c1fd4011800600dc2b4810f00521392001c0030022043c0088003019204f4012801501b601b486e84f101b6437409b84ff09fa13d40998015282a00f42af80c90ace00c401583b306a20344050807b278a042a015c1ab035202cc0468d9d1d4a0cf46c6402580060324008855f00ce02248ff800f274a0f12008c00323fe0014021830b000604f4008805d000a010c00180c9005a14441fb4011800a032401680e5005e02a404880bd019e420403d81108007000c0088037000a157c25694510afa0884a9c80748007000c00fc0370abe01d4008857c801f00142ad801d084e01e43d98096800700140078039003e024c001401f801e00142af8067011200e40088419008600aca288427021a212c1d2400f85b6003c00a8036801f003c00280390616009400f8002804b001401c80950005003e2b2855f00ce0af4012800f07490096002806d0abe049409e84bf0aae0f0c48a80cb0592043468a8ebf030615dc028803511aa009200ac119007500160028365002a3a2a007c01128a100160078005004500ae2af8023030601ec0158050803f008c07f8082800b007c0028449241610e400f800508925054086842f0a620dac014838b024e4a3c41d91e728621102002c01f00520e2c002855f0882004436a806500ea15e408c844d0092018c02f922117cd007e219801f0aaa4af42204037802a0c2c74d40338a0e010c1e1811a806300d4012400f80f6011c00740158022005476e400d8b7e0134006401981ea018200ac0150b6e00c41068791003100c604280150b6e01642f68791111e12ec2b08019011e081c11380ad27d20284018856300520cbc1618071229d00c618585ed002a16dc3c8808f044e158400c820727d200c402c80ad014207ec1089111111e021404e95e3010e0cba018c0150b6e01642f687910032023c10381150116008a00ac03300fa0ad42f68037229e00dc02c8033061600fc43c8471002a00c201bc033006e0114185803f08e2008a022c0332bce1e4415e801a806f0164027403380fa00cc86b84d5002e01642f68077061600dc04d84b1008900de048809505b200dc43c820b0102051402a4077806617b408b803d00222f02019c0a300b200cc238809f011500ce2f6805901460c2c03e80330136) (q (ReplayFast.packedGroup 4 0xc1b280010012000c003939b004e00640104009800600140008009206e001c327800b0786004c011400b8006000401b80271f76012c00e40098006001c0064001803e000c00380010112008a000c003000a00040038009006e0af4025801500160f0c007835b04a63ee2007c003000a000401b82bd000e002400a800b0086003c01b855f01d5002e0028037005215a4008800b159e005c00140118006004401b802914aa005e1b28003006e00a402580071cd2065c0818f3a802b000c003806f006e157c2b1851929aa047c00b807300d5004e0028003006e157c025856300a6202c8bf91c500a2006c28c806a8003000c003800900b600dc327804d0c3616f4a7980150026000415e801b80360014001804b00a6202400884dd169d006e00280030096014c40491a52615005601b81190035004e00280030c9e016c01b80430786000415e804b00a6202c3da843c8023001400180110026043c01b4011800600dc064804b004e39a41ad810e801f0014086807f0029000e002801100060094016802f00560edc007838300d24dac10987e302da469499180d8801f0014017800300560edc019800e8057000c017802b09ca000c017802b0706482c01a402b806a00c408b811f000600bc22d8025002201a4015821307f604e44128158806b) (ReplayFast.packedGroup 0 0x5006e000401680390039000600280030002010c1b28ea48003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33530 : (runProg 6 (evenMask 217) (s33530,get4 s33530 0) p33530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s33530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R (R Z7734 u28 28) u94 94),(R u1 Z3 1)⟩,⟨Z1027,Z4850,Z1027,Z1027⟩,⟨Z1864,Z5489,Z1864,Z1864⟩,⟨Z2667,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z177,(R Z4090 u102 102),(R Z7839 u64 64),Z177⟩,⟨(R u87 Z1195 87),(R Z4963 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2063,(R Z5747 u124 124),Z2063,Z2063⟩,⟨(R Z2865 u64 64),(R (R Z7347 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z398,Z4350,Z398,Z398⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨(R u107 Z2241 107),(R (R Z6246 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),Z7428,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4650,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1599,Z5369,Z1599,Z1599⟩,⟨(R Z2486 u80 80),Z6801,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3572,(R Z7577 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R (R Z7762 u28 28) u64 64),(R u65 Z31 65)⟩,⟨(R Z1065 u23 23),Z4871,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1888,Z5663,Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4208,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1221,Z5012,Z1221,Z1221⟩,⟨Z2094,Z5775,Z2094,Z2094⟩,⟨Z2882,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R Z509 u90 90),Z4498,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1412,(R Z5269 u102 102),Z1412,Z1412⟩,⟨(R u107 Z2275 107),(R (R (R Z6288 u16 16) u58 58) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3325,(R Z7455 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4736,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5391 u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6840 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z7622 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3886,(R Z7783 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1108,(R Z4895 u124 124),Z1108,Z1108⟩,⟨(R Z1969 u6 6),(R (R Z5684 u102 102) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2773,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2773,Z2773⟩⟩,⟨⟨Z330,(R Z4244 u124 124),Z330,Z330⟩,⟨Z1240,(R Z5032 u102 102),Z1240,Z1240⟩,⟨(R Z2176 u58 58),(R Z5804 u124 124),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u113 Z2937 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4554,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1489 u61 61),(R (R Z5289 u102 102) u124 124),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z6565 u28 28) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3436,(R Z7485 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R Z958 u23 23),(R Z4776 u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1731,Z5445,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3684,(R Z7657 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z4034,(R Z7810 u58 58),Z139⟩,⟨(R u87 Z1179 87),Z4942,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2047,Z5719,Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R (R (R Z7330 u16 16) u58 58) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z359,Z4322,Z359,Z359⟩,⟨(R Z1305 u90 90),(R Z5200 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2222 43),(R Z5847 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R Z7401 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z616 u80 80),Z4596,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 Z1528 62),Z5320,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6773 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3501,(R Z7532 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z993,Z4802,Z993,Z993⟩,⟨(R u107 Z1828 107),Z5466,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3756,Z7682,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R (R Z7738 u28 28) u94 94),(R u65 Z19 65)⟩,⟨Z1031,Z4855,Z1031,Z1031⟩,⟨Z1874,Z5495,Z1874,Z1874⟩,⟨Z2677,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z186,Z4101,(R Z7845 u64 64),Z186⟩,⟨(R u87 Z1199 87),Z4996,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2067,Z5756,Z2067,Z2067⟩,⟨Z2869,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z446 65),(R Z4358 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5253,Z1393,Z1393⟩,⟨(R u43 Z2245 43),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7433 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4674,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1604,Z5375,Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R (R Z7588 u28 28) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R (R Z7767 u28 28) u64 64),(R u1 Z37 1)⟩,⟨Z1077,(R Z4877 u102 102),Z1077,Z1077⟩,⟨(R u45 Z1898 45),Z5667,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2725 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4216,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1227,Z5016,Z1227,Z1227⟩,⟨(R Z2098 u102 102),(R Z5783 u124 124),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2886,(R (R (R (R Z7368 u16 16) u58 58) u80 80) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u43 Z531 43),Z4514,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1456,Z5273,Z1456,Z1456⟩,⟨(R u45 Z2301 45),Z6304,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,(R (R Z7459 u58 58) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4743 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1660,Z5397,Z1660,Z1660⟩,⟨(R u49 Z2523 49),(R Z6848 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,(R Z7641 u58 58),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4002,(R Z7788 u94 94),(R u1 Z89 1)⟩,⟨(R u70 Z1127 70),Z4925,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2018 u47 47),(R Z5695 u124 124),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7318 u16 16) u58 58) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z334 87),Z4269,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1246,(R Z5039 u124 124),Z1246,Z1246⟩,⟨Z2197,(R Z5817 u102 102),Z2197,Z2197⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4561,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1507,(R Z5295 u124 124),Z1507,Z1507⟩,⟨(R u109 Z2326 109),(R (R Z6732 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7505,Z3462,Z3462⟩⟩,⟨⟨(R u87 Z967 87),(R Z4781 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1771,Z5449,Z1771,Z1771⟩,⟨Z2574,(R (R Z6883 u58 58) u64 64),Z2574,Z2574⟩,⟨Z3708,Z7663,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z152,Z4054,(R Z7814 u64 64),Z152⟩,⟨(R u87 Z1183 87),Z4947,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2051,(R Z5726 u102 102),Z2051,Z2051⟩,⟨Z2841,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4329,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u26 Z1315 26),Z5204,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2226 107),(R Z5863 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),Z7407,(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4606,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5324 u124 124),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨Z2435,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2435,Z2435⟩,⟨Z3519,(R (R Z7538 u64 64) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1001,Z4806,Z1001,Z1001⟩,⟨Z1840,(R Z5470 u124 124),Z1840,Z1840⟩,⟨Z2628,(R Z7109 u94 94),Z2628,Z2628⟩,⟨Z3761,(R (R Z7688 u28 28) u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7744 u28 28),(R u65 Z23 65)⟩,⟨Z1035,Z4861,Z1035,Z1035⟩,⟨Z1880,(R Z5503 u124 124),Z1880,Z1880⟩,⟨Z2681,(R Z7226 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z190,Z4106,(R (R Z7851 u58 58) u64 64),Z190⟩,⟨Z1213,Z5002,Z1213,Z1213⟩,⟨Z2080,(R Z5762 u102 102),Z2080,Z2080⟩,⟨Z2874,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u26 Z475 26),Z4474,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1398,Z5259,Z1398,Z1398⟩,⟨(R u43 Z2249 43),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7444 u28 28) u94 94),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z764,(R Z4684 u124 124),Z764,Z764⟩,⟨(R u87 Z1612 87),(R Z5379 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2511 113),(R Z6820 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,(R Z7600 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7772 u94 94),(R u1 Z44 1)⟩,⟨Z1095,Z4883,Z1095,Z1095⟩,⟨(R Z1939 u102 102),Z5674,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u62 Z2742 62),(R (R Z7301 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u70 Z285 70),Z4232,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u87 Z1231 87),Z5022,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5792 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2890,(R (R Z7372 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z548 107),Z4528,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5279,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6354,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3392,Z7468,Z3392,Z3392⟩⟩,⟨⟨Z921,Z4747,Z921,Z921⟩,⟨(R (R Z1674 u80 80) u94 94),Z5403,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),(R Z6852 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3656,(R Z7647 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R (R Z7792 u58 58) u94 94),(R u65 Z116 65)⟩,⟨Z1134,(R Z4929 u102 102),Z1134,Z1134⟩,⟨Z2025,Z5708,Z2025,Z2025⟩,⟨(R u63 Z2795 63),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z341,Z4280,Z341,Z341⟩,⟨(R u26 Z1255 26),Z5047,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2204,(R Z5823 u102 102),Z2204,Z2204⟩,⟨Z2999,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨(R Z1515 u94 94),Z5303,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6765 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R Z7511 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z971,Z4790,Z971,Z971⟩,⟨(R Z1780 u102 102),(R Z5456 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3715,Z7668,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,Z4064,Z7823,Z161⟩,⟨(R u87 Z1187 87),Z4955,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2055,Z5732,Z2055,Z2055⟩,⟨Z2847,(R (R Z7338 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z380 70),Z4334,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),Z5212,(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u107 Z2230 107),Z5984,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z7414 u94 94),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4624 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 Z1576 63),Z5357,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6783 u28 28),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3546,(R Z7559 u58 58),Z3546,Z3546⟩⟩,⟨⟨Z1016,(R Z4810 u124 124),Z1016,Z1016⟩,⟨Z1850,Z5477,Z1850,Z1850⟩,⟨Z2646,(R Z7151 u64 64),Z2646,Z2646⟩,⟨Z3765,(R (R Z7704 u64 64) u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R Z7755 u28 28),(R u65 Z27 65)⟩,⟨Z1040,(R Z4865 u124 124),Z1040,Z1040⟩,⟨Z1884,Z5657,Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R (R Z7255 u28 28) u58 58),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4111 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1217,Z5006,Z1217,Z1217⟩,⟨Z2084,Z5768,Z2084,Z2084⟩,⟨Z2878,(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z496 78),Z4488,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨(R u107 Z2269 107),(R (R Z6272 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7449 u28 28),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4710 u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1627,Z5385,Z1627,Z1627⟩,⟨(R u113 Z2515 113),Z6825,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R Z7611 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R Z7777 u94 94),(R u65 Z64 65)⟩,⟨Z1100,Z4889,Z1100,Z1100⟩,⟨Z1964,(R Z5680 u102 102),Z1964,Z1964⟩,⟨(R u62 Z2751 62),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R u87 Z1235 87),(R Z5026 u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4536,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,(R Z5285 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2316 109),Z6466,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,(R Z7478 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z932,Z4772,Z932,Z932⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5409 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6862 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3677,(R Z7653 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4020 u102 102),Z7804,(R u65 Z126 65)⟩,⟨(R u87 Z1175 87),Z4933,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2041,Z5712,Z2041,Z2041⟩,⟨Z2816,(R (R Z7326 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R u87 Z345 87),Z4292,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1296,Z5196,Z1296,Z1296⟩,⟨(R u43 Z2214 43),(R (R Z5832 u102 102) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7395 u16 16) u58 58) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z612 u80 80),Z4576,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1521,Z5316,Z1521,Z1521⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3495,(R Z7525 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z986,Z4794,Z986,Z986⟩,⟨(R u107 Z1815 107),Z5460,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3722,(R Z7677 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z173,Z4080,Z7833,Z173⟩,⟨(R u87 Z1191 87),Z4959,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2059,Z5739,Z2059,Z2059⟩,⟨Z2856,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z389,Z4342,Z389,Z389⟩,⟨(R Z1383 u28 28),Z5216,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2237 107),(R (R Z6236 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z7422 u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4632 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,Z5364,Z1584,Z1584⟩,⟨Z2482,Z6789,Z2482,Z2482⟩,⟨Z3564,(R Z7569 u94 94),Z3564,Z3564⟩⟩,⟨⟨Z1023,Z4844,Z1023,Z1023⟩,⟨Z1859,(R Z5483 u102 102),Z1859,Z1859⟩,⟨Z2651,(R (R Z7173 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3794,(R Z7722 u64 64),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,(R (R Z7735 u28 28) u94 94),(R u1 Z4 1)⟩,⟨Z1028,(R Z4851 u102 102),Z1028,Z1028⟩,⟨Z1867,Z5490,Z1867,Z1867⟩,⟨Z2673,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z178,(R Z4092 u102 102),(R (R Z7842 u58 58) u64 64),Z178⟩,⟨(R u87 Z1196 87),Z4991,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2064,(R Z5753 u102 102),Z2064,Z2064⟩,⟨(R Z2866 u64 64),(R (R Z7348 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4352,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1389,Z5248,Z1389,Z1389⟩,⟨Z2242,(R (R Z6248 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u63 Z3229 63),Z7429,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4652,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u87 Z1600 87),(R Z5370 u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2495 49),Z6806,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3574,(R Z7579 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7763 u28 28),(R u65 Z32 65)⟩,⟨(R u87 Z1070 87),Z4872,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1889,(R Z5664 u102 102),Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4210,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1222 u23 23),(R Z5013 u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2095,(R Z5776 u124 124),Z2095,Z2095⟩,⟨Z2883,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨Z1444,Z5270,Z1444,Z1444⟩,⟨(R u107 Z2277 107),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3327,(R Z7456 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4739,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5392 u102 102),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2520 113),(R Z6843 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3632,(R Z7626 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R Z7784 u94 94),(R u65 Z69 65)⟩,⟨Z1110,(R Z4898 u124 124),Z1110,Z1110⟩,⟨Z1996,(R Z5690 u124 124),Z1996,Z1996⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7314 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z331,Z4254,Z331,Z331⟩,⟨Z1241,(R (R Z5033 u102 102) u124 124),Z1241,Z1241⟩,⟨Z2177,Z5807,Z2177,Z2177⟩,⟨Z2942,(R (R Z7384 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),Z4556,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1490 u61 61),Z5292,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u109 Z2323 109),(R (R Z6566 u28 28) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,(R (R Z7488 u58 58) u64 64),Z3437,Z3437⟩⟩,⟨⟨(R Z959 u23 23),Z4778,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1742,(R Z5446 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z6874,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3688,(R (R Z7658 u58 58) u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,Z4036,(R Z7811 u64 64),Z141⟩,⟨(R u87 Z1180 87),(R Z4944 u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2048,Z5720,Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z360,Z4324,Z360,Z360⟩,⟨Z1306,Z5201,Z1306,Z1306⟩,⟨(R u43 Z2223 43),Z5853,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R Z7402 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z617 u80 80),Z4598,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1530 26),Z5321,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6774 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3505,(R Z7534 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z995,Z4803,Z995,Z995⟩,⟨Z1833,Z5467,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,(R Z7684 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R (R (R Z7739 u28 28) u58 58) u94 94),(R u65 Z20 65)⟩,⟨Z1032,(R Z4856 u124 124),Z1032,Z1032⟩,⟨Z1875,(R Z5496 u124 124),Z1875,Z1875⟩,⟨(R Z2678 u124 124),(R Z7192 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z187,Z4102,(R Z7847 u64 64),Z187⟩,⟨(R u87 Z1200 87),Z4997,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2068,Z5757,Z2068,Z2068⟩,⟨Z2870,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z455,(R Z4360 u124 124),Z455,Z455⟩,⟨Z1394,Z5254,Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7434 u28 28),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4676,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u87 Z1606 87),Z5376,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R Z7593 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R (R (R Z7768 u28 28) u58 58) u64 64),(R u1 Z38 1)⟩,⟨(R u87 Z1082 87),(R Z4878 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1899 45),Z5668,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2726 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 Z276 70),Z4220,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1228 87),Z5017,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2099 u102 102),(R Z5789 u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2887,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z542 107),Z4516,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1460 u90 90),(R Z5274 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2306 45),Z6332,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R (R Z7460 u64 64) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4744,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1669,Z5398,Z1669,Z1669⟩,⟨(R u49 Z2525 49),(R Z6849 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R (R Z7643 u28 28) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R (R Z7789 u58 58) u94 94),(R u1 Z91 1)⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨(R Z2020 u47 47),Z5698,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z335,Z4270,Z335,Z335⟩,⟨Z1247,Z5042,Z1247,Z1247⟩,⟨Z2201,(R Z5818 u102 102),Z2201,Z2201⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7388 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4562,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1510,Z5298,Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z6736,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3463,Z7506,Z3463,Z3463⟩⟩,⟨⟨(R u87 Z968 87),Z4784,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1772,(R Z5451 u124 124),Z1772,Z1772⟩,⟨Z2575,(R (R Z7053 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3710,Z7664,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4056,(R Z7816 u64 64),Z158⟩,⟨(R u87 Z1184 87),Z4948,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2052,(R Z5727 u102 102),Z2052,Z2052⟩,⟨Z2843,(R (R Z7335 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4330,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u26 Z1324 26),(R Z5205 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2227 107),Z5972,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z7410 u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4608,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z5352,Z1572,Z1572⟩,⟨(R (R Z2456 u47 47) u64 64),Z6779,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3521,Z7542,Z3521,Z3521⟩⟩,⟨⟨Z1002,Z4807,Z1002,Z1002⟩,⟨Z1841,(R Z5473 u102 102),Z1841,Z1841⟩,⟨Z2639,(R Z7139 u94 94),Z2639,Z2639⟩,⟨Z3762,(R (R Z7695 u28 28) u58 58),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R (R Z7746 u28 28) u58 58),(R u65 Z24 65)⟩,⟨Z1036,Z4862,Z1036,Z1036⟩,⟨Z1881,Z5653,Z1881,Z1881⟩,⟨(R u49 Z2682 49),(R Z7238 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z192,Z4108,(R (R Z7852 u58 58) u64 64),Z192⟩,⟨Z1214,Z5003,Z1214,Z1214⟩,⟨Z2081,(R Z5763 u102 102),Z2081,Z2081⟩,⟨Z2875,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u26 Z479 26),Z4476,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1399,(R Z5260 u102 102),Z1399,Z1399⟩,⟨(R u43 Z2250 43),(R (R Z6265 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7445 u28 28),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4696,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1615 87),(R Z5382 u102 102),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),Z6822,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,(R Z7601 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R Z7774 u58 58) u94 94),(R u1 Z45 1)⟩,⟨Z1096,Z4884,Z1096,Z1096⟩,⟨Z1944,Z5675,Z1944,Z1944⟩,⟨(R u62 Z2748 62),(R (R Z7302 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4233,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1232 87),Z5023,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5793 u102 102) u124 124),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2891,(R (R Z7373 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z551 107),Z4530,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1464 u124 124),Z5280,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2313 109),Z6356,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,Z7469,Z3393,Z3393⟩⟩,⟨⟨Z922,(R Z4748 u124 124),Z922,Z922⟩,⟨(R (R Z1675 u80 80) u94 94),Z5404,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z6854 u58 58) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3671,(R Z7648 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R (R Z7793 u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R u70 Z1137 70),Z4930,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2026,(R Z5709 u102 102),Z2026,Z2026⟩,⟨(R u63 Z2801 63),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4284 u102 102),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1258 26),(R Z5048 u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2206,(R Z5824 u102 102),Z2206,Z2206⟩,⟨(R u43 Z3002 43),(R (R Z7392 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z605,Z4570,Z605,Z605⟩,⟨(R Z1516 u94 94),(R Z5304 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z6766 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R Z7520 u58 58),Z3488,Z3488⟩⟩,⟨⟨(R u87 Z979 87),(R Z4791 u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1782 u102 102),Z5457,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2591 49),(R (R Z7057 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,Z7673,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,Z4074,(R Z7826 u64 64),Z163⟩,⟨(R u87 Z1188 87),Z4956,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2056,Z5734,Z2056,Z2056⟩,⟨Z2850,(R (R Z7339 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u70 Z382 70),Z4336,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1360,Z5213,Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z6012,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),Z7417,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4626 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1578,Z5358,Z1578,Z1578⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6784 u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3547,(R Z7563 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z1017,Z4838,Z1017,Z1017⟩,⟨Z1853,(R Z5478 u124 124),Z1853,Z1853⟩,⟨Z2647,(R Z7166 u64 64),Z2647,Z2647⟩,⟨Z3773,Z7708,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7758 u28 28) u64 64),(R u65 Z28 65)⟩,⟨Z1041,(R Z4868 u102 102),Z1041,Z1041⟩,⟨Z1885,Z5658,Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R (R Z7263 u58 58) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4112 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1218,Z5007,Z1218,Z1218⟩,⟨Z2085,Z5769,Z2085,Z2085⟩,⟨Z2879,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z498 78),Z4492,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1408,Z5264,Z1408,Z1408⟩,⟨(R u107 Z2270 107),(R (R Z6274 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7451 u28 28) u58 58),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z776,(R Z4712 u124 124),Z776,Z776⟩,⟨(R (R Z1647 u28 28) u64 64),Z5386,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6828 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,Z7612,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R Z7778 u94 94),(R u65 Z65 65)⟩,⟨Z1102,Z4890,Z1102,Z1102⟩,⟨(R Z1965 u6 6),(R Z5681 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u62 Z2754 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z309,Z4238,Z309,Z309⟩,⟨(R u87 Z1236 87),(R Z5029 u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5799 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7379 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4540,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,(R Z5286 u102 102),Z1468,Z1468⟩,⟨(R u109 Z2317 109),Z6482,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,Z7479,Z3432,Z3432⟩⟩,⟨⟨(R Z933 u90 90),Z4773,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5412 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,(R Z7654 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R Z7807 u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z1176 87),(R Z4934 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2043,Z5713,Z2043,Z2043⟩,⟨(R u87 Z2817 87),(R (R Z7327 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4296,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1299,Z5197,Z1299,Z1299⟩,⟨(R u43 Z2216 43),Z5839,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3015 43),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4578 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 Z1523 62),Z5317,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3496,(R Z7526 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z989,Z4795,Z989,Z989⟩,⟨(R u107 Z1818 107),(R Z5461 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3733,Z7678,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z174,Z4082,Z7834,Z174⟩,⟨(R u87 Z1192 87),Z4960,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,(R Z5740 u124 124),Z2060,Z2060⟩,⟨Z2859,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z391 70),Z4344,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1384 u28 28),Z5217,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2238 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7424 u28 28),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4634 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u63 Z1585 63),(R Z5365 u102 102),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R Z2483 u80 80),(R Z6792 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3566,Z7572,Z3566,Z3566⟩⟩,⟨⟨Z1024,Z4845,Z1024,Z1024⟩,⟨Z1861,(R Z5484 u102 102),Z1861,Z1861⟩,⟨Z2660,(R (R Z7174 u16 16) u80 80),Z2660,Z2660⟩,⟨Z3795,(R Z7729 u64 64),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3821,(R (R Z7736 u28 28) u94 94),(R u1 Z8 1)⟩,⟨Z1029,Z4853,Z1029,Z1029⟩,⟨Z1869,(R Z5491 u124 124),Z1869,Z1869⟩,⟨(R Z2675 u124 124),(R (R Z7182 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z184,Z4096,Z7843,Z184⟩,⟨(R u87 Z1197 87),Z4992,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2065,Z5754,Z2065,Z2065⟩,⟨Z2867,(R (R Z7350 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5250 u102 102),Z1390,Z1390⟩,⟨(R u43 Z2243 43),(R (R Z6250 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7430,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4656,Z724,Z724⟩,⟨Z1601,Z5373,Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R Z6809 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7584,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R Z7764 u28 28) u58 58),(R u65 Z34 65)⟩,⟨(R u87 Z1071 87),(R Z4873 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1890,Z5665,Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4212,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1223 u23 23),Z5014,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2096 u102 102),Z5779,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2884,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u43 Z519 43),(R Z4502 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1445,Z5271,Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z6296,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R Z7457 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4740,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1656,(R Z5393 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2521 113),(R Z6844 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3633,(R Z7629 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R (R Z7786 u64 64) u94 94),(R u65 Z70 65)⟩,⟨Z1113,Z4921,Z1113,Z1113⟩,⟨Z2006,Z5693,Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R (R Z7315 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u87 Z332 87),Z4256,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1242,Z5037,Z1242,Z1242⟩,⟨(R Z2178 u58 58),(R Z5808 u124 124),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7385 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4558 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1491 u61 61),Z5293,(R Z1491 u61 61),(R Z1491 u61 61)⟩,⟨(R u109 Z2324 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R Z7500 u64 64),Z3439,Z3439⟩⟩,⟨⟨Z960,Z4779,Z960,Z960⟩,⟨Z1754,Z5447,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z6877 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R (R Z7659 u64 64) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z146,(R Z4038 u124 124),Z7812,Z146⟩,⟨(R u87 Z1181 87),Z4945,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2049,Z5721,Z2049,Z2049⟩,⟨(R Z2834 u127 127),(R (R Z7332 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z363,Z4326,Z363,Z363⟩,⟨(R u26 Z1312 26),Z5202,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2224 43),(R Z5854 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7405,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5322,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6775 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3506,(R Z7535 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z996,Z4804,Z996,Z996⟩,⟨Z1837,Z5468,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7081 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,(R Z7686 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R (R (R Z7740 u28 28) u64 64) u94 94),(R u65 Z21 65)⟩,⟨Z1033,Z4859,Z1033,Z1033⟩,⟨Z1876,Z5499,Z1876,Z1876⟩,⟨(R Z2679 u124 124),(R Z7200 u58 58),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z188,Z4103,(R (R Z7848 u58 58) u64 64),Z188⟩,⟨Z1201,Z4998,Z1201,Z1201⟩,⟨Z2069,(R Z5758 u124 124),Z2069,Z2069⟩,⟨Z2871,(R (R (R Z7354 u16 16) u28 28) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨Z1395,(R Z5255 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2247 43),(R (R (R Z6257 u16 16) u80 80) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7435 u94 94),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4678,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u87 Z1609 87),Z5377,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2509 113),Z6814,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3593,(R (R Z7596 u28 28) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7769 u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z1083 87),(R Z4879 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1930 109),(R Z5669 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,(R (R Z7299 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4224 u102 102),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1229 87),(R Z5018 u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2100,(R Z5790 u102 102),Z2100,Z2100⟩,⟨Z2888,(R (R Z7370 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u107 Z545 107),Z4520,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5277 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2308 45),(R Z6346 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3357,Z7464,Z3357,Z3357⟩⟩,⟨⟨(R u26 Z894 26),Z4745,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5399,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),(R Z6850 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3653,(R Z7644 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R (R Z7790 u64 64) u94 94),(R u1 Z100 1)⟩,⟨(R u70 Z1131 70),Z4927,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2021 u47 47),(R Z5699 u124 124),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7320 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4274,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1253,Z5043,Z1253,Z1253⟩,⟨Z2202,(R Z5819 u102 102),Z2202,Z2202⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7389 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z593,Z4564,Z593,Z593⟩,⟨(R Z1513 u94 94),Z5299,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R Z6739 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,Z7507,Z3464,Z3464⟩⟩,⟨⟨(R u87 Z969 87),Z4787,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1778 u102 102),Z5454,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3712,(R Z7665 u58 58),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4060,Z7819,Z159⟩,⟨(R u87 Z1185 87),(R Z4949 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2053,(R Z5728 u102 102),Z2053,Z2053⟩,⟨Z2844,(R (R Z7336 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z378 u16 16),Z4331,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),Z5210,(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u107 Z2228 107),Z5976,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3076 u28 28) u58 58),Z7411,(R (R Z3076 u28 28) u58 58),(R (R Z3076 u28 28) u58 58)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4610 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1573,Z5353,Z1573,Z1573⟩,⟨(R (R Z2457 u16 16) u47 47),Z6780,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3525,(R Z7545 u64 64),Z3525,Z3525⟩⟩,⟨⟨Z1005,Z4808,Z1005,Z1005⟩,⟨Z1847,Z5475,Z1847,Z1847⟩,⟨Z2642,(R (R Z7144 u64 64) u94 94),Z2642,Z2642⟩,⟨Z3763,(R Z7701 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R (R Z7752 u28 28) u58 58),(R u65 Z25 65)⟩,⟨Z1037,Z4863,Z1037,Z1037⟩,⟨Z1882,Z5654,Z1882,Z1882⟩,⟨(R u49 Z2687 49),(R Z7246 u58 58),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z193,(R Z4109 u124 124),Z193,Z193⟩,⟨Z1215,(R Z5004 u102 102),Z1215,Z1215⟩,⟨Z2082,(R Z5764 u102 102),Z2082,Z2082⟩,⟨Z2876,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z486 78),Z4480,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1400,Z5261,Z1400,Z1400⟩,⟨(R u43 Z2251 43),(R (R Z6266 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7447 u28 28),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4698 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1621 u127 127),Z5383,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),Z6823,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,(R (R Z7604 u64 64) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R (R Z7775 u64 64) u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1097,Z4885,Z1097,Z1097⟩,⟨Z1949,Z5676,Z1949,Z1949⟩,⟨(R u62 Z2749 62),(R (R Z7303 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4234,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1233 87),Z5024,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5796,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2892,(R (R (R Z7375 u16 16) u58 58) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z554 107),Z4532,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5281,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2314 109),Z6384,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R Z7473 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z930 u90 90),Z4768,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1676 u80 80),(R Z5405 u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,(R (R Z7650 u28 28) u58 58),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R (R Z7795 u64 64) u94 94),(R u65 Z118 65)⟩,⟨(R u70 Z1140 70),Z4931,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2032,Z5710,Z2032,Z2032⟩,⟨(R u63 Z2804 63),(R (R Z7324 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u87 Z343 87),Z4288,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1292,(R Z5051 u124 124),Z1292,Z1292⟩,⟨(R u43 Z2212 43),(R (R Z5825 u102 102) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R (R Z7393 u16 16) u58 58) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z607,Z4572,Z607,Z607⟩,⟨(R Z1517 u94 94),(R Z5307 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6767 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3489,(R (R Z7522 u28 28) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u87 Z980 87),Z4792,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1784,Z5458,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3718,Z7674,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z164,Z4076,(R Z7829 u64 64),Z164⟩,⟨(R u87 Z1189 87),Z4957,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2057,(R Z5735 u124 124),Z2057,Z2057⟩,⟨Z2852,(R (R Z7340 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u70 Z383 70),(R Z4338 u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1371,(R Z5214 u102 102),Z1371,Z1371⟩,⟨(R u107 Z2234 107),(R Z6028 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3151 109),Z7418,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4628 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1579 63),(R Z5360 u124 124),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2475,Z6786,Z2475,Z2475⟩,⟨Z3551,(R (R Z7566 u58 58) u64 64),Z3551,Z3551⟩⟩,⟨⟨Z1019,Z4839,Z1019,Z1019⟩,⟨Z1856,(R Z5481 u102 102),Z1856,Z1856⟩,⟨Z2648,(R Z7168 u58 58),Z2648,Z2648⟩,⟨Z3774,(R Z7710 u58 58),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7759 u28 28),(R u65 Z29 65)⟩,⟨Z1042,Z4869,Z1042,Z1042⟩,⟨Z1886,Z5659,Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R Z7271 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4194,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1219,Z5008,Z1219,Z1219⟩,⟨Z2092,(R Z5771 u124 124),Z2092,Z2092⟩,⟨Z2880,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2880,Z2880⟩⟩,⟨⟨Z500,Z4494,Z500,Z500⟩,⟨Z1409,(R Z5265 u124 124),Z1409,Z1409⟩,⟨(R u107 Z2272 107),(R (R Z6276 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3321,(R (R Z7452 u28 28) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4734,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5387 u124 124),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),Z6835,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,Z7613,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3884,(R (R Z7781 u64 64) u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1104,(R Z4891 u124 124),Z1104,Z1104⟩,⟨(R Z1966 u6 6),(R Z5682 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2757,(R (R Z7308 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z328,Z4240,Z328,Z328⟩,⟨(R u87 Z1237 87),(R Z5030 u102 102),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7381 u16 16) u58 58) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R Z4542 u124 124),Z565,Z565⟩,⟨Z1471,(R Z5287 u102 102),Z1471,Z1471⟩,⟨(R u109 Z2320 109),(R (R Z6561 u28 28) u58 58),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,(R Z7482 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R Z934 u90 90),Z4774,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5443,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6868 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,(R Z7655 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,Z7808,(R u65 Z128 65)⟩,⟨(R u87 Z1177 87),Z4937,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2044,(R Z5714 u124 124),Z2044,Z2044⟩,⟨(R u87 Z2820 87),(R (R Z7328 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z348,Z4300,Z348,Z348⟩,⟨(R Z1301 u90 90),Z5198,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2217 43),(R Z5840 u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4580 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1524 26),Z5318,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2356 109),(R (R Z6771 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,(R Z7527 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z990,(R Z4796 u124 124),Z990,Z990⟩,⟨(R u107 Z1819 107),Z5464,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3735,Z7679,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z175,Z4084,(R Z7836 u64 64),Z175⟩,⟨(R u87 Z1193 87),Z4961,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,Z5743,Z2061,Z2061⟩,⟨(R Z2861 u64 64),(R (R (R Z7344 u16 16) u80 80) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u70 Z392 70),Z4346,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1385 u28 28),Z5218,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2239 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z7425 u94 94),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4636 u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1588 63),Z5367,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R Z2484 u80 80),Z6794,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3569,Z7573,Z3569,Z3569⟩⟩,⟨⟨Z1025,(R Z4846 u124 124),Z1025,Z1025⟩,⟨Z1862,(R (R Z5485 u102 102) u124 124),Z1862,Z1862⟩,⟨Z2661,(R (R Z7176 u16 16) u80 80),Z2661,Z2661⟩,⟨Z3799,(R (R Z7732 u58 58) u64 64),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R (R Z7737 u28 28) u94 94),(R u1 Z18 1)⟩,⟨Z1030,Z4854,Z1030,Z1030⟩,⟨Z1870,Z5494,Z1870,Z1870⟩,⟨(R Z2676 u124 124),(R (R (R Z7186 u16 16) u58 58) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z185,Z4100,(R Z7844 u58 58),Z185⟩,⟨(R u87 Z1198 87),(R Z4994 u102 102),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2066,Z5755,Z2066,Z2066⟩,⟨Z2868,(R (R (R Z7351 u16 16) u58 58) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),Z4356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5252,Z1391,Z1391⟩,⟨(R u43 Z2244 43),(R (R Z6252 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7431,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4664 u124 124),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u87 Z1603 87),(R Z5374 u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,(R Z7587 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R (R Z7765 u28 28) u64 64),Z35⟩,⟨(R u87 Z1072 87),(R Z4876 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1892 45),Z5666,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4214,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1225 u23 23),Z5015,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R Z2097 u102 102),(R Z5780 u124 124),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2885,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z522 43),(R Z4504 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1447,Z5272,Z1447,Z1447⟩,⟨(R u45 Z2299 45),Z6302,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R Z7458 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4741,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1658,(R (R Z5394 u102 102) u124 124),Z1658,Z1658⟩,⟨Z2522,(R (R Z6847 u28 28) u64 64),Z2522,Z2522⟩,⟨Z3635,(R Z7634 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R Z7787 u94 94),(R u65 Z71 65)⟩,⟨(R u70 Z1124 70),Z4922,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2017 u47 47),Z5694,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2783 u102 102),(R (R Z7316 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z333,Z4268,Z333,Z333⟩,⟨Z1244,Z5038,Z1244,Z1244⟩,⟨(R Z2179 u58 58),(R Z5811 u124 124),(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7386 u16 16) u58 58) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4560 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1506,Z5294,Z1506,Z1506⟩,⟨(R u109 Z2325 109),(R Z6698 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R Z7503 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z962 u23 23),Z4780,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1755,Z5448,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z6880 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3707,Z7662,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z150,(R Z4040 u124 124),(R Z7813 u58 58),Z150⟩,⟨(R u87 Z1182 87),Z4946,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2050,(R Z5722 u124 124),Z2050,Z2050⟩,⟨Z2840,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z372,Z4328,Z372,Z372⟩,⟨(R u26 Z1313 26),Z5203,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5857 u124 124),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z3073 u58 58) u64 64),Z7406,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4604,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u62 Z1534 62),Z5323,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3517,(R (R Z7537 u58 58) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z999,(R Z4805 u102 102),Z999,Z999⟩,⟨Z1838,Z5469,Z1838,Z1838⟩,⟨Z2626,(R Z7106 u64 64),Z2626,Z2626⟩,⟨Z3760,(R (R Z7687 u58 58) u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨Z1034,(R Z4860 u102 102),Z1034,Z1034⟩,⟨Z1879,(R Z5500 u124 124),Z1879,Z1879⟩,⟨(R Z2680 u124 124),(R Z7201 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z189,Z4104,(R Z7850 u64 64),Z189⟩,⟨Z1212,(R Z4999 u124 124),Z1212,Z1212⟩,⟨Z2072,(R Z5761 u102 102),Z2072,Z2072⟩,⟨Z2872,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u26 Z469 26),Z4472,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1397,Z5258,Z1397,Z1397⟩,⟨(R u43 Z2248 43),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3310,(R Z7442 u58 58),Z3310,Z3310⟩⟩,⟨⟨(R Z750 u47 47),(R Z4682 u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1610,Z5378,Z1610,Z1610⟩,⟨(R u113 Z2510 113),(R Z6817 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,(R Z7599 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z7771 u94 94),(R u1 Z43 1)⟩,⟨Z1093,(R (R Z4880 u102 102) u124 124),Z1093,Z1093⟩,⟨(R u109 Z1931 109),(R Z5672 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R (R Z7300 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4228,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1230 87),(R Z5021 u102 102),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2101 u102 102),(R Z5791 u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2889,(R (R Z7371 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z547 107),(R Z4524 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5278,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2310 45),(R Z6348 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3359,(R Z7467 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z906,Z4746,Z906,Z906⟩,⟨(R Z1673 u94 94),(R Z5400 u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2528 49),(R Z6851 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3654,(R Z7646 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R Z7791 u94 94),(R u65 Z115 65)⟩,⟨(R u70 Z1133 70),Z4928,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2022 u47 47),(R Z5702 u124 124),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2787,(R (R Z7321 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z340 87),Z4278,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R Z5044 u124 124),Z1254,Z1254⟩,⟨Z2203,(R (R Z5820 u102 102) u124 124),Z2203,Z2203⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7390 u16 16) u58 58) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4566,Z594,Z594⟩,⟨(R Z1514 u94 94),(R Z5300 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R (R Z6764 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3465,Z7508,Z3465,Z3465⟩⟩,⟨⟨Z970,Z4789,Z970,Z970⟩,⟨(R Z1779 u102 102),Z5455,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z7055 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3713,Z7667,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,Z4062,(R Z7822 u64 64),Z160⟩,⟨(R u87 Z1186 87),Z4954,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2054,(R (R Z5729 u102 102) u124 124),Z2054,Z2054⟩,⟨Z2846,(R (R Z7337 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4332,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),Z5211,(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u107 Z2229 107),Z5982,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7413 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4612 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R Z5355 u102 102),Z1575,Z1575⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6781,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3545,Z7552,Z3545,Z3545⟩⟩,⟨⟨Z1008,Z4809,Z1008,Z1008⟩,⟨Z1849,Z5476,Z1849,Z1849⟩,⟨Z2645,Z7148,Z2645,Z2645⟩,⟨Z3764,(R (R Z7703 u58 58) u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R (R Z7753 u28 28) u64 64),(R u65 Z26 65)⟩,⟨Z1038,Z4864,Z1038,Z1038⟩,⟨Z1883,(R Z5655 u102 102),Z1883,Z1883⟩,⟨(R u49 Z2688 49),(R (R Z7248 u28 28) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,(R Z4110 u124 124),Z194,Z194⟩,⟨Z1216,Z5005,Z1216,Z1216⟩,⟨Z2083,(R (R Z5765 u102 102) u124 124),Z2083,Z2083⟩,⟨Z2877,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z492 78),(R Z4484 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1401,Z5262,Z1401,Z1401⟩,⟨(R u43 Z2252 43),(R (R Z6270 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7448 u28 28),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4700 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1625,Z5384,Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z6824,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,Z7608,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7776 u94 94),(R u65 Z63 65)⟩,⟨Z1099,(R Z4886 u124 124),Z1099,Z1099⟩,⟨Z1955,(R Z5677 u124 124),Z1955,Z1955⟩,⟨Z2750,(R (R Z7304 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4235,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1234 87),Z5025,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2916 u58 58) u61 61),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨(R u107 Z556 107),Z4534,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,(R Z5282 u124 124),Z1466,Z1466⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,Z7474,Z3397,Z3397⟩⟩,⟨⟨(R Z931 u90 90),Z4769,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5408,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),Z6859,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3675,(R Z7652 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R (R (R Z7796 u58 58) u64 64) u94 94),(R u65 Z125 65)⟩,⟨(R Z1143 u94 94),Z4932,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2035,Z5711,Z2035,Z2035⟩,⟨(R Z2810 u23 23),(R (R Z7325 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z344,Z4290,Z344,Z344⟩,⟨Z1293,Z5193,Z1293,Z1293⟩,⟨(R u43 Z2213 43),(R Z5828 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3007 43),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z611,Z4574,Z611,Z611⟩,⟨(R u26 Z1520 26),Z5315,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2334 45),(R (R Z6768 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,(R Z7523 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z981 87),Z4793,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1789 43),Z5459,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3719,Z7675,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z172,Z4078,(R (R Z7832 u58 58) u64 64),Z172⟩,⟨(R u87 Z1190 87),(R Z4958 u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2058,Z5738,Z2058,Z2058⟩,⟨Z2853,(R (R (R Z7341 u16 16) u58 58) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z386,(R Z4340 u102 102),Z386,Z386⟩,⟨(R Z1381 u28 28),Z5215,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2235 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7419,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4630 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1582 63),Z5363,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨Z2478,Z6788,Z2478,Z2478⟩,⟨Z3563,(R Z7568 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z1021,Z4843,Z1021,Z1021⟩,⟨Z1858,(R Z5482 u102 102),Z1858,Z1858⟩,⟨Z2649,(R Z7169 u64 64),Z2649,Z2649⟩,⟨Z3793,(R Z7711 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R (R Z7761 u28 28) u58 58),(R u65 Z30 65)⟩,⟨(R Z1064 u23 23),Z4870,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1887,(R Z5660 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7288 u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4196,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1220,(R Z5009 u124 124),Z1220,Z1220⟩,⟨Z2093,Z5774,Z2093,Z2093⟩,⟨Z2881,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z503 78),Z4496,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨(R u107 Z2273 107),(R (R (R Z6286 u16 16) u58 58) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R Z7453 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4735,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5390 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6839 u28 28) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,Z7618,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3885,(R Z7782 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1106,Z4894,Z1106,Z1106⟩,⟨(R Z1967 u6 6),(R Z5683 u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2764,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z329 87),(R Z4242 u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1238,(R Z5031 u102 102),Z1238,Z1238⟩,⟨Z2155,Z5803,Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R Z4544 u124 124),Z567,Z567⟩,⟨Z1477,(R Z5288 u102 102),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R (R Z6562 u28 28) u58 58),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R Z7484 u58 58),Z3434,Z3434⟩⟩,⟨⟨Z936,Z4775,Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5444,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z6869,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3683,(R Z7656 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,Z7809,(R u65 Z130 65)⟩,⟨(R u87 Z1178 87),Z4941,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2046,(R Z5717 u102 102),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (R Z7329 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z353,(R Z4304 u124 124),Z353,Z353⟩,⟨(R Z1304 u90 90),Z5199,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2218 43),Z5843,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3019 43),Z7399,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z615,(R Z4592 u102 102),Z615,Z615⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5319 u102 102),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6772 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3500,(R Z7531 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z992,Z4801,Z992,Z992⟩,⟨(R u107 Z1827 107),(R Z5465 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,(R Z7681 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z176,Z4088,Z7837,Z176⟩,⟨(R u87 Z1194 87),Z4962,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2062,(R Z5744 u124 124),Z2062,Z2062⟩,⟨(R Z2864 u64 64),(R (R Z7345 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u70 Z395 70),Z4348,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1387,(R Z5219 u124 124),Z1387,Z1387⟩,⟨(R u107 Z2240 107),(R (R Z6245 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7426,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4640 u102 102) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u63 Z1591 63),Z5368,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R Z2485 u80 80),(R Z6797 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3570,Z7574,Z3570,Z3570⟩⟩,⟨⟨Z1026,Z4849,Z1026,Z1026⟩,⟨Z1863,Z5488,Z1863,Z1863⟩,⟨Z2666,(R (R Z7177 u16 16) u80 80),Z2666,Z2666⟩,⟨Z3800,(R (R Z7733 u28 28) u94 94),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33530 ok33530)
