import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s18698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706796574) (lf 57349) (lf 57349)) (node (lf 102815948431499) (lf 103363622928398) (lf 102815948431499) (lf 102815948431499)) (lf 1990891) (lf 837759151492251678)) (node (node (lf 7379382255801213173892) (lf 1144030864859971624) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517816152213) (lf 134153036365940) (lf 99517816152213) (lf 99517816152213)) (lf 140203773452495) (lf 86871082516508)) (node (node (lf 1220629) (lf 1135020368680943680) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 1071960077353467954) (lf 140200686117023) (lf 140200686117023)) (lf 16980484285) (lf 105563317338140)) (node (node (lf 352291) (lf 122608164306980) (lf 352291) (lf 352291)) (lf 1062970472097415308) (lf 3244363) (lf 1134993975837704220))) (node (node (node (lf 1089541) (lf 9371783745845017919518) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674276) (lf 6567806583544469602324) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 15638241477) (lf 138550009159804)) (node (node (lf 1206980094170578948) (lf 138551888281724) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 170428463513638) (lf 801730897383931940) (lf 170428463513638) (lf 170428463513638)) (lf 16443662515) (lf 109961767157790)) (node (node (lf 10268893319) (lf 138552693866620) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 1062957276816310340) (lf 565315) (lf 565315)) (lf 2072769) (lf 1144001176972279838)) (node (node (lf 99517413499013) (lf 116010422566962) (lf 99517413499013) (lf 99517413499013)) (lf 990909030104334484) (lf 3383707) (lf 14228488220))) (node (node (node (lf 13221666949) (lf 1135023664934125598) (lf 13221666949) (lf 13221666949)) (node (lf 130853293572238) (lf 90170691289124) (lf 130853293572238) (lf 130853293572238)) (lf 16577781927) (lf 112163072270400)) (node (node (lf 1171471) (lf 1135017069340753972) (lf 1171471) (lf 1171471)) (node (lf 7010609527555859234970) (lf 846774597621006374) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9298262528114529304756) (lf 837768496401563700)) (node (node (lf 10671579283) (lf 122608164110348) (lf 10671579283) (lf 10671579283)) (lf 8412670172895966150788) (lf 3522845) (lf 113261778501684)) (node (node (lf 22542605918217) (lf 1071979319612260414) (lf 22542605918217) (lf 22542605918217)) (lf 1810643) (lf 13087473692) (lf 109964048203804))) (node (node (node (lf 1188972292462395396) (lf 9371756729744811786280) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1089973376418857106) (lf 12617777200) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16040943787) (lf 138552693776508)) (node (node (lf 79724190736521) (lf 1144024268998164538) (lf 79724190736521) (lf 79724190736521)) (node (lf 1135011022429913260) (lf 134148203675696) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 16980599019) (lf 1135012668878323776)) (node (node (lf 8191075032088930599054) (lf 14966587440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 15772262603) (lf 3424565) (lf 138551888117884)) (node (node (lf 57727649128457) (lf 9002812823478508863496) (lf 57727649128457) (lf 57727649128457)) (lf 16980353229) (lf 102265520603164) (lf 138552290541596)))) (node (node (node (node (lf 1204357) (lf 1144008873956327454) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 87970862727188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1597603) (lf 113260637700126)) (node (node (lf 1006739467) (lf 1144013272942362676) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460773) (lf 1071986464424575084) (lf 134702859460773) (lf 134702859460773)) (lf 7449976937) (lf 102264245534748)) (node (node (lf 117110136283283) (lf 13826097352) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325151) (lf 104466221613112) (lf 17114325151) (lf 17114325151)) (lf 2089087) (lf 14228324380)) (node (node (lf 1400995) (lf 1071979317867429924) (lf 1400995) (lf 1400995)) (lf 131405532684431) (lf 3277173) (lf 837761893560287260))) (node (node (node (lf 2483134469) (lf 954868684722536478) (lf 2483134469) (lf 2483134469)) (node (lf 12819194023) (lf 1098959680723877908) (lf 12819194023) (lf 12819194023)) (lf 15906676901) (lf 113262785364020)) (node (node (lf 95117487743115) (lf 139651668344958) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737953542185) (lf 103365099323428) (lf 35737953542185) (lf 35737953542185)) (lf 1675403390463279156) (lf 1134993977180651550)) (node (node (lf 88520954929301) (lf 1004392885984198664) (lf 88520954929301) (lf 88520954929301)) (node (lf 1663171) (lf 1099008064067895404) (lf 1663171) (lf 1663171)) (lf 3178761) (lf 864783497632940072)) (node (node (lf 8412490009117514285188) (lf 1099000916571226162) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 2023635) (lf 3539327) (lf 109963242799132))) (node (node (node (lf 2617368583) (lf 837764099965665320) (lf 2617368583) (lf 2617368583)) (node (lf 167130062790696) (lf 855774099891798052) (lf 167130062790696) (lf 167130062790696)) (lf 15638257833) (lf 116561320345664)) (node (node (lf 113809185431691) (lf 116562058444852) (lf 113809185431691) (lf 113809185431691)) (node (lf 9224218816401005428890) (lf 103365501911082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 17114783987) (lf 116560313319476)) (node (node (lf 12550627467) (lf 1071979316256817164) (lf 12550627467) (lf 12550627467)) (lf 13893165191) (lf 3178789) (lf 864793393237590074)) (node (node (lf 57727649128487) (lf 666607515399782408) (lf 57727649128487) (lf 57727649128487)) (lf 1827019) (lf 107214464548916) (lf 1135012667535654940))) (node (node (node (lf 92918464454791) (lf 9297996775047603634216) (lf 92918464454791) (lf 92918464454791)) (node (lf 64325255864371) (lf 134151156957232) (lf 64325255864371) (lf 64325255864371)) (lf 139104127639725) (lf 1144052856904466556)) (node (node (lf 720655664502898824) (lf 116562058494010) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738356244511) (lf 129754989428784) (lf 35738356244511) (lf 35738356244511)) (lf 17114816699) (lf 13826097296)) (node (node (lf 8191210140077751713934) (lf 14966816928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15772246155) (lf 3359035) (lf 139651668181118)) (node (node (lf 128104447385737) (lf 1044938476770623496) (lf 128104447385737) (lf 128104447385737)) (lf 1826975) (lf 13691543580) (lf 774711505487986718)))) (node (node (node (node (lf 1204359) (lf 918833290633707550) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 882793497827508244) (lf 103915460059277) (lf 103915460059277)) (lf 7047258149) (lf 810740302842593320)) (node (node (lf 10403029131) (lf 116560716202042) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319574692) (lf 846768000416923684) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7449944113) (lf 13825605660)) (node (node (lf 117110136283269) (lf 139651802792062) (lf 117110136283269) (lf 117110136283269)) (node (lf 175926223028280) (lf 134153036005432) (lf 175926223028280) (lf 175926223028280)) (lf 17114816759) (lf 94568604434462)) (node (node (lf 10773348927599102173218) (lf 122606687027238) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 1071978770998018190) (lf 3219847) (lf 116559507161116))) (node (node (node (lf 9463472261) (lf 113263120728094) (lf 9463472261) (lf 9463472261)) (node (lf 16040583339) (lf 9002812830075578630164) (lf 16040583339) (lf 16040583339)) (lf 7047274535) (lf 1135014320561684532)) (node (node (lf 112709673787525) (lf 7084387492795500675124) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104751532957909034) (lf 1098968476816965668) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16980549861) (lf 864783497096069160)) (node (node (lf 87971199107220) (lf 1004407179635572744) (lf 87971199107220) (lf 87971199107220)) (lf 125907840344261) (lf 3244301) (lf 105564660236352)) (node (node (lf 10847144904496058220550) (lf 134154579509304) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1826967) (lf 107212988088350) (lf 1135006070465789980))) (node (node (node (lf 13355786375) (lf 113261241761832) (lf 13355786375) (lf 13355786375)) (node (lf 102816485367955) (lf 91270202982438) (lf 102816485367955) (lf 102816485367955)) (lf 1049465172316979368) (lf 1144021520621748288)) (node (node (lf 10671497359) (lf 900825491073138746) (lf 10671497359) (lf 10671497359)) (node (lf 103916399665325) (lf 1062952877561839658) (lf 103916399665325) (lf 103916399665325)) (lf 2007273) (lf 113262181089338)) (node (node (lf 156132597465100) (lf 122608164126734) (lf 156132597465100) (lf 156132597465100)) (lf 128106595147913) (lf 3162407) (lf 1144016570135068730)) (node (node (lf 31339370061861) (lf 846766899026231304) (lf 31339370061861) (lf 31339370061861)) (lf 2056403) (lf 13826023576) (lf 14228717596))) (node (node (node (lf 84122371432581) (lf 954868685393625128) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638464533) (lf 107762877497400) (lf 31339638464533) (lf 31339638464533)) (lf 130307497500845) (lf 98966248226868)) (node (node (lf 87970662154376) (lf 116561655889984) (lf 87970662154376) (lf 87970662154376)) (node (lf 69823350956063) (lf 1071984262045827120) (lf 69823350956063) (lf 69823350956063)) (lf 208915598884980) (lf 138552693358716)) (node (node (lf 106113677861009) (lf 130856850292846) (lf 106113677861009) (lf 106113677861009)) (lf 130306960629957) (lf 3350935) (lf 756691601501437980)) (node (node (lf 127554691563656) (lf 666609714423037964) (lf 127554691563656) (lf 127554691563656)) (lf 1925349) (lf 14228676636) (lf 900812295054360606)))) (node (node (node (node (lf 1597579) (lf 7084387480700872769566) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 6567779561946705330196) (lf 130304812884133) (lf 130304812884133)) (lf 7852564517) (lf 116559508168744)) (node (node (lf 11476787339) (lf 113262583971904) (lf 11476787339) (lf 11476787339)) (node (lf 3825623079) (lf 90163711967268) (lf 3825623079) (lf 3825623079)) (lf 892977) (lf 94568604368926)) (node (node (lf 954862087049461892) (lf 14228766924) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575613) (lf 1062977062656868408) (lf 12953575613) (lf 12953575613)) (lf 17114718399) (lf 109961767223326)) (node (node (lf 95119098552453) (lf 14966816816) (lf 95119098552453) (lf 95119098552453)) (lf 1990867) (lf 3441021) (lf 105564659515420))) (node (node (node (lf 10000375941) (lf 116561924046878) (lf 10000375941) (lf 10000375941)) (node (lf 16040386703) (lf 1098959680723943444) (lf 16040386703) (lf 16040386703)) (lf 15638257863) (lf 113262785413178)) (node (node (lf 918813498284261508) (lf 927847088434708532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399648939) (lf 9002866882067200196644) (lf 103916399648939) (lf 103916399648939)) (lf 16443547829) (lf 105564660170816)) (node (node (lf 1269787) (lf 1004392886252634124) (lf 1269787) (lf 1269787)) (lf 125908377247941) (lf 3227925) (lf 138550009069692)) (node (node (lf 1035920284480454790) (lf 129756533588076) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1108007568218308758) (lf 14228414608) (lf 112162668757020))) (node (node (node (lf 11208417415) (lf 6862999535715749363752) (lf 11208417415) (lf 11208417415)) (node (lf 837768498751226002) (lf 93469226237994) (lf 837768498751226002) (lf 837768498751226002)) (lf 16846266603) (lf 14228766915)) (node (node (lf 10671480967) (lf 9298023806540972556346) (lf 10671480967) (lf 10671480967)) (node (lf 139101174472885) (lf 12616925232) (lf 139101174472885) (lf 139101174472885)) (lf 8389615675) (lf 109964048859200)) (node (node (lf 157234323775502) (lf 116009618112550) (lf 157234323775502) (lf 157234323775502)) (lf 1044945627757707400) (lf 3309867) (lf 116561118691392)) (node (node (lf 57728185999397) (lf 8560036922513145774088) (lf 57728185999397) (lf 57728185999397)) (lf 2056347) (lf 11544059932) (lf 14228750364))) (node (node (node (lf 92919001391241) (lf 116561924128808) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363446580124630417428) (lf 134151156957240) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1957999) (lf 13825671312)) (node (node (lf 12013707411) (lf 116561924325440) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 1062947375842525234) (lf 8523341855) (lf 8523341855)) (lf 16980599021) (lf 92369177608220)) (node (node (lf 864779649745617040) (lf 950357388916310052) (lf 864779649745617040) (lf 864779649745617040)) (lf 990904631520952460) (lf 3547567) (lf 109961766223900)) (node (node (lf 10994736881380117200906) (lf 801717703244398604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1925351) (lf 139651063988252) (lf 9371702681051725103134))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161730052126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 1062952875682791438) (lf 129205167038635) (lf 129205167038635)) (lf 1925283) (lf 878304192522305566)) (node (node (lf 7379454313395251101828) (lf 9372080988917983051816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134702322573477) (lf 1062977066146562152) (lf 134702322573477) (lf 134702322573477)) (lf 17114718439) (lf 92368640737308)) (node (node (lf 1243022085866012676) (lf 1135023667215827008) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819325087) (lf 1098981675117740082) (lf 12819325087) (lf 12819325087)) (lf 16980353213) (lf 13423018012)) (node (node (lf 417827) (lf 1004407181514620964) (lf 417827) (lf 417827)) (lf 131405532717255) (lf 3391835) (lf 1144001175226662940))) (node (node (node (lf 872488965) (lf 900825489194090526) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 765693304271880212) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15638241445) (lf 139649520787582)) (node (node (lf 1206980094170578948) (lf 139651399909502) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543157) (lf 846774597486788644) (lf 4362543157) (lf 4362543157)) (lf 16846315699) (lf 112160790413342)) (node (node (lf 10671546515) (lf 139652205494398) (lf 10671546515) (lf 10671546515)) (node (lf 614467) (lf 1062977068025610344) (lf 614467) (lf 614467)) (lf 17047716032) (lf 94569275523112)) (node (node (lf 125906229502117) (lf 122607492333618) (lf 125906229502117) (lf 125906229502117)) (lf 1098999269653364884) (lf 3408255) (lf 139649520484380))) (node (node (node (lf 13221798021) (lf 1144030864188882974) (lf 13221798021) (lf 13221798021)) (node (lf 130854635782286) (lf 801730904363253796) (lf 130854635782286) (lf 130854635782286)) (lf 15503777959) (lf 113262583898176)) (node (node (lf 1215988393071165446) (lf 1144024268595511348) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9224227824150620029098) (lf 103365233541158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2023667) (lf 864790094165835828)) (node (node (lf 10671579275) (lf 1004407179904008204) (lf 10671579275) (lf 10671579275)) (lf 13893181639) (lf 3359007) (lf 116560313385012)) (node (node (lf 57727112241189) (lf 1099000917779185732) (lf 57727112241189) (lf 57727112241189)) (lf 1810635) (lf 89620802109470) (lf 112163071459356))) (node (node (node (lf 145138219294726) (lf 7084387486198430908456) (lf 145138219294726) (lf 145138219294726)) (node (lf 1482805) (lf 127554087092272) (lf 1482805) (lf 1482805)) (lf 9224444023324234301610) (lf 139652205142142)) (node (node (lf 88520417992845) (lf 116561924276282) (lf 88520417992845) (lf 88520417992845)) (node (lf 1135012671898681516) (lf 104466221613104) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16980598971) (lf 1144019868133081152)) (node (node (lf 8191210140627843104918) (lf 122607493185586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758980235) (lf 3359031) (lf 139651399745662)) (node (node (lf 57728185999369) (lf 103363220275208) (lf 57728185999369) (lf 57728185999369)) (lf 138553297895628) (lf 107214866432028) (lf 138552693194780)))) (node (node (node (node (lf 1335429) (lf 6862999530218191224862) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 801728704534691860) (lf 103915460059301) (lf 103915460059301)) (lf 8929278100447367282850) (lf 113262785183774)) (node (node (lf 2885787659) (lf 864793394579767354) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 1099008062188847212) (lf 134702859460757) (lf 134702859460757)) (lf 909421) (lf 105562780467228)) (node (node (lf 99516071190661) (lf 14228750536) (lf 99516071190661) (lf 99516071190661)) (node (lf 1144019871287689374) (lf 107764756545592) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 210015244730478) (lf 138548666662940)) (node (node (lf 1466531) (lf 1098994318561935396) (lf 1466531) (lf 1466531)) (lf 1071978770998051014) (lf 3252619) (lf 864783491727163420))) (node (node (node (lf 4630618117) (lf 9298023791147809767454) (lf 4630618117) (lf 4630618117)) (node (lf 11476983951) (lf 801722101290909716) (lf 11476983951) (lf 11476983951)) (lf 16443547845) (lf 116560313475124)) (node (node (lf 112709673787531) (lf 139651802562686) (lf 112709673787531) (lf 112709673787531)) (node (lf 1531963) (lf 855774093315080228) (lf 1531963) (lf 1531963)) (lf 16980549875) (lf 1144001176435408926)) (node (node (lf 84122774184073) (lf 122604673695752) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459221259480481796) (lf 9003074061943710777406) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 3211529) (lf 1134999475275661352)) (node (node (lf 8412526037914533249156) (lf 14966816824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1728663) (lf 10939924508) (lf 112162266054684))) (node (node (node (lf 9597689991) (lf 864785697729937448) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 1044925284241702948) (lf 1466419) (lf 1466419)) (lf 15638241481) (lf 1135012670153392192)) (node (node (lf 87420906365063) (lf 1135020367875637300) (lf 87420906365063) (lf 87420906365063)) (node (lf 9224227823600260169882) (lf 801734195918815274) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 17114783975) (lf 1135006071808557108)) (node (node (lf 837756402512576650) (lf 1099000914021089292) (lf 837756402512576650) (lf 837756402512576650)) (lf 8486430125394151096454) (lf 3195173) (lf 109963646271546)) (node (node (lf 31338833174537) (lf 9002677715489687502856) (lf 31338833174537) (lf 31338833174537)) (lf 2056415) (lf 102265521373242) (lf 1144019866924613660))) (node (node (node (lf 110510650499207) (lf 9371783751342576058408) (lf 110510650499207) (lf 110510650499207)) (node (lf 29140480991253) (lf 97867272749106) (lf 29140480991253) (lf 29140480991253)) (lf 130307900154029) (lf 10201727004)) (node (node (lf 79724123619464) (lf 1144030866067931194) (lf 79724123619464) (lf 79724123619464)) (node (lf 69823350956091) (lf 130854501072944) (lf 69823350956091) (lf 69823350956091)) (lf 16846315707) (lf 14228750480)) (node (node (lf 88521357598865) (lf 116011228725310) (lf 88521357598865) (lf 88521357598865)) (lf 8634004080183119200394) (lf 3391803) (lf 14228766872)) (node (node (lf 92919873962120) (lf 1062952875280138248) (lf 92919873962120) (lf 92919873962120)) (lf 843877) (lf 13825761308) (lf 6641584558137745408030)))) (node (node (node (node (lf 1335431) (lf 954862087652671518) (lf 1335431) (lf 1335431)) (node (lf 130304812884139) (lf 1044923084413141012) (lf 130304812884139) (lf 130304812884139)) (lf 7852630117) (lf 864783498371137576)) (node (node (lf 11476770955) (lf 1144016571477246010) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574676) (lf 8560036937906308562980) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 909361) (lf 14228258844)) (node (node (lf 810731505810817156) (lf 138552693817468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028272) (lf 1044939574134423608) (lf 175926223028272) (lf 175926223028272)) (lf 17114816751) (lf 810734804546256926)) (node (node (lf 10773348921001831055364) (lf 122608164323366) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8781650092016033906830) (lf 3375485) (lf 1134999473395925020))) (node (node (node (lf 10000343173) (lf 116561655611422) (lf 10000343173) (lf 10000343173)) (node (lf 16040419471) (lf 103364025581588) (lf 16040419471) (lf 16040419471)) (lf 7449927719) (lf 1144013272338382900)) (node (node (lf 112711552868493) (lf 900822192135553076) (lf 112711552868493) (lf 112711552868493)) (node (lf 11585104751532957909018) (lf 1062952877159186468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16980549845) (lf 113260973129768)) (node (node (lf 84122707067016) (lf 1004380791624548364) (lf 84122707067016) (lf 84122707067016)) (lf 112713432342661) (lf 3293453) (lf 13423181976)) (node (node (lf 11342766215) (lf 134155384815672) (lf 11342766215) (lf 11342766215)) (lf 2023623) (lf 98966986424372) (lf 1144013269854748700))) (node (node (node (lf 10134610055) (lf 116559776645160) (lf 10134610055) (lf 10134610055)) (node (lf 133603213615283) (lf 103365234393126) (lf 133603213615283) (lf 133603213615283)) (lf 7315742763) (lf 139651399835774)) (node (node (lf 113810124972175) (lf 918839889582620730) (lf 113810124972175) (lf 113810124972175)) (node (lf 139100906021045) (lf 97860293378096) (lf 139100906021045) (lf 139100906021045)) (lf 16510779624) (lf 116560715972666)) (node (node (lf 1302559) (lf 1004407180038225934) (lf 1302559) (lf 1302559)) (lf 128106595131529) (lf 3162411) (lf 109964048924736)) (node (node (lf 26940786647049) (lf 747672308155727880) (lf 26940786647049) (lf 26940786647049)) (lf 1728667) (lf 89620801110044) (lf 138551887888412))) (node (node (node (lf 92918464454789) (lf 9298023796645367906344) (lf 92918464454789) (lf 92918464454789)) (node (lf 64325255864357) (lf 127554087092280) (lf 64325255864357) (lf 64325255864357)) (lf 139104127393965) (lf 102264783110202)) (node (node (lf 3422724115) (lf 1135017070146060352) (lf 3422724115) (lf 3422724115)) (node (lf 4228341791) (lf 1071986461069115440) (lf 4228341791) (lf 4228341791)) (lf 208915598884972) (lf 139652204986494)) (node (node (lf 88521290481808) (lf 134155385176180) (lf 88521290481808) (lf 88521290481808)) (lf 121509793800333) (lf 3375425) (lf 94568603435036)) (node (node (lf 1400875) (lf 9002677717688710758412) (lf 1400875) (lf 1400875)) (lf 1990885) (lf 138549404860444) (lf 918826693563842590)))) (node (node (node (node (lf 1335443) (lf 900822190659158046) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 738671706507608084) (lf 130303739076749) (lf 130303739076749)) (lf 6778560549) (lf 105564660326464)) (node (node (lf 13624270987) (lf 116561118855232) (lf 13624270987) (lf 13624270987)) (node (lf 4228325415) (lf 103365099257892) (lf 4228325415) (lf 4228325415)) (lf 860209) (lf 810734804009386014)) (node (node (lf 954862087250813060) (lf 138552693850236) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575585) (lf 1099008059235991608) (lf 12953575585) (lf 12953575585)) (lf 9408965512754617893054) (lf 112160790478878)) (node (node (lf 125905692598437) (lf 122608297689136) (lf 125905692598437) (lf 125905692598437)) (lf 1728659) (lf 3506557) (lf 13423181852))) (node (node (node (lf 11074117765) (lf 1135019266887614494) (lf 11074117765) (lf 11074117765)) (node (lf 16040583311) (lf 1062952876085444628) (lf 16040583311) (lf 16040583311)) (lf 15638257831) (lf 1135009371618508858)) (node (node (lf 918828891648401546) (lf 954868686198931508) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916399648923) (lf 91263223595046) (lf 103916399648923) (lf 103916399648923)) (lf 16443416757) (lf 14228488336)) (node (node (lf 2080612379) (lf 1004393985764278284) (lf 2080612379) (lf 2080612379)) (lf 117111747289221) (lf 3375389) (lf 139649520697470)) (node (node (lf 1384489) (lf 129757338894444) (lf 1384489) (lf 1384489)) (lf 1007643) (lf 14228676752) (lf 116560715268124))) (node (node (node (lf 13356032135) (lf 7084360464600666636328) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376486105250) (lf 103365502828586) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 15906726091) (lf 138552291123324)) (node (node (lf 13892706439) (lf 9371810782835944980538) (lf 13892706439) (lf 13892706439)) (node (lf 139100905971885) (lf 104457765847088) (lf 139100905971885) (lf 139100905971885)) (lf 8523833403) (lf 112163072114752)) (node (node (lf 105014166282395) (lf 122606687879206) (lf 105014166282395) (lf 105014166282395)) (lf 127556839325832) (lf 3211569) (lf 1135012669415194688)) (node (node (lf 57727112224777) (lf 74770549178376) (lf 57727112224777) (lf 57727112224777)) (lf 9224371956932425629850) (lf 13087637532) (lf 138552156323868))) (node (node (node (lf 110511187435657) (lf 1135019267558703144) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716797751741530132) (lf 104466222415934) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 140203773485263) (lf 14228324496)) (node (node (lf 12013723795) (lf 1135019269169315904) (lf 12013723795) (lf 12013723795)) (node (lf 12953575611) (lf 1098976173398360114) (lf 12953575611) (lf 12953575611)) (lf 16980598973) (lf 11543969820)) (node (node (lf 105563922038928) (lf 1004400584444756004) (lf 105563922038928) (lf 105563922038928)) (lf 1062962225558880396) (lf 3227973) (lf 112160789479452)) (node (node (lf 12550774955) (lf 9002812825677532119052) (lf 12550774955) (lf 12550774955)) (lf 1990887) (lf 94568940027934) (lf 810742501530304542))))) (node (node (node (node (node (lf 1106053) (lf 113261241679902) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 738678309751390228) (lf 12550758539) (lf 12550758539)) (lf 1990851) (lf 864780749256523806)) (node (node (lf 7379454317793767399558) (lf 864790096044884020) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 134702322573461) (lf 1071984265401319528) (lf 134702322573461) (lf 134702322573461)) (lf 17114718415) (lf 11543904284)) (node (node (lf 99516071190675) (lf 1144030866470584384) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325179) (lf 8707718984583891894322) (lf 17114325179) (lf 17114325179)) (lf 139104664527037) (lf 13691453468)) (node (node (lf 1351843) (lf 1044957720103157796) (lf 1351843) (lf 1351843)) (lf 113813078204559) (lf 3318163) (lf 94569274605596))) (node (node (node (lf 2483101701) (lf 918839887703572510) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 9002776801278559600660) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 16443613413) (lf 837768497676632116)) (node (node (lf 147335430619140) (lf 14228750508) (lf 147335430619140) (lf 147335430619140)) (node (lf 3825639465) (lf 8707664933691781955620) (lf 3825639465) (lf 3825639465)) (lf 9224480056519836713138) (lf 113260302041118)) (node (node (lf 10671546503) (lf 1144052858045317244) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 1071984267280367720) (lf 1614019) (lf 1614019)) (lf 3227907) (lf 810740302104395816)) (node (node (lf 6641602578041397330052) (lf 122608164421682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1098995421161226388) (lf 3441023) (lf 837768490630152220))) (node (node (node (lf 7231862348606289805445) (lf 9372080983420424912926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130854635749518) (lf 90170691354660) (lf 130854635749518) (lf 130854635749518)) (lf 9076870068535266164902) (lf 113262785462336)) (node (node (lf 87420906365067) (lf 116561924227124) (lf 87420906365067) (lf 87420906365067)) (node (lf 9224227824150620029082) (lf 1044926379994841126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2089207) (lf 109963243552820)) (node (node (lf 12550660251) (lf 1004410478438940684) (lf 12550660251) (lf 12550660251)) (lf 15503794375) (lf 3408159) (lf 1135006072345428020)) (node (node (lf 31339370061863) (lf 1099008066416705644) (lf 31339370061863) (lf 31339370061863)) (lf 2056413) (lf 11544060056) (lf 113262583087132))) (node (node (node (lf 145138219294724) (lf 918836589839728680) (lf 145138219294724) (lf 145138219294724)) (node (lf 31339638579237) (lf 129753110380592) (lf 31339638579237) (lf 31339638579237)) (lf 1941613) (lf 139652205404286)) (node (node (lf 88520417992841) (lf 1135019268766662714) (lf 88520417992841) (lf 88520417992841)) (node (lf 1564735) (lf 107764756545584) (lf 1564735) (lf 1564735)) (lf 17114816755) (lf 13691846800)) (node (node (lf 8191210140627843104910) (lf 14161281080) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 15772278987) (lf 3424567) (lf 13826097304)) (node (node (lf 128104447402149) (lf 1044909887320424456) (lf 128104447402149) (lf 128104447402149)) (lf 1827023) (lf 105564055535644) (lf 139652204838940)))) (node (node (node (node (lf 1597573) (lf 7084360459103108497438) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 87970862792724) (lf 95119232770189) (lf 95119232770189)) (lf 1876069) (lf 1144003926154002462)) (node (node (lf 2885804043) (lf 109963646435386) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 747687701318516772) (lf 134702322458773) (lf 134702322458773)) (lf 7449976881) (lf 13422952476)) (node (node (lf 117108257235077) (lf 138552156946556) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 127555966140472) (lf 1581121) (lf 1581121)) (lf 210015244730430) (lf 139648178307100)) (node (node (lf 1351717) (lf 1099000915631702052) (lf 1351717) (lf 1351717)) (lf 999912930287337614) (lf 3449251) (lf 112161460650012))) (node (node (node (lf 2483200005) (lf 9371810767442782191646) (lf 2483200005) (lf 2483200005)) (node (lf 16040419495) (lf 846774596413046804) (lf 16040419495) (lf 16040419495)) (lf 16443547813) (lf 116561320247348)) (node (node (lf 112711552835723) (lf 138552693588092) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638576115755) (lf 1044925280483213348) (lf 34638576115755) (lf 34638576115755)) (lf 16443662549) (lf 94569275457576)) (node (node (lf 88520954929289) (lf 122604673761288) (lf 88520954929289) (lf 88520954929289)) (node (lf 1459221259480481796) (lf 8781713156148537688168) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 3293449) (lf 98967590469684)) (node (node (lf 8412526040113556504708) (lf 122608297689144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1827015) (lf 13087408156) (lf 113261777682460))) (node (node (node (lf 10134560903) (lf 109962706878504) (lf 10134560903) (lf 10134560903)) (node (lf 3959857203) (lf 1062939682751217700) (lf 3959857203) (lf 3959857203)) (lf 15638241449) (lf 1135014321366990912)) (node (node (lf 9731956871) (lf 1135023666410520628) (lf 9731956871) (lf 9731956871)) (node (lf 106115557187765) (lf 9002812842170206535722) (lf 106115557187765) (lf 106115557187765)) (lf 2023669) (lf 1144013271063314484)) (node (node (lf 156132597514260) (lf 122606285078542) (lf 156132597514260) (lf 156132597514260)) (lf 128106595147973) (lf 3227941) (lf 116560716038202)) (node (node (lf 57728185999399) (lf 103364831543304) (lf 57728185999399) (lf 57728185999399)) (lf 1826971) (lf 105564056256576) (lf 13691846684))) (node (node (node (lf 92919001325703) (lf 900825489865179176) (lf 92919001325703) (lf 92919001325703)) (node (lf 64324987412517) (lf 103366039699506) (lf 64324987412517) (lf 64324987412517)) (lf 139104127590605) (lf 86871620321310)) (node (node (lf 87970662170764) (lf 112163609378880) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362592287) (lf 1098982770468175920) (lf 4362592287) (lf 4362592287)) (lf 16846250171) (lf 139651668115582)) (node (node (lf 106113677910169) (lf 122608298491966) (lf 106113677910169) (lf 106113677910169)) (lf 130305886871749) (lf 3506491) (lf 139652205052030)) (node (node (lf 127554691580068) (lf 720657313635139596) (lf 127554691580068) (lf 127554691580068)) (lf 876647) (lf 13826023452) (lf 6862945487022662680606)))) (node (node (node (node (lf 1597575) (lf 9297969747952281223198) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 1062937482922655764) (lf 130303739125901) (lf 130303739125901)) (lf 7315693605) (lf 109964250382376)) (node (node (lf 13624254603) (lf 109964049088576) (lf 13624254603) (lf 13624254603)) (node (lf 1098977826827436180) (lf 9002758795676143108132) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 893033) (lf 138548129792028)) (node (node (lf 954846693886673028) (lf 139652205445246) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1441187619047669808) (lf 1062953972912341048) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 17114816703) (lf 837756402310529054)) (node (node (lf 88255274414891845003001860) (lf 122608164356138) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1745107) (lf 3391869) (lf 1144006672784883740))) (node (node (node (lf 11074084997) (lf 1144024267119116318) (lf 11074084997) (lf 11074084997)) (node (lf 12819161231) (lf 855765297222058004) (lf 12819161231) (lf 12819161231)) (lf 16040927463) (lf 864793393975787578)) (node (node (lf 112711552835717) (lf 9297996781644673400884) (lf 112711552835717) (lf 112711552835717)) (node (lf 11585104751532957843482) (lf 1071960076413943844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16980549813) (lf 116559508013096)) (node (node (lf 87971199107208) (lf 1004384090159480844) (lf 87971199107208) (lf 87971199107208)) (lf 125908377215173) (lf 3326221) (lf 13825835160)) (node (node (lf 15503532199) (lf 122608298721342) (lf 15503532199) (lf 15503532199)) (lf 1630359) (lf 102265521307706) (lf 864793387331960860))) (node (node (node (lf 11208351879) (lf 1135001675372658728) (lf 11208351879) (lf 11208351879)) (node (lf 133602810945683) (lf 1062940782262845478) (lf 133602810945683) (lf 133602810945683)) (lf 7449960491) (lf 14228750499)) (node (node (lf 13892722831) (lf 927847088837361722) (lf 13892722831) (lf 13892722831)) (node (lf 139100906021037) (lf 855781789896425520) (lf 139100906021037) (lf 139100906021037)) (lf 2056315) (lf 1135009370343440442)) (node (node (lf 157232243359758) (lf 1062972117136277518) (lf 157232243359758) (lf 157232243359758)) (lf 127556839325892) (lf 3195179) (lf 112163072180288)) (node (node (lf 57727649128485) (lf 747672308692598792) (lf 57727649128485) (lf 57727649128485)) (lf 2056395) (lf 107212987154460) (lf 139651399532572))) (node (node (node (lf 110510650499205) (lf 9371810772940340330536) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864341) (lf 129753110380600) (lf 64325255864341) (lf 64325255864341)) (lf 1135037413930598604) (lf 105563317993536)) (node (node (lf 10134659219) (lf 1144024269400817728) (lf 10134659219) (lf 10134659219)) (node (lf 8523341883) (lf 103366038847538) (lf 8523341883) (lf 8523341883)) (lf 208915598835820) (lf 1144052853481914492)) (node (node (lf 105563922088088) (lf 1004393987374891044) (lf 105563922088088) (lf 105563922088088)) (lf 130305886822541) (lf 3408193) (lf 810734797835190300)) (node (node (lf 1342130966965346338) (lf 87970325921804) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 1876163) (lf 138551552344092) (lf 954855490582806558)))) (node (node (node (node (lf 1597587) (lf 918836589168640030) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 846766899831537684) (lf 130304812884109) (lf 130304812884109)) (lf 15906709733) (lf 14228488355)) (node (node (lf 7453250302387237781643) (lf 1144019870012129344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228276263) (lf 1044925280483147812) (lf 4228276263) (lf 4228276263)) (lf 1990771) (lf 837756401773658142)) (node (node (lf 10268893331) (lf 139652205478014) (lf 10268893331) (lf 10268893331)) (node (lf 12953559201) (lf 1044939579771912254) (lf 12953559201) (lf 12953559201)) (lf 2089213) (lf 113260302106654)) (node (node (lf 99517145063557) (lf 127558314950704) (lf 99517145063557) (lf 99517145063557)) (lf 134704470204565) (lf 3539325) (lf 13691617308))) (node (node (node (lf 13221601413) (lf 1144026466142371870) (lf 13221601413) (lf 13221601413)) (node (lf 104465014505614) (lf 1098981673104474132) (lf 104465014505614) (lf 104465014505614)) (lf 16040911047) (lf 1144016570873266234)) (node (node (lf 918828891447050372) (lf 9298023803242437673012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816351084699) (lf 103365233475622) (lf 102816351084699) (lf 102816351084699)) (lf 139104664461525) (lf 138550009004156)) (node (node (lf 3959660571) (lf 122604942131212) (lf 3959660571) (lf 3959660571)) (lf 8412634141899923931268) (lf 3391773) (lf 837768496938434612)) (node (node (lf 26940786663461) (lf 130856850522222) (lf 26940786663461) (lf 26940786663461)) (lf 190223699492890) (lf 139648916652158) (lf 1135009369000722460))) (node (node (node (lf 7305658333200028598407) (lf 918833291304796200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089970077883973778) (lf 1044928582776586282) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 16846282987) (lf 139651802751102)) (node (node (lf 13892837519) (lf 116561655840826) (lf 13892837519) (lf 13892837519)) (node (lf 1135012671898730676) (lf 127550328602672) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 17114833147) (lf 113262583742528)) (node (node (lf 88521357582479) (lf 122606956314666) (lf 88521357582479) (lf 88521357582479)) (lf 1486246156182241290) (lf 3244337) (lf 1144019868669952064)) (node (node (lf 31339370061833) (lf 103363220209672) (lf 31339370061833) (lf 31339370061833)) (lf 14832804045) (lf 98966985670684) (lf 139651667968028))) (node (node (node (lf 110512261177481) (lf 1144026466813460520) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915996995749) (lf 127555966599272) (lf 103915996995749) (lf 103915996995749)) (lf 17114718443) (lf 138548666826876)) (node (node (lf 12013756563) (lf 1144026468424073280) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 855787295239290930) (lf 106115691405471) (lf 106115691405471)) (lf 16980549869) (lf 98966247473180)) (node (node (lf 303139) (lf 116009483042852) (lf 303139) (lf 303139)) (lf 1062970472097464460) (lf 3260741) (lf 113260301107228)) (node (node (lf 11611234443) (lf 103363488710668) (lf 11611234443) (lf 11611234443)) (lf 1892547) (lf 107213927727134) (lf 837764099294576670))))) (node (node (node (node (node (lf 1138821) (lf 116559776563230) (lf 1138821) (lf 1138821)) (node (lf 15772115115) (lf 765699907515662356) (lf 15772115115) (lf 15772115115)) (lf 1990819) (lf 878307491057238046)) (node (node (lf 7379454317793767399556) (lf 116560313548852) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915996881045) (lf 1099005863165591656) (lf 103915996881045) (lf 103915996881045)) (lf 1144045712696983758) (lf 98965710602268)) (node (node (lf 117108257235091) (lf 9372081002112122585152) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551866527) (lf 9003074055346641010738) (lf 140200551866527) (lf 140200551866527)) (lf 9335178535360133824700) (lf 13825671196)) (node (node (lf 1368227) (lf 1062972118612672548) (lf 1368227) (lf 1368227)) (lf 131405532717199) (lf 3514795) (lf 810740295393411100))) (node (node (node (lf 1409392645) (lf 927847086958313502) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 801722100888240148) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15906676933) (lf 864790095440904244)) (node (node (lf 1206980094170578948) (lf 138552156717180) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543145) (lf 9002812838871671652388) (lf 4362543145) (lf 4362543145)) (lf 2007157) (lf 116558836924446)) (node (node (lf 711652314142883974) (lf 1004379691844468744) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1630403) (lf 1071986466303623276) (lf 1630403) (lf 1630403)) (lf 3285391) (lf 837761899868667944)) (node (node (lf 8412526040113757855906) (lf 1098994319501459506) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1728711) (lf 3506559) (lf 864790088797028380))) (node (node (node (lf 1006706695) (lf 810742502201393192) (lf 1006706695) (lf 1006706695)) (node (lf 4362477609) (lf 103365100175396) (lf 4362477609) (lf 4362477609)) (lf 15638257865) (lf 116561118781504)) (node (node (lf 9731956875) (lf 1144026467618766900) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150619963546) (lf 1062952877293404198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2023655) (lf 113261778436148)) (node (node (lf 12550627475) (lf 1044957718492545036) (lf 12550627475) (lf 12550627475)) (lf 13490512007) (lf 3490079) (lf 1144013271600185396)) (node (node (lf 26940786663433) (lf 6567707497755597504520) (lf 26940786663433) (lf 26940786663433)) (lf 1810587) (lf 98966986489908) (lf 116561117970460))) (node (node (node (lf 84122371432583) (lf 954865386858692648) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339638579221) (lf 130852622024752) (lf 31339638579221) (lf 31339638579221)) (lf 139104127639757) (lf 1144052854756982908)) (node (node (lf 88520417976457) (lf 1144026468021420090) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362592315) (lf 127555966140464) (lf 4362592315) (lf 4362592315)) (lf 17114816747) (lf 14228717712)) (node (node (lf 8191210140627843072142) (lf 14966587448) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13893197963) (lf 3506487) (lf 14228750488)) (node (node (lf 128104447402121) (lf 1098953083654176776) (lf 128104447402121) (lf 128104447402121)) (lf 2089183) (lf 107215269134364) (lf 1144052852273938460)))) (node (node (node (node (lf 1138823) (lf 900818892124225566) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 103364831641620) (lf 130303739125925) (lf 130303739125925)) (lf 7047258181) (lf 94569275613224)) (node (node (lf 9597722763) (lf 112162669690938) (lf 9597722763) (lf 9597722763)) (node (lf 846776247694688404) (lf 747687701855387684) (lf 846776247694688404) (lf 846776247694688404)) (lf 909417) (lf 13691387932)) (node (node (lf 117110136316053) (lf 14228766920) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356228145) (lf 130854501072952) (lf 35738356228145) (lf 35738356228145)) (lf 210015244632126) (lf 756691609017712670)) (node (node (lf 10773132748219717271556) (lf 122606686961702) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1071978770998050958) (lf 3187075) (lf 113260972277788))) (node (node (node (lf 4630683653) (lf 112163609100318) (lf 4630683653) (lf 4630683653)) (node (lf 12819193999) (lf 8707664924895688933396) (lf 12819193999) (lf 12819193999)) (lf 15369543845) (lf 1135006073083625524)) (node (node (lf 95117487743109) (lf 139652205215870) (lf 95117487743109) (lf 95117487743109)) (node (lf 11584834533905444192282) (lf 1062939679261130788) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16443662517) (lf 810740301567524904)) (node (node (lf 88520954912905) (lf 122608164077576) (lf 88520954912905) (lf 88520954912905)) (lf 117111747322053) (lf 3178765) (lf 102266125353018)) (node (node (lf 1368103) (lf 127558314950712) (lf 1368103) (lf 1368103)) (lf 2023647) (lf 89620802043934) (lf 116560312565788))) (node (node (node (lf 11208302727) (lf 112161730134056) (lf 11208302727) (lf 11208302727)) (node (lf 3557187603) (lf 1098968479770247204) (lf 3557187603) (lf 3557187603)) (lf 15638012073) (lf 1144019869408149568)) (node (node (lf 113809185431687) (lf 1144030865665278004) (lf 113809185431687) (lf 113809185431687)) (node (lf 106115557187757) (lf 1098971775351849002) (lf 106115557187757) (lf 106115557187757)) (lf 2023657) (lf 864793392700719162)) (node (node (lf 156132597514252) (lf 122605076348942) (lf 156132597514252) (lf 156132597514252)) (lf 110514274869385) (lf 3309861) (lf 1135009370880311354)) (node (node (lf 57727112241161) (lf 1098966279136378888) (lf 57727112241161) (lf 57727112241161)) (lf 1728715) (lf 107215269855296) (lf 13826064412))) (node (node (node (lf 110511187370119) (lf 918839888374661160) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412501) (lf 12617777208) (lf 64324987412501) (lf 64324987412501)) (lf 139104127590573) (lf 11543969936)) (node (node (lf 87970662170760) (lf 113263121006656) (lf 87970662170760) (lf 87970662170760)) (node (lf 8523358271) (lf 1062977062656868400) (lf 8523358271) (lf 8523358271)) (lf 2072701) (lf 14228766864)) (node (node (lf 106113677910161) (lf 129757338665068) (lf 106113677910161) (lf 106113677910161)) (lf 112713566560397) (lf 3522875) (lf 1144052854018785404)) (node (node (lf 127554691580040) (lf 6567707499954620760076) (lf 127554691580040) (lf 127554691580040)) (lf 1892581) (lf 14228414492) (lf 7084306415907579953182)))) (node (node (node (node (lf 1204363) (lf 9371756724247253647390) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 1098966279941685268) (lf 103915460010125) (lf 103915460010125)) (lf 7852564549) (lf 112163273637928)) (node (node (lf 10403045515) (lf 112163072344128) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675319459988) (lf 801730896981262372) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7315726385) (lf 139647641436188)) (node (node (lf 954862087250813074) (lf 1144052857240010876) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 175926222979120) (lf 1098982770468175928) (lf 175926222979120) (lf 175926222979120)) (lf 17114783983) (lf 864778000074801182)) (node (node (lf 99517413531813) (lf 14965735472) (lf 99517413531813) (lf 99517413531813)) (lf 1728707) (lf 3416479) (lf 102266124582940))) (node (node (node (lf 13221568645) (lf 113263389163550) (lf 13221568645) (lf 13221568645)) (node (lf 16040583335) (lf 1062930883168108564) (lf 16040583335) (lf 16040583335)) (lf 16577798375) (lf 878307492936286266)) (node (node (lf 774698310208405636) (lf 900825490670485556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105016045559987) (lf 1098981674178215972) (lf 105016045559987) (lf 105016045559987)) (lf 16443547861) (lf 98967590404148)) (node (node (lf 87971199090824) (lf 122606285062156) (lf 87971199090824) (lf 87971199090824)) (lf 117111478853765) (lf 3244303) (lf 14228488344)) (node (node (lf 15503515783) (lf 127558315638888) (lf 15503515783) (lf 15503515783)) (lf 2023575) (lf 107215269789760) (lf 109963645501468))) (node (node (node (lf 13355835527) (lf 1144008874627416104) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 1071947981517602854) (lf 133603213598867) (lf 133603213598867)) (lf 16040960235) (lf 14228750531)) (node (node (lf 10671480971) (lf 954868686601584698) (lf 10671480971) (lf 10671480971)) (node (lf 106115557138605) (lf 1098976173398310960) (lf 106115557138605) (lf 106115557138605)) (lf 8523849851) (lf 1144016569598197818)) (node (node (lf 157234323775514) (lf 122606553661476) (lf 157234323775514) (lf 157234323775514)) (lf 110514207752328) (lf 3244331) (lf 113262583808064)) (node (node (lf 31338833158153) (lf 846767998537875464) (lf 31338833158153) (lf 31338833158153)) (lf 1663131) (lf 92369915805724) (lf 13826097180))) (node (node (node (lf 92919001325701) (lf 112163609182248) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987297813) (lf 130852622024760) (lf 64324987297813) (lf 64324987297813)) (lf 1135037413930598572) (lf 13691453584)) (node (node (lf 10403094675) (lf 113263389442112) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 855781789896474674) (lf 69823216705567) (lf 69823216705567)) (lf 16980599029) (lf 86871619387420)) (node (node (lf 105563922088080) (lf 122606552743972) (lf 105563922088080) (lf 105563922088080)) (lf 1062970472097464516) (lf 3522881) (lf 864777994168942620)) (node (node (lf 1342130965958639626) (lf 103363488645132) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1876131) (lf 139648916504604) (lf 9297915704756752678942)))) (node (node (node (node (lf 7158066364012550996100) (lf 954865386187603998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 9002749779680795328532) (lf 846771849111306380) (lf 846771849111306380)) (lf 16443580645) (lf 14228676780)) (node (node (lf 1155085) (lf 14228717740) (lf 1155085) (lf 1155085)) (node (lf 170428463513650) (lf 1098968476816900132) (lf 170428463513650) (lf 170428463513650)) (lf 16846332147) (lf 864777999537930270)) (node (node (lf 10671562903) (lf 1144052857508446332) (lf 10671562903) (lf 10671562903)) (node (lf 106115624304800) (lf 1071961177536184382) (lf 106115624304800) (lf 106115624304800)) (lf 2089153) (lf 1134993977717522462)) (node (node (lf 125906229469349) (lf 130856849883184) (lf 125906229469349) (lf 125906229469349)) (lf 1098999269653364932) (lf 3359103) (lf 13825835036))) (node (node (node (lf 11074183301) (lf 116562058264606) (lf 11074183301) (lf 11074183301)) (node (lf 130854635782310) (lf 9003074038853966594068) (lf 130854635782310) (lf 130854635782310)) (lf 16040911015) (lf 109964049014848)) (node (node (lf 918828891648401540) (lf 9371810779537410097204) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 138001260109995) (lf 1044926379994775590) (lf 138001260109995) (lf 138001260109995)) (lf 139104664330421) (lf 139649520631934)) (node (node (lf 3959676955) (lf 122604942196748) (lf 3959676955) (lf 3959676955)) (lf 8412670170696942895236) (lf 3490077) (lf 864790094702706740)) (node (node (lf 31338833174565) (lf 1062972120357503038) (lf 31338833174565) (lf 31338833174565)) (lf 1827037) (lf 10939990044) (lf 1144016568389681180))) (node (node (node (lf 1188972292462395396) (lf 9297969753449839362088) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8929061900174174208146) (lf 10737877040) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 16040943819) (lf 138552693514364)) (node (node (lf 7600770206283894702214) (lf 1135017069743407162) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1135012671898730668) (lf 129749620293680) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16980599027) (lf 116561118625856)) (node (node (lf 105014166282391) (lf 14161281072) (lf 105014166282391) (lf 105014166282391)) (lf 13893214411) (lf 3375413) (lf 14228717720)) (node (node (lf 57728186064937) (lf 1044909887320358920) (lf 57728186064937) (lf 57728186064937)) (lf 16980353237) (lf 107214463729692) (lf 14228766748))) (node (node (node (lf 110512261243017) (lf 1135023665605214248) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915996995733) (lf 129754989854828) (lf 103915996995733) (lf 103915996995733)) (lf 16040943823) (lf 139648178454654)) (node (node (lf 7748434236364146507923) (lf 116562058543168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575583) (lf 1044938479589195826) (lf 12953575583) (lf 12953575583)) (lf 16980549821) (lf 102264782405660)) (node (node (lf 319523) (lf 122606552809508) (lf 319523) (lf 319523)) (lf 8707854107422429315212) (lf 3342661) (lf 116558835990556)) (node (node (lf 15772000427) (lf 1098955282677432332) (lf 15772000427) (lf 15772000427)) (lf 1892515) (lf 810737553727979550) (lf 864785697058848798))))))
set_option maxRecDepth 524288 in
private def p18698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fec0aa87ff0552147440482ef17a20c442ba85970a7a0e7c0808c0f100d0a7e40082d3053e1cb4169830307d22e240b586b6873f0eec0a6429f98160554154839f0606147439d8bd105de0eec18885730aea13fc2d08597162e158c29e829f04de05321cfc155055205141f4811f060614745c4816902d6035c06c8247062e15cc2ba85a10b2e167c29e86bb072a12cc1ef839f181e0c940208101020e053400f83bb177a188a607c3951825215e1ca8856981b0e5422048018a3a20025e5c335073d200640088090e760fa435f816b179520066068c0f100e20044018c15872a12cc1ef8856982712cc5f14c0f8606303a608c2a70621303e0aa82ef048e2b8a5f5c39507be2faa604c11f07d205ac0b08135026203146044c0d98161ffa4e9cabf03c6274a605c3030e620fa45c4816b0d7130260828bf8980f0e545f54c05976a15d2601c1110212007a600c3df0a0d2ffe1af83da97fb042c00f4b95878a0f1c1624315972a0c525fdc07b02692fe60388067003d2fde2cb856a97eb16842b14bf38992132c2054b9785da2e5c5d94bf187762f022bbc5790aed2fbe17c8be497db0b9c1884b3587d20c1c59a4beb821e0e8a5f4c0d3168d2f9e1cc83da971704f4286814d1716167a17ec3e905f92f9626b8bd797ae055a17ec2fd16692f8e1ef83a297c303545a34bdf81a205ea5eec5730b42150c0ab4bdb94de2a041398a468acb16342b24bd9898e130c2054bd7967e2f025eac4db17a12f4e5cb815697a30bbc5dd4b939726167a5e7c3e906062cd25e6c3e917970c0c5c44ba989ce13942054ba1873213942524b9f872a0e925c6c4d905d221542d085431671214e1f384e9060e146a427c39507ba0e8a426c395074505560aa8853072a213c42683dd10af0cbc1cf48558ae6164c189849909e5212e1ca839e8fd303e412c4785827a0532391cb8d02ad1ab60928087868e0ee2042c085000a021a2cac5430b4215cc189458f8b2a165c2a28bb282ab055442b851d10aa1c8c3c2884b0b1e1ab40b58b9f0fd1214625684b7109311f4241840a908f12bc25c840a8f0b055428f88568b1f055442b8ba90b1e2144307ca6f061e29822c7c15510ae21443c287e9174229ec423860f060e163c4244bc989b213c25d7c24d15f9163e126858f14d91e160aa88570f0a2ea628f884a8f0b2e7c42a84b310a5055639181551096214c25384b3176e21520aac15510921e1409e84db094e214c2598855175e1fa417b8ba8975f047c0b6813102022eba5e3c143018a05825e2c24d05852f0e2d0859e82ab05544294bbf89ae2ef6177850c82ab2ef4259885509ae2144253878509e216542cb85450b4625a40aa4bbd977e2ef25e0c2f90a192efe39181710d592ef62598855094e2edc4254baf829a2ebc29f485190a2214c25984bb063a0b8a428c85309662154253885107ce215c26b84f10b36161c29f878507d21fa41df8bbc90a3214c25988550976129c3c282e305c2147c42b84d709e216542cb85450b460556391850d0a162134172847917121fa409d815501822d0c4284bbd872a04ec0a6810107422134197884e977714342cf85a10ae60c425dcc13f09b209341798ba785662e9c2b54bb785de2eb25dac5970b292ece1748bb1827e055a5d7c5870b3613c25d6c4d7172214342ca8bab8b2e168a5d4cb910b2a2e9e2cb854502ad2e960b6811f02612e8e1ca84b708ba102a5cfc4a705da2e7c18882a3108e2e8625d8852973f15cc2ba85a10b2e150c2ca8b31077613c25cec4ab0962102a2a3c5870a8d2e6e2cb853c97330bb459c8b9786222e562a18b938b4215ca5c8c4d709e12e3e09d8b39171b05342a18b8b8b4214ea5c4c11f1669110e0a4836907b511061ee832f074102fe22184410771016e0c3844300b502ee05d8007017d2e1e26284d29707062c5c14b8580a60ee25c1c0f9050a2d6a5c0c08d03ed2dfe22784d296fb15442a44b7b81f200e40894b7986e60f6a5bbc347003d0cae190832a965f062c5974b7580820e7408c405b80b606e222fc04108bd2dce0a48147003d2dc617d82c096df051c1624341864a0dd41a0432d8642105c1964b6d830a00fc14381ac96d714e42c5853086db0dc41b683da96d30f541be4b6780ae0ee22c4c325068115f602d83b88a4f10d422844a98afa149c2c484a88b1f128412d45518b1e15425b2c185008610bc0d5441388260c84015832c96c70c9c02b8389087a0d2a5b0c47508b3116422d83da8aab16442aa452f870214ba5afc325008610bc19e4553864a010c217833e8703163c2a9437b87020f0c1bd45338b0a14ca5aec5310af7162c2bd4b5b8942097a5acc185008610bc0d4454d8b1615325abc181009206c25aac5a10a852d0e1f28b4296330d341dc4adf95be126c24c8b1895bf2b7424a8ade96a711742434b5189da13ac2054b4f967a05a45a6c143003d117e192839d08560d0222ec45f08ba0f6a5a5c14301392d261f383b90a220f6a5a3c3e506860d7c1c64b4589c607ec16a82c696870d0c1c84b4189c6141a4e9c9d313b607344ef4b3f8a8e161c2d342c3827a0aca160c2c307b20b0259ec123028205a259dc46708da102a59cc13b16612cde234846f08152cd60a2816296670a8c173824d053d09ee126827a96630bb40ab4095812202541ed4b2f81f209720c9c17d0325) (ReplayFast.packedGroup 6 0x32e607b8097003d32de3a988570ea932d622684d29513134c0998a85806e10841a9833c94cf2a245338497150932ce1ef83e10b1130ae14b8afb81f20982553c007002e0452550c429035128c60b68162834f10b40d34095812a30aa2d2c5a5111d28ae00b8118943328ac5188aa704ea2862518c27304e228c2515cafb145609dc5504cb180720462657c03d195b023c05c4cab894e215a0d6c1fb035932a601f8043074106461c08190994b212c652884c994f213442580f9194b01040894ca3878a0f1c1634ca183f6088235bc2f90d6e1ffa64fc5470ffd32761c8838f076a0f5c0b44c9b807200f41d0488b991e222a61cc2c718720b025a6c1b30479222e4458165991e059c0b281251699326606380cd003d325e0398069003d32561f9825a990305bc6404c9387aa0dda648c14502c90d661da8358819f0d24067838c991f050409181628b4305042d04c8d83f60892645c031017132260fd82c0990f051c12e4c85894609725d1c1251745320e06881648a87150c5fb85a31755320617f8c7f81a2059a63ec2ff02cd31ee1678c7098f30dac1ed4c77849a0bcc57e4c7589ce146a639c0f5024d10e60208588886f10e421b83b898e30bec637c1fb058d31b60fd821e8407080c205455f97562f0c2af459f8b3e164a2aac5550ab5046e09e814e822f046c004811698d72d543ff4c6997361e12633cbc9176a15122d2c5a50a75319604c801e98c708b428d4c6184a6102a59fc32907b51ade59f850e8b4b2d545d84567876e05a22b2c5670aca151c2d286b6986f04fc17b84db17ad226e0d981ea912f115c205489588c2102a240c207058d11ee240847b08151e66213833c8e630d2c1dc456f856615bc2ce458b811e02da2c3c4e90a350e2e1a1838a83b7076c44a43a5978e2faa0edc7311136076c44b8799053e04345c483a5089e01fc2c341db8e62226c44b879903b62254086810f089e01fc2c58c36912f225c44a4c5f80f207c244bc89b181a225a62ec06d024204ca62dc4c3094931661db813098af0f5c1be4c5588560cfa629c16918a3035c06c801e989f138c1698506989b01e409b4c4b80f204d2624c3b50265311e226840a988b10bc2c44c43876e04d2620c11f02692ec61798bb0987f013c0f64c3d87aa141a61dc03d067930e62518b2e986f113c2698c35898a148a619c4b3109530c625b8335109530be227844d0679021e0298086985b0c5c1ed450b89ae142a615c039016d30a61b0840a984f0eec2864c25840a0b1a5f8cb5517861ade5f886b6984705140b44c21802e044a60dc2f918362f0229ec4a70a790e1e22e838706d5307e1b18378983b0d841ed4c1b8b4e151c0ac4c1981aa0e3a5e5c0d501dd186e03e844f0c352e8e091801e9703135c2864b4f87ae0e4a356c35f0715168609180fe8b2f11841044591808610bc0d6458d9096010419e458b896e161e0d681f08b0b0d7c1c6458387ce148a2c0c033006e0e822bfc05107710ce619c884a8af300fc5cf4571895a2e8a13dc3e9169d07e6151827a83ef0fa4356417f82fe2e020d8c17f036106060c081f683eb06040fc4191830207d20bec17d032106560be8194831f05f40c7456f8af215ba29fc5870a7d000e2c580028a73162c29c454b8b22152a2b0c58d0ac10ef62cb83bc8ad316842b4452d8ae215fa292c5850a590ef62c183bc86bb16041ae40038a4a000a42bc3dd10ad2e8608f8162874b0f7c1d247e983161fa2196c02f06592d6e0c58b5a835b06140d641ab830a06aa19fc325067d12961cc84a481ff0e6c07f41a7830a069a0d4c185035106960c281a48373061c0dc43a1872a0e821b5c32906d50cf6192833c871b0f941c6434b864e0d2a104c18904110e3e1f2838e87170f941c5439187ca0e421c9c3e50725146e1f3851a84bf062c12f42618316098212ec18b04b909660c5825884b7062c12d416787d2059a0b0c3e902c1058e1f4816282cb0fa40b24b3d89922e8244cc3e9167905a61f48168910b0d141dc461b86860d6a25ec35f06f911065e3801e874b0e5425e8bca83b7226c1ca889503b62214087844083b7055414f889b112a0e5430d826305c6306444c84cd099e0a945378b11161a076c51983a516b2304a0edc12f021a278c0d281db1551306613182e3072a0a9453781290883110444b4899912a226c1ca8899182f0f941a183b8982709d413b8aa898172fdc2a24beb826204d40838bf8978f0fa45e34b3586a20ee244ec13b17dd2246080888f82760532446c42308a1222e06280cb003d1ae608f8b34853f147414f453d8202213214fc6b902aa0a9c14f431789c2137c205429f8d720a7c0aa888d111e2f5412383170aea165c29e87850202222a447c89109660f7c42b888e911b1ae414f888d17aa228a445cc0f115d15062bc85408fff04ec35b46b98e62147444e829f11161ffc35c459f8b42167c5d5c4db05ea14323ffcb310ffe047c0b58bfb112915ae5d5856a9663136c09e82f717ad150e26d82f517890c56058801e853f0a7c2a1813b02aa0a9c59882ed048e0c525f1c1850521150e14f813b17d616842a18be297d714ec44d83a3872a12cc1d14be38d6e147444e45638522158c1494b89897e2faa400c39517c51cb6178831087470f7c1d146b785f2055a1d1c14d02020e8a2b1c03f03510a7e400829f05a6)) (q (ReplayFast.packedGroup 6 0x1ff4014830d12a225142a789b5079a0f2c44982810a49224e4a2808d10eb075c0aa823503d51ff643a808d0ffa21de18683e705a6148a3fec3e707d21ff440482e911251ff617882eb0ff9065618681948a4b0f9c1f4830b045e0b220cac4311369017e02f819480530c344b78525035200a22a4c3e907ce0c3418541a987ce0fa44aa8522805325bc014854908520c3443b808d07d224f449f803512ea06a249fc3af0a9e0a34269493d935615242148185061a023427e893d0a9e0a042b189a503ca0a644c9454f87620fa435940299356250404482631302266401481d116ba153c29980a4927b07a401a81a88a930c340be41e783ce1522292c525128624fc187893c8a4b0c34292887512ee0b4c2184977861a160a292c30d136a14942c1497580f205d2292c877011a098c2808525125624c44ba8b5d004a017e023805f0a9d14961f4817507920efc03c837d053e1e7202fc52500bd25d61d883e905a605d409982870862260a4b7c961061a0f9c1f4896712d20c3c4b6858312ab0b4c185494f879a0f2c637494b87d2039c0b9492f8f760bd43f2492d887e06e2495c99b135a07744984929997a090a0ebc92d125225dc0eb892a925307740e88928925b265c4bf81d312590236662808d037626644d581df03ba07144db892f0a92264a4a4c9ad03a2260a4a3c30b12d925160728876927705dc0738132886710cc4b043fd87fa06dc00f4933887606e2218c3e707d21854208c431082220b22adc55b132e25dc0df898e8ab7156c4ba81d11321156e0e281bd12fd152621d804f0371060622981808867256c0e28966811b156c662808d013e1524219821f032e0f2c1e68c71127626d22adccc50a920c6c4b444338ab61524662808d04c6251421989771336253c5ae4433861a098c499831b086524ce499898288670c7c4ab822f045208c45ae894d12b610cc4b849458ab633142a4820f136a08c418d896112de12344b84617877e0a04141884c8ab7156c1f383e9128a185c17989458a9233141e583cd18e2156c4c4493b87ce0fa44c482f30c2f0bd43fc455b85ca07f46628549032e0c7c30b855b1301185e1f283e9045607ac0728cca8ab7098c0468b5d0a96156c6628549063e065c04f822703fa0f2c1e68c71061a185c116893b0492267c247899c9277079c4a283e9127605ca4a2c1e7076204cc082810b128e1344148493b813e03aa30bc1ed130e09122a4ccc5011a027c2a48617043e24ec0fd861492771524662808d013e098c10f893b046208bc4de898112a2252c5ae843396fa10ca49dccc5136921d64a289988c2f185c43a8549198a023404f826307d2087c0fd81fd127621dc4a48174928f062c0d9894715f525260c583b100f204cc0f580f9021606cc1308947880a007a49dc95712c224ce5ae854b0ab6092230bc549198a023404f8617043d249e43b896c8c2f07ec30b4875998a023404f8549044e13f4148461585de0f9c1f482e705da208227ec3e709fa148a2a4c549032e06840c28cc5011a027c1e683cb124e0b24140825112d20f341e483b107d205d40bb88750266039403d809d0c2a007a493c1fb0a9121d61d883e902ea05dc03381328c2f218c1f3887507d21fbc598878a8a93065c21c8cc507ce0fa418589b488730f9c1f4898507ce0fa421c87ef05ee21d221cc3e707d20ba417587f888630be417a881888230bcc46d408d998a02320bec3cb07ce0efc21c8522811b24d44cc808d02fa088410a89bc83630f941f481b0842b126c4c389b68363023c493417d926a185c1318955042a25244c38947082205f42a48551036208b449d41b1886206c402482331265255649a899907ca0f9c4dd89bd092e11842438435136d252e4c982291369251618789aa926b124c4cc492781c2332a0c7c18f02fa10644a58411128e106c4a28025005a249c4aa8934929f15242a8822f045208c44a7898f133e10ce024843293130f9c1f487ed05f221aa4c2c8630fda0bc44354955873a32ea49cc049036106460c885488c2f023449c8955130a185c4c489870442331616b8cc4930f10d41f283e708ae121a30bc987199211e41f283e9048608fc04780550c2e037a664c3e707d22604168830a886710cc0d8498785ae26024c2c08d130a25dc24b8986998f1154664499588d6102a4c3c08d1272261c10e898092ab023449c82111301185e0718956811b0234105820d12810236046894112aa02346638197034206141e683c907620fa41df82d7043209f4143817502ee03fc03380e5013a0df430b801e92ab331c1d883e912aa0b5c14386b292ab02344a046b3826605d2046c2171332086c6638197011a0f9435980e30932255221cc4b50a0d02364ca8cc70872039c046487787d205da046c21704360fa404681768873331c4ca8439042e086c046c30d011a155422989ba88730fa40bb819703460fa40598175075a0ec4099810f08720d5c43b4995842e2652665c04b01bd332604685558aaa0922663c937042e25a2662c2db0b052d76014818e935f2d744d7899703aa25fa661c271156d2d765ae899d03b225da5aec1d103be2612095c12b18e5028e015832b16ba028a2aac55503013306045818099070bfc0b78c82997f128412e4cad806203846564cbd88ae11d2619c3df186530b61f08c2c99770d4c2108037067d) (ReplayFast.packedGroup 6 0x32766578cad06ad3246184848501ba327263ec14102c1307e090816b0196058249bc07b07ba0cbc606859506ae041c49b80ab183d0a161428b2e829703dc0a54c0185f6300263ac185030e07aa612c17100f604da605cc0b1849185630a8225034931c609a8131009600cc65c4945830a25140d54c55806a311e21181aa988b0e6c1ca8118987f047c0b68c7c987b128412d4c2b823e3202449c28d112506560f6828703292c0e2ce8b90956f2c0c55b8265162113061d084c0955b2a6455681c9151d30965208a4503be292a50dca1b04de2ac2605cc0b03aa07445394c0b94c6076452f4c09817e1cc2602c2d519193006167831e97ff03dc0894be7872a0e642604bd785da04ec0ab4bbb981205041b34b8596e6266219cc4b7067113f617684fc8ae315c442b4b7d86c2118a5bbc4a109812dae2628b0e96bb131459fc485161d0cfe1518310806f32ec01b833f0856134a1aac447068a0d52587c3050b0d2bee5e1850e956b10b42604aa189ae28e61518bd09463089430a821e810302040f74a1f836a07ba4e2c4250981270e27584ed01762d4426384d29383135c27949bf87360e6412e49bd890a0e3a4dbc205013926d605d81f086b301fc1ac8132935f0d8c04e49ad872e2cfa4d5c12f03dd0a3e0c5828e80df01bc099438f81aa0d7c1c749a588e6141a4cfc2330b0d26761bd837d073a30f202ec1b300b9266e03f813293330f945ff499786760e824c9c35f071524464888c0d124526462058b5117cd263e5b98c25003d002e005801b0225262617988d68b13109c2c44977977625dc188498581f200fc08c498387c202cc23984bc8833041420c498183f608f20acc2ed02b11656086859492ef15d45cd839e92eb068410f43ff86860ffa4b8c18b03120b024b7c4bf180125a60678b7280ab090c02a81b892c7109c212884a92c300e408a495d83fa300a4adc19703f60b441104955815e087a4a9cc9901d12546197837880af015c5c2494d98160ad220cc1470831252e00f80af018e03a24a4c067015e03b24a3cb6b014925161fa801e926b0b4449a4943860a25061688c888b2b0cdc2c08c9b195201120abc59502ad24fe197893700d60d5a49ec0b301e124ee0fd8222926b07ec65147fd82421ff219ecb5f126a0cf249bc32716ed24d62138220926300ec2ab492b95522bd41358a328adf15bc5e44927817e06e22c5c3ef0b15226e0218c44912700fc0d5487798560a4243ac0f904bd1ff61a383868e6f06140c4821e8e6b06d420546b3832e087a30ac4290355162e1fc84748abb0fcc20084748ab708041634557885a06aa2a7c1fb047d15360f88c3f010106c61a181b08a9332f463a847486d70f6c22e848506d50a3e0c2828e8a4b067c14b44fd85de0b9c4104455980a0c4a219c24702a9106e1938397077102be05480af003d106612880ff823a03fa159c3cd03710176090805c80cb168c5fb82b280c717bc2f8801e8003018c0008064881b0c0c64843ff81aa12141c843fd87fe061c0c48403090e08fa1e6c18707f90d7613a8cc286470c8c1ae434187ce0d021dfc11f146104ae026812a85fb047c17e43bb84a62cf21d8c4d705e22f5a17ec16d05f90e1e1ca83b881370f6c04d8386875f05140b0436782d6047c09a8bc717f10d061cb8327098a0ee218dc0d507250b2617d831e856301e422842af943228e41328a1e84930d6409a421596022c3c1328ab4836303241b3838c831f0b440fd81a3043d05f615883bb055d02ee2248c46816f01fc22781f08127266404980290592098c124855d0a9a26045ae818e81270234164815507ce0fa41a082e5081a024c1d7817d0d7e1a1434c86bd02762f92049c3cb011a0b142068b8906820b240aa83c907620efc18d817d026204d401c807f0176024c1bb8c550a0d024e16283410636103404682c902aa05f41d88131007202dc0498135036200a44b082150799103604683e50e690f364b0894d12ba331c4b843af86820c6c1624341811a0b240aa82c5063e10341a081f103d6061c0d983af02e21cdc01c83bf09a21134227884b067a0c940558c02875f02341648155058a0c7c206834103d600e40f8843b07ca0f341e583e7016e162c04982c70486121c20084d1075d1036162831f011a0b240aa8297081a039c26881f0881b0a5c14784a1058a0c7c04683cd07960ec41f48173026600c405b801701260b1c13043af95f60a421a0c12f12950b262ad81d703ce26ba162c029011a076a0d4c0691135065614082c482fb0ec4625405f831606241644029861a00a402f83af09a605f44c38935137900a643b830d07ce0fa4185802880bf13f40be403d80762a82014c19500520c34131861508aa10cc143828b021e15244c181a90a4a00f44b680e701c624c44a9802500bd00f6206841b083210544e189c5007a0d02292c9491335115618683e902ea185418683e707d2251a219c3b107d224ec09841a9861a249a014c0290ffa06a44a6893712da25a422a8235086511564b38263045e08ec11a895d12e2256c22a8cc10aae15345ae8957053209f44b141a98a4a1ff4014830d0a9e06a44a9454f861a153c0d4899a8a9f0c341f4854f01ca05da2a7c30d011a0ec41f4854f02ea04cc14388748a9f0c341d883e90d6602344958155050e07ac2c182390a02270424689be8a4b))) (q (q (ReplayFast.packedGroup 6 0x277e28a82a31611130627284e904b5093e5b2842d0981022628a8a7a808f066c10f822108e202e2001c2a314022bd4519824f0226008401c803313fa278c04480470005276e2b4857293b304fc5d3456d99ba15b212fc39b04bd27561818c5293a70b440ed4997811602921cbc435072d225e18182ca872f0e641cb841d112d14162828996933b2d7c449884a8ddf09cc3774997884a2f9a349c35d056e0aba1c2c3e5074e0e141ed435d8d260d7450e82731479105e29184d10a0d045607c811486732924520830f14890cae1788bde80bb01b402e40c382e2030a01ec21b007907661ee833883ab0f7c4ce41d1850e00fc08941cf98ce2ec20abc13f02ad073660781010e45072e1ee89968393105c19541c3838607244e981df03ba27620e4c1c313aa2aec0f08ac48387070c0e581c7039227920e5c1c313b6073c56e41c3838a07340e589de837f070c0df8aad038a073454e41c3838607540e881d9157d070e5478a8d03be2a4a0dfc1bd038606fa4e5c9e71396099c4f049f1833a0a524f7c9f113e609a44f749398a8619fa297ca670a5e12342488a828a5f29942448a6284d709ac29743eb83260fac49c4bd1890a2f4264ac07902653206184848501ba2f442888566969f121408f830901ba2f440b483b3169d31fe0b68c4098d3046400f812117d50a36425828d0741228608f88a08bdb0f7c2f64c5580f604ca206ccd70819309e0598c0585a2334a314c325001a00741ee884b0c522fee1ee83a0975b02cc2398c04943329ac1358a44897f04042538a18877f0f7c192800d003a12fc1d0430186020efa4d6c16b023e26b255bc16b1437047c5fd4a198f0a15042ce8bc8897f12fc42549ad861231fa450c16b18fd12fe25f8112855f0abc50c826904da286a334c6a7156d14be1388a6a83030bfc1df411b89b2046c3c284f3004e022c052852f0301197663485a28cb705ac671465989b20ba4322cc27176518e61928665186619a2314c4bb022517b627189ac8ba317b42e8460b823e0d022f6c5ed0c16047c1a0865d0cb218e432282ef064a30cc32d8bad1542129c45086288bdb18e432285ed064a19ec3148659156312ec45049ad87d205144d642af94320abc133826b15612f060f48c548c731964192863909762e7c08785d08c730c94619865b190218e428f865d0ba22f0417e860a990318a42f685430a3e19725e0c4d71782169c64f85ec97c70f441e583b895230f7c42542898512155a2b1cbe30ac5274664a81aa927f27440e38a908b2f0bfc0b783e901a224fc6418c810b2e0f4c0a183b703720fe421f82090485165e0b780d1127e320c11e82450286165a672c189030e034417f823c99c7047c62548ad87c22662032c4db00c906fe0df8adc8e73300c66846218c421ce2453c30d0a451af628f81da8c43188435e48a1821e2e7a310c621115a228449b88a6979f043c6684565823e05ac5e742a18aca0a82670c3b3199d302608f80d102c1026e04d85868afb15f4604472382761c8a142c4a105092fd61e2846296672fd45994cdf802a0074093841a83ab2b140ea8aba99bb151c5d84baf85ce2eba66dc42118753366261825c96b32d645cf4afb85e22bea66bc17b02ee047c611453797460ee2061c07901d1000e001853701851606068888b193616040744cd582de0c7a669c19718d9334625d884e999f113c1ad4ccd898a2dfa665cc0310990ec609d83b08a1b14ec5e1850c9993047c1818c2298e312ec6034b57886e11424a8c2db0a0d24fe068840c8b1f163c5e44333823a04c2058c0b107ae0f1c6068951126e03dc5ff80ab127e300a058c3d7078e0ccc0588378912710b444943ed85021fa21c0c14509d20c1c163417f8aa20e045ab83ed02fd304e20e847497a30c2406e851b07aa0f641c983b502d12d164df8b2f09460f6a588c07f02692aa608e810502611bce5ac884a8de307c40f7819d0366263a048c09101711bbe1328b068dd7062c0c482ca84bf0e6412f46e7824215fa36fc187031209021b5c3e70a260daa369c14302c11a4e3498a328d4f1a9c134827315451a9e554826d15e91a4e6098b108cf70a8c5cc45bb82d61ae22dcc40b16a212bc1298c5a8a1f19ec2dc850f0dbe0bf435386930276147c3798bef0a421bc22dcc50f0dbe16e428f86f28b731b4c28786df0b7616e43498b310d4e19ec364c2ff0d6b05b408f83bf18e2059a356c4db05ea0196126806517550b0e26c82c28a1f1ad437982ef0d261bbc37383430dd61ab45a3847901ba143c35385a70a8e2ce235ac51d0d691aee0a28b448d6b19ec37886bb0de6135c5508bd10d6a1b2235dc6f10d760c142628587090a1bba35dc6bb0da5331e5e481010496129c14a4cc5832e02ec0f64cc3983a102a5a2c3031689330617789768d7719ec66186c919822fb435ac2a70d6a1b9c227807f03e2065c35d4cc18ae62d545e18bb117561a9c66086f299870a8c34982e709b22f145fb857517d9330664886ee8adf1364126856e995f2ec426c8c2796aa21525efc57317ba2f0c6134b9397262eaa2b3c5670a35296e05680b5003d25b60b18bdf02d1183e3078a7a8953283c540827514dd0cae254832a92d725b44b583b8855b29ec1568a5a83eb114c0fa4cad887606e602d81b900b20ee2529c2fb1281040e5238a61037a294a079c0f30205) (ReplayFast.packedGroup 6 0x323235ac3b51845197616881fb0701195e28e89048cab0bdc287876b17c21d7a1d3c43504890bde1d387d90ece220441c887311c621e448e86570caa2e9435a810105ca148448d865d1701019617b813f00c9220643c891d10e6238c59887d890e721cc47c82fb0fb22204290891a910321e448e86570caa227441c86b50ecd21e628f83a790e623e204dc30709d205141da83b3074e026c611487390f2238c43988c510fb0a8c5f68b330ae521ce43988390cae19543b38bbb0a1d21e643c891b114a21cc35d883890f3143c43c887d123921e6439883910f223143ec876702d61ae447184d9067d21f655088c510f321cc41c86570caa2eec3b3487390e6247419582f1182221e448589190c36143a439c8730a3a246a439c2ed10e632bc4714873898a2c3c2428918851b21cc5af828c90e732a44ce8557109921ae0c4818b16e121a6077803101d9219e151872890cb138c44b4861925a08f242dc171189902f6002800f017921661e183c701391fe61288b6e8feb09d452747f38022001408c416598a205923f8c03900760aba3f6c72502951d363a68a23159e09bc565474d8e9a28941338acc8e9b09d41348a208e872c1458a826916551cfe447873598d614ea392c00714551b2e13489788c632c5c51a8277155518be09f894d1761180e56d8aed04d22b522e4caf904da2c6a265c48309962c3a20dc60308362f6c5c185c88837106c301ca6f14da099413482671502291c4498a0e8b9b0b0464282c68b9329bc5238271141d166e271853f87c22692254c59b0a7e054220dc5c909522d6c004841a8b9300fc43a83f3035513560b184d510bd15b60b88071026d01be090806e8a7b138c169898e8a23094c252450d87ba212a278c47306f51376073813082c7058c3f687710e1e136426e87ef067e1fac3f98bcf0fe90cfe1738bc513b60cfa26ec4dd0a3e1fe226ec4d905ea14343c287f10fea040460687f289832fdc161416382a6058c26e813b09822fbc28f886a8983054c26e81630a3e13c426c813b03061302278c2f302761c8c5f781011102334443e44e7894e073a26ec1630f1204fc28f8bef0f29058e0b184e709ba19645d88545176a2f24437886d195621c2273c7890cb21e2a26ec863171e04044338cd110c9058e0b188590cb2216a0b1c4dd02c61e2226ec67b1772218a26ac79310d21fdc0c184db1106147c33d887289832fbc43044ab826604dc08f8176892313a41654455862615cc222cbc31701045608b811505211106220844515ae099454f444584e609a454b444195c22a641368ad288370a0c2ab438b89561292180c3e106f90ab612a84a4853b0f744cc429b885208645b6423f994a045a05fc2ad14d902260c38189047d016e059837c8007147c180800309ca137427482dd0836016c12d8515049a31dc28a8afd0a260f54536829d15ea0a6c560808910460e2c4134089830e0f1404483d107ce047c0b580bf0db230c45d4429d94da20a40b5850e849f224c127405b8006106c26e84e905ba0a7402d8301088204f4222880d1762151427888ba888b05ac361444187b214545d08a7b05e6203220dc301083613a4272825b098a137416e800309ce0f641e285130a2a093463b85cf0b9a1c5c3ac896d076a048c65284d1096e2bd420582a5088a06d4394441b80061cfa1cec00718410c8660f84408603000c28f84e907aa144c468838b11a90a7628f8003053a1e2c3d384e90f6a137416e84c1049a0a9457a429d80061e9c2f384e90f6a179426e82dd09ca139c05d851304b6093457f848f1601058e5dc877080b7137402d80030a3e1f2202dc3d9053a016c180829d00b6047c00184dd07b214540b1816b0dc1016e26e805b0006147c415405b8a3e016c00184dd09d213540c188d8853b000c26e851f0eb5060e179856d17890226192834102520e8202dc4dd0006147c45e40038a2a137400184e900b60c3416e87b10d96022440a84dd09d222d4174813d09ca139c2898bdd163e0c4c3178631048e124442f80bb1639022626e830911421d1202dc08900b60f6428a8ba102d6000c64086c6811313a400181830a2a13a426e830d05ba13542898b1f0916124c22a84f280b713a400184dd061a0b7427284e7053a0c8415387250b8e172405d80890a2605d4184805a864313a4001873d0dfa04f45f6857509e21d0a14ec2e70e79060e17382ed1015016e58f8b1d09222b8a001c4dd09d20c3416e89df05ca1374274830d05ba139412d8baf0a7a0a8c17684e905ca137418682dd0c06016c14e83c507b205a408f8899194a0ed415184e909ca096c26e830d05ba139c1ea851307262b0c2e881870e6a0a8c57a818302020e74001832116150a7627484e504b60a7202dc2a309d2139412d84dd061a0b7402d829d835e0a7202dc2a30a7a180c4f0815d09ba13a418682dd09ca139c1ec83d507a20f141f385111692106c5618187017e016c3a6840a93c313a426e830d05ba29ba14ecaf5053a2b0a301c53d05460bb427484dd061a0b74301860114de131427484e504b6137416e84e707b20f541e883c507ce05d457a829d15861cd40948b49017e016c5d4874d896e32d239ac3a1109a24ac215873516c914f617684e9103e0b941ec853d02c6047c274874c8a7b13a4287816b0e9913c626a83c517362ed40a6853d09e1)) (q (ReplayFast.packedGroup 6 0x13bc31c85c5181e1da4083816b14360df222cc4e3028a0b4c02f84588b8b13bc31c86630eda2eec2b285c488b30fa41ef8145072a303c619804109661f1c627879908b2258c5ec840b088e134a2e2c8cf10fa23aa2c8c10701fd15e64538567811213145e889ad0ec9144e1c685d088ef16442bc4335866a2e7a19fcc0d097e215a0c3c187031208f2044c089067e26b40b084ef0c723054607810706fb194c1b3433f861a08264d685228113022428e816101a730543b140b187ba07643148395181a0cbc1aa800b081602c460e408981a602240b087510ede1364104833f0e8d082625d88570ec502260b0808901a20f741848899137a1744262837d07b2050c28d847d0412144c23b8ca48a270e54420437d81a20f741848899137a17441f4830d12da04941be8003194a159c23bc8510b9621f42e3437d87ba0e540ec8477137a174466885c507aa144c1be45c587ba0e541ed83630b8a300a044c3dd016603441848899137a1744262830d01120f640a1851b109213141ca80b301a20fa44218125077201440754089937a174418484c501a20c344b6812510e6146c0448243000607f439c487386120c344b6812501a20f741ca80b3113226f42e883e90a260f6c1b1884310930b74652873710a1210e4de85d119a2210c0c48c0290870e5418489bd098a21060688cd10976044442b823d0ba20fa40c38ba30af90df6044831506f911de22c84768cab02cc062836304022d2a069c30d0a460c3433283b501a61744091812506061dac068814509d21954375801f02c20cee19d88510a1920fe168881e9067174464c482982022e3a40fc0cd193202bc0d08c6c8e1f1514395446d854e1c3a233c7c7096a0f84627846d1676119c5ec844909a5204e21e8b52900f1dac00f47f7845207aa3ecc12100ce04d23e3c4e30986094c1c5433188e20dec1be833118510da61b48462815b02b405a8ba318a51e860a2830318dd1e1606e8cc88eff2e4c608475f96fe01f46704727854633021cfcbc317360e7c5de4665828a0c0c4b64661894e2eda32fc981086515161538b98858715145cd8bf70585063e59c85451736063a238c4711329063e274830509960b444a181fb12e2094c1638139029e027c0c7821f0ad2065c02ac0550a9d0596184865f191e17440b2465f86122f4406e83b702cd195632a88528caf0c241224655860e0edc6114645860e0514165462f80220474398462d844224c4112462b854e1c9a2b4c4850ba22122161cbb50585046e26c813d062615cc2ba856917362ed408d461f82c61fda2c2c66d0cfa2e3433940d381a6161230ec2d10ebd046e08d82b485870b0c66387848be30c1c206436586ca118a2f7c1210269130626085a28b5301ec5e54577832e06a44aa438f87aa0f5c63d41af891e2b9a0c1c1af02c2060c384838f0f8e15dc17384d90a1e26b4322877e8aef14743f1438f8a3e060e15587e503061c244978bab0b5215dc1c787c70a1e196c6088790871f1c240c185ef0be21b22158c07b1279060e3bf8c370fc905860c180cf819e19540d7861d03b605844d6850e82c3143c43e82e7023e05ac5e380d102c2050430f865b026218ac620843302160e3c0338455056118ae32d829e8c3f18ac31683668c3b060c32a82f70a1e02cc0b580d101d916e603f84aa83070bdc0d780cf030616e430f82e70cb221fa2dcc5b904c604f41558829120626245d884d90a8a1c8c3178b9b17ee053c16180270116251c07945b98b7221f44098659119916e641488bb1772240a0c1c51d030506c61e283d506f1060e0c18807166222ba0c1c50f0c3a195c153887d055606c432f81830cb216e40b1465f81660f842398983060223241ea84b512a106c648789830362060a32bcb9717aa210a30ec829166224120d8c8f10cb220ca0c1c92516622102067c51f05ee06bc32a850f0a4230ac0b881b10c3a2cc40c188cf1552033a1c7c65f0cc22eea158c6650cc6007a150c07b056106c626d84d9124906be17b865503621eec0d786570efd06be287838f035e1f944de87de835f1f1c176850917e215cc60887910fa201e422781ef06b606bc1d982a109a60a8c29184b50f5d0e3e287817118021e820d8c2f703620e3c28788eb137a23a21c7c7d9071e143a3ecc6b70fb2207a1c7c479071e23a23ecc50f11ba2fa4474476b81560d8c0a480c7136d06c632a81b10c3e195e2b2850e8c3f0bdc287861d90662f8441f461980ee07aa2cdc2d50b3516e630d883e83630bdc32a81b10cae187430f84cb098a2c3c23e84850ed6174409d8b3905da15145ee8b9b029a0c44080890f054e143c62a807b076a333c1ad83570c3210842dc476b898a2c3c242867b1191187e3b58915171e143c0808be1122118761f087d905a612d443c8c4f08da119c30e861f053e2f645bf889e8fb3143c5d687d9110d195e17b813b0cae21cc2628b0f090a23fa32bc6570d6e11e4478899311fd21fe09d8bdd182221fc28789130c36248243cc4b50b3521ce4828bef12051f6633d81da836319540d882f687270e4c2e841b18fb221ca067c6630cca24542878923184a0d7c0d880cf17f921ce28f850f02e230044574839816a25d23ecc7d90a1e0bf40b88c01100d1f66290876b913a1adc23c8913132624823b3c46b03fe089218ac0ab06291d7e059818f132a) (q (ReplayFast.packedGroup 6 0x11de5d582f50981069e2cf8b90806300c42a641a5834e11dc0d245af86be25a44cc459581f232c22c6c89d11790c560558beb023a048418a458583fa2184121455b96e6007c5a8855a8b03227431041c996a207222bcc2ff19a915de1c183b8887b10f42a745758a8620b22a2c2ed17a50c6e19485d10ad20c6a288c569048513c6072824489ab05144ea40ef929203ba0e4c203058d055e1748156805f00bc0e4446d897232d204dc3e7013511a605984f088cf13a4322446389d614421c5c4c30715116663a86f0886725c44c743bf98ea26d21d8c94105a207ec128881f04850e4e06881870b01072e08881ca85d7326c6548222853f0c9c1948392835b0bbc3bf40b196e615c200dcb17155609b457b400b8016006c0588161035a14746078101053e0ec4175872710150ec640b887d10410a7e1df8c0f02021c9c2ff84e31866010419284b307be0a7c12387eb0ff6166c16a8c2f0a0e134c4b183b0877f147425988090b3620f2058c51d02c202c40d68c0f02022e2439083bf08da25da1dfcb8905de1c821d8c46917b102c605881ad9052303a058cb890e42303c08082eb186604445c483bf07be12d42e1871508ce1f1c6278c2f09a6131c59b87108037002c058801b035a05841d8830d0cf615145c786af020216e436243b187621aac3548aa10d350ec600184c507ce1a6c43e86a30d3a0f742d785b1072a1a8435287fd0b2a2e1219dc4ad011106b6336867b0ce1006e2bc800b061a02c40bb801b031f143c014c4bb021e2f3c558813718b2182a00dc00b016206b40b0818f0b0a1dbc014801b0e1d063e4538161097613140c784d30866113c2ba41ad801602c42bb850e8237118c5be83c30b1a213202ac1fb00a902c60b0800b023602c422c81ad0676135433d88cb0c36230219dc3b10cf618cc4638937118506b60058161023602c422c81ad0675135633d854510bd0cee19d867b0a8a184449b885c86770cec2a284d4867713141f3839509962c3c242862f0cf613141f38395099606e42628b0f090a17441828bd70a8a197c308885d067632620d6c00b02c2046c0588459035a183c30c83ff0cf6232a30cc67b1181183e03c860f199e20a4624460f8cf62e344594459861a11642914609821a072a2e2c2c1190e0b1a22cc459137a0ffc4174459906220dc3048936835b131458784850ba2132c18283e7072a01e463a885116fe32d431781ad109e2e7c61d861f077708e407541ad80f231d42e88395021a32641dd857d03d606b411e43bb861a04a409080e90c1e02bc17140b1861a148c005811b07761864005816102360eec22c85c5095a000c1f3843307fe02c43b245c582c2046c00583bb08b2171230cc67b0e8911662628b0f090a19ec3a043bb87761c5443e8712873b12b425b808882370584005830d0c32148c25d8bcf098a046c1ce82ed02762f74608887b16fe24321cec11b156212ec26284d30842172c08e8c07078a2f3c087830d073a11642ba461f96fe2d7c0f5411b979e20ec5e784bb180e0f1426284d3021e2ac42e5811d0c5618e418684590c3e091c08d881c8c730b9c40e462b884213141ce4619861a148c00581610aee063c09d84bb0b8a0bb45ee8c110e5633343b045c58866215c1ff876488672e343a5418f8052006c5eb818f086515de25d871b10ae1c621ddc4c5161e121438e401b898a12ec2698b0f090a11f42658cdf07760e5466680bb0026006c09387308aeb15140b14459898a2dfc6178cdb16be27c430c829704c20b7c2ae82230452318a1cec3c7078a0c14375838d877602262b48b0e80bf0c0c06e86b50719002e02f8089001615dc1ce850f181e04041758c0f02022e2439386c0873b143c607810105d619ca069c4bb1995002e02f85770016047c271850f0bda303c083810d01a50a7e177829f0625002e186850f0bda303c619845900160e7402085748aef15e404440d3828a0c0c2e2408980be02242bb850f0a3a034c5c486d710fa1b32069c51d01a61da22bbc0890aee229c02f84c50c56047c2e58b4f0da221f4363462b898a2f4433c4625967a15a22e5c4bb021e172c558460b950a134a2e5cbcf151115de02f850e8113017c2878577011117163758c528aef15dc08f8c0f020e30cc60780410bda14740a285bd13a915de6198c0f008211642f6830d00160e742bacba30cc915c61ca81d907ba2d44661453d820e0434628439f898e2f645a88c1c8113017c287830d0112148a19bc337173d02262628853060e051427486eb061a17c41ca83e90112047c30583b9071210f45b186e902cb0f742b84089861a05ec183814509d21bac262885317a205942e8833b0ced017e044816100be15e20dbc1b70371017e1cf8c0f18660c94080805f05de14f4393873d0c4a041c1b342eb85d614f21cfc05f181e0404177853d073e25da29ec4db17150e7e5c48c33064a303c2e5862b0e5e0b6c2bb429f8ae60e7c2ba412585de135c5df8bc310a9017e1868579024a303c6198041028a138c2f6811f0cb605ac60f8107178e007c02f82d5053d04962bc8c0f18660104259830d07be17b4271814501a20c0c33288990dd6049429e8ca48aef04240cb8577035225722bcc509114d11662f682d3097605141ca83e909c611641ef8c3306da2d022b3c16b18110df61ca896316c1022604485670af2) (ReplayFast.packedGroup 6 0x532257c395096630cc58c84d28903150c37144598a762f0c22c447783160614148446d899e2cd2231c18700161b6222ccbab0dc50d9e0c38522841303cc4d682090556061c0058367030a101c32785430c4e12d420d4367841203cc0c3800b08b205ac08f8c41026201c423183670282159a231c01d064a30cc08c445982d600a43248bba841303cc10481878a3e061a222c0351289001600280110645061e0798ba518fe00cc17e816d0726061c17f8c3f191e0b5c22285b2830f061c07944458b7a150c2da4393985603ca161c4c7110903ce16180f3001619d2166c2010b990a761ca829c81e70b0c166851f01e60b0c33940f381e60b0c49c40f3858603cc33842c385860e4a21dc6bb03b50e4e00586b50ea90b0e0b782ff01a2339416142b58726060a079c44501e610ec32e82b50a4503ce0798445896a0ad40058cb70eb103ce00582b50eb61d2413180f30a221d7221dc00b056a076a1c9c16f05fe0e4c64142b58a3e0ad220dc0ff10ed0fc607f8562877b002c33d43bb81fe1aca1d4c0ff10710e7e07f8524871b03fc4b7429381fe0a4a14bc0ff052d0a4607f829085c303fc17042e381fe0b8a16ec0ff05b90e2e26f838a86d303fc282428f81fe0a3a049c61701fe024a1a0c0ff08b10c8e634811286370ea41cf411b87e2046a16fc39b0c5d0b6e131841a85b3118c05d84d285af03742e88c5085a703fc0d082970072087a168c4ed09010ad629082b48587078c434888a856b0ad416182cd8cde0e3c02f867885870ad4131867d0cfe03cc33942b585fe05bc143c31f01ff03fc143800b05b60b4c3cb82b501fe147414382db058603fc143800b05b6183c2ec85db177630dc3b942c380161e8a15ac28701fe0b6c00586fa852b14743e5428b966214743ae428781fe0b6416d81da84fb1e0c005882c84970c9460141cf888a164a0a7c90700161f9a07fc0ff0a46053c16b8620829f092c0a782d7059a073c397426181aa2d0a125c14f0496098416b8263186e03cc3b94261839e0b5c5d585a3176a2e4425387330cde1d7c2cb424b81fe0b5c39d81cf83060c74014418782da06da0a7c0ff0a4503ce5d585a3176a270417a813d17ee0ad42298b9b08ee13640a7814d0116009c07983bd0a720c8a07fc0ff061a061c16f84c5161e1214005879e830f03fc0c381cf0496002c3f18bcf0fb5092e168800b04961eec5e787b88497196400586a50d01061e07f8235030e03fa11bc00b0dfd061e0058187137a1c120e7c6c1039d08d6005866a839f03fc2628bd1030f002c38340ff8a3e274c36280ff030a192c3028635046e179207fc6af0d8a061c07f8177036f00a40c14187864a2ac432440ff8d5e1b1407f81b7098a134c25d84a704c2073c46b40ff81fe10d416f86af0d8a11f4423824b036e10d423e8847090a08d40c3424b834609f459e840a846b209c17988d481ff1abc11a82df01fe0b9436283e709a214540db8187050e068c13e81a10416086459e824b08a210ec1208c990736047421b424b888e3154037840b023a0da400f418785160a5412581868517043c0c1426190460ffc41341b792062f3c47d4187830e0ffc46a84d913b2209a0c3c8d109b2276441140ff898a0f9c28d84d107a20f6427281b704c209f40d0818701fe32620dbc10b020a32642c281b70489098614a826100220474554893309e204ca11bc2f3058508d611a823713a618d213fc07918e908de11b84c508da0b7c2628089095e0e3211bc2350d5e0b440cb80b711a108d615586af05be065c05b86d9055609fc16f81970d5e01e40d481eb18ea08dc11a829f06363254082828a863701e463a811d051702bc075427f84fe1abc15582df032e02dc36c427f898a1abc23682ab00f20b7c0cb81f103d631d4224831b068232545d4828b04fe189428d431b876a0eec202831a8777048408e84c5175202bc1dd851a85870b0c5d846c58d5e1b0608f84c50b96060a357c51f0d5d0e4e1e383928d5f144438087170d5e0bcc39181010eb233443aa46b58ea62fa43ab46af93a61d22288c4c517a21d5a0c3c1870346082c28846a982220cda352c77b137a1df234dc77917621eda33dc2a30df9136e26d8a388cef04fc3da46638fc2002c48044fd9056002c3c0441189fa10422c0c5811145197e5dc87b28ca72b6c58a849716250ad626d82b48c83041407f4585830e161400f45e98c82002c2f446458d9e002c34446398d3e002c34046339046002c3bc462b8db2002c346461f8276206230dc6870d2e1a2403286808c331bdc61b86fe8c1f002c342460b8016091c34145ff860a1242289c0fb04b10ca618b84a5166d0c9e0918c7c83c70c9c194851283a7002412c41c18382074c55e41e183c22b9c56c81e313b9170e3f98c5c8aff01342bf45b9806a155a0e0c1d303822a6a2d8c3c516d1167e1e38c5686df0dbc5bc45378a6e2a8c1338a1c8a6f09941388a2c881f0d0c64e41c18382277215fc12d077105a61f4853682c72e8c0b440df857e128c1304031806207c2042c1630f2500ee01d804306fd014e06f805316cd020e04186e70109014e02980de83c307844f481dd161907860f081df13c5074e49f81d3037a275a0f4c43503d22232051c40f014515362a682e705de1efa2a6c7b505ea1f2a260c7bd0fce30dc3c0409599260dec1bb83cf0129))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c626856d026e04c43ec808500f6047406e80a901c2111415981e301de06fc1fb85270dbd037639b8a3103fa08bc118829f17f102c6058818281b7112450f40318a4200c2048c3d1079610dc18b4081819e1eca02ec0cf0d1d011e5b28ca90aae212a018c031064200c40c380db0122011c0cb8080806300c434a40478062017406f82fb059e011a02ec03101ba060c17e805c81bf0c84385404781220c7c0b98971071e011a06ec3210d2902f630c870c816f065c08a82d300661fda04ec6690fd20d72036c06d0bdd00c601883210062060c06780b7013a036a05bc0310306033c02ec51f059e024460082fb10d6017405840318a3e00c433582ff02da0372018c51f0062024430d81970cd6186c040c0b700bf118c0c1403181220b3c17d886b071e07ec6448ca3040e051417e87a105a213ac023895b180a0944018805f0ba100c60cb8cc5017602b41df81b5006211d4645884718622a9c14b40478f4213ac1e8814505a207ec651894f01be17340088009003a048c0238991017606d4161808080bb32240fd89bf01be02f42e6825d07b20fec202805d086606dc110821f016a157202ec40107f601740d984870a9d02f600e894f191207ec0048147023a03e412b804705a204cc0e48bd9017a0afa103c6810a3e1a5c26b8c1b0d220304103868c836f25c40cd81990ab502460db831d050e061c14381b702e6024419042878cd6147c0db816d050e024617d8183013a0242143c6890d0230dc34b41b7836e3004190866a849f0a9450c41b7836e300419041e1854a297a0dbc1b70be617d4600851f0d9213020dbcc010a3e06dc18c81e101bb2e9463f8c3f191e00cc06e83fd05ad078607f81e10d1106de28f8c01036e0c7a125c46d16ad06de17f81b7049607860f08c370d01092e16d87a4840f2d1c347408586420212102c3b50269074e0e989d083c3197c3c141cb8e1a1bdc03286fc833f0f5c1e3837904360dda0cec0d50ba220fa02ac1fb00aa153c2c583a9079906564df8243047a10fc49681b90022336206fc149002e0b32048c94f03f6328c1608091050a128465f824f0c5a0e840a3821f06ea0df2048cca3109621345b280411872087c048822081630b3c17d886b1802253c0fd817319460b0465384ad096e1334058825d0b8a337c07d8b5117c602f60da843c816307ec651862d049e31b405980e31251024e08784bb08c602c44cd83b716fd01be190809303060bec03740b1852e0e24149406f8832043c07f84bb18e22ac423186a9078a0c940378432813b0bec49a8c7081230dd40484093819e024c0b9832105f60a1a049c32101fe21ac17d8183019e147c25d8355017a02740e5820701262e54148884b033e0c941a0409385f603fc43581cb040e12ec12982510126037c15e80b1064a337c5cf84cf032902c607f886b05f6067405d8194813b12ec07f82fb063e21ac0d9809d045a0814103822b053e0b64601839f17b102760d981b5097603fc65182c110962134129825101260a0419280411932300c0588b73086630bc1ea81f101ce027205ec4bb01fe02f45ca86f3052102f605e81cb0976094c1288093057a0e2414b811106ce0f7431481d9063615c464c83a709a5072e25d80ff194608f4425884d019a031c12540bd897602f41168205040e08ac14f81e119a2072c0ec8109079a31841f841e1897603fc0f08b9505220fc4618828c83c308ac116829f040a12ec07f839504a2024c1c482970222300c1e6804f0372055426781e087130a045ac40bd897603fc65182c110962134128832500823264121892d009e02f442b8580817b02f40754367913a22a21aac4bb01fe21ac17d8a53126a212c426832505020ec46368ca108ae02cc21384748643147c079c0f30642239419080f3019e239c44e881c864303cc1aa83211662247a1aac0f306422cc40c187690dda05c40148bb9118d0c860798321067e033c2a1883c867f033c40843218306033c190802902e21a8a190c0cf0e35069e5218267148903ce28f818301e6069c190863d0dae24dc4704321819e060c07981a7067e0d5437a8667126e0c821aac1830b4a0404273884e867f1aac30689371069069e07987510ede060c19f876281e7060c0798b31034e227436a863b126e237a0d3c0f316621d3c44e80f38306033c079869d0c02069c49b881a834f033c38a40f383060f74067835518e203cc0c1836710ae129c0d3436783060f7463880cf0a86203a1aac0cf0e3e060c067833f0e310cc6197885706aa12b4198434982021cfa1a0cbd905b10c86598891681b705cc600405d81b60172122c0ff0ff1067617d80ff05260e7c14b825304a206742198c9900d206cc1a08245047a10d444a40f381e621120a6c273140903ce2a18814819f0d240a6818701e6002c067843b028a0d9c6198c0f0bda147402081070c9e0c84371436781e6061c0a68349019e10ec08f83e900160d9c26285bb0be2214c1c383890db910ee00586cf135a236a1a4c18700160d2421d84de869314241b3405d8692017226fc14d030e002c07986cf019e05ac08f8bc70c6a18dc5f54321823e05ac190428f821e0a3a231c10f09762ac45e78b5f052d116611482208413190c49b88f6829b08240a684630a3a061c00586e10a1e0cfc36d414d841204f40c3800b06ce143c607810108b2) (ReplayFast.packedGroup 6 0x5843c841b7860a0b720dac1a500320b7407f81150a46131426984250675069600c8523001a069421a80ff022a107422b840b197a006416e8b51130e0e5c2688b3d05760db4286818283530a8c152878a834b13440d2801905ba148c27584c9167a0adc28d41a5801a006417182dd01fe04540d284710996148a0d2c41d0032062c0d0c523098a15220c5c01905ba0c140c04187830e25f44d8826d1341061e0c386cb1315061e1328273134d060600c852282e7323c12e846682e305c40b98af904de2c6a0b9c17104ea099c5834171947e28bc1348a36806300c429082e0822b05cc00c811502e2192c31385e5019e181444e8bb90c9e2d7431a4173803204543214171822a00643238019022a17940678605096614740b887350c9d05c6448880082df04e435641558016178208ac019022a055400580190bc216fc005816f0ba61e142f5416f80160a8c0b982ed0bee2f4c09c8189031617fa0aac171055605bc00c818b02aa060416e8309175d060600c816f0a4505c60b78019030a062c0b8818102ae061c2e382470b6609fc30841878556163c16e86a6830305bc00585f282df05bc28e800b003217dc2e98173801a0bc4195800b080e100c0c28c110b5616fc0888079077d05be0058189031605bc2f0814510c905be00c81150a3a136c0b741718016174a0b7c00b0bed05b639b806e82cf08840374155803204520a8c59b00dd043622e811a81e70f146494063801a06246324013837e16e426940058026019c0028136803b2e0c43a84a30a0d0016006800f0009005635681390301003600a8409001a007407781e2802b006400a85cf0016170200ac015003300c40374015802a002c2d64015802a03cc32685e7080a10241fa80cf0c0e2ee409d863717de030c32840158b6e002c2ef801d001600540068019064a2ac403140f3864a30cc2d6800b0c910326112806e81871314044409f86561cb2049c47904c101be0b380cf01861a640b3800b03b6060c03780cf01861fec2fd809f01260c940b887d9034a0554626807910060104083831512a5030e0b3813b0016076c0c185210c422fbc28f809f0352059c00581db0a3e04ec290862117de1afa04fc1670016076c29086210a3e033c0d0406f82ce002c0ed81830a421884067806e812b147c29080f28127024c0b3800b0d79024e0c18c330c42059c00581db019e0254037c09300dd02566198621036e059c00581db019e05bc04a816d02e617ec2fe81870fb207240da8151013e072c0868107064606940aa80c3019220120d2c1bb054a07840d28a45037a302c4998a508397313450682a502a9072629d854117861674285848b138106de619873b035202520dac101026231345cf811d02aa069465f824e8353059c06788090c4618842c0893706cd05be619862102ce002c0ed809502de05c40d0c73b030f2274388406f80de1c4204ac167019e02544548173100502560b38c33019e18841ee8bfb0a1a129c04a417382ce04ec6198bef0c4105b606787fb113a222204ac10102ce05b41f2835f012a0de4232809f095213d20b6c699111e150458188aa82cf1a143cf879d17c21e6a0a6c17b02cd037624d80dc82970d3c1dc413f841204ae00587d6822b189c00585dc8223184c00585d68213062410140e581560d8c18040e18fde002c3b840df81be2bbc2458af081bf12542478af281bb124c24c8b2c817b053450640b784da2912058c0e503c6325a042c11f074900c6290803080ab02cc1ee8330806301540188085072603fc05887a9156e1bf2058c0b10a3e00c40428393190604e435685f9056902c60588055006202141c982cf0dfd02c60188c2b010b147c02a82cf01fe0c8404287e70f021ef403287b0810b015428f82cf064203fc01880e102e202143d482b10f55021602a831900620154167851f064205c43ec80ff010a216c03c8c4b18ea04740c1810d022a252a042c0550a3e0b3c190803102e202c405b8085017a04fc3be85a90ef102f602a82cf01fe0934152856f15ee129c3f481d30c6102de17a82f30f0502c63db82b10f710156018857900a9023623c86b680ab02340c1832100aa00c405884bb08ee0bec0fd8c89126a0b4c128884d109603bc140833d048632846188cbc811b00c4046805502e21c1202ac0b70162015419040b7811a147c05e80b7006102f60588055806202cc39b8c2705f61dac6468c6d19120684129825100aa03bc4c0892d087e005430e40b18a3e00c404680b1064202de0b880bc816300c4046817101610236018831f01be03740b682fb0222065c0d4812b016602a40a5808d021212ec23b841b080a02ba046c197011a0f8c05b896109a212e41cd81ed16c21162095c1970e6e0eec0fe8229045e08c40f6829f09a2300c05b4111863e0bec06e851f022203cc3824111806205b404680dd01be02cc3b3873702e60e540848111097618a40ec80ef17b203a4269812b049505ce18f82fb0a3e03cc06e870882db037418f851f05f60c8407040dd81be147c1648183021e041c086832101ba17742fb85e100ca174a06ec0310fb2147c07780dd015e04562fc85e30baa01942ef40dd80620c7c06180dd01d103be06a883281bf147c16480f301be0b2418f851f05ca1bfc37b870d0e1604fc5f240df8592060c01480de81c3072c37f40df8062)) (q (ReplayFast.packedGroup 6 0x1a5c01882a30102027c00580ff022a1f943ea80550fb902061768031054614745e98139001603fc08a808101821c14055866a818303fc18682dd0006002c06087cf053a1f32060c0ff00160c3408a8b5d0d22015409f408185da00c415183110ae62d540ac80c100161f4417b8b470fbd00de215803717ce052a018c0e5098a0064018808101fe2cfc45c40e5820e033c0728019010203fc45f815302e60d2460741738102006407f88ba82a703fc0408019117e041c067858d01c9041e07f808100321e9a018c081006203fc0a9810702ca22fc59887a682cb14740b1c03105b9054e0728031010203fc06787a6820f03fc04080311161020600580ff0352054c08387b102c61ea40b280810f56198442b4165801603fc3d481a902a6041c0b18395061a0b740a283e9022a0c1c26285870342215c02a8165095a17c40a382c302ba05ca083c1a902a603fc08a81ad02c60f7c60784b3186601040e7811f020e089a0e7c0ff03520c3411f81230cc906b60d480ff00161e9428e80810d0e1bf400580ff0cb606b43c341a981fe002c18680e503521e9416e8c370a3a1eca0d4c0ff001606a43d980e506560bc418982bd0f62135c0e784f310aa123457d41a981fe002c2628b3f0f59058e07280cf01fe1eba072c0ff00322034005877481a70ef4380403b80b60fa40688309090600ec07280d3041e08f4241818504a20e6423e842903b206e2069c05b090600ec059830901a2061406481fd01a6010c2cf816281cb016c18480d11132120c0c281990336065c0e582e104b2189426880e5045a07f411281ee81cb06a45a6801e807703fc02d830901a226b40c280b30416086411e81a901ca0f1c1eb803b06fe08840db8b4d16c90396068818507d225b40b183ab076e06640dc40df864e0782055c70300aa1c2202dc0190a46016c02182d280b7148c05583e1030a0fa415882d305aa016c072842f079e0d84110824305862c6424380dc815702ac16940d381660dea055c0d3015603140a181fd135d034e2a9852301a612cc1ee82b10166037c2d8838d16c9037e00881970cb63292069c1850aa6148c259884f07ba0e5421783e901a6007c0d5814101f20e2c109829681bb037406f421387f20d8410942f584860e1a0d4c0ab028626ba037c4c3098e07ec0d4850680b7016c0374109821201ba02ac05500dd067e0cf806e85e732240374287850e01ba13fc27f00dd09ee13d806e85d7301403742e5927601ba171c2eb00dd0946128806e815b02b403742e18f4201ba0cec19d00dd0b6e613806e85b32eb403742d5930601ba169c46900dd0b462a7806e859f323403742cd98da01ba164c95b00dd02be057806e835306a403742bf88d601ba10cc21900dd086e10d806e833306640374217842e01ba15ec2d500dd0836106806e8423084403740b5816a01ba107c20f00dd082e105806e83ff07fc03741fd83fa01ba0cbc19700dd088e111806e856b11bc037419b833601ba0d1c1a300dd087e10f806e815302a40374201840201ba159c53f00dd0ac6239806e816702cc03742a5997e09741f983fb09861144269429f8da6007a14bc0bb0523090c269428d819e1a0a048c461034900360068090821300340844055801a0152042c00d01090a1e0068a5a82cb00340b2427f801a161213dc00d065109ae00685ae82d300340b44163801a058a130c00d0a7909460068470815b003405640d3801a034a127c00d0ae1090e0068bd8844f003426a4225801a325a110c00d1745087600689c2815f003405740bb801a02ea109c00d185908260068cb8840f00345b94203801a11ea0fdc00d062d078e006884683c300345fc41db801a2e720ecc00d17e5072e0068ba8839300345dd41bd801a2d420dbc00d04f506a60068b36834b0034205401f801a007a0d0c33f0f55044e089811700822a420c5c3b506ad0526113806e828f07ec03740c3854a219a022c82500161dea019c033008a0064291801905ba12b421280ff022a030a058c4c50b0d00ce022803300320b8c10c82dd0d26213c5cf842703410116019801905c6084c16e80ff022a06041f380b1008a0c1c35c84670b76047c0d2840d026613142698853072e11b45b182be808b0034058818107ce03fc001803300320b8c10c821d05ba04540a382b70576069426284d30a36107421a839708ae32f4205836d04ae01140bb80bd817a052413887f4829329e413b8a44808b003421a841d054204cc0228121100d051e00680b103020f9c019801905c6086410982dd01fe04541578369138a0fec26181a702ee062c24881390292051c2688bf903e206e40df81610f1606a42a28770834f06f413581a6816300cc00c82e3043203fc0588175036e06f43ac826b077a29120deca0b141a099450241b785c6086416e80ff056e06940da40b1830200cc00c82e30432084c16e80ff08ce06940588759077a29e45228277017902c600c82e304260b7423380ff0006086410e811502f60f9c2628853001a115c0a284d3083a10d4609839708160db432a8257016211440fb801f00ea0112058c00d016201145d184d4836b05d405e8759067209dc1388a78817b02f450b41a5884a2dda019c019186a003407f81b50fe6069400c82e30432084c16e81150302000c269842516ee06dc28d849116e600cc0f8892d037e) (ReplayFast.packedGroup 6 0x3fc08a8223005602bc143840d081e1ba2015c11504ae0222011c10905722cf2010c5190106147401984cf09a2004429380ff07ce045417281470ad22cfc31281950732095c0478087015e014a008c0ff1782008c0088b65188e002401f80210266062c152402181de0064010817509a203fc0088b65188e00fc5cf84cf000e008c00c8173137e074c15e82b70a46161c01d83e306d5008626880ff00222d94623803f173e008410b820b178200640a58031014a283452c89f514e200ac53c40a5814a273c534875903ba059600586f8814b09d44f68a07142a284404580a50a6215ec20940ef81fe0044623803f16ca13445cf850e802f0dec1ab83ad068631e2008c44f01fe008c4df817301de06640f2820b1782006408a84cf0892148c28184fb057a0fb412d851304b204cc2008011002e05940bc834b077205a4218830b02ea25aa0bcc3e507720e141204165890e0f942bb83da81df06640f28023042e082c07f8bc10032059428b85190a3a113c16e83e7034e03ec07f811501de0b5c11e40ef81fe04540bc80ef035105e60bc8030834f00c407f89bf07722d8c611817981d605c631c808105fd0596011809902c9046e17c811b0219008e00c80ff004600fc623817105ba020c26884cf0a4603fc08a821d094a02220b8c0ff004600fc62381e5188a052c1058bc10032045427f850309f6133c62d851d0892113c05d817107d20434620811f0772046c22e8b6302b608f208dc11b06ca0b7c08c410d988a2ffc086811682e30af40a58031061610443a184990c05028622785528047008c0b18027981e060a011c2ab09a2085c0a5820b01fe2f04018817902e21d3404581f50ab214cc0138023034e2722011c031029605c4105874d08a6085c0bc808b01fe2f0412281b304d2271c0ee8023014106ce4e581a780460292013c031042e05e4013820b132e1d32050c0a1001615520bcc1b313dd05360f08178814f029c1098219149d02c601881750179020e018841f084603fc1f98083165e110420e83ef099e1134058814d093217220bcc1a71345053601884410162126455740b1830e084c0f0826d0372099414c8a9481370c2c208801a81070fcc211841f04a603fc01882af04b626fc12e8083083a0ae411180fb0842133c5cf809b09ba04ca04dc031055e0ae411180ff137e0af4004801701fe04540188019016606d429183e3013605a2041c4230062107c15780fb0012006415e852307ce02c4267844d0896020c09983b902f22d8c0a64253806203fc349825b055d084e139826904250916122827504ce2b5a122ca2904d2289a0d9c1b313f6099c4ff41b384ea09bc4fc4099856e02c2047c099011e088a00ac0150d2d00765a0801c831306140c48166833b0c1407f897109d2091426583e7028e0bcc163825307a62dac2b481a305c20674166823d015e06cc26281b885c303fc27482e1061b00640bb418f850a05dc17f86c3031e019217fc2ff0dc20a1434f8bb90d9e04ac2628b3f0db90bfe28e812b850a1a7c34586e30d6e11e409541258d2a049434b42fd82660edc26942f987862fd214ec0150dc6002c34b42358a6e24aa0e6c46108ae059a032c235003219d200ac01900ca033c00a866a80cb019400a866c80cb00540408674802b005403280cf053a006431c86e105f20734287429d80ca0064067889d0c71019600a80190d15005600a8081061a18e400587850d21005604a80310a12019417e80cf0cd6005426d829c80cb0254032803085fb150c34040958d12025432242fb872a060a015c08b00550bde2678cac85e302ac3d342b5845a059a055c00b0f52002c343800b0f5e002c3d58115126e02aa10ec2b504390a4615a8290813b098c04e42d58c2a087a042c16b010902460c48090851f0a3c08a42b588ee045213dc2b504f50b0e0258062853b1204345429785620dea048c43501210a16067868a84db0864109c6690296084c552422588ba069210cc66902961bbc109c499088107860f0827304ca26a20f0c98d04d225ea0d3c9b304da25fa0a9c0ff03c2069c0a98cbf050a0cca0d3c225003213fc29182dd01fe04540f7875882a713440f0814b0032069c105819902a601b4297801904260862124c2bd0a45084e07f81150a3a0b7428c82070921054e21680ff022a084c10c84c50492303c2568152849308943ac42279426285424b8a08843313fc291421381fe04541098116834f078407f81150032069c10c82138966084c16e41a7806207840d384d101fe00641138c5f0351089e588807f023a2dd412442258016020437b4219806203fc08b81a683c313fc00c80ff022a0b740f082138a4607be262839c83c3006416e814702ee05d403c80ff022a170c0f08133050a06042ff84d1040e00fc0f841e180320b740a3817702ea052c07f8115023a02bc65f82e50332081c2ff8522839f32540bb41bd825e05ea0d6c1cb0a3506860d0872300161fba0d4c6d901021a820d0c77101021e2a0bcc03102f202f205bc25f030d029e53c80b714d500ae015832d0a5a14d40b080a682e703fc15d80fd04b105660de82ca82a7022416e414b8a0200ce0198030827f0f444df82ca82571b6436e89930db5041e3e280810ef9039600580cf11a623f45988044818304ac47b409f91de002c3e7408180620a8c04f80810016))) (q (q (ReplayFast.packedGroup 6 0x840dd802d0322064a015c14b0022290452584971499009e013803905c9009e07f814705ca2ffc5bd85fe8043052c0138009002605d40088020804f002406180308043297c00dca73092e29d200bc27514bd004e002852301fe0044009812302c613142698cbf028e119a009c005001219940b140098012033c00b8009000a148c2628013001623fc07f8115013e01540604013967e058a004c0050062006c0408163001213f45508783098a0082004c11f000a052c0b180ff022a004c0138cc901ae1e14130802b0066002412b8037181a02e4172899b01fe06ac1448334806f00140b18785060633241ca811f07d200dc2be838716c60b4201bc00502c6332407f811504c2035c0138145023e0fa40a584c7099a093c0998b9f19162d7c172403381b20fa408a82d7197e097419b83f307f610041a582f48057051c1818cc9028a164416582d7078a0b8a013c0ff022a0212009c00502c6051408f83e9002203fc5e68cc90aca0c0c0a380d9027e004c0de8027124e070c3c84027828e04540f880db130a066c0ac4013800a058c0a385650026119c14e4013800a058c0a2830301fe051c09f8cc901b21e142b28011186a047c09983e909a60ee401b8b7707de0d2c1ac892700260a3200dc01b000a058c262868b0b76008659f81068037148c002c51d000a009c15e85210062006c3da87cb00661ab200dc005057a14842808011010d00160138005041607cc15e852109fe004401880ff0a3a1534036802100b200ac12c82a3003500862a680310f6a1f2c1268021175501b601385210a3a0af4002820b002208a402cc1bf03da1e2c3ca806d0f1100ae1158898804f147400582bd0a4213fc0154005800a009c15e852109fe1474015c083020220040c14027800a14840158285004e00ae2908005057a1ddc3da8c370529009e15e8521000a1ed401380310a3a1f2c0b78566804f147400282bd0a421d7402987010e922cc438b4005804e0014015851d0a420a72015c00b0055001628e802700b20204290827d053a03fc0b585670282001202cc00b057a01b402c87b8804f147403b80270a020af403c8223031a03fc1de8237001600c412682790abe1c3203cc2bd0a42140407f81150022021c03c829c810f002c2a6803106160a8c3294079823e03440b58bc701be03a203bc02700ee147403c82bd0a42020e067803108221c8c2ba881880f30af429080310f6a14743e586ad027200cc2b3829c80ef01dc290870080ef0af429087490a42014c145871680db136c01840278202009a02cc7bb0dfe1a242f089370f6d014e0678700807708a444c4033806604f430f40338cee1dda011c0a116c900862b5817c802f05c4018401581ee32c2002c115000a02ba008c0150042004415e80868023005401080fb002e113c267801100320b7401985230572008c07f8115044606a4057806900b207aa011c0fb167e0adc15d80ff022a0b9405689088043005400b844f099e13440088019010603fc08a802305ba160c29182b7013200846118b6307720e64044402185ba0264227802100760b741e0802100da0b7415c803301fe088c0298b7a80db2cfc2be405383d601e40d4403b856e0aec15c844f01fe26fc5a283b907062d8c2be823c8047005400b84cf09a2004400c80ff0a0213ec15e80230fd20082011c2bd01fe1fa415e80b707d20ee4227844901fe04540118c5d0266196c1a58077007603f40a1801e807722b43724023804605cc4b68211181e033c11481eb19760a5c38240238046033c111802b81661c12011c03102f602f2010c0b1039e04c200ac017099e13440088019010600ac01085010a0613ec28e80ff022a00841c580bb0062061c0a683b9055e113c22482bd0046033c2a68015003607fc11187f1021a046c01d847f02b601b41a540158062008c07f80d30cb60052011c30b01350086018814d030e0abc227844901fe045416e8523006608740118b3d08ce02ec0108175025e07ac2be820306c900ae268803100220abc00b84490032020c07f805300560f142818c5b05ba148c084846680a713440188011055e0064010812902e900860538030802f13440088019006203fc01081630a061474047801701ea00ac11f805304b2026e04d8411042609b41328ab8802f00442688021016e023c0b18019099e020c01880ff02d2005c0a680a50226092c1dc8451026a0d0c1a680ef02ed005e0b4801109a2008405b808f0202058c27d85030032052c04180ff01f221d411f83fb002e05e40c582a103ad062e018817712e6255c139896682f310e40d0401790ea0fec2288401099e092c2578b190e4a1fb42ca801682d300442688021011e020c26781630a3a03fc1f480cf014a044c2288ab7002902de01880ff016d044e01880ff07f610dc43a8186814b044c08b839b095e2d5a047c0830032004426884cf0042058c01880ff055e097c04780a507d2033c21b8451182e2c6434880ef85a60302052c01900221344010808f01fe00c4157825f02c6303c04180b1026204cc0bb8cbb01ce092c62a829707ca2422047c031055e021e07f851280a7047c185403b81fe1fa407f81150062061c62d814d0449008600c8021049100ae091811f047d00862678b0f0a3a006426784d10022020c28c80210a4e051407f8435004604fc0fb803308ce) (ReplayFast.packedGroup 6 0x4f60b5801680e301c400b40c7818e005a09dc3ad1025033e2768442814f0ac40534093819e024a09cc2b10601000e1ad800282630d5c001412b865e000a03ac0750005046e1a7800282230d34001407d80fa000a082c4470005040e1a8800280d701ac0014101868e000a07ec345000503be08a81a481af041400587b8815b046c00587dc8143055408140938016035c05080ef07be30cc60784b30082054405687990236002c35b813d01260302077c18101430c1426280a1167e07bc06088570005035e07781810966054406b40ef8016131459f811080ab005c02a800281b3113c00140d780160364022406f913612cc077804300de30bc5b2406f9136010c2178cb3109a03bc5af81850502035c044806f088e09ea06bcb5f01de10bc0c280d681df226c021842f1966061407740eb81d6005a077c4b300de134a076c1471879038627c85b081bf010c103802081af111c0fd408d8276035c005801701c204fc06f813901aa000c0468b4281c3005c00183ff0275035e09d8017030226f43ed400983fe005c06b800908b630641fc840308020944060405f83da017a055cb870301014e02980fc812b03b400b4083898a060203fc1dd00610196193829e80670d0c0014017802e03bc00b812b01c2143a00bc143002e0c34098800b0066025432c851d0d2900ce18282ed0105005e00b80330129005e28e8065002e13140a4800b0d2a047c0a78b7f00fe052c25381011792166428785610b9607e4055414f829200dc18482e7054e01620a6c2330091006e382800b0211006600c801a8297006425540538032014a0a4c019050904ae00c812a828700640c7414180320bc209fc019029d011600c80448183006406040e580320392069c01901a504f600c86da827700643314139803213f2098c0190c7104be00c85e88173006405c412980320b12092c01902e9046e00c88fc822700643e241118032209a086c0190eb1042600c8754820f00643ae41058032234a081c0190c6903fe00c87c281fb006438b40ef803204ac005812481d307f4015407b80f6000a071c07f0005017e0df8036802f324400b40398056012421484748067006426283070162267c2f84003803218ac019800300161f5401c84c501c500e6001800b0e06006401c800300161f4c3db84d900661f544d6863305d221545aa869a8073000c00580330a3a1f52019c0190006002c01c87b700be18ac16c803280bf000c00580390f6e000c00587d305de000c00587cd08aa2a84123868d01560b6c01b40398032000c005803905e2136c001403980be000c00587028007006431f800300321d4a001c01900062d5401c87c10c661ffc07488f48007006429d80390f8218cc09d88f10c5623bc019839508c60f743048003074623ca001c019116e1f0444e8bb911ea2344001826a81d3006426280390c662ec446880e3967e005a070c00b0d1e3054346403781c6002c37c801901d200dc00c80e3001603843ca8bab0b4e151c5d987710222136c05581c90d0503a600c80e901c2148a074c0e300161e4425981510f190386070816501c50386071800b0f1e006426280e300162d3c59f80e1006e055c3c689bd0c15038e00c81110e520064438886f0d6224dc43640df8032033c3e44039803200e206cc019019e1f0a04fc11d020a04ca019c019006623b200bc019013d0016002801680270014009401d800a007206bc005039901be002806e8193001415940c3800a05b204ec005013902fe0028102817b001416a40bb800a19a205cc005082d02de00280be816300141c040af800a0d72056c0051681029e00281d4814b001416740a1800a25c204dc0050469026600282148123001458e408f800a2b92044c0050a0d021e0028b24810b001457a4083800a29ea040c00515cd01e60028b0c80ef0014530406d800a2732030c00513ed017600282c080b700145644059800a2c22024c005043d00e606787c0806f218c0058788806300145374027800a0ac40b34011800a0702000c019000a29fc00081770022000402e40118022001459180270002134442b850e802300140084027800218aa004c00502cd00060028ae9006e00140008ac7004e00240f28005137226ec17b4027800a000415a8ac6800300140008a7e804b03ec07a8292800300140048435031200c44dc89bb000203ac0a480c9006a2f040f4842308c2098c03d806b06a20d4c048824303c612741dc802703fa08846394001800a00c45018ae901ce27ac0e3802515660834568817f0a520002012c1c70092009403085290a5615442a583ea801300140048b228063001401880e301922ba4119803789262c9a019c00b0f9900c60028a7e805f001453e402d800a0522015c0050191009e0028a3b165200bc590402186da162200dc17500b605ea00bc3fb07e607ec1594013835e2baa008c4950013126c5744005803200240098175000a0044018814b0042089c00d801714d1006e01382750035009e5438497151500160138009000a03e40e84005800a0086010801302a50016010802703360a6c00280ff022a004429786250a45009e015814b001200140b180270a4500ae0028163028e00ac0a58021002600c40168a1504ee054c545402d800a058c15580330022105424b8a1314ba114c0164033806228241388a5e805b)) (q (ReplayFast.packedGroup 6 0x1a400280490892030c15f81fd083a0ac400f8013012a049444c83090301004e0a6822f0026060200ac0e3002e07aa008c0b3004600dc00a807b0021005601280370166008c02481fd018604fc00a80d1044200b4015804f0076007a016c0d104620352015c037002a034400282b10055009601b80230166009403a813e8057195c0c0402580e2004600b8010804702cc0008023007e00d409f8c490261008e0598005041e00040cf802501b2008a012c0c7135d008e05980c3083a0afc121820f017a04a4000802d004606c40cf801f004a00dc141802b0c820052016c3c1079e0de2012c0b3017a04a401180c3017a007c1568251004a10da002c0b3000a0dea011c57f00ae03aa010c2010141005e024822b01d5004e0ec81ac800b000401640038026126c24980868003001400081810042000c002802f09a2008c0208adf0436083c00b80b1024900be0028b65098a019a011c005000630f4050804b00820212010c00500fa2d92001c021000a2d9407180d900ce0ecc0014021808600140008b6505f60614018821b005e008c2e18ab501c6000c24f80eb075a31241048020805f00bc01882bf085e00145b284ad01de038c06d4031800a2d94017804300020bec09580e301b22ad4001849f075a0814624811901ee0dbc4d580dd047203aa017c00516ca038c000802f01b202ac22f807f026500be0028b6501c6036462184d308be04da000c00100dd00661518030800b001444d84bb003231c4087842f0086061403d8133013e0bf40908105003e017405480c710b10066002801a802b04940174005832e013400281250032131400a8043016604a4075806b00a2048c0af827e802b010c09482fb030a032c062815d003e00ac00a405185f6046c1dc404d832e00f2007c00f00c900ae44982830b41005626981110771001603d8051032e06140028893093e027c09b813302420a1c2d8807f020a0942002c05107b20f54026802b030a00141db8121023a0a1c217818501c2060426981050395001617d8005002a04440554005830a0012028c0b3009a010c0cb812905f6014409080550266224c064808280a304a40c2809f003e0d8c1ed809701d501361b8837301d2010c03d83e102520bec0c2809f003e020c02a402b805602cc02680ea8057010c0c280510112024c20c8043016604a417d836d005603340314051809a02cc04e8145024a005a026c0990252010c2178185013a081c026805101350276059812905f6024c1b680a4813702cc0c2859f057e0bd204cc0b3012604a417d818500d6037c052409389c613a40c0400b8016044a025c00b0281010600580d2804f002c051401d801603fa00acb490301000628e82b100020054059807d005a00640a340158002005401384b1181e14741f082b1022a170c02083cf07920f541eb835f06c20d8c05c8243013a0f841588199003e047400e404182720a1c08e80e30265009e158804b020100560598014803b0ee409d80dc802b0ac408a80a7052e04e439281170fe601041e783c906c2012c00f81db099a047406b40018016050428e83e10562045401b8093002a029c14b80e1097a1c943f98b65008202e400f802701f2026400040158016024c0a083e105620054064801d01e62d9405d40158016024c05a8c45006e05041f082b1096613dc26889310b2a0054000802713320262049c00b02820ac404d80af052e04e45b28093009502be158809d12622d9407980c8813b002c0a082b1004e02bc26880dd00bf08b402f409b81660a5c5b2809a8133027404c822d037d0276005811309120aa403c4085849a0212049c0ed004d0226066820680ff0ed4096800280ef0c14050406d833a0282033c0d909a501760fe81ff003e078c0d282550525014e090806702690036554801f021601c409b4005896a0014064841b09c2068c006829080970f0c1ea808880670b24050400b801600cc0868053011a012c08440538066002c029810d01260284598851d020d0156090809c806700cc050809302c100ce0b0828f055600cc046851d00aa0392019c2ab0096030407284850065012e04980a10256143425f8bfa807b00dc017c07700fe00f401780fd14aa29940e28a74807b126403b402f837600bc01e80be805f01dc017806d016e01245e08129006a030c20e80fd0292052c22b80950486012c081807b077203ec07a805c81f703ec00f80c5024d052e07e814b038a124c52b414b892629da0a4c14912b103d611d8094816f02dc07a80bf81fa02fa07ac0fd01ea25644af8149838a259207ac02f178204a4106803508460254161814b01ea05220a5c02f178200d410680950586052c07d84d10525052e0178bc10252108c0a4c02f0376092a07ec02f03ce02de05b8076805f01dc01881df005d02de03f806c80bb02dc02e80a081ab01d403581b68067035401940d781fa0ee2019c03307210286050818300aa035a0a3c0b3002d0406059813880cb0314032409d82020ee2023c3df023e2e242598143008e02720a1c0e3026904fe075801701a20492078c0330005005e078801680eb01d400b407d80fa005a035c06b002d01ee03d8016816702cc00b407380e6005a06ac0d5002d0346068801680d301a400b40cb8196005a066c0cd002d03160628016815302a400b40e781ce005a033c067002d) (q (ReplayFast.packedGroup 3 0x7c2003c06d00ee012c15180588007000409e801a8003007427780250036006402581290052000c00f8007002a1964010800f075600340548000801f050c01e4007800e047c007401980320072000c0010071009e00080c0804b000409740238002304a00dc0010035007e00083e2803b000400e4017800202b200ac0010089004e0008aa1015900461558046801b033c050400b85d60282002c3af0141000e029800c8003004405980050562000c0098001041e060428c8485001600540408091061e01e200ac49b011e018402d808b004d004e001805f0091004605980230022005409f8073002202cc0118015027e) (ReplayFast.packedGroup 2 0x1d000603440c180030036047c09e8005000202345c480110095000e001801500360bb400b832b1822009c01b807b01b203c2001c0010a3a0232000c01d0002000c32c801480030074001801509de00041768007002e004c5f8804b0ae6304401b800b0066065c07380090046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18698 : (runProg 6 (evenMask 217) (s18698,get4 s18698 0) p18698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h46 h48 h56 h64 h78 h87 h88 h91 h92 h112 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := negOk (f:=f) (i:=176) (fun eq => h176 ((endpointIff z 47 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u44 := (R (R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u40 := (R (R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u104 := (R u40 Z2049 40)
  have u39 := (R u56 (R u48 (R u40 Z2057 40) 48) 56)
  have u38 := (R u56 (R u48 (R u40 Z2063 40) 48) 56)
  have u36 := (R u56 (R u48 (R u40 Z2066 40) 48) 56)
  have u8 := (R u56 (R u48 (R u40 Z2069 40) 48) 56)
  have u41 := (R u44 (R u43 Z2210 43) 44)
  have u59 := (R u44 (R u43 Z2213 43) 44)
  have u11 := (R u44 (R u43 Z2214 43) 44)
  have u108 := (R u44 Z2242 44)
  have u42 := (R u48 (R u44 (R u43 Z2243 43) 44) 48)
  have u12 := (R u48 (R u44 (R u43 Z2249 43) 44) 48)
  have good : Claims4 f s18698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5213 u22 22) u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,(R (R Z7128 u30 30) u92 92),Z1076,Z1076⟩,(R u113 Z2515 113),Z4210⟩,⟨⟨Z189,(R Z5407 u42 42),Z189,Z189⟩,⟨Z1341,(R (R Z7368 u16 16) u30 30),Z1341,Z1341⟩,Z2830,(R (R Z4751 u8 8) u78 78)⟩,⟨⟨Z459,(R Z5772 u39 39),Z459,Z459⟩,⟨Z1608,(R Z7702 u30 30),Z1608,Z1608⟩,(R u128 Z3199 128),(R (R Z4911 u12 12) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6316 u30 30),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1995 u104 104),Z3665,(R Z5071 u78 78)⟩⟩,⟨⟨⟨Z35,Z5267,Z35,Z35⟩,⟨(R Z1143 u88 88),Z7216,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u113 Z2551 113),(R Z4362 u22 22)⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z5479 u22 22) u36 36),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u59 59),(R Z7434 u92 92),(R (R u27 (R Z1385 u11 11) 27) u59 59),(R (R u27 (R Z1385 u11 11) 27) u59 59)⟩,(R u113 Z2928 113),(R (R Z4775 u8 8) u36 36)⟩,⟨⟨(R u107 Z547 107),(R (R Z5841 u39 39) u42 42),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7778 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u128 (R u124 Z3303 124) 128),(R Z4936 u12 12)⟩,⟨⟨Z926,(R Z6494 u92 92),Z926,Z926⟩,(R Z2203 u108 108),Z3881,(R (R (R Z5096 u22 22) u42 42) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5301 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z7295 u16 16) u88 88),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u113 Z2616 113),(R Z4558 u38 38)⟩,⟨⟨Z300,(R Z5623 u36 36),Z300,Z300⟩,⟨Z1513,(R Z7513 u30 30),Z1513,Z1513⟩,Z2997,(R Z4827 u8 8)⟩,⟨⟨(R u109 Z657 109),(R Z6068 u30 30),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1782,Z3458,(R (R Z4984 u12 12) u39 39)⟩,⟨⟨Z992,Z6620,Z992,Z992⟩,(R u109 Z2314 109),(R (R Z4052 u12 12) u78 78),(R (R Z5148 u36 36) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5351,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1306 u91 91),(R (R (R Z7334 u16 16) u30 30) u88 88),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u113 Z2720 113),(R Z4688 u42 42)⟩,⟨⟨Z380,(R Z5724 u36 36),Z380,Z380⟩,⟨(R Z1570 u78 78),(R (R Z7650 u88 88) u92 92),(R Z1570 u78 78),(R Z1570 u78 78)⟩,(R u109 Z3139 109),(R Z4866 u8 8)⟩,⟨⟨Z772,(R (R Z6248 u16 16) u88 88),Z772,Z772⟩,(R u109 Z1924 109),Z3566,(R (R Z5027 u12 12) u36 36)⟩,⟨⟨Z1008,Z6837,Z1008,Z1008⟩,(R u109 Z2363 109),(R Z4146 u78 78),(R (R Z5176 u39 39) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5221 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R (R Z7176 u16 16) u88 88),Z1093,Z1093⟩,(R u113 Z2520 113),(R Z4226 u39 39)⟩,⟨⟨(R u1 Z195 1),(R Z5442 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1351,(R Z7392 u16 16),Z1351,Z1351⟩,(R u56 Z2841 56),(R (R Z4757 u8 8) u78 78)⟩,⟨⟨Z495,(R (R (R Z5789 u36 36) u38 38) u39 39),Z495,Z495⟩,⟨(R u87 Z1618 87),(R (R Z7733 u30 30) u92 92),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z3211,(R (R (R Z4915 u12 12) u42 42) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6340,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2041,Z3847,(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5271 u42 42),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1185 87),(R Z7236 u88 88),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u113 Z2555 113),(R Z4444 u39 39)⟩,⟨⟨Z276,(R (R Z5487 u22 22) u38 38),Z276,Z276⟩,⟨Z1424,(R (R Z7444 u30 30) u92 92),Z1424,Z1424⟩,(R (R Z2970 u42 42) u60 60),(R Z4782 u8 8)⟩,⟨⟨Z592,Z5972,Z592,Z592⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7792 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z3351,(R Z4942 u12 12)⟩,⟨⟨Z932,Z6528,Z932,Z932⟩,(R u107 Z2233 107),Z3886,(R (R Z5118 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5316 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z7299 u16 16),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,(R u124 Z2663 124),(R Z4568 u42 42)⟩,⟨⟨Z330,(R (R Z5632 u39 39) u42 42),Z330,Z330⟩,⟨Z1517,(R (R Z7569 u30 30) u88 88),Z1517,Z1517⟩,(R u107 Z3037 107),(R (R Z4832 u8 8) u42 42)⟩,⟨⟨(R u109 Z664 109),Z6092,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u107 Z1828 107),Z3488,(R Z5002 u12 12)⟩,⟨⟨Z996,(R Z6754 u92 92),Z996,Z996⟩,(R u109 Z2319 109),(R Z4072 u12 12),(R Z5155 u78 78)⟩⟩,⟨⟨⟨Z173,Z5371,Z173,Z173⟩,⟨Z1311,(R (R Z7341 u16 16) u88 88),Z1311,Z1311⟩,Z2769,Z4732⟩,⟨⟨(R Z400 u88 88),(R (R Z5732 u39 39) u42 42),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1575,(R (R Z7656 u30 30) u88 88),Z1575,Z1575⟩,(R u109 Z3147 109),(R (R (R Z4876 u8 8) u38 38) u39 39)⟩,⟨⟨Z776,(R (R Z6260 u16 16) u30 30),Z776,Z776⟩,(R u109 Z1936 109),Z3589,(R (R Z5035 u12 12) u38 38)⟩,⟨⟨Z1031,(R Z6851 u30 30),Z1031,Z1031⟩,(R u109 (R u107 Z2421 107) 109),(R (R Z4158 u38 38) u78 78),(R Z5193 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5239 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z7181 u16 16),Z1129,Z1129⟩,(R u49 Z2526 49),Z4262⟩,⟨⟨(R u65 Z225 65),(R (R Z5458 u22 22) u42 42),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1355 u92 92),(R Z7402 u30 30),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u56 Z2847 56),(R (R (R Z4761 u8 8) u39 39) u78 78)⟩,⟨⟨Z505,(R (R Z5801 u36 36) u39 39),Z505,Z505⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7739 u30 30) u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u128 Z3238 128),(R (R Z4922 u12 12) u22 22)⟩,⟨⟨(R Z905 u22 22),(R Z6364 u92 92),(R Z905 u22 22),(R Z905 u22 22)⟩,(R Z2047 u104 104),Z3868,(R (R Z5082 u42 42) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5278 u36 36) u39 39),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1189 87),Z7246,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u49 Z2579 49),Z4464⟩,⟨⟨Z286,Z5598,Z286,Z286⟩,⟨(R Z1488 u30 30),(R Z7451 u92 92),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u124 Z2983 124),(R Z4789 u8 8)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z6000,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1769,Z3375,(R (R Z4956 u12 12) u22 22)⟩,⟨⟨(R Z959 u23 23),(R Z6562 u92 92),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u107 Z2237 107),(R Z3984 u8 8),(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5320 u22 22) u39 39),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1286,(R (R Z7310 u16 16) u92 92),Z1286,Z1286⟩,(R Z2677 u120 120),Z4588⟩,⟨⟨(R u87 Z334 87),(R Z5708 u36 36),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1550,(R Z7601 u30 30),Z1550,Z1550⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z4852 u8 8) u39 39)⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z6136 u30 30),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,Z1873,Z3498,(R Z5011 u12 12)⟩,⟨⟨Z1000,(R Z6784 u30 30),Z1000,Z1000⟩,(R u109 Z2323 109),(R (R Z4096 u12 12) u39 39),(R (R (R Z5159 u36 36) u42 42) u78 78)⟩⟩,⟨⟨⟨Z178,(R Z5376 u42 42),Z178,Z178⟩,⟨Z1321,(R (R Z7355 u16 16) u92 92),Z1321,Z1321⟩,Z2779,(R (R Z4738 u8 8) u12 12)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5755 u36 36) u42 42),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1582,(R Z7679 u88 88),Z1582,Z1582⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4892 u8 8) u42 42)⟩,⟨⟨Z820,(R Z6284 u16 16),Z820,Z820⟩,Z1986,Z3613,(R Z5057 u78 78)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z6907 u92 92),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u113 Z2507 113),(R (R Z4168 u42 42) u78 78),(R Z5199 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5258,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z7191,Z1139,Z1139⟩,(R u49 Z2531 49),(R Z4290 u42 42)⟩,⟨⟨(R u65 Z232 65),(R (R Z5466 u22 22) u39 39),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1362 27),(R (R Z7424 u88 88) u92 92),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u56 (R u40 Z2856 40) 56),(R (R Z4769 u8 8) u22 22)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5817 u38 38) u39 39) u42 42),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u128 Z1655 128),(R Z7759 u92 92),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u128 Z3246 128),(R (R Z4928 u12 12) u36 36)⟩,⟨⟨Z921,(R (R Z6460 u30 30) u88 88),Z921,Z921⟩,(R u109 (R u107 Z2140 107) 109),Z3876,(R (R Z5092 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5286 u38 38) u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1193 87),(R Z7255 u92 92),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u113 Z2604 113),(R Z4528 u39 39)⟩,⟨⟨(R Z295 u78 78),(R Z5610 u39 39),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1497,Z7466,Z1497,Z1497⟩,(R u124 Z2987 124),(R (R Z4803 u8 8) u22 22)⟩,⟨⟨Z618,Z6044,Z618,Z618⟩,Z1774,Z3415,(R (R Z4964 u12 12) u22 22)⟩,⟨⟨(R Z986 u91 91),(R Z6586 u30 30),(R Z986 u91 91),(R Z986 u91 91)⟩,(R (R u107 Z2241 107) u108 108),(R (R Z4026 u8 8) u42 42),(R (R Z5140 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5341,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1301 u91 91),(R (R Z7322 u16 16) u92 92),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u113 Z2712 113),(R (R Z4652 u39 39) u42 42)⟩,⟨⟨(R u87 Z343 87),Z5715,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1558,(R (R (R Z7643 u30 30) u88 88) u92 92),Z1558,Z1558⟩,(R u45 Z3115 45),(R (R Z4859 u8 8) u36 36)⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),(R Z6238 u16 16),(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,(R Z1887 u108 108),Z3524,(R (R Z5015 u12 12) u42 42)⟩,⟨⟨Z1004,Z6801,Z1004,Z1004⟩,(R u109 Z2327 109),(R (R Z4130 u22 22) u78 78),(R (R (R Z5166 u38 38) u42 42) u78 78)⟩⟩,⟨⟨⟨Z184,(R (R Z5391 u38 38) u42 42),Z184,Z184⟩,⟨(R Z1328 u30 30),(R (R Z7360 u16 16) u92 92),(R Z1328 u30 30),(R Z1328 u30 30)⟩,Z2787,(R (R (R Z4744 u8 8) u12 12) u39 39)⟩,⟨⟨(R u65 Z440 65),(R (R Z5762 u38 38) u42 42),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1591 27),(R Z7693 u92 92),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u128 Z3186 128),(R (R Z4905 u12 12) u78 78)⟩,⟨⟨(R Z828 u112 112),Z6306,(R Z828 u112 112),(R Z828 u112 112)⟩,(R Z1991 u104 104),Z3620,(R (R Z5064 u36 36) u78 78)⟩,⟨⟨(R Z1067 u22 22),(R Z6982 u92 92),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u113 Z2511 113),(R Z4188 u78 78),Z5207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5214 u22 22) u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R Z7141 u30 30),Z1077,Z1077⟩,(R u113 Z2517 113),Z4212⟩,⟨⟨Z190,Z5417,Z190,Z190⟩,⟨Z1342,(R Z7388 u16 16),Z1342,Z1342⟩,(R u87 Z2831 87),(R (R Z4752 u8 8) u78 78)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5777 u42 42),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u87 Z1612 87),(R Z7703 u30 30),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u128 Z3200 128),(R (R (R Z4912 u12 12) u36 36) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6320,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2034,Z3735,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5268 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),(R Z7217 u92 92),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u113 Z2552 113),(R Z4366 u22 22)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z5480 u22 22) u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1414 27),(R Z7435 u30 30),(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u113 Z2937 113),(R (R Z4776 u8 8) u38 38)⟩,⟨⟨(R u107 Z551 107),(R (R Z5842 u39 39) u42 42),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7787 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R (R Z4937 u12 12) u22 22)⟩,⟨⟨Z927,(R Z6496 u92 92),Z927,Z927⟩,(R Z2204 u108 108),Z3882,(R (R Z5101 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5302 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7296 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u113 Z2617 113),(R Z4562 u39 39)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z5624 u36 36),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1514,(R (R Z7522 u30 30) u92 92),Z1514,Z1514⟩,(R u124 (R u107 Z3028 107) 124),(R Z4828 u8 8)⟩,⟨⟨(R u109 Z659 109),Z6072,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1815 107),Z3460,(R (R Z4985 u12 12) u42 42)⟩,⟨⟨Z993,Z6648,Z993,Z993⟩,(R u109 Z2315 109),(R Z4054 u12 12),(R (R Z5149 u38 38) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z5363,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1307,(R (R Z7338 u16 16) u88 88),Z1307,Z1307⟩,Z2731,(R Z4690 u42 42)⟩,⟨⟨Z381,(R (R Z5726 u38 38) u42 42),Z381,Z381⟩,⟨(R Z1571 u78 78),(R (R Z7652 u30 30) u88 88),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u109 Z3141 109),(R Z4867 u8 8)⟩,⟨⟨Z773,(R Z6252 u16 16),Z773,Z773⟩,(R u109 Z1925 109),Z3572,(R (R Z5028 u12 12) u36 36)⟩,⟨⟨Z1009,(R (R Z6839 u30 30) u92 92),Z1009,Z1009⟩,(R (R Z2381 u78 78) u112 112),(R Z4148 u78 78),(R (R Z5181 u42 42) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5236,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,(R Z7177 u16 16),Z1126,Z1126⟩,(R u113 Z2521 113),(R Z4228 u39 39)⟩,⟨⟨(R u1 Z200 1),(R Z5454 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1352,(R Z7393 u16 16),Z1352,Z1352⟩,(R u56 (R u40 Z2843 40) 56),(R (R Z4758 u8 8) u78 78)⟩,⟨⟨Z499,(R (R (R Z5790 u36 36) u38 38) u42 42),Z499,Z499⟩,⟨(R Z1621 u91 91),(R (R Z7734 u30 30) u92 92),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R Z4919 u12 12) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6342,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2043 u104 104),Z3854,(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5275,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1186 87),(R Z7238 u92 92),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u113 Z2556 113),(R Z4446 u42 42)⟩,⟨⟨Z277,(R (R Z5493 u22 22) u39 39),Z277,Z277⟩,⟨Z1466,(R Z7445 u92 92),Z1466,Z1466⟩,(R u124 Z2973 124),(R Z4783 u8 8)⟩,⟨⟨Z593,(R Z5984 u88 88),Z593,Z593⟩,⟨(R (R Z1755 u36 36) u42 42),Z7813,(R (R Z1755 u36 36) u42 42),(R (R Z1755 u36 36) u42 42)⟩,Z3352,(R Z4950 u12 12)⟩,⟨⟨Z933,(R (R Z6536 u30 30) u92 92),Z933,Z933⟩,(R u107 Z2234 107),(R (R Z3978 u8 8) u78 78),(R (R Z5119 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5317 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R Z7302 u16 16),Z1254,Z1254⟩,(R u124 Z2668 124),Z4582⟩,⟨⟨Z331,(R Z5636 u39 39),Z331,Z331⟩,⟨Z1518,(R Z7578 u92 92),Z1518,Z1518⟩,(R u107 Z3042 107),(R Z4836 u8 8)⟩,⟨⟨(R Z665 u78 78),Z6096,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1833,Z3489,(R (R Z5003 u12 12) u36 36)⟩,⟨⟨Z997,Z6762,Z997,Z997⟩,(R u109 Z2320 109),(R Z4078 u12 12),(R Z5156 u78 78)⟩⟩,⟨⟨⟨Z174,Z5372,Z174,Z174⟩,⟨Z1315,(R (R Z7343 u16 16) u92 92),Z1315,Z1315⟩,Z2770,(R (R (R Z4733 u8 8) u12 12) u78 78)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5742 u42 42),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1576,(R (R Z7657 u30 30) u88 88),Z1576,Z1576⟩,(R u109 Z3150 109),(R (R (R Z4877 u8 8) u38 38) u42 42)⟩,⟨⟨Z808,(R Z6262 u16 16),Z808,Z808⟩,Z1939,Z3591,(R (R (R Z5036 u12 12) u39 39) u42 42)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z6852 u30 30),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u49 Z2490 49),(R (R Z4162 u39 39) u78 78),Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5241 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1130,(R Z7183 u16 16),Z1130,Z1130⟩,(R u49 Z2527 49),Z4274⟩,⟨⟨(R u65 Z226 65),(R Z5463 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1356 u92 92),Z7406,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u56 (R u40 Z2850 40) 56),(R (R (R Z4762 u8 8) u42 42) u78 78)⟩,⟨⟨(R Z506 u78 78),(R (R Z5805 u36 36) u42 42),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7743 u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u128 Z3239 128),(R Z4924 u12 12)⟩,⟨⟨(R Z906 u22 22),(R Z6368 u30 30),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2048,Z3873,(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5279 u36 36) u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1190 87),(R (R Z7248 u30 30) u92 92),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u49 Z2588 49),Z4466⟩,⟨⟨Z289,(R Z5599 u36 36),Z289,Z289⟩,⟨(R Z1489 u30 30),(R Z7457 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u124 Z2984 124),(R (R Z4792 u8 8) u39 39)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z6032,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1770,Z3378,(R (R (R Z4957 u12 12) u22 22) u36 36)⟩,⟨⟨(R u87 Z968 87),(R Z6564 u92 92),(R u87 Z968 87),(R u87 Z968 87)⟩,(R u107 Z2238 107),(R Z3998 u8 8),(R Z5126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5321 u22 22) u42 42),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1287,(R (R Z7311 u16 16) u30 30),Z1287,Z1287⟩,(R u49 Z2688 49),(R Z4618 u36 36)⟩,⟨⟨Z335,(R Z5709 u38 38),Z335,Z335⟩,⟨Z1552,(R (R Z7633 u88 88) u92 92),Z1552,Z1552⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z4853 u8 8) u42 42)⟩,⟨⟨Z724,Z6140,Z724,Z724⟩,Z1879,Z3517,(R (R Z5012 u12 12) u36 36)⟩,⟨⟨Z1001,(R Z6794 u88 88),Z1001,Z1001⟩,(R u109 Z2324 109),(R Z4122 u78 78),(R (R Z5163 u36 36) u78 78)⟩⟩,⟨⟨⟨Z179,Z5380,Z179,Z179⟩,⟨Z1322,(R (R Z7357 u16 16) u92 92),Z1322,Z1322⟩,Z2780,(R (R Z4740 u8 8) u12 12)⟩,⟨⟨(R u1 Z414 1),(R Z5759 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1584 27),(R Z7682 u88 88),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4893 u8 8) u42 42)⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z6288 u16 16),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,Z1987,Z3614,(R (R Z5058 u22 22) u78 78)⟩,⟨⟨Z1042,Z6915,Z1042,Z1042⟩,(R u113 Z2508 113),(R Z4182 u78 78),(R Z5200 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5259 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R Z7192 u92 92),Z1140,Z1140⟩,(R u49 Z2532 49),(R Z4330 u22 22)⟩,⟨⟨(R u65 Z233 65),(R (R Z5467 u22 22) u42 42),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 Z1365 27),(R (R Z7425 u30 30) u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u56 (R u40 Z2859 40) 56),(R Z4771 u8 8)⟩,⟨⟨(R Z511 u78 78),(R (R Z5826 u38 38) u42 42),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u128 Z1661 128),(R Z7764 u92 92),(R u128 Z1661 128),(R u128 Z1661 128)⟩,Z3263,(R (R Z4929 u12 12) u38 38)⟩,⟨⟨Z922,(R Z6464 u88 88),Z922,Z922⟩,(R u109 (R u107 Z2141 107) 109),Z3878,(R (R (R Z5093 u22 22) u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5290 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1194 87),(R Z7261 u30 30),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u113 Z2605 113),Z4546⟩,⟨⟨(R Z297 u78 78),(R Z5611 u42 42),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1498,(R (R Z7502 u88 88) u92 92),Z1498,Z1498⟩,(R u124 Z2988 124),(R (R (R Z4807 u8 8) u22 22) u42 42)⟩,⟨⟨(R u45 Z622 45),Z6048,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1775,Z3451,(R (R Z4965 u12 12) u22 22)⟩,⟨⟨Z989,(R Z6588 u30 30),Z989,Z989⟩,(R u45 Z2311 45),(R (R Z4028 u8 8) u42 42),(R (R Z5142 u42 42) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5342,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1302 u91 91),(R (R Z7323 u16 16) u30 30),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u113 Z2713 113),(R Z4668 u39 39)⟩,⟨⟨(R u87 Z345 87),Z5716,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1563,(R (R Z7644 u88 88) u92 92),Z1563,Z1563⟩,(R u45 Z3121 45),(R (R Z4860 u8 8) u38 38)⟩,⟨⟨Z753,(R Z6240 u16 16),Z753,Z753⟩,(R (R Z1888 u104 104) u108 108),Z3546,(R Z5019 u12 12)⟩,⟨⟨Z1005,(R (R Z6819 u88 88) u92 92),Z1005,Z1005⟩,(R u109 Z2328 109),(R (R Z4132 u22 22) u78 78),(R (R Z5170 u38 38) u78 78)⟩⟩,⟨⟨⟨Z185,(R Z5395 u38 38),Z185,Z185⟩,⟨(R Z1330 u30 30),(R (R Z7362 u16 16) u30 30),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2827,(R (R (R Z4745 u8 8) u12 12) u42 42)⟩,⟨⟨(R u65 Z446 65),(R Z5766 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1600 87),(R Z7695 u92 92),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u128 Z3188 128),(R (R (R Z4906 u12 12) u22 22) u78 78)⟩,⟨⟨(R (R Z829 u78 78) u112 112),Z6308,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,(R Z1992 u104 104),Z3635,(R (R Z5065 u38 38) u78 78)⟩,⟨⟨(R u87 Z1070 87),Z6990,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u113 Z2512 113),(R Z4194 u22 22),(R Z5209 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5215 u22 22) u39 39),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1082 87),(R Z7173 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u113 Z2518 113),Z4214⟩,⟨⟨Z192,(R Z5433 u22 22),Z192,Z192⟩,⟨Z1343,(R Z7389 u16 16),Z1343,Z1343⟩,(R u87 Z2833 87),(R (R (R Z4753 u8 8) u22 22) u78 78)⟩,⟨⟨Z488,(R Z5778 u42 42),Z488,Z488⟩,⟨(R u87 Z1613 87),Z7708,(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z3202,(R (R (R Z4913 u12 12) u38 38) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6332,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2035,Z3756,(R (R Z5073 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5269 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),Z7225,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u113 Z2553 113),Z4426⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z5482 u22 22) u38 38) u42 42),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1415 27),Z7440,(R u27 Z1415 27),(R u27 Z1415 27)⟩,Z2942,(R (R Z4777 u8 8) u39 39)⟩,⟨⟨(R u107 Z556 107),(R Z5862 u42 42),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7788 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z3321,(R Z4939 u12 12)⟩,⟨⟨Z930,(R Z6500 u30 30),Z930,Z930⟩,(R Z2205 u108 108),Z3883,(R Z5116 u78 78)⟩⟩,⟨⟨⟨Z87,Z5312,Z87,Z87⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z7297 u16 16) u92 92),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,Z2626,(R Z4564 u39 39)⟩,⟨⟨Z328,(R (R Z5626 u38 38) u42 42),Z328,Z328⟩,⟨Z1515,(R Z7526 u92 92),Z1515,Z1515⟩,(R u124 (R u107 Z3031 107) 124),(R (R Z4829 u8 8) u36 36)⟩,⟨⟨(R u109 Z660 109),Z6076,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u107 Z1818 107),Z3462,(R Z4989 u12 12)⟩,⟨⟨Z994,Z6696,Z994,Z994⟩,(R u109 Z2316 109),(R (R Z4062 u12 12) u22 22),(R (R Z5150 u39 39) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R Z5365 u38 38),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1309,(R (R Z7339 u16 16) u88 88),Z1309,Z1309⟩,Z2734,(R Z4692 u42 42)⟩,⟨⟨Z384,(R Z5730 u38 38),Z384,Z384⟩,⟨Z1572,(R (R Z7653 u30 30) u88 88),Z1572,Z1572⟩,(R u109 Z3143 109),(R (R (R Z4868 u8 8) u36 36) u38 38)⟩,⟨⟨Z774,(R (R Z6254 u16 16) u92 92),Z774,Z774⟩,(R u109 Z1930 109),Z3575,(R (R (R Z5029 u12 12) u38 38) u39 39)⟩,⟨⟨Z1019,(R Z6843 u92 92),Z1019,Z1019⟩,(R u109 (R u107 Z2419 107) 109),(R Z4150 u78 78),(R (R Z5182 u42 42) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5237,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z7178 u16 16) u92 92),Z1127,Z1127⟩,Z2522,Z4250⟩,⟨⟨(R u1 Z206 1),(R (R Z5455 u22 22) u36 36),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,(R Z7399 u88 88),Z1353,Z1353⟩,(R u56 Z2844 56),(R (R (R Z4759 u8 8) u36 36) u78 78)⟩,⟨⟨Z500,(R (R Z5794 u36 36) u38 38),Z500,Z500⟩,⟨Z1625,(R (R Z7736 u30 30) u92 92),Z1625,Z1625⟩,(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R Z4920 u12 12) u78 78)⟩,⟨⟨Z883,Z6344,Z883,Z883⟩,(R Z2044 u104 104),Z3861,(R (R Z5080 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5276,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1187 87),(R Z7239 u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u113 Z2557 113),(R Z4448 u42 42)⟩,⟨⟨Z283,(R (R Z5497 u22 22) u42 42),Z283,Z283⟩,⟨Z1477,(R Z7448 u92 92),Z1477,Z1477⟩,(R u124 Z2975 124),(R (R Z4784 u8 8) u22 22)⟩,⟨⟨Z596,(R Z5992 u92 92),Z596,Z596⟩,⟨(R (R Z1756 u38 38) u42 42),Z7843,(R (R Z1756 u38 38) u42 42),(R (R Z1756 u38 38) u42 42)⟩,Z3357,(R (R Z4953 u12 12) u22 22)⟩,⟨⟨Z934,(R Z6540 u92 92),Z934,Z934⟩,(R u107 Z2235 107),(R (R Z3980 u8 8) u78 78),(R (R Z5120 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5318 u22 22) u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1255 27),(R Z7303 u16 16),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u124 Z2669 124),Z4584⟩,⟨⟨(R u87 Z332 87),(R Z5641 u42 42),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1546,Z7586,Z1546,Z1546⟩,(R u128 (R u124 Z3079 124) 128),(R Z4837 u8 8)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z6108 u16 16),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,Z1866,Z3491,(R (R Z5006 u12 12) u42 42)⟩,⟨⟨Z998,(R (R Z6770 u16 16) u30 30),Z998,Z998⟩,(R u109 Z2321 109),(R Z4082 u12 12),(R (R (R Z5157 u36 36) u38 38) u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5373 u36 36),Z175,Z175⟩,⟨Z1316,(R (R Z7344 u16 16) u30 30),Z1316,Z1316⟩,Z2777,(R (R Z4734 u8 8) u12 12)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5753 u36 36) u38 38),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u27 Z1578 27),(R Z7665 u88 88),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u109 Z3151 109),(R (R Z4882 u8 8) u38 38)⟩,⟨⟨Z809,(R Z6264 u16 16),Z809,Z809⟩,Z1975,Z3595,(R (R Z5046 u12 12) u42 42)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6901 u16 16),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u49 Z2495 49),(R (R Z4164 u39 39) u78 78),Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5245,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R Z7184 u16 16),Z1131,Z1131⟩,(R u49 Z2529 49),(R Z4280 u36 36)⟩,⟨⟨(R u65 Z227 65),(R (R Z5464 u22 22) u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1357 u92 92),Z7409,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u56 (R u40 Z2852 40) 56),(R (R Z4766 u8 8) u78 78)⟩,⟨⟨(R Z507 u78 78),(R (R Z5806 u36 36) u42 42),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7744 u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u128 Z3241 128),(R Z4926 u12 12)⟩,⟨⟨Z907,(R Z6416 u30 30),Z907,Z907⟩,(R u109 (R u107 Z2129 107) 109),Z3874,(R Z5087 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5284 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1191 87),(R Z7249 u92 92),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u113 Z2602 113),Z4514⟩,⟨⟨Z292,Z5606,Z292,Z292⟩,⟨(R Z1490 u30 30),(R Z7458 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u124 Z2985 124),(R (R Z4793 u8 8) u42 42)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z6036,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1771,Z3380,(R (R (R Z4959 u12 12) u22 22) u39 39)⟩,⟨⟨(R u87 Z969 87),(R Z6572 u30 30),(R u87 Z969 87),(R u87 Z969 87)⟩,(R u107 Z2239 107),(R Z4006 u8 8),(R Z5138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5325 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1290,(R Z7316 u16 16),Z1290,Z1290⟩,(R u49 Z2694 49),(R (R Z4626 u38 38) u42 42)⟩,⟨⟨(R u87 Z336 87),(R Z5710 u39 39),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1554,(R Z7635 u88 88),Z1554,Z1554⟩,Z3105,(R Z4857 u8 8)⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z6156,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,(R (R Z1884 u104 104) u108 108),Z3519,(R (R Z5013 u12 12) u38 38)⟩,⟨⟨Z1002,(R Z6796 u92 92),Z1002,Z1002⟩,(R u109 Z2325 109),(R Z4124 u78 78),(R (R Z5164 u36 36) u78 78)⟩⟩,⟨⟨⟨Z180,Z5381,Z180,Z180⟩,⟨Z1323,(R (R Z7358 u16 16) u92 92),Z1323,Z1323⟩,(R Z2781 u120 120),(R (R Z4741 u8 8) u12 12)⟩,⟨⟨(R u65 Z434 65),(R Z5760 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1585 27),(R (R Z7688 u30 30) u92 92),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4903 u8 8)⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z6296,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,Z1988,Z3615,(R Z5060 u78 78)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R Z6922 u16 16) u92 92),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u113 Z2509 113),(R Z4184 u78 78),(R Z5202 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5260 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R Z7193 u30 30),Z1141,Z1141⟩,(R u113 Z2549 113),(R (R Z4346 u22 22) u42 42)⟩,⟨⟨Z244,(R Z5472 u22 22),Z244,Z244⟩,⟨(R u27 Z1371 27),(R Z7429 u88 88),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2893,(R Z4773 u8 8)⟩,⟨⟨(R u107 Z542 107),(R (R Z5827 u38 38) u42 42),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u128 Z1667 128),(R Z7771 u30 30),(R u128 Z1667 128),(R u128 Z1667 128)⟩,(R u128 (R u124 Z3291 124) 128),(R (R Z4930 u12 12) u39 39)⟩,⟨⟨Z923,(R Z6476 u88 88),Z923,Z923⟩,Z2201,Z3879,(R (R (R Z5094 u22 22) u38 38) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5291 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7263 u30 30),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u113 Z2613 113),Z4550⟩,⟨⟨(R Z298 u78 78),Z5615,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1509,(R (R Z7503 u30 30) u88 88),Z1509,Z1509⟩,Z2989,(R (R Z4811 u8 8) u22 22)⟩,⟨⟨(R u45 Z628 45),(R Z6056 u88 88),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1780,Z3452,(R Z4980 u12 12)⟩,⟨⟨Z990,(R Z6592 u30 30),Z990,Z990⟩,(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R Z4046 u8 8),(R Z5146 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5344 u38 38),Z139,Z139⟩,⟨(R Z1304 u91 91),(R Z7327 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2718 113),(R Z4672 u39 39)⟩,⟨⟨(R u87 Z346 87),(R (R Z5719 u36 36) u42 42),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1568 u78 78),(R (R Z7647 u88 88) u92 92),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u109 Z3134 109),(R (R Z4861 u8 8) u39 39)⟩,⟨⟨Z755,(R Z6244 u16 16),Z755,Z755⟩,(R (R Z1913 u38 38) u39 39),Z3547,(R Z5020 u12 12)⟩,⟨⟨Z1006,(R (R Z6820 u30 30) u88 88),Z1006,Z1006⟩,(R u109 Z2360 109),(R Z4138 u78 78),(R (R Z5171 u38 38) u78 78)⟩⟩,⟨⟨⟨Z186,(R Z5396 u38 38),Z186,Z186⟩,⟨Z1338,(R (R Z7365 u16 16) u30 30),Z1338,Z1338⟩,(R u87 Z2828 87),(R (R Z4749 u8 8) u12 12)⟩,⟨⟨(R u65 Z449 65),(R Z5767 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1601,(R Z7697 u30 30),Z1601,Z1601⟩,(R u128 Z3195 128),(R (R Z4908 u12 12) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6310 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1993 u104 104),Z3637,(R (R Z5066 u39 39) u78 78)⟩,⟨⟨(R u87 Z1071 87),(R (R Z6992 u30 30) u92 92),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u113 Z2513 113),(R Z4196 u22 22),(R Z5211 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5216 u22 22) u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1083 87),(R Z7175 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u113 Z2519 113),Z4216⟩,⟨⟨Z193,(R (R Z5437 u22 22) u42 42),Z193,Z193⟩,⟨Z1350,(R Z7390 u16 16),Z1350,Z1350⟩,(R Z2834 u120 120),(R (R Z4755 u8 8) u78 78)⟩,⟨⟨Z489,Z5788,Z489,Z489⟩,⟨Z1614,Z7728,Z1614,Z1614⟩,Z3209,(R (R (R Z4914 u12 12) u39 39) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6336,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2038,Z3763,(R Z5075 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5270 u39 39),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),(R Z7227 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u113 Z2554 113),Z4430⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5486 u22 22) u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u27 Z1418 27),Z7442,(R u27 Z1418 27),(R u27 Z1418 27)⟩,Z2946,(R (R Z4778 u8 8) u42 42)⟩,⟨⟨(R Z559 u91 91),Z5956,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7791 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z3324,(R Z4941 u12 12)⟩,⟨⟨Z931,Z6526,Z931,Z931⟩,(R u107 Z2232 107),Z3885,(R Z5117 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5314 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 Z1219 56),(R (R Z7298 u16 16) u30 30),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u124 Z2662 124),(R Z4566 u42 42)⟩,⟨⟨(R u87 Z329 87),(R Z5631 u38 38),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1516,(R Z7535 u30 30),Z1516,Z1516⟩,(R u124 (R u107 Z3033 107) 124),(R (R Z4831 u8 8) u39 39)⟩,⟨⟨(R u109 Z663 109),Z6084,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u107 Z1819 107),Z3465,(R Z4990 u12 12)⟩,⟨⟨Z995,Z6753,Z995,Z995⟩,(R u109 Z2317 109),(R Z4070 u12 12),(R (R Z5151 u42 42) u78 78)⟩⟩,⟨⟨⟨Z172,(R Z5367 u42 42),Z172,Z172⟩,⟨Z1310,(R (R Z7340 u16 16) u88 88),Z1310,Z1310⟩,Z2768,Z4730⟩,⟨⟨Z390,(R Z5731 u38 38),Z390,Z390⟩,⟨(R u27 Z1573 27),(R (R Z7655 u30 30) u88 88),(R u27 Z1573 27),(R u27 Z1573 27)⟩,(R u109 Z3145 109),(R (R (R Z4870 u8 8) u36 36) u42 42)⟩,⟨⟨Z775,(R (R Z6256 u16 16) u92 92),Z775,Z775⟩,(R u109 Z1931 109),Z3578,(R (R (R Z5030 u12 12) u38 38) u42 42)⟩,⟨⟨Z1025,(R Z6846 u92 92),Z1025,Z1025⟩,(R u109 (R u107 Z2420 107) 109),(R Z4152 u78 78),(R Z5192 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5238 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z7179 u16 16) u30 30),Z1128,Z1128⟩,(R u49 Z2525 49),(R Z4254 u22 22)⟩,⟨⟨(R u65 Z221 65),(R (R Z5456 u22 22) u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u92 92),(R Z7401 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u56 (R u40 Z2846 40) 56),(R (R (R Z4760 u8 8) u38 38) u78 78)⟩,⟨⟨Z501,(R (R (R Z5796 u36 36) u39 39) u42 42),Z501,Z501⟩,⟨Z1630,(R (R Z7738 u30 30) u92 92),Z1630,Z1630⟩,(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4921 u12 12)⟩,⟨⟨(R Z904 u22 22),(R Z6356 u88 88),(R Z904 u22 22),(R Z904 u22 22)⟩,(R Z2046 u104 104),Z3866,(R (R Z5081 u39 39) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5277 u36 36) u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1188 87),Z7244,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u113 Z2558 113),Z4462⟩,⟨⟨Z285,(R (R Z5498 u22 22) u42 42),Z285,Z285⟩,⟨(R Z1487 u30 30),(R Z7449 u92 92),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u124 Z2976 124),(R Z4786 u8 8)⟩,⟨⟨Z602,(R Z5996 u30 30),Z602,Z602⟩,Z1768,Z3372,(R (R Z4955 u12 12) u22 22)⟩,⟨⟨Z936,(R Z6552 u92 92),Z936,Z936⟩,(R u107 Z2236 107),(R Z3982 u8 8),(R (R Z5121 u42 42) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5319 u22 22) u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1257 27),(R Z7305 u16 16),(R u27 Z1257 27),(R u27 Z1257 27)⟩,(R u124 Z2674 124),Z4586⟩,⟨⟨Z333,(R Z5642 u42 42),Z333,Z333⟩,⟨Z1547,(R Z7595 u92 92),Z1547,Z1547⟩,(R u128 (R u124 Z3083 124) 128),(R Z4849 u8 8)⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z6124 u88 88),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,Z1867,Z3495,(R Z5010 u12 12)⟩,⟨⟨Z999,(R Z6777 u16 16),Z999,Z999⟩,(R u109 Z2322 109),(R Z4084 u12 12),(R (R (R Z5158 u36 36) u39 39) u78 78)⟩⟩,⟨⟨⟨Z176,(R Z5374 u38 38),Z176,Z176⟩,⟨Z1317,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1317,Z1317⟩,Z2778,(R (R (R Z4736 u8 8) u12 12) u22 22)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5754 u36 36) u39 39),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u27 Z1579 27),(R Z7678 u88 88),(R u27 Z1579 27),(R u27 Z1579 27)⟩,Z3158,(R (R (R Z4883 u8 8) u39 39) u42 42)⟩,⟨⟨Z811,(R Z6280 u16 16),Z811,Z811⟩,Z1976,Z3596,(R Z5056 u12 12)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6906,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u113 Z2506 113),(R (R Z4166 u42 42) u78 78),Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R Z7186 u16 16),Z1138,Z1138⟩,(R u49 Z2530 49),(R Z4284 u38 38)⟩,⟨⟨(R u65 Z231 65),(R (R Z5465 u22 22) u38 38),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1359 u92 92),(R Z7423 u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u56 Z2853 56),(R (R Z4767 u8 8) u78 78)⟩,⟨⟨(R Z508 u78 78),(R Z5816 u36 36),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7746 u92 92),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u128 Z3242 128),(R Z4927 u12 12)⟩,⟨⟨Z920,(R (R Z6456 u88 88) u92 92),Z920,Z920⟩,(R u109 (R u107 Z2139 107) 109),Z3875,(R (R Z5091 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5285 u38 38) u39 39),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1192 87),(R Z7253 u92 92),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u113 Z2603 113),Z4516⟩,⟨⟨(R Z294 u78 78),(R Z5608 u36 36),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1493,(R Z7459 u30 30),Z1493,Z1493⟩,(R u124 Z2986 124),(R (R Z4800 u8 8) u22 22)⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z6040 u16 16),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1772,Z3385,(R (R (R Z4960 u12 12) u22 22) u42 42)⟩,⟨⟨(R u87 Z981 87),(R Z6584 u30 30),(R u87 Z981 87),(R u87 Z981 87)⟩,(R u107 Z2240 107),(R Z4012 u8 8),(R (R Z5139 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5326 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1299,(R Z7317 u16 16),Z1299,Z1299⟩,(R u113 Z2708 113),(R (R Z4628 u38 38) u42 42)⟩,⟨⟨(R u87 Z340 87),(R Z5711 u42 42),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1556,(R Z7641 u88 88),Z1556,Z1556⟩,(R u45 Z3108 45),(R Z4858 u8 8)⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),(R Z6236 u16 16),(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,(R (R Z1885 u104 104) u108 108),Z3521,(R (R Z5014 u12 12) u39 39)⟩,⟨⟨Z1003,(R Z6797 u30 30),Z1003,Z1003⟩,(R u109 Z2326 109),(R Z4126 u78 78),(R (R (R Z5165 u38 38) u39 39) u78 78)⟩⟩,⟨⟨⟨Z181,(R (R Z5382 u36 36) u38 38),Z181,Z181⟩,⟨Z1327,(R (R Z7359 u16 16) u92 92),Z1327,Z1327⟩,(R Z2782 u120 120),(R (R (R Z4743 u8 8) u12 12) u38 38)⟩,⟨⟨(R u65 Z437 65),(R (R Z5761 u38 38) u39 39),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1588,(R Z7689 u92 92),Z1588,Z1588⟩,(R u128 Z3185 128),(R (R Z4904 u12 12) u78 78)⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z6304 u88 88),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,(R Z1990 u104 104),Z3619,(R Z5063 u78 78)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z6973 u30 30) u88 88),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u113 Z2510 113),(R Z4186 u78 78),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5262 u42 42),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),Z7200,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u113 Z2550 113),(R (R Z4348 u22 22) u42 42)⟩,⟨⟨Z247,(R (R (R Z5475 u22 22) u36 36) u42 42),Z247,Z247⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u59 59),(R Z7432 u88 88),(R (R u27 (R Z1383 u11 11) 27) u59 59),(R (R u27 (R Z1383 u11 11) 27) u59 59)⟩,(R u113 Z2924 113),(R Z4774 u8 8)⟩,⟨⟨(R u107 Z545 107),(R Z5837 u38 38),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z7773 u30 30),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R u128 (R u124 Z3297 124) 128),(R Z4935 u12 12)⟩,⟨⟨Z924,(R Z6484 u88 88),Z924,Z924⟩,(R Z2202 u108 108),Z3880,(R (R (R Z5095 u22 22) u39 39) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5292 u39 39) u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z7288,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u113 Z2614 113),(R Z4554 u36 36)⟩,⟨⟨(R Z299 u78 78),Z5616,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1510,(R Z7507 u88 88),Z1510,Z1510⟩,Z2991,(R (R Z4812 u8 8) u22 22)⟩,⟨⟨(R u45 Z634 45),(R Z6064 u92 92),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1781,Z3456,(R Z4981 u12 12)⟩,⟨⟨Z991,Z6616,Z991,Z991⟩,(R u109 Z2313 109),(R (R Z4050 u12 12) u78 78),(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z5350,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1305,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1305,Z1305⟩,(R u113 Z2719 113),(R Z4686 u42 42)⟩,⟨⟨Z348,(R Z5723 u36 36),Z348,Z348⟩,⟨(R Z1569 u78 78),(R (R Z7648 u88 88) u92 92),(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R u109 Z3137 109),(R (R Z4862 u8 8) u42 42)⟩,⟨⟨Z756,(R (R Z6246 u16 16) u88 88),Z756,Z756⟩,(R u109 Z1918 109),Z3563,(R (R (R Z5023 u12 12) u36 36) u42 42)⟩,⟨⟨Z1007,(R Z6824 u88 88),Z1007,Z1007⟩,(R u109 Z2361 109),(R Z4140 u78 78),(R (R (R Z5172 u39 39) u42 42) u78 78)⟩⟩,⟨⟨⟨Z187,(R Z5406 u42 42),Z187,Z187⟩,⟨Z1339,(R (R Z7366 u16 16) u30 30),Z1339,Z1339⟩,(R u87 Z2829 87),(R (R Z4750 u8 8) u12 12)⟩,⟨⟨Z455,(R (R Z5768 u39 39) u42 42),Z455,Z455⟩,⟨(R u87 Z1606 87),(R Z7700 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u128 Z3197 128),(R (R Z4910 u12 12) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6312 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1994,Z3641,(R (R Z5067 u42 42) u78 78)⟩,⟨⟨(R u87 Z1072 87),(R Z6999 u92 92),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u113 Z2514 113),Z4202,(R Z5212 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18698 ok18698)
