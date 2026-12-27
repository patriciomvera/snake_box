import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s23596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516910646) (lf 57349) (lf 57349)) (node (lf 7852204083) (lf 1062965521945559082) (lf 7852204083) (lf 7852204083)) (node (lf 53331750412365) (lf 140753461706862) (lf 53331750412365) (lf 53331750412365)) (lf 132507192107217)) (node (node (lf 1207006484530044932) (lf 7527172385566955733016) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 864792845495894168) (lf 1153019370268934152) (lf 864792845495894168) (lf 864792845495894168)) (lf 6510288981) (lf 141303956300009)) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 140200551866527) (lf 6936804512115580141582) (lf 140200551866527) (lf 140200551866527)) (lf 1585320401457348688) (lf 3211529)) (node (node (lf 15637815465) (lf 139651399532616) (lf 15637815465) (lf 15637815465)) (node (lf 128106595147973) (lf 140749300908074) (lf 128106595147973) (lf 128106595147973)) (lf 132506789159081) (lf 3490145))) (node (node (node (lf 4630683653) (lf 112163608428616) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091763) (lf 950362887414054962) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353743) (lf 1153029269094957112) (lf 132506252353743) (lf 132506252353743)) (lf 141303419117745)) (node (node (lf 12013756563) (lf 9371954879332323426328) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 140747420631052) (lf 105015911276715) (lf 105015911276715)) (lf 15101272217) (lf 2056315)) (node (node (lf 10551960982613777399822) (lf 136351656640566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389105) (lf 882802293920530452) (lf 106115691389105) (lf 106115691389105)) (lf 133056612319460) (lf 3440927)) (node (node (lf 1053944578930204810) (lf 136354475212896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443753096) (lf 9002947950159027896362) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9224444023324234301610) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1687630) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 140751649882174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 1153035866433257532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121131093)) (node (node (lf 10268893331) (lf 9371810767442782191646) (lf 10268893331) (lf 10268893331)) (node (lf 4362575917) (lf 104465416306700) (lf 4362575917) (lf 4362575917)) (lf 2056413) (lf 141304358887615)) (node (node (lf 123158188507288) (lf 8265069188806141919290) (lf 123158188507288) (lf 123158188507288)) (node (lf 11953868503918762827780) (lf 1153051256911921172) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1876165) (lf 3506487)) (node (node (lf 4228210727) (lf 116009617113100) (lf 4228210727) (lf 4228210727)) (node (lf 121510062301381) (lf 855785096081817656) (lf 121510062301381) (lf 121510062301381)) (lf 1080994218402152620) (lf 3539327))) (node (node (node (lf 900812293645844612) (lf 7084306412609045069848) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8120639529) (lf 792711608869699592) (lf 8120639529) (lf 8120639529)) (node (lf 1777875) (lf 1153051260938453072) (lf 1777875) (lf 1777875)) (lf 16712130791)) (node (node (lf 12416393367) (lf 9372062969021915398174) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956063) (lf 140749836845068) (lf 69823350956063) (lf 69823350956063)) (lf 15101305037) (lf 141303419248833)) (node (node (lf 126455112851590) (lf 8265069192104676802624) (lf 126455112851590) (lf 126455112851590)) (node (lf 5302198343) (lf 9002893904764476096550) (lf 5302198343) (lf 5302198343)) (lf 108807456308923179341512744) (lf 3342661)) (node (node (lf 131953275011240) (lf 950367283447365652) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912858300615) (lf 936853187909517374) (lf 114912858300615) (lf 114912858300615)) (lf 140203907735759) (lf 136350046027806)))) (node (node (node (node (lf 1138821) (lf 139650191573046) (lf 1138821) (lf 1138821)) (node (lf 4094107669) (lf 116010826203192) (lf 4094107669) (lf 4094107669)) (node (lf 62128917192783) (lf 7674701316454277955634) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074417)) (node (node (lf 5301854223) (lf 9150485864056349065240) (lf 5301854223) (lf 5301854223)) (node (lf 9150449853405433495704) (lf 1153024867827154952) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6510288969) (lf 141303956283577)) (node (node (lf 12550660251) (lf 102266795671606) (lf 12550660251) (lf 12550660251)) (node (lf 9371810785588751548574) (lf 7231979438893234110478) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 17248821465) (lf 3178765)) (node (node (lf 101716705222793) (lf 9372062994310682837068) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035269) (lf 6936804527508742930474) (lf 128107132035269) (lf 128107132035269)) (lf 9150634525732254580904) (lf 3309923))) (node (node (node (lf 1220741) (lf 136352864600136) (lf 1220741) (lf 1220741)) (node (lf 135802505339063) (lf 950362887816708152) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 8707908139066776682552) (lf 132506252353737) (lf 132506252353737)) (lf 9445818464106941382832)) (node (node (lf 1677893637) (lf 6862945487022662680606) (lf 1677893637) (lf 1677893637)) (node (lf 102816351084699) (lf 855775192826560524) (lf 102816351084699) (lf 102816351084699)) (lf 9150593986187708924056) (lf 17114816699)) (node (node (lf 10671546511) (lf 7822284280641524072506) (lf 10671546511) (lf 10671546511)) (node (lf 17248559295) (lf 1098975076034707476) (lf 17248559295) (lf 17248559295)) (lf 7047258181) (lf 3162407)) (node (node (lf 59927477723179) (lf 9372063014101892137072) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772262603) (lf 1153051258388316202) (lf 15772262603) (lf 15772262603)) (lf 13429734148749317144652) (lf 3449251))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (node (lf 3825655849) (lf 140751649931332) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 1153051259596275772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136355885498596)) (node (node (lf 10671546515) (lf 9371846796239801221150) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 129754184122380) (lf 12953559213) (lf 12953559213)) (lf 1728715) (lf 9445881521099734106334)) (node (node (lf 15302230184) (lf 9150593969139103825978) (lf 15302230184) (lf 15302230184)) (node (lf 117111747322053) (lf 1153014974235623462) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3350935)) (node (node (lf 7449600043) (lf 116010825220108) (lf 7449600043) (lf 7449600043)) (node (lf 990906280989769924) (lf 1062950678941237304) (lf 990906280989769924) (lf 990906280989769924)) (lf 1080994217999302828) (lf 112160387203096))) (node (node (node (lf 2885787659) (lf 7084369463003828371480) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023577) (lf 792724803009429512) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777815) (lf 9003083094431732973676) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 14563877013) (lf 9371783751342576058408) (lf 14563877013) (lf 14563877013)) (node (lf 4228341791) (lf 140750239547404) (lf 4228341791) (lf 4228341791)) (lf 1810637) (lf 1157564758318907584)) (node (node (lf 31338833174537) (lf 9150593972437638709312) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 1153051258119880742) (lf 15503843527) (lf 15503843527)) (lf 136905372803303) (lf 3457359)) (node (node (lf 3959873587) (lf 140752454844436) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 1062957276011003972) (lf 114912858267791) (lf 114912858267791)) (lf 1080995317913796814) (lf 105564391079976)))) (node (node (node (node (lf 1204363) (lf 109964048269376) (lf 1204363) (lf 1204363)) (node (lf 1387172460931514418) (lf 116011631509572) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 62128917192777) (lf 9003074055346641010738) (lf 62128917192777) (lf 62128917192777)) (lf 141303419347177)) (node (node (lf 927828394254614662) (lf 112160387203096) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 94905178124558541550665754) (lf 1153049057083326472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5973286937) (lf 141303956185273)) (node (node (lf 1548443) (lf 105565330604086) (lf 1548443) (lf 1548443)) (node (lf 35738356260921) (lf 1153025967741452302) (lf 35738356260921) (lf 35738356260921)) (lf 876645) (lf 3326221)) (node (node (lf 3020251147) (lf 131955220676686) (lf 3020251147) (lf 3020251147)) (node (lf 128107668971721) (lf 8707691958588081111082) (lf 128107668971721) (lf 128107668971721)) (lf 16846266603) (lf 3309929))) (node (node (node (lf 1006706695) (lf 123158993305676) (lf 1006706695) (lf 1006706695)) (node (lf 105015642841239) (lf 140751649833016) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898670280) (lf 1153055657374416952) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16846332147)) (node (node (lf 14295441557) (lf 7084369466302363254814) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150620029082) (lf 828755793682972684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1007699) (lf 14093884496544902529118)) (node (node (lf 8191210140077751713934) (lf 7527172404258653405242) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 9002839851673342902292) (lf 12953559217) (lf 12953559217)) (lf 16443580645) (lf 3326247)) (node (node (lf 130304007577771) (lf 950352988990685192) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053955576194228362) (lf 846774598292176946) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 13429734148748914294828) (lf 3219847))) (node (node (node (lf 79791760605869319544422404) (lf 2031736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737953558553) (lf 1099008065611399276) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 8781587035567761784900) (lf 729159) (lf 729159)) (lf 136355885383892)) (node (node (lf 12282159239) (lf 8265096195010743402526) (lf 12282159239) (lf 12282159239)) (node (lf 4362592315) (lf 1098976173398310924) (lf 4362592315) (lf 4362592315)) (lf 1663131) (lf 9408965512754617893054)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1062946280223637542) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 3473729)) (node (node (lf 7449403407) (lf 116011630624780) (lf 7449403407) (lf 7449403407)) (node (lf 1062970472298815684) (lf 855787295105073212) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 7584211023) (lf 136349643374616))) (node (node (node (lf 13624270987) (lf 9150404799263056248856) (lf 13624270987) (lf 13624270987)) (node (lf 136902151184567) (lf 9002776794681489833992) (lf 136902151184567) (lf 136902151184567)) (lf 1827015) (lf 66528306077753)) (node (node (lf 14564139161) (lf 9150485872852442087464) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 1099009158747635724) (lf 8523341879) (lf 8523341879)) (lf 778271) (lf 3227907)) (node (node (lf 11879653543) (lf 136352327729216) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 846773498377895978) (lf 1646665) (lf 1646665)) (lf 128108608430249) (lf 3539285)) (node (node (lf 102816619585683) (lf 950367284655325222) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 1071971072335528016) (lf 131405532684431) (lf 131405532684431)) (lf 1974385) (lf 1376296)))) (node (node (node (node (lf 1409359877) (lf 131954281152576) (lf 1409359877) (lf 1409359877)) (node (lf 93694038668630720082395158) (lf 130856045117550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085573325) (lf 8781496956978144444472) (lf 123709085573325) (lf 123709085573325)) (lf 132507057660081)) (node (node (lf 927828394254614662) (lf 8265096191712208519192) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916399648939) (lf 801722100888010764) (lf 103916399648939) (lf 103916399648939)) (lf 16711885013) (lf 9445854497302812229816)) (node (node (lf 120958896783508) (lf 112162400469046) (lf 120958896783508) (lf 120958896783508)) (node (lf 175926223028284) (lf 1153014973027663892) (lf 175926223028284) (lf 175926223028284)) (lf 1990885) (lf 3490073)) (node (node (lf 129205167038635) (lf 136353669906516) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 7674728333653995716650) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819) (lf 3309933))) (node (node (node (lf 11208302727) (lf 139651667968076) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 1098994320172548156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 1153025970828460092) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 102265185058846) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 140748897206284) (lf 1548349) (lf 1548349)) (lf 1007643) (lf 141304358985975)) (node (node (lf 12953313433) (lf 109963645616186) (lf 12953313433) (lf 12953313433)) (node (lf 17248559281) (lf 1153029266679037972) (lf 17248559281) (lf 17248559281)) (lf 15906676933) (lf 3277107)) (node (node (lf 12685025453) (lf 950360685572194312) (lf 12685025453) (lf 12685025453)) (node (lf 59928551661581) (lf 1071954579661111346) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823917) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 8264852997332330070040) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362543145) (lf 765686706262343688) (lf 4362543145) (lf 4362543145)) (node (lf 974919) (lf 9003083072441500418116) (lf 974919) (lf 974919)) (lf 8523800691)) (node (node (lf 10330573011789929414664) (lf 123155906297886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 882806686598234124) (lf 35738356211743) (lf 35738356211743)) (lf 6510321749) (lf 141304358904033)) (node (node (lf 127005875314855) (lf 109964048269376) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284611965060) (lf 8707709970787567370278) (lf 954875284611965060) (lf 954875284611965060)) (lf 1908841) (lf 3178821)) (node (node (lf 132503030833321) (lf 950350790772703252) (lf 132503030833321) (lf 132503030833321)) (node (lf 100948774286038799349235726) (lf 1062952877964492860) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203907735787) (lf 105563719991326))) (node (node (node (lf 1206988890263601156) (lf 102264782405656) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 106115288604825) (lf 846773496096194568) (lf 106115288604825) (lf 106115288604825)) (lf 1630359) (lf 13872496543862660726840)) (node (node (lf 2080595979) (lf 9150593959243499175976) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117051) (lf 7010528438015769264142) (lf 140200686117051) (lf 140200686117051)) (lf 1826975) (lf 3293443)) (node (node (lf 97318121824393) (lf 9150593976835685220424) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 1044931881982558250) (lf 57729259970569) (lf 57729259970569)) (lf 136904835899561) (lf 3375457)) (node (node (lf 133053122240658) (lf 950360687853895722) (lf 133053122240658) (lf 133053122240658)) (node (lf 8781650092566125265038) (lf 140753059053672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722695761) (lf 105565330604086))))) (node (node (node (node (node (lf 90117) (lf 131953610063926) (lf 90117) (lf 90117)) (node (lf 4094058517) (lf 1098994318964588586) (lf 4094058517) (lf 4094058517)) (node (lf 62127843434573) (lf 140753864360052) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107185)) (node (node (lf 1171471) (lf 7600959361861928157208) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780456) (lf 8707691939896383438856) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 5973385289) (lf 141303956299961)) (node (node (lf 1532059) (lf 139649520484396) (lf 1532059) (lf 1532059)) (node (lf 140200551833759) (lf 1153022669206519822) (lf 140200551833759) (lf 140200551833759)) (lf 1585320401457315920) (lf 3227913)) (node (node (lf 12416524425) (lf 116561923440716) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 6936777505910978658346) (lf 110514274869385) (lf 110514274869385)) (lf 136904835670185) (lf 3514795))) (node (node (node (lf 10000343173) (lf 113263120072776) (lf 10000343173) (lf 10000343173)) (node (lf 101717107957927) (lf 950367285460631602) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 8560226100085774745656) (lf 123709085556937) (lf 123709085556937)) (lf 9445818464107210014928)) (node (node (lf 7748434236364146507923) (lf 131951596797976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528610995) (lf 765703198936973324) (lf 138001528610995) (lf 138001528610995)) (lf 16711885001) (lf 8523833403)) (node (node (lf 10551960982613777367054) (lf 139650191573046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 1044931880506163220) (lf 12953575609) (lf 12953575609)) (lf 1876069) (lf 3473695)) (node (node (lf 128655344099466) (lf 9372063005305799114848) (lf 128655344099466) (lf 128655344099466)) (node (lf 1663051) (lf 8707908131370195288106) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 3375481))) (node (node (node (lf 11208417415) (lf 136353669906516) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 950373883738456132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 8707908141265799938108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320661)) (node (node (lf 10671562903) (lf 8265042151815214858270) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187757) (lf 107763951239180) (lf 106115557187757) (lf 106115557187757)) (lf 1810587) (lf 140204578889919)) (node (node (lf 11611218053) (lf 8855364999165921312826) (lf 11611218053) (lf 11611218053)) (node (lf 11953940561512800755716) (lf 792727004045983782) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7449944167) (lf 3359035)) (node (node (lf 2886000655) (lf 116009885581324) (lf 2886000655) (lf 2886000655)) (node (lf 130306155323589) (lf 882806693846089784) (lf 130306155323589) (lf 130306155323589)) (lf 8855504637150434525356) (lf 86871619387416))) (node (node (node (lf 900812294652502150) (lf 7822176175558769311768) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120639513) (lf 7010402333927667777544) (lf 8120639513) (lf 8120639513)) (node (lf 1827033) (lf 1153055658985029712) (lf 1827033) (lf 1827033)) (lf 16712130743)) (node (node (lf 101715094462601) (lf 7084369471799921393704) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341815) (lf 1062952873400696844) (lf 4228341815) (lf 4228341815)) (lf 1843421) (lf 1157564758855909600)) (node (node (lf 1035927981128999046) (lf 113262583201856) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893181639) (lf 1153029267886997542) (lf 13893181639) (lf 13893181639)) (lf 108807751456828358694338600) (lf 3424585)) (node (node (lf 131954281685164) (lf 1044951121959649300) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405666967755) (lf 1044939578966605886) (lf 131405666967755) (lf 131405666967755)) (lf 140203773485263) (lf 1294366)))) (node (node (node (node (lf 1204357) (lf 123157785346106) (lf 1204357) (lf 1204357)) (node (lf 7852236857) (lf 116011094638652) (lf 7852236857) (lf 7852236857)) (node (lf 53331750395977) (lf 1153025970157371442) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363537)) (node (node (lf 113810124955787) (lf 109961363914776) (lf 113810124955787) (lf 113810124955787)) (node (lf 1116998273120665752) (lf 1153025967338799112) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 8120967257) (lf 136905641238713)) (node (node (lf 12550627475) (lf 9371783759039157452854) (lf 12550627475) (lf 12550627475)) (node (lf 1144019871287689374) (lf 7674701296663068655630) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 17248821457) (lf 3195149)) (node (node (lf 8560118009301034123400) (lf 139651667968076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 7010591503803715354666) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939) (lf 3178857))) (node (node (node (lf 13221666949) (lf 1638472) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 950367285863284792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 1153049060304551992) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9445818463007429755056)) (node (node (lf 5704458261) (lf 92369580261406) (lf 5704458261) (lf 5704458261)) (node (lf 138001260109995) (lf 1098969576328445964) (lf 138001260109995) (lf 138001260109995)) (lf 761931) (lf 16846315707)) (node (node (lf 12819095703) (lf 8265006138411358617658) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 140749300727828) (lf 106115557171377) (lf 106115557171377)) (lf 7315693637) (lf 3211559)) (node (node (lf 59926403964941) (lf 139654083887216) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 9003083058147849257002) (lf 13758980235) (lf 13758980235)) (lf 110016382146554406048989228) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 1835104) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655833) (lf 1062965524495695952) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 1153052359107919932) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136355885498580)) (node (node (lf 12282159251) (lf 8265060166213724373022) (lf 12282159251) (lf 12282159251)) (node (lf 105565801365676) (lf 134152230699020) (lf 105565801365676) (lf 105565801365676)) (lf 2056403) (lf 9445881521099733975230)) (node (node (lf 125355869667460) (lf 123157785346106) (lf 125355869667460) (lf 125355869667460)) (node (lf 125907840344261) (lf 846773498109460518) (lf 125907840344261) (lf 125907840344261)) (lf 15638257863) (lf 3375425)) (node (node (lf 7449436175) (lf 116011093688332) (lf 7449436175) (lf 7449436175)) (node (lf 1062963875027697860) (lf 1071957878195994680) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1957999) (lf 113259898847256))) (node (node (node (lf 2885804043) (lf 7379517368183718068248) (lf 2885804043) (lf 2885804043)) (node (lf 66524279021593) (lf 792727002032717832) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728711) (lf 1153052362329145452) (lf 1728711) (lf 1728711)) (lf 17114783927)) (node (node (lf 101715094446217) (lf 9150449844055423057960) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341883) (lf 140750642249740) (lf 8523341883) (lf 8523341883)) (lf 794719) (lf 9482770504547611443392)) (node (node (lf 57728185999399) (lf 123158187999296) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 1153055656166457382) (lf 13893165191) (lf 13893165191)) (lf 132506789404841) (lf 3211601)) (node (node (lf 3691405331) (lf 950352991003951142) (lf 3691405331) (lf 3691405331)) (node (lf 131405666967695) (lf 140750643134532) (lf 131405666967695) (lf 131405666967695)) (lf 1144046262788374734) (lf 113260972589096)))) (node (node (node (node (lf 80273610948740) (lf 112163071557696) (lf 80273610948740) (lf 80273610948740)) (node (lf 1499191) (lf 127557510234216) (lf 1499191) (lf 1499191)) (node (lf 12396716465226540220488) (lf 1153051258925187122) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 132507057856689)) (node (node (lf 113259295359110) (lf 7822347312344609701912) (lf 113259295359110) (lf 113259295359110)) (node (lf 94905178124558541550600218) (lf 1153051256106614792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8120901657) (lf 141303956054201)) (node (node (lf 1548437) (lf 9371810780636921724982) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702584) (lf 792727002838024212) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1594336947366314084) (lf 3375385)) (node (node (lf 7181017131) (lf 123159530176596) (lf 7181017131) (lf 7181017131)) (node (lf 119311039013001) (lf 1153022671085568042) (lf 119311039013001) (lf 119311039013001)) (lf 15906726091) (lf 3342697))) (node (node (node (lf 2617319431) (lf 131955086458956) (lf 2617319431) (lf 2617319431)) (node (lf 135802505322675) (lf 950367286131720252) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069898653896) (lf 8560145037491505184828) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443662515)) (node (node (lf 117108257235077) (lf 8264961087021922041886) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 882798990016725004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 679963) (lf 14093884496544902398014)) (node (node (lf 1302681) (lf 7600959380553625829434) (lf 1302681) (lf 1302681)) (node (lf 17248559293) (lf 1153022669609173012) (lf 17248559293) (lf 17248559293)) (lf 15638241477) (lf 3162411)) (node (node (lf 12684992683) (lf 116010289004552) (lf 12684992683) (lf 12684992683)) (node (lf 1679437) (lf 882803395311206450) (lf 1679437) (lf 1679437)) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 9740205152083657170950) (lf 139654620758136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 66524816023607) (lf 140753327775852) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 1153035866970128452) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 1253401) (lf 9150539910550412492830) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 140749434142732) (lf 35738356244511) (lf 35738356244511)) (lf 2056347) (lf 141304358969585)) (node (node (lf 3691323431) (lf 7600959383852160712768) (lf 3691323431) (lf 3691323431)) (node (lf 125908377247941) (lf 140749300875302) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 3506497)) (node (node (lf 1360147563424301070) (lf 129756532932620) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1695823) (lf 882808892869345340) (lf 1695823) (lf 1695823)) (lf 69826438324303) (lf 1245208))) (node (node (node (lf 11476885643) (lf 100065759117336) (lf 11476885643) (lf 11476885643)) (node (lf 101717107875993) (lf 1153014972222357512) (lf 101717107875993) (lf 101717107875993)) (lf 2023647) (lf 13872496543863466164312)) (node (node (lf 7969822186296669536392) (lf 112161460944936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216672799) (lf 140753863868428) (lf 69823216672799) (lf 69823216672799)) (lf 1843423) (lf 3252619)) (node (node (lf 12416524455) (lf 139650862661696) (lf 12416524455) (lf 12416524455)) (node (lf 57729259986953) (lf 855780697632653354) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803301) (lf 3359063)) (node (node (lf 133603213631667) (lf 1062965521677123622) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 140751448440912) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946281) (lf 139649252048936)))) (node (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855654) (lf 134154580000884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595533) (lf 1153024871048380472) (lf 132505178595533) (lf 132505178595533)) (lf 141303419314385)) (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 828743699054886924) (lf 138001394393267) (lf 138001394393267)) (lf 14564368537) (lf 9187586568371679461560)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 801737500627714068) (lf 175926223028280) (lf 175926223028280)) (lf 1925351) (lf 3522841)) (node (node (lf 102266125508746) (lf 139652204838996) (lf 102266125508746) (lf 102266125508746)) (node (lf 8560226109437932765320) (lf 8707746001783609655338) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787) (lf 3342701))) (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 140751649865788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 8707746011679214305340) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 2080579607) (lf 9371783745845017919518) (lf 2080579607) (lf 2080579607)) (node (lf 4362575931) (lf 97868346441740) (lf 4362575931) (lf 4362575931)) (lf 1827037) (lf 141304358985967)) (node (node (lf 1581209) (lf 7600977394952135344186) (lf 1581209) (lf 1581209)) (node (lf 9445602264933595545776) (lf 1153035863748902932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1941733) (lf 3391797)) (node (node (lf 15906250925) (lf 1062965519663857672) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947140) (lf 1098976177425383474) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057627309) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 9150296712871999160344) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543129) (lf 96766150148104) (lf 4362543129) (lf 4362543129)) (node (lf 581655) (lf 1153052359644790852) (lf 581655) (lf 581655)) (lf 8523800631)) (node (node (lf 10330573028832560988180) (lf 9150666011339979096094) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956087) (lf 1044936275599491084) (lf 69823350956087) (lf 69823350956087)) (lf 6510321741) (lf 141304358904001)) (node (node (lf 127005875298439) (lf 8265060184905422045248) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026932878649892996) (lf 1153024869840420902) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 66528037642313) (lf 3195205)) (node (node (lf 132504104607917) (lf 950352989795991572) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465358) (lf 1071960077219250236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192090831) (lf 109961766567966))) (node (node (node (lf 1207006482449645572) (lf 8265006119719660945432) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136902151184553) (lf 855780695350951944) (lf 136902151184553) (lf 136902151184553)) (lf 2023575) (lf 13872496542763149099064)) (node (node (lf 3959676955) (lf 123156577386536) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117047) (lf 846773496498847758) (lf 140200686117047) (lf 140200686117047)) (lf 1843297) (lf 3350935)) (node (node (lf 128104984289447) (lf 123158724870216) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 1062946280492073002) (lf 57729796874249) (lf 57729796874249)) (lf 128108474212521) (lf 3408225)) (node (node (lf 133053390676114) (lf 950362886877184042) (lf 133053390676114) (lf 133053390676114)) (node (lf 8781650092016033906830) (lf 1071986465498316908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1657386792662138960) (lf 109963377180726))))) (node (node (node (node (node (lf 1161938600137375748) (lf 136351656640566) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7852236851) (lf 140751649718314) (lf 7852236851) (lf 7852236851)) (node (lf 53331750412361) (lf 8707691962986127622194) (lf 53331750412361) (lf 53331750412361)) (lf 141303419363561)) (node (node (lf 43432789794827) (lf 7822320290746845429784) (lf 43432789794827) (lf 43432789794827)) (node (lf 1116998273120780440) (lf 1153022668803866632) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 8120901717) (lf 141303956283625)) (node (node (lf 10671579283) (lf 7084387493895012302902) (lf 10671579283) (lf 10671579283)) (node (lf 864796144299327646) (lf 8707709957593427836942) (lf 864796144299327646) (lf 864796144299327646)) (lf 15101305041) (lf 3293449)) (node (node (lf 15637881001) (lf 123158993305676) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035271) (lf 7010564482205951082538) (lf 128107132035271) (lf 128107132035271)) (lf 9150666052579048063144) (lf 3539297))) (node (node (node (lf 1122437) (lf 123158724870216) (lf 1122437) (lf 1122437)) (node (lf 105015777091751) (lf 1044951123972915250) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579145) (lf 8707800052675719594040) (lf 132505178579145) (lf 132505178579145)) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 136349643374616) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 96768163627020) (lf 105015911211163) (lf 105015911211163)) (lf 14564270233) (lf 17114816755)) (node (node (lf 86441664369572064459407374) (lf 7379562422871689527354) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 1062946279015677972) (lf 12953575601) (lf 12953575601)) (lf 7315726437) (lf 3490079)) (node (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1153049059365027882) (lf 5302231115) (lf 5302231115)) (lf 62129722466349) (lf 3408249))) (node (node (node (lf 13356032135) (lf 1736788) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 1062965523690389572) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 1153049060572987452) (lf 134704738771141) (lf 134704738771141)) (lf 136905641205973)) (node (node (lf 10268893319) (lf 8855337962174994251806) (lf 10268893319) (lf 10268893319)) (node (lf 12953559227) (lf 114361021104140) (lf 12953559227) (lf 12953559227)) (lf 1827019) (lf 140204578824383)) (node (node (lf 15369347241) (lf 116560715481146) (lf 15369347241) (lf 15369347241)) (node (lf 11953940565910847266820) (lf 6789167522324991524902) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7047274535) (lf 3391803)) (node (node (lf 7449436199) (lf 14161412108) (lf 7449436199) (lf 7449436199)) (node (lf 130306960662733) (lf 936849889374634040) (lf 130306960662733) (lf 130306960662733)) (lf 1080994218401956012) (lf 102264782405656))) (node (node (node (lf 900812294652502148) (lf 9150341748868272947224) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737953443865) (lf 792714907404632072) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 1153051262549065832) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 10268876937) (lf 9150404808059149271080) (lf 10268876937) (lf 10268876937)) (node (lf 34638576148511) (lf 140750105313292) (lf 34638576148511) (lf 34638576148511)) (lf 14832804045) (lf 1157564758855909568)) (node (node (lf 126456052375686) (lf 9150539929242110165056) (lf 126456052375686) (lf 126456052375686)) (node (lf 15503794375) (lf 1153035864956862502) (lf 15503794375) (lf 15503794375)) (lf 108807751488355205487591464) (lf 3391821)) (node (node (lf 131954281685160) (lf 1062965520469164052) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858300559) (lf 1062953977476120638) (lf 114912858300559) (lf 114912858300559)) (lf 140203773452495) (lf 139648580960286)))) (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (node (lf 7852204053) (lf 116011228856382) (lf 7852204053) (lf 7852204053)) (node (lf 62127843418185) (lf 1153029268692303922) (lf 62127843418185) (lf 62127843418185)) (lf 141303419363505)) (node (node (lf 113810124955783) (lf 8265060162915189489688) (lf 113810124955783) (lf 113810124955783)) (node (lf 1531963) (lf 1153029265873731592) (lf 1531963) (lf 1531963)) (lf 6510288921) (lf 136905641107641)) (node (node (lf 12550627467) (lf 8265006136212335362102) (lf 12550627467) (lf 12550627467)) (node (lf 1144019871287656606) (lf 8560145012202737745934) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 9445746397716005191888) (lf 3244301)) (node (node (lf 1400875) (lf 116562057658446) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 7231952432688632627242) (lf 128107668906181) (lf 128107668906181)) (lf 7315742763) (lf 3211625))) (node (node (node (lf 1613957) (lf 139651399532616) (lf 1613957) (lf 1613957)) (node (lf 135802102669479) (lf 1044951124375568440) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080978823360118984) (lf 9003074058645175894072) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1990771)) (node (node (lf 117108257235091) (lf 9371702681051725103134) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010609527555859234970) (lf 140748628738060) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1007709) (lf 16846250171)) (node (node (lf 12819095695) (lf 105565599039546) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 8707664924895688933396) (lf 12953559225) (lf 12953559225)) (lf 7852564549) (lf 3227943)) (node (node (lf 59927477723149) (lf 139654620758136) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772278987) (lf 1153055656434892842) (lf 15772278987) (lf 15772278987)) (lf 13429734148749316948012) (lf 3539321))) (node (node (node (lf 9740205143286557491204) (lf 139653010145376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8120639543) (lf 1062977069569114216) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 1153055657642852412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1117027414004498644)) (node (node (lf 10671546503) (lf 9150503881753393463326) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 17181310988) (lf 1564735) (lf 1564735)) (lf 1728667) (lf 9445881521099197104318)) (node (node (lf 15302197380) (lf 9371954898024021098554) (lf 15302197380) (lf 15302197380)) (node (lf 112713432342661) (lf 936845490657034278) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 3408193)) (node (node (lf 4228177935) (lf 116011227922444) (lf 4228177935) (lf 4228177935)) (node (lf 1062970472298815690) (lf 1098979475960266808) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 69826572574799) (lf 123155503644696))) (node (node (node (lf 10403045515) (lf 7527091320773662916632) (lf 10403045515) (lf 10403045515)) (node (lf 106115288719529) (lf 6789167505832317108232) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023635) (lf 1153055660864077932) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 12416393353) (lf 105564391079976) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705567) (lf 140753058463756) (lf 69823216705567) (lf 69823216705567)) (lf 778319) (lf 1157561459784024256)) (node (node (lf 57727112241161) (lf 9371954901322555981888) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 801737502104109098) (lf 15503777927) (lf 15503777927)) (lf 136904835915977) (lf 3375445)) (node (node (lf 7717969971) (lf 116010289250342) (lf 7717969971) (lf 7717969971)) (node (lf 113813078204559) (lf 1044949474571255888) (lf 113813078204559) (lf 113813078204559)) (lf 1144046262788341966) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 113262583201856) (lf 1089541) (lf 1089541)) (node (lf 31339772796967) (lf 127558315540584) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396716473473078755400) (lf 7010609525898806263864) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 141303419347153)) (node (node (lf 113260302033034) (lf 8265069170114444247064) (lf 113260302033034) (lf 113260302033034)) (node (lf 105016045559987) (lf 855761998686830604) (lf 105016045559987) (lf 105016045559987)) (lf 15101272277) (lf 9445854497302812360920)) (node (node (lf 1810581) (lf 7527172402059630149686) (lf 1810581) (lf 1810581)) (node (lf 1441187619047702584) (lf 7010528441314304147476) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892581) (lf 3408153)) (node (node (lf 10994736881380184383498) (lf 9371954912317672259668) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128107132035209) (lf 8707709972986590625834) (lf 128107132035209) (lf 128107132035209)) (lf 15906726059) (lf 3178861))) (node (node (node (lf 9597689991) (lf 136353133035596) (lf 9597689991) (lf 9597689991)) (node (lf 105015642742935) (lf 1062965523153518652) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 8707718990081450033212) (lf 696403) (lf 696403)) (lf 16577880243)) (node (node (lf 14295408773) (lf 9371765731446508404766) (lf 14295408773) (lf 14295408773)) (node (lf 9224218816401005428890) (lf 1044928579017981964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1007691) (lf 14093884496544365527102)) (node (node (lf 1581215) (lf 8265042167208377647162) (lf 1581215) (lf 1581215)) (node (lf 12953526449) (lf 1153024868632461332) (lf 12953526449) (lf 12953526449)) (lf 1908965) (lf 3457327)) (node (node (lf 15906218155) (lf 122607358771208) (lf 15906218155) (lf 15906218155)) (node (lf 44535388872717) (lf 1044932981896839218) (lf 44535388872717) (lf 44535388872717)) (lf 130307900154029) (lf 3359103))) (node (node (node (lf 9740205152083657170948) (lf 2080894) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 66524279136297) (lf 140753461993582) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 1153049061109858372) (lf 729111) (lf 729111)) (lf 8523817079)) (node (node (lf 31337759285257) (lf 116558836432926) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956091) (lf 846777889042399244) (lf 69823350956091) (lf 69823350956091)) (lf 9224371956932425629850) (lf 141304358969569)) (node (node (lf 10847144912192706764806) (lf 8265042170506912530496) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 117111747289221) (lf 8707691956389057855526) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959) (lf 3522881)) (node (node (lf 1360147564766478350) (lf 134154579509260) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 61028331806735) (lf 936852088397889596) (lf 61028331806735) (lf 61028331806735)) (lf 69826438291535) (lf 92369580261406))) (node (node (node (lf 13624500363) (lf 9371765728147973521432) (lf 13624500363) (lf 13624500363)) (node (lf 136901614297257) (lf 801737499822407688) (lf 136901614297257) (lf 136901614297257)) (lf 1826967) (lf 13872496543863466164280)) (node (node (lf 1269787) (lf 113260972589096) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 792724803412082702) (lf 8523341855) (lf 8523341855)) (lf 1827023) (lf 3260675)) (node (node (lf 11342766217) (lf 8265096218100487585864) (lf 11342766217) (lf 11342766217)) (node (lf 57729796874309) (lf 882802295396925482) (lf 57729796874309) (lf 57729796874309)) (lf 132506789388457) (lf 3424599)) (node (node (lf 102266796662930) (lf 116010289283114) (lf 102266796662930) (lf 102266796662930)) (node (lf 8191291231262545068174) (lf 1062977067220303976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946257) (lf 1409068)))) (node (node (node (node (lf 1409392645) (lf 1572928) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 17181597872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573321) (lf 1153025970560024632) (lf 123709085573321) (lf 123709085573321)) (lf 141303419314353)) (node (node (lf 12013707411) (lf 9150593950447406153752) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 846758097832804364) (lf 103916399583387) (lf 103916399583387)) (lf 15101272265) (lf 9445854497302006923448)) (node (node (lf 10551960965571011592206) (lf 9371954895824997842998) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011896) (lf 828759098391986196) (lf 175926223011896) (lf 175926223011896)) (lf 1990887) (lf 3359007)) (node (node (lf 128655344107691) (lf 9150666047623862812768) (lf 128655344107691) (lf 128655344107691)) (node (lf 8560262138234951729288) (lf 9002893906963499352106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846250155) (lf 3457393))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 140752455172156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 1153029269363392572) (lf 64327135043605) (lf 64327135043605)) (lf 8121131123)) (node (node (lf 3691192343) (lf 8265006123018195828766) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026797) (lf 101166881374220) (lf 35738222026797) (lf 35738222026797)) (lf 1810643) (lf 141304358985919)) (node (node (lf 1843353) (lf 8855355991966666555450) (lf 1843353) (lf 1843353)) (node (lf 1613893) (lf 1153049057888632852) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3359031)) (node (node (lf 15906349229) (lf 140751649439752) (lf 15906349229) (lf 15906349229)) (node (lf 114912724082885) (lf 140749435174962) (lf 114912724082885) (lf 114912724082885)) (lf 130307497500845) (lf 3473791))) (node (node (node (lf 756688309476966532) (lf 86871619387416) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8120705081) (lf 828737101985054728) (lf 8120705081) (lf 8120705081)) (node (lf 974871) (lf 1153055658179723332) (lf 974871) (lf 974871)) (lf 16712130803)) (node (node (lf 10330573028832560988168) (lf 131951999451166) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592287) (lf 1062950674377408524) (lf 4362592287) (lf 4362592287)) (lf 6241820749) (lf 141303956250849)) (node (node (lf 100066833784966) (lf 9150503900445091135552) (lf 100066833784966) (lf 100066833784966)) (node (lf 1026937276696404100) (lf 1153025969352065062) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 66528037642281) (lf 3227973)) (node (node (lf 132504104607913) (lf 116010289102868) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929432590) (lf 1098981674983522364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735783) (lf 112160789856286))) (node (node (node (lf 1207006484530044938) (lf 9150449835259330035736) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 136902151184537) (lf 1062946278210371592) (lf 136902151184537) (lf 136902151184537)) (lf 9076798002143725928598) (lf 136905775554793)) (node (node (lf 1302683) (lf 139649252048936) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 1044931880103510030) (lf 105015911309471) (lf 105015911309471)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 12416589993) (lf 9150666034429723279432) (lf 12416589993) (lf 12416589993)) (node (lf 99135754527527676485877828) (lf 1071953479746830378) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136905372803273) (lf 3440993)) (node (node (lf 4094107699) (lf 950367284923760682) (lf 4094107699) (lf 4094107699)) (node (lf 1712209) (lf 1099008063262589036) (lf 1712209) (lf 1712209)) (lf 132507192107241) (lf 112162400469046))))) (node (node (node (node (node (lf 1106053) (lf 1490998) (lf 1106053) (lf 1106053)) (node (lf 7852154901) (lf 116010423550002) (lf 7852154901) (lf 7852154901)) (node (lf 62127843434569) (lf 1153022671622438962) (lf 62127843434569) (lf 62127843434569)) (lf 132507192074449)) (node (node (lf 43432789794823) (lf 8265042148516679974936) (lf 43432789794823) (lf 43432789794823)) (node (lf 1116994424628641944) (lf 8707709954294892953608) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 5973385241) (lf 141303956283609)) (node (node (lf 10671579275) (lf 8264979114614571089974) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689398) (lf 1153024868229808142) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 15101272273) (lf 3326217)) (node (node (lf 15637749897) (lf 136353133035596) (lf 15637749897) (lf 15637749897)) (node (lf 119311039013061) (lf 8707664936990316838954) (lf 119311039013061) (lf 119311039013061)) (lf 8855486620552901755048) (lf 3162467))) (node (node (node (lf 13221568645) (lf 131954818023496) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091735) (lf 1062965522482430002) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353741) (lf 1153035866164822072) (lf 132506252353741) (lf 132506252353741)) (lf 8892402629997261095088)) (node (node (lf 46730922074131) (lf 139648178307096) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001528610987) (lf 828753594659684364) (lf 138001528610987) (lf 138001528610987)) (lf 16711884953) (lf 17114816747)) (node (node (lf 10671579279) (lf 7527136375461634375738) (lf 10671579279) (lf 10671579279)) (node (lf 141300197744817) (lf 1071953478270435348) (lf 141300197744817) (lf 141300197744817)) (lf 7852597349) (lf 3522847)) (node (node (lf 33538124898317) (lf 136355548954736) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893214411) (lf 9003074050948594499626) (lf 13893214411) (lf 13893214411)) (lf 59930162339885) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 131956428636256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543159) (lf 1098994320709419076) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 8781713131959281877052) (lf 134704470204565) (lf 134704470204565)) (lf 1117027414004498644)) (node (node (lf 12282175639) (lf 9150485867354883948574) (lf 12282175639) (lf 12282175639)) (node (lf 12685107373) (lf 127555160834060) (lf 12685107373) (lf 12685107373)) (lf 2056415) (lf 140204310388927)) (node (node (lf 11544100996) (lf 8855446063959214129210) (lf 11544100996) (lf 11544100996)) (node (lf 11953940565911115702276) (lf 8707628905994274553894) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040927463) (lf 3506491)) (node (node (lf 4228210703) (lf 116010422517772) (lf 4228210703) (lf 4228210703)) (node (lf 8707854109071898132676) (lf 1044936280431722552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1067481769849749676) (lf 109961363914776))) (node (node (node (lf 1006739467) (lf 92369177608216) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023593) (lf 1153002877594271752) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023641) (lf 1153055660595642472) (lf 2023641) (lf 2023641)) (lf 16577880247)) (node (node (lf 12416393365) (lf 102265856147496) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 1071961172301299724) (lf 69823216705591) (lf 69823216705591)) (lf 1810645) (lf 1157564758855778496)) (node (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 9003074048749571244070) (lf 13490512007) (lf 13490512007)) (lf 108807751488355205353373736) (lf 3359055)) (node (node (lf 1466419) (lf 140751649538068) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 140750240481342) (lf 131405666967751) (lf 131405666967751)) (lf 1144046262788374758) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (node (lf 7852236821) (lf 122608298623038) (lf 7852236821) (lf 7852236821)) (node (lf 62128917192781) (lf 1153049059901898802) (lf 62128917192781) (lf 62128917192781)) (lf 132507191877809)) (node (node (lf 86871016292486) (lf 9150503878454858579992) (lf 86871016292486) (lf 86871016292486)) (node (lf 33539064487979) (lf 1153035862943596552) (lf 33539064487979) (lf 33539064487979)) (lf 8120901705) (lf 141303956185305)) (node (node (lf 1269909) (lf 9150449851752004452406) (lf 1269909) (lf 1269909)) (node (lf 1581121) (lf 8707718964792682594318) (lf 1581121) (lf 1581121)) (lf 843877) (lf 3293453)) (node (node (lf 3959791659) (lf 123159127523406) (lf 3959791659) (lf 3959791659)) (node (lf 128106595131529) (lf 8560118005998136262698) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235) (lf 3228009))) (node (node (node (lf 1105927) (lf 113263388508236) (lf 1105927) (lf 1105927)) (node (lf 105015642841255) (lf 1062965522885083192) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898670284) (lf 1153051259327840312) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577896691)) (node (node (lf 14295408787) (lf 6863008537417445982238) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029098) (lf 96768432095244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 761883) (lf 2089087)) (node (node (lf 105014032031887) (lf 9371810782835944980538) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197728441) (lf 8707691946493453205524) (lf 141300197728441) (lf 141300197728441)) (lf 15906709733) (lf 3309863)) (node (node (lf 11879686315) (lf 950340894362599432) (lf 11879686315) (lf 11879686315)) (node (lf 13893197963) (lf 828760199782662194) (lf 13893197963) (lf 13893197963)) (lf 13429720636300764741676) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 1966192) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953558569) (lf 140753059340392) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 1153055657777070142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134706416615636)) (node (node (lf 12282224791) (lf 112160789856286) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 828760191729549324) (lf 35738356244535) (lf 35738356244535)) (lf 2056395) (lf 9445881518900173848766)) (node (node (lf 15302230148) (lf 131953878499386) (lf 15302230148) (lf 15302230148)) (node (lf 125908377215173) (lf 1044931881714122790) (lf 125908377215173) (lf 125908377215173)) (lf 16040911047) (lf 3440961)) (node (node (lf 7449600039) (lf 122608297689100) (lf 7449600039) (lf 7449600039)) (node (lf 1062970472097464516) (lf 140749837828152) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8523751535) (lf 131951596797976))) (node (node (node (lf 11476787339) (lf 8264961083723387158552) (lf 11476787339) (lf 11476787339)) (node (lf 106115288719513) (lf 8707628889501600137224) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 1153055660998295662) (lf 1728663) (lf 1728663)) (lf 2039929)) (node (node (lf 14563877001) (lf 7822320299542938452008) (lf 14563877001) (lf 14563877001)) (node (lf 4228309023) (lf 140753326931980) (lf 4228309023) (lf 4228309023)) (lf 1040479) (lf 3162371)) (node (node (lf 57728185999369) (lf 131954281152576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035941177416278150) (lf 828759099868381226) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 136904835915945) (lf 3391829)) (node (node (lf 11289920815357227327506) (lf 950362886608748582) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 131405532717199) (lf 1062963873080770640) (lf 131405532717199) (lf 131405532717199)) (lf 1144045712696983758) (lf 136350717116456)))) (node (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 34638441930791) (lf 129756533489772) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 8707709980683172020280) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347121)) (node (node (lf 113260302033030) (lf 113259898847256) (lf 113260302033030) (lf 113260302033030)) (node (lf 138001528627387) (lf 96766955520012) (lf 138001528627387) (lf 138001528627387)) (lf 14564368585) (lf 9445854497302812360888)) (node (node (lf 1810621) (lf 109963377180726) (lf 1810621) (lf 1810621)) (node (lf 1441187619047702584) (lf 8707628896098669903892) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3424537)) (node (node (lf 102815948431499) (lf 131955623329876) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 1153024870108856362) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846282987) (lf 3244397))) (node (node (node (lf 10134560903) (lf 1671244) (lf 10134560903) (lf 10134560903)) (node (lf 135802505322663) (lf 1062972120223285308) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 9002866895261339729980) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 954846693886673028) (lf 7084387480700872769566) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 1098971775351734284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 614427) (lf 14093884494345342271550)) (node (node (lf 1843359) (lf 8855337977568157040698) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 1153025968144105492) (lf 17248559289) (lf 17248559289)) (lf 16443613413) (lf 3522863)) (node (node (lf 130304812884139) (lf 950357387037261832) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162573) (lf 1062947380406353970) (lf 59928820162573) (lf 59928820162573)) (lf 132507057823949) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 7526983234382605828120) (lf 92919001325703) (lf 92919001325703)) (node (lf 66524279136281) (lf 140753864646772) (lf 66524279136281) (lf 66524279136281)) (node (lf 778263) (lf 1153051260133146692) (lf 778263) (lf 778263)) (lf 8121147447)) (node (node (lf 10330428896601853558792) (lf 9150593953745941037086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592311) (lf 855785088431357964) (lf 4362592311) (lf 4362592311)) (lf 1810525) (lf 141304358969537)) (node (node (lf 100616656707719) (lf 9150485886046581620800) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276964864197) (lf 1153022670817132582) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 106114751766697) (lf 17181597708) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465414) (lf 1044938479454978108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735119) (lf 100066161770526))) (node (node (node (lf 909820593553129611) (lf 8264979098121896673304) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 136901614297241) (lf 828759097586679816) (lf 136901614297241) (lf 136901614297241)) (lf 2023623) (lf 13872496543863466033208)) (node (node (lf 2080595987) (lf 9150539916047970631720) (lf 2080595987) (lf 2080595987)) (node (lf 106115691405495) (lf 6789167509130851991566) (lf 106115691405495) (lf 106115691405495)) (lf 2089183) (lf 3285391)) (node (node (lf 15637749927) (lf 8855446071655795523656) (lf 15637749927) (lf 15637749927)) (node (lf 44535120437257) (lf 936845490925469738) (lf 44535120437257) (lf 44535120437257)) (lf 136904835899593) (lf 3318163)) (node (node (lf 133053390700723) (lf 950357389318963242) (lf 133053390700723) (lf 133053390700723)) (node (lf 8781650092566125297806) (lf 1071984266475061352) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856913489) (lf 102266795671606)))) (node (node (node (node (lf 4630618117) (lf 139650862661696) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407757334) (lf 17181696176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 8707746009480191049784) (lf 132505178595529) (lf 132505178595529)) (lf 132506789224625)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 1098959680723648524) (lf 138001394393259) (lf 138001394393259)) (lf 16711950553) (lf 9445854496202495295672)) (node (node (lf 10551960982613777399830) (lf 131953610063926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575613) (lf 846773496901500948) (lf 12953575613) (lf 12953575613)) (lf 1990891) (lf 3408159)) (node (node (lf 128654404575370) (lf 131956428636256) (lf 128654404575370) (lf 128654404575370)) (node (lf 8560262142083443769480) (lf 1153029268155433002) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187) (lf 3482023))) (node (node (node (lf 11208351879) (lf 136353267253326) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 1062965523287736382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 8707800054874742849596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131109)) (node (node (lf 3691241495) (lf 105563719991326) (lf 3691241495) (lf 3691241495)) (node (lf 4094124077) (lf 103365904662540) (lf 4094124077) (lf 4094124077)) (lf 1810635) (lf 141304358953151)) (node (node (lf 1843393) (lf 112162668904506) (lf 1843393) (lf 1843393)) (node (lf 46734412161093) (lf 9003074038853966594068) (lf 46734412161093) (lf 46734412161093)) (lf 2007269) (lf 3424567)) (node (node (lf 1062952877965025450) (lf 116008409006092) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 130306155323595) (lf 846777896827060280) (lf 130306155323595) (lf 130306155323595)) (lf 1080994218402152652) (lf 3506559))) (node (node (node (lf 900803497552822404) (lf 6715371531134182948888) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825541145) (lf 140746615259144) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038938879508502) (lf 1153049061915164752) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114800375)) (node (node (lf 10330573028832560971784) (lf 136350046027806) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523358271) (lf 1098979471933243404) (lf 8523358271) (lf 8523358271)) (lf 15101305045) (lf 141303956250817)) (node (node (lf 126456052383911) (lf 112163071557696) (lf 126456052383911) (lf 126456052383911)) (node (lf 1026937276964839556) (lf 7674728331454972461094) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 66527500509225) (lf 3293509)) (node (node (lf 105564995944616) (lf 950360686377500692) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644899552838074382) (lf 140750106263612) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192058063) (lf 123155906297886))) (node (node (node (lf 9887797121270128132100) (lf 105563317338136) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136901614182553) (lf 140749300629512) (lf 136901614182553) (lf 136901614182553)) (lf 1777753) (lf 136905775554745)) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 140200551866551) (lf 140749300678670) (lf 140200551866551) (lf 140200551866551)) (lf 1585320401457348696) (lf 3178761)) (node (node (lf 11879653513) (lf 131954818023496) (lf 11879653513) (lf 11879653513)) (node (lf 99135164195684672269221896) (lf 1098975077511102506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905372803241) (lf 3473761)) (node (node (lf 3825623061) (lf 1044951123436044330) (lf 3825623061) (lf 3825623061)) (node (lf 44535523156041) (lf 140753327489132) (lf 44535523156041) (lf 44535523156041)) (lf 141303419363565) (lf 113261912113206))))))
set_option maxRecDepth 524288 in
private def p23596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbfc6a34dc58caa0b546b74dc387d602526e0cd53063136fe2b287a499af10dc66b47458f661d1268acd1504391cf63db873c9a2b345439e47738f6e1dcc22f4dbd8cca19a42904dbb9b020c6a66ac43719a936e625c8d729b6f13cc214849d0a191d563ab87549b6b31e43c087830f56190433b47698f3e1da2641c657049a320a6d9ccc50565362627782f51b1136c621c84d49b5f15342c34dad8cc61a626c6c4e1084e143238ec74b0ea61edc3c1871d0f02363408f4dab9ae202ec3c2811f0e4f1d5c393473f8f521cfa6d4c77d1b4f1ea438b4da58cc219742904da389c611326d0cd57023d367e3a587530f6e1e0c38e8781023e12bc27f4d9d840a1edc39e821c9adb0b6c6b68d789aa7354c3da4d9b8bc20fca6c2c4eb01f613f43bc87b701760ba46c24d879b0e1c726ccc6a70d4a14826bfc4390d4a18e2392c7251afe0c626cbc4f70d520c04368444d886e1132224c3490891365621b84489b271e0c3c04c939926036a6c8c0cd00cb0d9c23e406380c6001c0324d8f8d520b2a6aec5731ab9363622a84fe9b1717642ee85209b13173c35a4d6389de358a6c3c7b70ef1361638e811e9ac713fc3bc87b70e3a1ed46b1476f890e10d43b74d8398f20c5c6c0c7811aff1e0c3a94d7d894615f434e4d7b8f6e1ed26bcc4ef0cb60b6c3594d778ef231e26bac0dd041203626b9c4ef0cb60bcc3594d71891a13fa6b7c6b31adb1ed43db874b062d35ae1b1839e9acb121c21a84d91ac935a627882d301f6047a6b2c0ab1ac9359e21a84811acb110c2b38c788edf110c06d87158ede1ecc38a4d63823e11743594d618d52197c27b86d705f21b2a6afc5470d91357632f84f70ad2148435385d90d91356e21b86450b2e14826acc7830e49355e18b8d558e3a354e3db874a9aa3031c335823c9a9f126434c4d4d86c20dfa6a5c49709ce112a6a4c4e50692112a64ec3af19391ca602787290f5e1bfa2a9c5550aa611f26a3c6a90d3f19ac365422d8d3e08b4698c47d0aaa34c234fc15f0506198434f40a18a3e02840fd476b8ed632fc0cf47198f561e0c38c4d1b8a7a346a2c4c533070216226a2c5370b8d01ce03984d49a87128c23e43d18aa2166c1e881649a8316540ce4d3f8a3e170269ec47b01e534ee2a6817b1a0d34e603883ed1a6f023c01e847c996f11942338cb6864f183419381e49a6b198c699c4a30b061a6a698c04502c134be037819e9a5b039c05b434787720d1a695c63303f11d7e3bb875e9a5314640fc45af8b1a16ba190c32103c9349e1b380129a4b10f41a24d23801e07e2690c06700f1347e24b847c9a3b14c42c34d1b888e194234fc55508f91a5e34b84670d3d1e3e3d0878e9a33163c2e04d17821a042c009470b8f621c2a68ac7b70f451bbe37780049a27167426a471b8a5a10f41a346fd8dfa1c6a688c4cf0799343e29a814c9a1b14ec0a64d0b808a11f2684c5470b0d341e01f81609a0b14fc0a4479b813a334237dc6fb0f35340e3d787288f2b01a41dc879503291cb6016854102991bce379872c998706946614d01805233fe29f814e99fb01041f88cfb8a9e0dba67cc5910b2613520adc5210026056c29080130cda33de068824099eb07ec00881a099e707ec28f81a099e314fc319814f001607e2677c6330c9133b6342864899bf05c4676814b0a2a145c66f4ced800e00240b0851b033d33ae2ca819e8e7300240a746f78dee1ce2674c1030561339e016854106b53396016854106b9338e29a81488e671ebc3994ce18a76053a66fc16107a300340cf43cb87a212fc1e54cdd994e046266dc07f19b31e64387c7770e1d335e24b8cd589ce1132669c70d0ebb1e843ae4cd18c6607ea667c069035601fa666c02d0a82052a665c59f00ea0682664c53f0c6607ec005814e998f02740fd4cc580de330e2cd819e8f2b16ac39987af0f29172614a81f503ee002c28c814e8b8b171428b85c8812f1edc38e4095812a003404b4a7b8c661932411c82314f610341ff883c904729ec413840310453306133825304d2217a53dc82f1066101c410488992ae096c4444a6994d629a40e08a7a997f01d426a4cbd88c61184036807109a932ee18d8cb98f4e1ea43a74cb789e6142428386c9099e0fca65ac0070a7a0d721fcc62103c90e3627a83f887030e341c0847c939f166c2f449cd939a273c23e4cb38b3a067a658c2b5195f1ab435585208743321c098810700250e6e1d08465073532b62a0814e99571afc37545978b32165c26a4ca9894a03ca653c0ff0202004a2b3c77b0acb1ecc3b7450f8ace143c2b24ca5875e0fea651c4f708fa1ae426a4ca189ee11f436184d4993f1274279841d193a327c25f86c10a19115e22e84570d65327e279841d07f30d8c1fc4c9d86c613cc20e83f499371aa43664c9989e6108c270850c992f1aa464ac63703f517b62cd81a28bd717b428d85ea99271c743db8712992319ac1854c8f8d66323639287830f7d322e0cd819f020616742cf84d48ed70a7403981a0882b0ddc1a18415055f1d6c3d8876a855b0abc26982ac991300240cf4c87819204140984c8584ba0aec18b4c8383d20872640c05b073931fe24982570ced31f616c8c7698f717dc2fa8c4298f313ac24084d909fd243e63c825b0496243a63cc87d048e21c263bc0bf023d31d628b8c738052053a638c09d03f1) (q (ReplayFast.packedGroup 6 0x173c35b43dd9c760f726bac0d91aea03740ff82909d5f02ac756c24b01b53aae6dc87789d53087439e87129d4f106c1fb4ea589b213f2751cd8718f1323664686b69d43151c6cc4e9f88f604c26eec2710d961b3c6ee869d0d4e1a9474ec5470a62148271cc2eb1c713a6e6cc86c89d33167c03a819e8e7f1d0439f8d5918ef1eec63b4d6381f60bb43518d629d2f195433b457b8ae215ec2904e958a6e163c2904ddd8dae3772749c6a905613a4666983429d1f0bec6cc86ca9c9f03ec7274e8d8296001c0b04e8b97d610f45954e898afe1a5a743c5e50bc61482742c53906b538b61b7847c9c2302fc708471f9c5a1c7a741c51d0c910d5e29e83569d031b546ee4e7f8f5639f66c984fe9cf718c43244e798d521b4273bc477073d39d61b183f29b3f1dd43b18d9e9ce7015c0628e609ce30d846c24e6f894e15fc13f869c9c2f1364240840b067e385a70dce1b086939b61ae8539079939ae17f86d09cd31b4c32f869c9ccf197c3644e6583e618e2731c46508f203ca2bcc5790a413986253827f01e5397e2a0835e9cbb1da43bf4e5b85ca03ec7004e5986c610ba641c2e51905395e19e863b1b2939563b487bd0d6d394e2a385e89ca336fc21a4e4f85da37c2726c0cf0cd60c0c11e4e4b899e0f3a724c1590cda155a723c6630d39391624b8645069e3652721c66b06061b4222cc4590ced39062c1857906b5384607d8e1080bf00d402f4e3f860238f635486ca9c33040c3548e189c771da43914065807a019271cc5cf0d6938de13180db1c6b117433b4e3387521482358c0df1af60f5c25a86b09c6312e43594db9812e35ec63bcdb918ed1ea624a87a89c5f0eb42ed83f29c5b159421f4e2b821204c2714c6550d65389e2cb83ef0761378612b8de09c4b0eac1e44e23817a095c06e4e218a6e17023d3c3a909a9034606887a69c3f35640914e1d893e1b7428645678ace10fa70dc5650ef613fa70cc6c907c6135270bc4410aca1dec27e40c98192004a70ac48d0885384e29e835a8ca30e9c1f9464b8ca214643254e118d460b946474e0f874a0f62706c4fd0ace10d2705c0c9014538262a881649c0f165c2f44e058df21bd26f1c66b0d9533de0ab8cf69b3f378c3394d918eea36446cf833d0c76113a6fcc0bb1bf132b60168cac9bc711641be4d9f8ab619ea6c8c7630eea156c1be84590cf136161d283d69acf190421a47158e2a11026aec3bf09a9356e2c1839a8f6f14cc1ab46f18de21c323d9c363072d1ec6011802708951ebe1a98d948f53137c28647a78196004a3d0c3a90b811e563218d5a8f2714ac3ca478989d6367a38ec4eb0e390e8627c83a08f0f03ec6f14777891a36123b3c6d31ab9140e26c8d6689e3107c3b344ed89f236421a3c52b068d04862788120888713ac28143d989da0f6221ac435088510fe21a843e8a0313ac28046b389de1aca092c4f102490476278811c824713c409146b589de1ad2358c4ef0d610f7e27683de87bb13b41ee43d789da0f5a1edc4ed07b51bc63d086f08e071e84381475b8f621d6a22fc7a908bd1dd63d487a68ecb1ecc3b2473b8f661cea3a1c7b70e851d263a487928ec31d243b047058eee1c12289c7af0a251bbe3d786ee8a271e1c28946f58f12144a22fc77508bd001637a80048de31bc40024dc98caa1a8c07d8dc89c0715140aa4ced8a6233b2700c0bf023f13c408f44fd89d613f2224c49709ca112235bc4ef0d6d31fe32b8c7e98fb13c463e4d5f89ee357a6f2c4a71bc9352e21b8d4a8e37008438d4d3584ea34d253dc53f14f537fe2a889ce993713dc64d4ca589ea329231cc4390c71028e21d80a28a1b13cc286444f886e113a225c43708950fd627a83f487ef13d41fb43f389ea0fca1fdc4f507f51b4627b86d08d9313dc36446cd89ee1b32365c4f70d951b3e27b86ce9b8f0bf46e34d7f8cca35fa66fc1af19bd326624e8c98990f13e46434dfd894615f434d413189f204c26fdc103023137e605580da9bef0d9423e4df5801e02da6f9c3a70799357e3348d5e8edf02ac3b74d8d89ea0d8c23e4d7185fa033c11e479f887a286a3c1c4f31b191e0629a85868e2f054c5ad455f89d635c43c0877d0f061ea43d5871704d7124c135804b0abe1e7a27fc4eb09fd37c627880bb023d32e665c83149bdf1d2c18c47638f521d8a6f6cda901ad37ae24880dc9bd31c5c3d4874f062d1e7e3cf80dc9b8b13bc3518dc49bcf19e43d187b58f6e13bc3da86b29b9f093c6e74d639ac611542298c8e9bcb198c13b869c9bc7122c35182ed1ac5378632b86788d3f13e4181869e888310d42204ddf9baa0c723b7c6410edd1e7e22e86788e6b1e7c39a81d49bbb197c34c46f9800a1ddc37c4dab89e236aa6edc0bb01b531de27882f318ed351e27b8d469b3713c41778c768ecf0d8c6cd40df8f6e1d9a06bc0df08aa035a6ecc6951afe35726ebc73d0e95375606d8dd39b4e1d3a224c4370891352621b8d489ba31e143aa831c9b9f0b5c189479d8f3e1e726e6c46908f61a626d9c66b1b66365a3abc2df06351cde3ab87369b4313c46d04dcb85a602ec6b4c3171aaa35a26d9c6a905fe04246d98dc69b930bb4647c4ef191d08ee249823a9b7f36fc33b4d6f89de35ba6e3c4f9019e04240984db5874e135238cc48b1b6908ee06d87190ced08e611c847b0475323e647811e9a8f) (ReplayFast.packedGroup 6 0x3ec621983f29f5f39ec32481f305613eb6673844e904f102c4134fab89363e2a79ccdab0d65371626d87709b5336a43b8490b8576371245dc2d905a6242a02acf3900aa22ea763cec708ba1dba6a9c6550b9e0b7c6a94065875e01940474fa9800e00240474fa7893a10746b54dd79bae08727d2c2bb1b953e8605d865505c23e847cfc0971af63e7a6b9c2e11b4212e46b74c93817a036c6498713097235ec6b94fa184d21d2c7d083168edf13743b74fa3815e02d40094fa184d2124c3d187130cee083c7af4f9f85c23e7671484b91be13096617850b18493e6e04b8d7b024212e4714494f8b4a253a7ccc56b0aea36627cbc64112cd03fe008843b01fd3e56781849b1c263e2a7c9cacb087a2a5a7c8cbe903562dd2051c0c101453e3e08083af00ed3e3623684391f0f07ec11f4bdd97a62f7421e8b1e80ab0b4c7c34053881e100c41d400180a6000402a46758cea114c33d4dbf891e137419f86411b7d3e2e0588cd49f1319ac33281f89d8f124c0558ec69d8b13747624f87859e0b5445a4f6d84f63db20d8c59503610b9e16d82e69c1b13647064de189263782711c4931c450d7629e835c9dff138477f4f1580863c5277bc0251ded3e16037819a9c4b13a47124e81893e3a02278c4f709e10d1e00f83469eeb18d428f851d0bd218dc3684f5b892a3d6a3dcc6a305aa38a2214c4290bd11d1614887470e8a35643dc8f749f071c940904f818db60cea7bfc6690cca36646c586cc9a3f10dc68f4e27886e139c1c1c4d500e2389a1b7c03b07060dba7bec467047d3dee24c8eaa9ef30b1408182f91d253c0e2738f029eef05fc0a54f7581f63dce1768f718d663dbe22e811e9edb07742bf818a854b0a9426a4b3181562cc27b2c66b1ec93c0e24d8f029ed712647b4c4e708953d9e24c844a9ecb031c23e4eb39d66047a7b1c0cf048106c60d885c29ec3053c0eb814c9ebf09a47514f5d8da6399a2dfcf130b7e164436447b3883e1eca7adc4df08950d76223835c8af315bc2bc4dab895a12e46d54e8d8e4e1f0435a454d8a9a05c429a8e8c9eab066c0ce80091ea918e631c85209eb300e402e4d538636354c35b4f578f120c6a7aac51702953d4e6e88c789ea303ec6f84f4f8afe1ba27a6c4051e113d2e29a8187004a052a497c92f11813d2617689049e8f15440af4f45807e05727a1c58b0b553d062a685209e7f00e40b04f3d8072057279dc54d02c1384632d8e108c8f1a143234f3985c20b6c16a88ae9e6f13646b142e785e60b9c45b4f35861608f2497c2e5125d3cce0bc80391e6315440b04f2f80660552796c4f509ee17aa795c5430ac13ca62da85209e4f01bc2f64f2581e60502752c4811d49361e6c381229e471544683421b894e1a7210cc21b08ba0862790c01f0686334c03d4f1f8b2a06c46974f1d809e3c6e3b087069e33175c35a4f1786c210141ec43db8ba210241ed4f1588f61b243658551046a0592789c58f0b7d177e2ef836907e53c4627283a7083616dc787c353078d3c3629785370d293c2e244840509f93c2624484428d6312241b084050bae110c35887789c731a8c71c4f0789d204626cfc48f0ab6367a782c0270a660e3c1ad486f849a098c4374f038162112a780c5e1085618aa093c12700da023a706c4811c193ace2408eb29dff10642864efd886a0a1a77dcbbd179e08040ff8c031a022caa77cc59b03393bde0bf81469deb14ec6394ef38a7605223e4c7cf081e1f22778c3db095613f2777c6cd0d9e19a46cc4eed89b613f2775c08d0116004a767c029089d3b26014802d08953af628b85e89d57139c6ca4e1b9d5613fa6a4c4970892352431d80a51c353a8e24980da9c37195c75e49218a6e192243ac6490a7a112a421c4310f5a10ba1d0cc87108604c41d084d106d60fd2421c479019a0fd41d780128f5b125c6a447a59b7a1b3a3b8c48d09fd1c6628c81f68dfb11a423c839c8a973a8c700443590861eb413c813f0a96211438c864109b202ac21a85650f4a1dc437e8e368e331c64421827904da04d4439887907ba217238cc3370646211413c88430f5a09b412287190ca638f443a484384f6210c13d827912421f42705c4d91c35248613d87ad09b2120413682450156248405e8ec88f5b04fc13d87ad134104160828e0a8f5b04fc13c87cd027e1eb409a88d88f5b04fc13682791326091448d80ab017619042a580db0dfa1eb432b8ece9dd315840278ee78e0a1e42772c3eb085d3b8e1d283da9dc3178444b4c838c7608ea1eecc8307ba396a6cecd9d0e25032606680c89dbf0ffc6204edd80920e626dfcdbf087d320e05f8c8281ff03fc76dc3b109a90f766ac8740824b0f740924c93817e324c7004ed997ba2b2c0d38b7e9beb001c6fa4ed78012004405b454b8916152a76ac0bb192637c244cc4ad09fd152e242849311310e4626e8434870b0e441c2847c8a93152c2a4847c9da7136421a4ed18902121c24188869d9f19dc63f848511313b360f488008f6b1ed427e4ecb817a036a764c0db1b5213fa763c64109ba3942762c33f088121d632a865710e93b0e32a865712393b061588cb305593afe0cc85209d7b02f411d4ebb8c82226a75cc2d9017e3ade3c483169d6b040c749435186a202d46a547b58f6a1de2759cd871d49323617a85cf191a37c2758c1f30c9d36b61388dac9c77))) (q (ReplayFast.packedGroup 6 0x195417a8f389dc710040448ee2928719ac17f8d8b1cf124de28d85c0926724cc2088405128524ce4998409126d2dbe55e81ab16dd406e1a483c8a03318743764fe792723f9c49f5017908a20ac19f8836a02b22647144e6d9cda0f226c8c4111b21404e01f808e8e4b1c9408f4ea99d52178421084bf09820fcc23b86c89ce30ffc738501185ba02247c14f9f89160b8432a80bb1f3e36ac803c779200e323a807c3491e05403615d894aa01311ac26a436786921eb471283669b9709a46e54fa3820613521b3c35106ce3e8a3a0c657017e08743a08d931ab2402263ec4af18f9402e63f87a30f56025c6c9900998fa401e25784fea00b0b2c801c5bb07993fd66a38ff50dd91f1e3e384070f950f9e1f3847ca0030b4c6424e0f8802383a7ffc48b04a63ae27fec5e11fe53d261798f488ff309343fc467b909604f433d4ffb89ce02c408c4ff98cda37da7fbc7b101e53fd6373860b1fe719ac17f8e789b7f195c1298dbe9fe3031c13980f29fdf0c143654feb818e016c1398ca89f1719044c9486f89363e2c31d880384ba03ec16982bb100611546d0480385a603ec12e82bb190a3684401874e8cf73f6433d886e921709744854e35893a1074286467b8cf61f4a2aec55d0ce932ee65d86769aab1aa47da82b3184b167c1d84b0b9aaa048a47fccaf09a9200e3ba8e348ff71dd43a8c25d0ced19ee7f7881d1fe219ec33787fb050a1fec3a884e31a2a09a408180bb05ba0c6c3a78da71ebe02943ff82690766200c2e281e317911fee17f875109c63454134810301760b7418d874f1b4e3d7c05287fb0fff0b1c08c47fb876617143ff81e317c91d462718d15109d19ee40e82691fde040c05d84e30cde19ec3a882850ff60b1c16e831b0e9e369c7af80a502311fee2f88269076617144018c25081a2c2c3fd480384d2169458588fe8ea319ec7f78ff10d522074134866b05fe1b442e582dd06361d443ce8feb10551ffe2d287f48cf73fc440e866f1fe60a14401826909c6046c36c8ea90ffe022433d480384d22c2c4014da3892a368a3ffc26909c63aa458587fe9fe73fbc7f88d470db2213a7f8c81d1f42215218ec2c10639395e16e831a960719546b9467b812a2c0a1bec7750ec619ec72b837c9fdf20747f4cfdb101d3f9e19f89449fb709a47d24fad84d2124c32a82e11fb53aa636c85e1084232dc2864ea38cd61b2268ac6d91b6d32fe65f8c8a98ff195c1298676961f13047f4486f90de227a585c2d901763fb463f831690df2c2c4378b0f1fcd31fe32b80bb18fe083c1028ea91d4531fe32b80bb18fe34547d64b0f82062c3c76380bb05ba264c48d84e70cae3fb418b82b9023202947f78ea296172c2c44f4f9d84ba354a585cb0f1f423f647f3866f16161bb46a389a496172c3c7f38fa11d8e040c16e8993134a13dc17f866b1a8e1aa473c85ff0c1617844c780891615389e04b8d7b1f392c3e7ec896a96170ecc7138b0f16160edc54a4fef9b3a3eb27f6c65709261d2c3a7873d0eea369c10e8c7f040e036a7f5c55b081a17ea080c5ed1fa6040426a4fe79fb23f9a7f4c4d302313f9e7f48fe69d071454741436781a20d9a7f4c25d04c621ea7f3c89f12963e944b54fe58c82265a728c16506d215441fd4485890a394268ac2031a293f8e01a808e9cbf00b472f4fe18c021b227efc02902993f7639f82f304393f6e33b87a3012e35ec7188df09fb304fc4254fd782ba057c02185529fab12546d18e131eb53f4e03a81a286cf0d9c68f4fd183e2056a7e7c2c90b893f361018c069f972efc1018bae9f9315046394fc782061aa41594fbf805202da7d7c46708d208f20abc46908ce055c11f4fad817608ea7a8c5170a3e1922776c03500b9378e17d8de29cb706ec2e240cb8472090406581fa9c9f14740b04e23846608c423e4de18cd61b3a6cdc46309a9352e3198fba92eb1214247897499af10047764c9385e6324a1a7c34f10961f4c24580a51b8a1df46d38fb698ef065c15943df88b60f7a43ac53f02991e1e2738cd71f591c863908c768ee7139c26a434f869e212a275c4e706e721d466a415782ae004a1a7c7e3069e213c3e98787091637143be8da71c461dd46f08657017e1de404b84eb10560dcc3b984b31b351e1e6e2877d0eea31fc31d82130cde335c77e848b04ae37143be8da71bb61dd463f8779012e396c26d8e1b0f0e0b146a547878f0e1b6c1078c1a9bf7102c3e3476f85f2326a1a7c7e3069e1f4a2afc48b09b63efa1a7c84f100e37143bc8097069e098c3b7855f1bf62154727880e9bf7139c6fd455f9b8a1de404b84db07660bec36d866b1f8a1b3c2f0842b1ea2102c2af8c2704da1fc27a8c93905d23d426fdc2c51bf50d3e1a787e29d1f17bc3144d4b9d8e25123c3cec713350d3e26d866f100e3f1c66b8d4b069e3ebc7e4866f10f219243c38e8f114d3f2631d848b0cde37143be877504c619dc32a864910aa3a3e333851d0db63a3a7d7c2c502060bdc7d74fc78fa61dbe05d82630ede21127e2c6db1a8d3e0617d8f808b6716cc2904f019e0218927e1c2f91c793f0636d82f906753efe32085669c6f122c27f877d0eea369c71b4e59873a39641cd4fbd807201822b3c40b067e159c27e4fbb8a7e19227dcc3f707f60d8c2194fb784c6376a7dac4f70d5232fc1594fb3866e351a763c2631d8d) (q (ReplayFast.packedGroup 6 0x14f41e345db8d5a176c3a8476b8176048a3a8c4f5074e106c8048650869f016c1a7472584c6093443445d59b02110a2afc48b0f450e46230839088c736ac05d848b0caa389c803439188c632fa042c0850baa38121a7c4a50dfa03ca08fc11f0916157c052834f1d4e0e44058882d0ef6159480087fa8723122c1c884ff09b6224412e899a872340043a8434f8abe029408f834f091619bc27d83910e4a02c407388ff105a1de43bd80df0aca1dac3548d471cd61bb42e585e11ace260c771898c8ed719bc27d86e70ed520b627f8c7909b6260a3b5c66f0c96097461887418c822112392c48b0cde13ec3a08725112221cc26d84ff0ef21e1406f87550ed6229c354866b05fe1b446a385cb0dda3b8c770476b84ba0b8418d472589161c921c8c0a509161dac4af877b0efa15946d38b1110fe02c4416839112cd2c462458fb693373e9449f497f8eaa395a4b1c2dd0245250e2348242920b2c3c7e048fd85d224122afc11f069e122c27d811b0282207441b82dd09b613fc3c2875504ce1fc4800825d0e82203c18b880702060ae47f58ffb1056157c422426784ce0c6a437cd77130520b631d8fab1f2d1dde12982d906351dae27f84db12bd1d4624588790e4b09a416e8da88ce702ec392455d875601da08fcea7023e046c27d834f0282400463c886f1089047e08d84fb069e050408f8963091619bc339880f1a8e1bb422183fd0cd613ec0818d4705fe39e42ff83cb0aba044c68d87770ea11576274844307fa351c33582ff1cf217fc1e684c90bb21aa408184f702321ffc3b582b703e6157433b47fb9ace2512339c7850eaa19cc75347b98b760f341e583a91fa606fc0ec872c8eef16ec33586a91fea39941e5854112851d4633584f709d2351c17f86a91fea39e415985ff197e13241e6467384ba395a2aec49b09d50dfe0d38b80823f047c6da8ea712c60d3c33784fb0dce19cc1bf87510efa1dd4325899b135609743208c310aba09cc47e455d84ce15721bfc4e90caa0b8433b87791af63e6c71487b90d6e020c35085cb0eee3f942e6837f09ea0e9c1fd846b09aa040c32089448eef122c32a8b110ced1d4663c899a8ce73a9c08f88550ce619de63c88448ce70b8424586550ef21df46bd8f9b0eea1adc04185cb0eee1d44044837f8c82263208fcdb51d4e047c7d5863b201e122c1bf86730cee40544d54677a01e3eac31d8f03067a0dfc3be89ab0822367a339d00f1f5618ec416837f89160dfc4159015109d0dfe245865505c21de43be8d7b0eea1adc339837f0ab6213a1bfc5cf12fd047e6da8ea712c62154781833d1f5618ec058849b018e122c32a82e11f8a047c27f84ad0d661fec3dd411f891619543bc877d012e35ec7cd87750ec638a435b80830cee12e42e58245023e1ddc079845b00920dfc20288409f8b403c4154fc3879e0f2c1d384309f8318547f04f5f857e24b202bc0571fe13bf60f880a29d4f0d3c40e4db5869e13ec08d81409a93098c6a44d6789b2359a3ffc1030ffd364605d8f5e887f136421f4c83874e40241fd4b118ff61df24b1c34f103a23fe3a088068d630ae408c46af92b21dbc1eec40512c50e8e04487ca869f04ec3e983a302760f7427d811b0be20d3c41b43dd87460f74357810309d202ec32a8d910ede21041318c830d6220aa3bbc3a71d4d1abe05d86af0eed1dbe21b84f5074e106c2ef88fe889713d46da435586aa112a1eec85516220e8c09d86db0cde0f7408182c50d520be47e1876f1d6a0acc23386650bb207e4638801109d6067c77e81db1f810f761ee880696230e8c36d8fc50cd60bec36785e1101e046c04a82e916223ce6044884087470e8c4274dc9874e105c77843a38746323609d87d287470e8c42a865509163ce4646900b0f7d320e3d68449014a320a6c8ce3710891dde4078dc910a911662b0834307af1d6c3c643a38eee0b1417c8eb503ce04ec3e9884f01760e8c403865704ae116441b83d72051116609d87d304ae195c05d848b206a0f5e3bc873d05de08721d1c13b0fa6040c16286a905f20acc27b8d471cd60cdc19c85cb0b36098c71b8845086e139c7da84d5074620dc1d8840f07c62f121d1c3a31c6e21142738263091640d41d387790efa210406f87751b2210241eb863b08b11dde09d87d3109e40cc407883709b6103c3bb5033901e122c81990349b23369c24582631c6e376c42280a508923644415503598f2110c80a884507fa10244158841074e3bc2819c0fb0ef2025c1748df0a05b0e9c20b8e749e23133c1e6842509a6133c816811891ff3c4447f4db18a4232bc6d85031895e13f280dc66b05f61b3a778c4e92035395639180970ed21de477843dd87ba203a6c2c5cd1caa36127bfcf7f0d951cde39b87849c6f136405586411c6d0986131826110c140be0a3872d1d9d39ae3358e6aa05b0f3c1aec02b06b940ae80f8316a053371433d50158822110a3d5c2c11ad91e8e3d190150f55409e3bc8f089b533b546ed84af1b5139fe06383089c27112c709844c9bcf39f43a946798caa379c33c84ad1cfd379e32a8de6a04b00a40a3501f8916407a811c0bf05b2048a810cd8118f1407e3a58753202b35ec6c9901491770b8445d500b895e39f2800c7850eaa40023a0c25d09160b6475c900b040a1d0280ec02910e937fe33582ff1cf2090c6ff82b69e73) (ReplayFast.packedGroup 6 0xb7c71d4cf385ae0c6a65ac66b0da12c4635486c89207089448149918016002414c81b319e5260600b8525077225d61bc834292470a842f64911836a3382481c17302b923fe32f86d31cdd22ee12d83168f5f165469747ab81f60b4c090445785c2115a189c24706251e762bb856d1b31115e6bd809708ad1dfe091812108aa40c23b1c64509321eba39ac25b1f49015645d80548d5f042c77e443f890210fa2fdc6671cc9176e24589748b3f120c76245398b3e3f4a20ac4f51c310f5600d841486a30da41fd40d986920d443d684971c4a02940578d271dba03621b7c6330c9d056e07d8d7b012e1a8c7b94125817e176a08ec15b0276040c274811f06de1aa41ea88510cbe207408e83a7089610dc4228c790f0a1d5409285e30bca0b7472b8319124614e4052820b07fa3832092c6a9089610dc42284d91cd61abc05f8806823b213c32f84a709d2040c27b86a91082102409285cb0e6a1dfc08e879d100e17ec06382ff04ee37fc2ac82410d3615443ca8ebd1d611cd663c8f091f8a211208ec0bf023a1de2092c4090d5239ac73c8807059a02fc47f811d011217442288779024a12bc28046af8d5213dc73c82cd089611ac641865101060ff46c3850087ab0dbc354815b020613a408f83d310a2197c3698e671cde1b2c6a385cb059a201c42087f1017e054c04481230e6a1c8a1e9c5e10ea10dbe0ad813b023e1abc42a84fb0dd2040c27483d310a2129c40e83d5018e198c13b8de50d3214c41b78eb10c9e08fc28e84390a3e1aac3d585e7089630042e7899086df031c08184e9086e3c0c0588e5501e6078c50f847d0a920dbc657844a87ab240c058900f1caa201c3fa891110550f4e27d86e902360f4c42884a70ec6031c33182771bca1a6429883d51d6208fc2f587ab1802173442747ab82f607921eac3d30dd202c44218e55012a17ac0f18aff18020f545f94763903a213c58888068d5f215408f885102b6129c3b1813b020613a43d586af018e198c13b8de51cde1a646be85690ae63ac411f8161001a00e40228cb5195e03cc08982b50c9e10e428f847d033e13142dd83ce8ec7056c09d84fb0dce1eac3b1885492e715cc34d476382b604ec357867702b604ec35782770cc6129c3bd87850aca1d543b182e1108a120426c8e0b12473954491476382b604ec40e46af84ee031c253810309d23c0c058900f067a3954079876f009221043578f4d10551abe3be87850ec61d5435782e11247346c3fa46af92b21abc2448d4c8f571eac481885488af048409184b908ad240e6dc87790ced1eae08184e90162403c72a89030f561dbc420490392e6260448189231223091c16084891d711eae4888db90ef23a9c25688070fea091c3d54ea79e1620aa6dccdb9100d244648889590d5e36e48134e0b814a382c220863b067a1a6c30d8611079539762dd84250799395608182c71e0d389e17a82ef122536b61b283969b3f3dd4638415b82b6047c27d811b028235844284b0b817e022458583169b1315fc34e4d67812e35ec35a86b709723dba68dc2c10631263629f864e8f130b843a587530f1235ec6c987a19132115a2dbc2471ad90f6e68681be878f198434e415b82b61f4a0ebc11f1149066608f897082b721544c683c702b6387c0eb87a3023613ec0a08113014a123433b877b0efa15946d38ddb048a06644228ed30c761a5c403853505ee00a47b0833a8333123405286770efa369c6ed82450f46046c27d81410226040c2748329100e198c0cc84cf07b600a40da80b703e20ab20ebc7a3023613ec0a080a5091a19dc3bd877d0aca369c6ed824503ae2114769863b0d2e0ea629a8c7283af091408984e90652075c26788070cc63bd41ed41d7820606661588197813a3efa0adc11b09f60504052848d017613a405a80af02b6387c24c819701b6369c3be844307fa367c7788e45069211241d583a90c861484693856d072d065e70f8113048a097c0cb8d1b05ee0cec0eb87f0832f126405a87a30226040c274832903323dec1a988070cc6065c6b3814c832f39940cb4199891a111c3228643032e1a8426783c907fa110c3bc8d7b1b12213a0cbc2b1056631c40cb81991fa1056e3d1811b09f60504052848d017613a470f815b01b6369c3be844307fa367c72283491de21e841e5415b848a056c68084991b5a201a0adc0b5022613a4194815b099e1ab42db8e2682b702bc05a810309d20ac4159815b1c4f3dec1a9814e82b710dc22386450c8634ac0ad84c5079e16542e0415b89aa0eac1d4815a8b6f111c2db4e1f823e21426dac295048136ae29b864e9b3f20ac208884e87b73b5c1e7802b016e03440f8823c823b037c04b8089023a12dc1ed4d678d561ab42bc8caf0cc21a6a4c6c4e90206046c27d8141058a04621e3c10309d2047c27d811b028221444c688411a361b7c13883c6931b02ec42a82f51b56263268dc807191f1e8c42a4c7d887610e40fc453989ee0f341e485391b612c4632d82e10b9a102435b87bf1b26356463e850093371b4c6a349638112258a4c6cf190f7e022470f47718e26369c04b877d0ee10f6672e83d891ff102404485d11caa048a416c4d913311fee6c98d590ee31dc42578df08f47123405d82f30cb6386c6d584af191d176e32d8c8e8b6f38841e743c789ea0e9c20d85df0bb636c42b985b70d2e)))) (q (q (ReplayFast.packedGroup 6 0x3552080c59b020136a62608f10849b09347f647cf891a36a23e3c7c70f9d3b8e05f8ee2821b04347da4f8d88de3e323c9c58d0f254056244901484c309741304f4985c23d22846d08d0c9d17ee35585faa0e303540284e8b89d2139c1af44a18942129c376435589ca0d526fdce8b18052a7e28b9070907b100441e47c98f921f3254dcdfb0f992a6654d8a9f04022a62083c1070bd942ee04482dd024139c62448e7101be42ea862c65f0da62c427b3c4e51ecd430e32f86d31c7d43060498dc69d5709a418d4497892e3aaa3d0c2d50f4142fe0678ef09e170c0c78550bd86061a7c0678f088acf12042b350bb8ef2335a2a5c54b108942e632f8fee8f07127c36e8782a16f096c4744e0d830e383285ac4cb098e11f2859c2d112990ab616282aca16306e468250af88e611b408b811119f116ce2dc85b28dd7198c33586ea8043149c1bc8020a15b127c36a8694a15714fc1b750a9825a3f8a853c1af1eed42960c188749d5b02f475650a390ea1a5238cc719029942861288cf28f43123418b874b0e9e1d4c6bd8da71b261e8406d509fa0660ad284ec2531fd9362633182751b11426e331857f213309d434e508b84d2354a17dc2fb0cd609c436b908b0d953aa636c8ea89aef199c0f9823c8e7f3edc6bb421f817e1cfc10f5097817a123422185d50ef21df439e8da7043a080c7654d89893e1b746c45095893233526e0cdc10d6937e612d8df89bc30c0c6f04f159d9233fa705cf151a17342c705509380e23f8a74ac6610cba18ac74a8628a1231264723508f8cca07da4bac01b12e9423624c869ca117197c251879d0d393a8632f822d1d421b2a7cdc65f1f36086a6f5c04b1bd542261128f468047008c05b402b80560d623b7c4e50edd421e20f8e74a05f34148175085814a3b2a3b6c0ab0ed9420e14a81f68b87163c30185c280db04bc03683f70129420624d8d94a0ff18843764d25834a051a010c0211a4941f60d28caca0f700cc2a2816d02a937662728dd881c70694012814680bb069477b4037806e038c02e4daf82f636ba83cc7610e0e014283bc0510e021c1c3ad8749068616942b04f77804a3dda742c0271d0941d628f85370596193c273810319f141ce00b83b512e941c628f864e9dcf158c7738050a0df14fc0d28499029e139c764506d9ea2171a835c17d0d2d41a61da8820a0cf14ec6398786a0cb0f5c28750638a3e171a222cc7319fe193c70c84451d913fb605e8fec9f6f0b846b34f179f2a0d62767c2e11f6d1db63b6859e9bb300b476747bd819211f23dac0b1093603ca32ac65f1bb112d6253865f0da63e6c34a44ab891610142558f1701be1da43bc87bd09fa12b471444ab8916195425a84ab0f69346e32a8d1a8edb1db406f8e70a0c3197c71e505f8212135282ecdd301ad22b62c188aca043197c6994fbf85ea048276ac5490b0d367e6cf8f0691d3408415d8fbe8b3302ac76a43b18b320ec2456c4a3073d17ae1f585ea915322a417482eb115922a645482f511d125d62948974a0b704243548301056541662e78fb79f6e395a82bc11f0cf541567cd8622a0a7312c5cb81c516b5320e27a84e91905121612e86550c8212127a7cd4f1e9e1a6a828c66304ee129c6f286990a620dba827cc7d18e218dc26a4ded9bda13fa826c6bd09a9412e1d58092a09310e40fd50478fb219ec409504580e2024a821c8df0c822352820c1451b3122be16e82d705a222ba669ccd300fd40fe1bc8f209ecb13dc7b2503d87723c8249bc515126d1d063a0885092e33e5c4b8503b818e030c18250398b2e0f8c1d850378c42078a81ac42103c53a367468122a067040c1538cbea06312447655029a03e0c626a1cd471b0e3be436445858b0e16143318d42a04f18247cd4d178302338a63bc0131a2e31da807c6071f35402e0968094a01300642938379087a0d14803c3d70ac5400e07880e108f94006081829f197d3d360be8f4c9faf06e477b422b84563f5a7fdc29903f53fe6138866304793f86063823c9fbb0bd42314fd3881e14023a2c6a301f60bb43a24fd19bce0c6273ec4531cf922ee24684ff0f0a1d5445d4fbf85aa0c5a6e8c25b0cef374433b4fb79ace1d2a7d2c7a70a412c2e16b8b0a9f371d9c3528f5c9eeb0b4418c4f7384fe34ca6b4c2bb1ad13dbe0a28cb08f131d2c3c4871d1af638c62298e309d3f02f412b80da9adb09446b645d584b612342ea83169c033a7c3684def85c2359c6f74d57848e355c70047b18f62384a116c65f0d9d08ae115822c9ec3031c2528ff89e9b06e40a4419580d216340ca4f1b801a002402e4f198bea3d0a785c0cf196a3c2626981309d9709447654efd8bc236f474d4ef181fa04c2771c65b1fb9396672c84329d9b3b344054ee195120de461e467d8946127c21946498a6219f43244edd875a0fea6c2c00f0022024a201c4031b093b4e396814d0a6a0e72000c52906f2000478d83429a1b34340df81469d8b18cc0fb4ebd89d20e9c20d90029d7300c4758c017009d3a9e292854506f617e42b04e6b80de068a0d0c59d0341377617d866b0dae12646ee4e65893e138c2864e3b8b2a164415943f787e60fdc1b5808e9c4b129c34c4e198c9e3d9c3244e0d804a343a705c5531c5937fe1978689051536e6187825d121d087e32d821e9b0f16740ce4d4d886e349e21c864e9a37) (q (ReplayFast.packedGroup 6 0x135415182970bc6050421081e303ca39247b74727844e08a485a45e389ce031c058849b216a08a4867441d825a0c94186800100ca020c20e85050282379440d88451092214c63c84570ef110760968325061a402c0008dc300ca3ea420e85e30842106c20f861902820d646f285b3014a044c073864b0e4e255c41a88f104b230bc1dc8c2091e323dc47c8e1711e1255e0ec817118ea34bc41a895707722e7c5b181c518b5255e5d48c6b038a2da22d9c12d064a0c34805800108420504063830b07ca13d443781df04e616cc0bf8ff08b67040c2d9486f825a0c943ff830a8b67118423385b309a9178e09683250616078c2f187c18ffe188e09690cd1f5202da2f1c12d064a0c2c186800100ca04f46f285e3086604744d045e3864a079480583e9025a370c032902d00b6129472f839c883b04b4192830d2016000403285e3083a1f040a045e3825a0c94186800100ca402c2f1862303ca1f040a0887d0a0e0a9c84c47c19bca206a311c421083605046f2896512ae25744b8856712d1178e0968325061600048668fa92016034c0a0842103c602dc3ff4001864a000440e4157823e22fa077ce751ad60ebc7f14001864a000480586230bbe0eb46de81572016000431185df00ca03bc1d685e31b79188e1928065000203bc80586c9099e0fcc1b48d9902ae178e29d862282af078c0a281e481df00040328325201604b42f086c703ca055c0a083ef01de09fc10d43ef894a016c6b540ef825a0c940ab8141201600042f081e307e23ea407784371f2a02c424d8e551eca0c12077d00b07de04b47d48485000203bc192900b0bc2078c163812d02ae05040f286c70bc617941f883ef00ca3ea427a8f1710de12f4801864b18c6192c3e087411c520dd463348c583f20ad2437c103028a36c2077c12d20160fbc7d480ef090b13a473640efa01613d40968fa907de000436283250bc207940ab8141060a09cc1f880651e2e03bc0b88f8c81df050424284d5022e03ba242c141022203be077864b18c503be3e0886f149e2bb47b280ef090921be1bd837514922a340778f648f8312744bb897d023e231224ec821081e20920abc325201600042f081e502ce078c36283ef025a01948668fa909ea1ea409e84e31cca02dc2868cbd08c212747f1901309aa04440818e6d060a0d640be815714f606ec3e08c631c521c9c12e848506ea22223e0cc2f184e30ac6108b5718622ccc2fc85451fca402454245df88ee1b1c1f94001825a0c94185830d210e00040a087a909c614342348467020643347d480b70b6632f4809823f052a04622d9cfa905460a5c11f9083202512165488c5518be08ce1bb9068800304b4192830d018e01946f280d3210e0c2c7d4900b09ea040c24282a1052a07cc15182331f7e1ed4437811501d235ac8698e23099200047368f1680030a342d9816714f638a452789bd0f8200022d9c9d70992077c0f285f10bbe16cc5298e290f262812869c4f508d60fb426a4e6389ea388c26483f290df04b4192830d018e421c805830b00ca3794242829504663efc3da81031f520b347318ca9023204f425f84e907e63c5c32585cb1c521f0441c87dd1ace21bc4c24fbf9f5200d407780e519ba12f46c6817f00c1121609683250616040c18680c7210e402c27a8f7d1f6a12147df8fe301ca01c43ff84d503be11b40bc823e9f7f040c06384f501e6044c15a806f202608fc23681af19151216096832506160c348438fb51efa031c0328de51f52402c16680830d42133c14b90cf014a02c40728d6b1cda192c78b8e290f821212714c64b0e8231723e0c727076a318a393cae115ca082c57944859072121439387c11c52261a631cc271882082c63144858fba3efc2578987090a260a868cb93184230bc3c98ae0a19f3ea407990831fc53ed67be80c7025a3ea423380e9047e404c65e829721053df608180c7025a130408b8115056a01bc7da90131efa03ca843c12d064a0c34185900b09ea088411490870282040c13980e703be0b1c3ff84bd0982400c15a804100de023a856c17d03c9421e192813d1cca421a135c7751b4e09aa843c17d051516861828ea30615019680590ad0c3e184c03283a709d20f32032c12d20160c94856861f0c3a182430985a11f5213d421b87a902823e547d584a5210e192403245a18b423ea468745a18afe15ac2ba864b0b420c141858f991d4516862d083f7075a433a2d0c06f00e232bc2d090cf9dfa14842fd830ca19b003c008808ea19732841d7808ea1932c6453980d51725431e096832519220c2c182900b09ea12fc26484cf09a20ebc1f683ef1d46023c01e8ca108fa12840a050ad864a06040f2504f9f1a135265bc10f022a13d48274ca1807a010465b8ca0a153133425e8118a14b3f0c2194ca189ea11f435f8ca107ca1432841c00d19b9324664883049e27138478942a78cc6197c18642a5854e0a927c9cf9315853a4e0848e92a0b3215440e87e31fdb0b8482c4e1d8842138c70e434586f20d123c4c60f1dc919e617087888003006c000448b891619e27aac1b31ea93a7e2498e9e9f6b01bc8544d438cd6350a2b3c4db0acd3e3621d8f8c8f2706ac3c94f118cbe42b2612c2212105192631786488ec70094852407580ea30922e9c4e50ec5123e683851b1a5d02162e9808486fb123c1be4d55897e) (ReplayFast.packedGroup 6 0x3c7c7e1405f869e000480584f5064a04b402f830d060a1afc36086bd0206434c05c814101a2212436984a708660fcc26483af1a6d03460968325069e017c1868305020602e4241866f1062106c82b88b311a236fc45e40b9a016000435e90d30d8204b428583f30992432a02fc359098602e409e80010a12142c1a7812d1f520c948058ce70546183402f84cf0d560a5c1fb8fbb2106365476b405f898600048058325025a3ea4866834f06b2142409e80b90546183430b85f119ce017c285810305fe0a3427a82cd0106434c20f8e2f07e6398c26483af01a211f4329866d0cce3eec2908d950a4602dc3ff8e99056a0ae41ea897106321d2c04b8d7b09421acc25c812120851286422864113590f56250850707aa2d9c0e28ba687ab0f545ce81c516c1141e55581c5156d0f561dc879314e20f545d044a198b22eac578879318d10a8e17f86e4817304b47d4813d00021424285810305fe0194192900b059a020c36e82a703c6079416382750d360a8c05c8479046203440378071056a0fcc35085cb0942141c35a881e8a0f1efc6ac81230fb11286250884f04b64162250c85d1d1a229a151c32503ca040c17f834f201613d415190d3094211f46a685150a2e179a151c2a302e208fa261c35902060bfc1a7800100ca04b47d4832502823e5406386e90dce188430682a7094e09dc34d84a10d562632250d00b025a434c20f8e63047d106e20d897889130edc5224359825a0c94185848306b2212a241c0010d7a1b041a7812d1f52402c27a8325086e3e540a08fd5021e432c2cf4359800204b4192830b0d820d3c8668fa92016142c09e8359016e420c08c84d107ed0d66000850b025a0c9418586d90d7a1b041a7900b0222431c1ac441f807e404c093807106b3434c1f9434f8002019409683250106135c27184e9022a139c0a0834f06b2079437586e90dda12847f5827305fe1a6c31d841f1296264c46c896b130a25ec24187ab067e1c7a20fc84518f21dec2b29017087d0d661a7812d064a138c0a084e7097e0004032900b0c4218341f98e7508ca11dc1ac86d304ee1a6c18590ab1ef90d661ac85068837415c461435989ce13a41ac841b106a047c3ee441b908a1d042b3435989d212221a7c12d064a138c0a084e709d2045c26b84c3098212fc0008065219a3ea48058083061a0c1435f86c1069e0fcc1fb8e7508ca0da4020806f06b2059415a841f218a141c20d84899052208482b87da8837122427f8779012e211420d833f08162d7c62881c51731141e27184e90a0b20c43ef90571091107e0f286ed04fe34ac34d441b8fba1ff48118812869f045427484e3097a13d41f4862107f2400c21986ed069e34cc29e8e8a800304b4866900b09ea0c940008dc307ca141c18683050d522c4423686650836049c04784d500de045c462441b825a0c94283830d0002370c1828b1108da11ec23386a90836402c1f283fd09ea0b3401a85050282040c2cf84d509ae13a408a80f3048a42b420f85db0b42047c27e8dbb117d1686418905711b1141609683250a0e0c340008dc3060a2c44236900b0a0a040c65045078bc6402c27a800107ca141c282812d064a370c2d0842103c6040c2d9813d058e188c08c45b3886e3e8a283c12d064a00046e185e30b42402c1f284f50206141c2cfc4370ee5141e096841b0b66167c28345b3825a0c940a080011b86178c751900b07d213d4114827301ce0c8480184bd0b65141e192812d083600046e185e302821684081866f20160f9427a86c31efa08bc32585068d8713543258a568a0f04b419280011b86178c2d081030282402c1f284f514ae13547be82a10a0d178e20d900b00020f941f4812d1b8613d419284c109961b0c0ef81e5084205040638727054a0bfc43780e701ca03a485a82370bc51c9e09683252016000436181e5084205047d481df099613041f48dc300ca13d41858c911eca1a9c352900301d21c9c77e8557202606e484147278282031c86685151a0e3e1a361c12d219a05f40b886c308ce11a411f82a319291b0e032812d0002370c80583e91c92132c19286c306163d946cc8141028a40d2361c17102fa05fc032812d0002370c80583e91c92132c260841b07ca13d419282a5195e05140f184210282031c2f1c66f02821ed432585070b3f19bc7c5811f2085141e6378bad083b07145b5441ba01600041f4812d1b860ff403283250106106c28386c916220c1420e842103c607947249040883b132c0a08de51eca126c46f881b109210743bc80970f562032283c41b201600041f2812d07fa13d4192808308da0a9c648866b0d86040c26a850509ce1f8440d8849083a1de404b902310091076752899888370c94096841d08360a9c3f0441b825a0c941858103201600041f284f50a0e106c0a0842109c6078c26a84370f81106e283841d025a0c94186830b201600041f283e91b86019427a813d1bca031c46b88e10bc611f425e843714aa234c2e78c7911b61dec20d841f0b66159446688c7014a167a2f1c12d027a235c081900b09ea1184252849b09aa231c46984e9119a410c2b34507883a04b4192830d0616402c00083e900ca13d426582a30a0e031c8018fb52169141e18681410a0e1c9c34e87e0883b04b4192830b02060c34805800107ca0fa46e1806509ea107421b84e7054a))) (q (ReplayFast.packedGroup 6 0x37b2406c261121d1ff60d58bb7040e2ff23eec72716251f6e01985451dd10dfe5ef837f15991f065e98ac3034e2dd23dfcbbf157a06b45e447a59912052a3c5c00910e9157e2af8e968ee7296c552816d158d08263b9820916391dce7e582098ee608240ff8bb08ee72c7c0fe8b1a8ea300947a58cff0d2d1ce658d8b2904022c72397c02502ea051a393ca9703562c920cec19d0336145c39c470b8e1626440a7471f9e2a365238ec71f02ee08e4664871c8e3f198c34b869d199211a47fc471d8cc63734120470b8a2e146467a417782ee338a380c10305651bfe6b184d9108904e601a8095012604e478d46eb8d4a18bc368408b81163292361c65f0d951afe6b082868d67133c36283fa8d631aa415b4653915e194c17182ef116d194e47e88b08a9b15346608265049e21c2323c383026118e607d82d30e3a0c5a311c6331849178e36f8e8903ba3a5434e45db86023a4a2d9c5f31e851686295801f0685161e03780928a9b15344308cc110c915362a688e304ae23aa2a6c25119822392299c2df05ba2322293c6d10c1a1b2a284c53b03763ddc1e185088a471c04385807a8a1306ec6728ccd03020e7a283c9230c71130e272844a8943126423e44898a6a06042c3448589460e62241c53b037a31ca20fc4cf09823c3a20dc6a50d4e362c3d243d3a03a0f4a20bc15904810fde24c83f70c8a1a52209cd85192d0fb623483ed1b990fde29985311b290fbe005806087db14c434e43e5892a0dca1eace0d0d350f4e396853f1c310ebe0148d0e86bf09dc6a8435d82da2f5a1acc43b209103ae35182d5062e35bc73e8752811f03ac0478a4a836f06dc6a0434f81da018a157c2af14990c9e4f28a51087a2912157ca510ce228ba151c4c9086e12f472f8ce507120f3214bc4390b2a14ec290417982e642220aac4391d39049e2c78e2081d70ed424440b982ea3cfa028c439086e14c4323404f887210dc4c64019803227d2011c4370876009405c4019887210ec00c81b913f601440be89f9004607ec0fe89f68047008c4d8805102e227ac019818113fe00640b389c3002e06ec50081b9099a132c21c843708760ad40fc82131c061cac397875b0e0a260402789fd06e23392028c0190372133426584390876014407581fb03f2088415940eb803206e44fd89f7040608144ed901d1405014600c81b913f627e4028820b1405014600c81b9099a12f480e81188033014468280231362014468089db0032059c0b8817d030227ac4fc89ff0066151465689fd06f241c437f8d0302aa084c10a8cf113ed01460118a0301d640940b3817102fa06044f589f913fe149c3388fc913fe15144d8803313fa006c1bc85630f161e44681870502aa092c02840eb93b603ac4fc817d199a27f421e80ef886e2112075c0231362276c00c843708de118412280d501e603ac0b38171030227ac4ff80330a8a149c338900913fa33941b88ee681d7008c4d880d5086e33344fe843d10c605a40b789eb0a9a27fa011c17f01d640940bf80eb203a280c01189f90372082c4fd40eb899a12f407589db004627e40bf843708da11847bb8f4b199a145429f89ff13fa280c34d843d0ce223dc0b58f3f13d5008e77b8023099a12f4075c1b90231008e21b843b01d6008a068c58f0bd102e607280b680db10e421d829503f501962308d9a80bf0d0c157841280af015c02f8aaf03522afa02fc1ad03562dc202bcac916f6069c5ec403d96de2f22000c00100ca402c192812d069e00f41b1805f1b92105c81680570c1a0c9c36081e30dca22b418587ff1dae3f8a02fd00b007a01940968fa9064a017c0a08fa702fe3bb202fd00b007a0d8c1a7800100ca04b47d484f5064a04f4252805707ca18841fc80d100b60e7402f8d1f06be14f47b986ec80bf0a9c6554057894a0fbc19380ee807b0d3c000812d00ca402c27a832500ae017c27d8141007a0a9c25380b901a201b435e90b506160c341b48277195e03a629f869a80db00040968325007a0a9c02b805f09f60504253900b017213d41a780d101d211ac093815700da183437441578c4210ca093c6c10da63ec2074c47d09aa010409340d188de031c81d830d0206413205cc4f5099234e2047c3b9148500f602b832500be13ec00086e7025a3ea402b832500be13ec0a08f95069e000480584f50d7e1b0435e80b90c4201b426484d1075e0fb4047803d08fa11fc07486b1059a034408f815706321d4c6c98c7911a9034641684ff0f0a1d5418c881a81730004192805700be13ec376406d87e601b48694057869e0004805832500ae02e437386ed0d7a1b041d3862100da0f4a05cd00b074e0d3c0008325083202e43728617079902e600086c100da02e202bd00b074e0d3c0008065064a04b415380570832142436a878306160c340f181e51caa09d41e4835d0d35015e0968325054e402c1d3834f0002019427a8141094e0344182830b207609dc35e86d30d36079414b8e6100ae05e4093904e852f043c1ae84d51f86048629b8d4c81a304b41928141094e0a9c000806501a209dc17f869b02420a5c37486171b510486081812d20160e9c7d484f50b3e04846e1848482430bfc192810320160d3c00087510dd10346081812d064a050425382a720160e9c1a7800100ca0c3435e86d303c607941638e5504fe32dc34d82b506ba) (q (ReplayFast.packedGroup 6 0x8a6673817f030208a2183c25d11110a9e045884b060e04dc271830d054e0e3671a80950fb22c1a186c30d1872389c45882f111810a9e411808b109604dc09e84e3020628ec51e86a909aa0a9c35483ac854f0a9c1428c1b070f1fe44874307826e04f42718103147628f41c686a909aa0e1c71a89eb00ea0ad41838e670b063c441d880111a550e1e2718a3b147a040c09b838d0d5213544118387075b1b3471e83e308ce14321c3c823026e0e34187813d09c628ec1c3438d861e0c3461c82dd11690e1e18382a79cca0a9c20a4307861e0a146dc8c1a85c7121c6fc4253862e3edc3a542259e3e2c1a046c3eb139d022e55b8137156e022c046825313b60892129c13512da24ac1758225825a30e2046cab70116023409a80cf160e04cc77882cd102e202c3e6884d0d4637040e88b5b044a096c60d408b956e022c09a82528117022c55b8135102e0b8c096866d18710b8e099813517be0b8c4188825060e10ac76f883a860f2c1c2f08c4b039607445cb8b5b0a720fec1b58e5085c7205c40087cd04a2306c0be8a3b0a9a0b8c32f84a309d90b8e40087ed02ba1c5a114cee11889022e55b8137011503362ce8e6a8117247455b8847019a31041148363026a205c04589db187204b4583838d07ea0eb429c85e7172e15445784229845220c2046c135011908a6206849c8313103441840cd8866022c09a8a3b011a033c09980cd0cc619f46c640cd811a10cc1b18a3d12d6276c18c8c390e9635ec06681891a3609a460d82291a3e26547638838831324cc4a440cd90ee38e4450408d860e30e443682e28117211c09a81330116023462087c904a620c4620840d102e200424e825106c62f7c60d81e5031222b2046c08b0cbe28ec219867d1b1a033c09581290199022e0998135011631040468253860630e440b82d1101502363e48817109209a4588408b81fa04d404580cf11fa0c0c468408b886604cc09a808b019a023477286cf0d9a19a435381651cd6414a066cc391de223e458380cd0bca05940e68b5a81170d8c096812b160e24341298c4b01163b740e581a3172d094e1668363147628f43638d8d1a3e11fc1c389a11236227c4c988db04a610f461e490d921a25a443d825716212476423842f1882014c41842e3929a0b8c48e47d98fb2022440a454d8a9a0a2460d4b1b811220ba588c28518352bc60e18b5a956f2adc09e884a956f3f6440e87e305ba203c07d86730fa5208e411842d1881227629c8d1290b3223442c867b11392aae28c8d3e952306940f14a8d834a4092541c51920c529ee24d8cad1e2a4202538c8a30b4a224252acebb1149257e4b785a512bd290e52a83231485295660d8329182904961798124949f0dec06b4a43866e30e2501ccaf1405241e36f909a90db0bac17889068ccf199c0f98d708677076c36f833a8cdb0b5c1688906882f19b420b464789f2191a2bacf990aea362c36847f785ae1fda10cc153043121ae435833f10d9094e32b8253197528161298cb918fd0df61be874e94073afc159421f85e6087a500c6d320a927fe2dd8da893eb13244fa49eb89a227aa3fcc25d0ff1218e18788628b6714942d9454d861e15321a2c5290689240e0b68ea68b430ee42d041278bfe049a1f6c47b07d9021e01f8902810b021c04249fd84b6425a4fdc0170e5127e63698f9a8b33121c2cc46558da619524fbc2c7200127d625f903893d713246aa49db85be42ca222c53f0889275e29b906c938704243548dc707063fca4d1c6651fdd231618188c4933b112c7034933933a24cc4d14227844e3b524dec6d50cbe127c7868f1292e712643228972916b0b5c45a48d391a61fd2224cd85190d0d2624f8c9908460d2422486430d0a36b44de43f1821213e41f840a18142165a46ac5e11eb90fc633188d4808301041f88586937b10dc2e984e50f4f32bc7d2423d8cc2369465787a6815b198c24c8437015a08f24d8c663093209d47a749ad84b608ae6b7831708ba114c6ea40ad848609d411540a3815a028a4ccc02d0735264616788da92fb33e42e0485b84b6216a499c6a3126525e616e8fd092ef34c4120496584ca1d5a4aec2751d11235646a8dc692af198c7f049479a6208fa45bc251116d0d2e2de83cb079a0d2c719494189c20f3c1e6842319c924d634c8d1d0d3922d616f88b49267173c16f8dc08b7b16f479445278cd61aa417f8526924719ac1818f6291fb19ac18186ce8afb15f46cb46cf8dda1b3a47cc6cf0d9a11ec784457d860211ec71540c184ee129c369865f09ee15f434587670caa10e40fa800f018238b247bcecb1ba6373a470c51d11c123c66cc8e668fef0b443fb48e585b2355a471c933128e24cc49a8933080e2502470c51f0bd1237e1bd87da91b709446f48eca91af02ec6b948d5915e11f2469c5a5132d16fe32f8f0d0b7d0ac626784d10561106e20d8f7e91a30fac09848c984ee198c71248c78606106c34f48c58aea3e646c58cb481d314d407448c3866e2f7a45bc2db091a0c5c45b8d6c917b0bd42e78d66916f12b46f345e38afe178a11bc5cf1bdd01d603a82a4846b08d411b8d0a9167138422548af808211ac26a90d3208921c682584d490df13e40fc81f518fa18dc82f486183562a0a42fc86104b6091c42f486191c6092c4304865840e2eba431c26104b60964432482d891a) (ReplayFast.packedGroup 6 0x2d6c60d8f2319be05e45838b97038e30e2022c03b17be01fc6248043188a14941d9804515123ccc0bf802516b6151403d8c41079617e42a08ccd214e06945cb858d038616ac5838797006a1e3c03083710ac101ee7998b5b02fe01ae307806b160e01ec0e18b9680f706bc0f0406b8c1e0fac09c81e4808b31240218c4515ca149400b804516b601ac62085f911bd01ae0218c45008a2d6c01d8bdf00fe31245728a3b147a01ac5838067075a30f41de83c1038607345cb8c39035e0a9477c406b97be01fc307803b1892010c6228ae5002e0ecc51d8a3d1b8617ac20a8b97199e1c343ae8975038230f461c83bd078204bc36284d4808b2f7c03f8c490086311457281711e46337c5838b9700d60eb41ca4043989201fc5ef803b0c12151c5728043091201ec5ef807f02ce14d40458b970a8e1824244837100760ecc00b8ccf0e1a1d742d08394808700ec5ef807f00862d6c57285470c12312429a81810912022c5cb804500f72a2403d838f0795011601d83b30066005c022870d199d022e0d7859b0f4901161b887031d61010e03f854717be182451d8a3d02f63d1c0b08045008614d42c2407f97be312c03f808b16b607445838f1f20a5022e2978c4517be01fc21981bb00760ecc0b88ccd15ca30f47708225068101fe5ef807f00ba01fc0d28c4b189208a45448c4917be00ec1d98cdf16b60f5c62285250be605b40458ae5097e129429144bf802e05b42728ce506e21f6a252cbdf147628f425f43d79a2e2f7a045ca89011630f203fcc4b18922f7c01d83b30a5e31142d987970eba01fc54483d716b612940e28b96894b05fc85381af0a7e15046268c3d0e36409459a43d7804a05fc51d8a3d19be00e45cb81cb160e341c7768061039f3cf406384a50aa501fe625803b076616cc3cc870f0f2e1d743c78bdf147628f44ba8c3d00fe2d6c48181d11882414c0e78b07077a0f040d783d7187101fe5ef803b0766337c5cb8ae500d2005c03f452f97be312c2978181035e338a297cb9703962c1c69d90528a47074458343958e5a30f203dc39500f513b600b80670a463ae21ebc2a51f09022e770897507ae022a24ec52b207901ee303807a860f00fc2c342a78a2a058210bc83d1065022e2f98f2a80772f7c1538c3d007606ec656403b854e30f401d8ae51892022c1c58f05042e310462285f9060e18ac419430782fe1cb200ec0690b1a2cd42d5801d19b5022e6248bdf054e30f483e82a7187a15040168e8b1512022c27d8a3b147a0c1c620849d160e1e2462584bf172e07145ad81710e5912fe0d7806f191512761538c3d0a8200b4572801700760dc4690870d0e063ae40b3814c860f0a9c61e8ae5007615040168a89002e0dc41db80810e1a1c0c0a6816702e23ac40198b5a854f2f7c18382a7189210ce29d81bb1eed0a9e183803b06e22b9410b82a718820e54622805d0b421d7c3cc852b011613ec1a185b300ce312c3c48b06854f10cc0d281ab1eee3d2c5cb8517188a34bc5838067054d10ce2d0875f0f3214ac1a18f1900d2019c6258b97160e10560d78cc4881b007c1da8e9101010d0e00f8cd306850c1e5ef803b081a0c1c30c8e5a860f06ec183440d95122b9400f803b06e2312429583b90b421d7c3b087910e221c1c04081a503562e5c66f8b5b060e1034622816d0a8a3ae42b08b070be63314625440d8c3e06040f04307867a345c1cd42b3876a3c820d8c1a519c101ee2a381870f0100ee01d8bde809b0c1c207882680772b94026807b0076184c30c8225188a310474282a7187900ee03d804d15ca022c27d81b11882183c215817f004a018c030803b006a0fec25f84d101ca0462153c375081906c61538c49036231144108375056506c615386091e0a312c61e801f0a5606c40d28f4a8363020466c8f1880f70134572808b09f610cc62082a7060d01365728a89009a06c462486130c320894622807b188110361da83418a523c820d8c5f1151206c4620861f0c1e0d0462543ad8a4a0ee481f4341988a2a24159858b0a4a0ee44c0875f0f3216a20d8c3b7081a2082026c08b09f601340d840a7834a1712026cae5075a08940268c45151201ee053801700f61c343ae9073056508960348067044a2e5a026c08b09f601340d8c4331881013602680a7876a0aca026ca890a5e36bc5ad803303622e5c034801700f61c34384875d0e060acc544837706821bbc1a1804d014e14b459a8c4d037634021d6cae501160eb4624440d86ee0aca1d6c4fb086631041db83079066104441042a7876e0ed46248e851879085e1db83b918820e2c61e410d842e380a045c84b021a022c5ef813f03bd022e425810d01160a9c5ef81bb1892138c6db85f1051a06bc5cb8ce715ca1e4c61e42a797be04fc0f2410d9096022c08682a68567339c61e410d97be138c6db81dd021a0c1a114cb9703562b92086c1d909c636dc09b83ad1872040c08682b30d5208a2086cc39147628f4645810d045308a429943ad83b2138c51d8a3d000240cc1d68b06871b097442d42a797be212c09b84e3027e0a9c1c682a7109604fc183c22910210a9e045884b027e0a9c0be8c1b026e04f427183071c6a025458384151872096c2064415947628f403a83ac881b0b7442e4307827e0c1a1d6cb9702e22bc2183c17d183604f41148307093e198c186c1810d39))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec7bc8103130a130c6cf423b817a3a7c6ce823a8b8b14d47a045a78cc6169a1f7c79b19a203cc00783ee86770b0c19d41db83b63e021eac63b014a0f5407943dd87ba20422d9c841080a20aa2d8c5f317e116b652f8ae102de2bb22d4c6611bed0dce233866506e5130e21b84c28b4f0b2c120459b866a230a1a0c16706810ace1bb82b28b3300c4376454d8cba153203dc17500f515a613b895682f319740bc43f1819e0fc211ec46d047903062b480c08a0f166c28344f3834a3bea056cff901590d2627983488ab709c438e450984f6178a26fc16d0fb513760909074897313e44e140a186b202821f2c471115d0bae2848e5e84ab137c1f2421984aa0862149c2eb0525125623d903b0d9510a6170842888430b842104429863210863a58679012e35ec25784ad1ee11066415804b0fe10ef65928be9087a2ff2165c437093234c2115c0fb08223aca0f7c4e91339078e18190be806304fc01881ef103900c611581e30062127c08982ca83df04f43e980850062078c41581ef106d021609b87e28063207427180311c6a021409b813d05721f4c3f183bd101e0b4c07d8672877b351c2ad42cb99ce3da2115c22b09c600c404281e309e610dc3d484950222044c275851d0a3e199435286c909aa0f8c4fa80090852384a115c851026e08ac3258031027a02140f184211a8e0b1c14285c5077a25c4165890112be30b21dec64b006213ec12e83bd0831108609b881d027a179a115c4e3006204f40f18db7026e08ac414881b106a1f443f081ef83de211220cc25d0062078c4c18641186108ae09b81e3027a13ec41b867b04561f0a1dec64b0cf6410c61843bb959a16645ff4085827e02121abc3570f6e1a5a042c08504a704f43e941ef89221062042c4dd010a207442a8137057207bc427408590aa207401883bd1cca10842718db702260ff409b81e30572021416384b8810b16a44228f5b1faa0cf400a87f50fc6210412d825305c202ec1d283171ae619cc3a5874d0cb212bc07b80970eca1dac1dd85a7010916a62ef87e28b330ee45f544dd83c620da1dec3bd10a1106626e80ab067e1c546fc425384b60b8412943bd827e04dc09e81e309f60ae42d6904683c704f40f143a38cc6031c13b823e83c704fc0f1423781f616620f1c81d006208dc732878308320e8c09b87c30f960ae40f187c501f640420f1c031026e1f0c16381e287470ef41d1455b8fc6210412d8b0b100d0ef609b84b9026e0ae435483bd108a121c12d85ea87470e8c11b44b98fc61cd440743a380621e0c7328419026e1f8c42a8841109e173412d8ece83c702540f183a315fd08de3e981370b520ae411b855b10a108de0188d470972192c3a082368b5304dc15c85a910a112e627083bd02261aac1f243bd806213cc3d484950222044c2cf83bd1ed108de1428db91861015602a823686fb16cc45242938d460a4a173c9dd140e081c50d42cb8e4a243a018c3330062207211bc237125e244a11bcf4905ce22c2115cec7108900c609e8137006108460d282ca80630df401886d510a100c61be87d30062215415c81ef846e1f8a018c5b1057223744d380bb0daa26ac170873504b619cc2ef83171ae612e407b80f9132e1d2c3a6874f08a6196432d822b012e1cec6d380dd014a02a43b58da3000b00c431d80050dee07bc108437d86fa04dc3f184fb0cf620da2d9c8910cf621722adc5b30fc50df62f285b10572181c09b86090d52040c24a843711660b1c3fa825d09c2044c3d6884f1056210418e855b080e0d841be460984ba1f4c24985eb8fc6211405d85ea8c0f04dc2f3c5e70572044c6d1863b0c0e21e4401885c8bcf04dc15c85e70c0f203c6e587e28bd702ac6ef45e78cde21e442e8a5510051796337830f0dca16c62d886e1103916c62d886dd10a1177e170825b015619cc25c822a8b671f4c6e5880e8b6304f409b86d9057216b63e985a984d21f8c42a80bb1605167652e886114d901c604a901300e20fca28dc5150a35162e7788140842f085c42345238a46256a28dc51b0b8d148e291840b0802254a1a2c01b0689161623284771e19154e21c86a50d96040627b86c50201154604f81f48a9b126432186948a67002c0fa452f87e6177c1b48e9a8a4725541ff8960808b36f4022451188de03ca25fc11901fa0502252c62f1f7501865eb8bbf02de29e201cc025007201ec7b08060833f06940cf408d8c0e0232250c5ad0a2216c2244c37920ca25d2046c54701191056012887487af00cc75841478292051c28b8c8887a312642518ce48783130468843ad8982392a031c4a300c50e5629a8d08829b1504016814d03b2053a153c007054d0d06130886304be21f2152c4a7050108a621b84a0844b166c72941e191a6260a0e8c067075905ee1dc834282f3190c6a74101854a040209cc4f90f7904be06481308117350c1e840818bc217742ec84f71b1636f46cc84391c1501fe04a8e3f1e4d01f613a8e4680f700947ac400380fa000c040406b8cc60a02022c5571d35010e34b8e670cbe1a94846403b825a050200ecbdf00fe00740dd86030a76346200ecbdf00760ecc6248043188a1494572804502ce01ec544806b18820f2c2fc8541199a429c7ef81a5003a2e5a035c07f17be01ec5448f3316b601140b3806a80f701140b38bdf00fe010c622816d02de) (q (ReplayFast.packedGroup 6 0x69454145e3834a178a2d4c1a50b51142e0d2850a89bb069426e47b7834a40ba136c26d0fe909e60d2827886970d2c3fa423b834a08ea3d7ce5d0fe9087e10f87f48f4b31dc3fa404b80961fd228dc1a50a35051e0d281468f3f0694555479b834a29ea3ccca030fe916f62de87f48f2f06944be478f834a33aa3c5c1a50f490ea60d283a8833b06940ce4177834a05da3a8c1a50ea1049e0d28126891f06942474789834a338a3c0c1a50f5d11160d284448ee306948334765834a275a2e1c1a50b851d864ff87f48ebf069468b475d834a34123a3c1a51b1d1cbe0d29036834306940d04727834a361a392cebd0fe91c7e0d28e988e3b069467f4719834a388238bc1a51d811c563dc87f48e2739543fa470f8ffe1fd2383c1a5197d1bde0d28ef48ddf06946a046e5834a3312370c1a51de51b5e0d28f848d9f069468046cd834a36ca363c1a519991afe0d28cca8b9306942e446ab834a332233cc1a519e119b60d28cb28b6b16d43fa41bd837a1fd20ddc1bb0fe9050e0a187f4829f06940a741b983721fd20dac1b50fe906ce0d987f4835f06bc3fa4149834a05220a5c1a50295077e0d281de833706940cd41d983b21fd22ddc5bb0fe9171e0d285c6828b05143fa45b98b721fd22e0c1a50b810c4e16083128cd30eac0094661829e05240fc80251fe1197609e86ec8c6b18d41018b13034e2a5a31acabb034e2db2304ca8914e6069c52f460783522dca177c2ef17b9097e76c825f17b90bbe1de81ad1f25097e1778f928493217c124825904be21a2130c26110c623aa2fdcc9b0cbe1bb22f2c5e50e7106de16281b68b230ccc2c845eb94221e7c4ee45918662012c045853b0b8216442c985ea8beb2eb458c843d173d17ae50e8a1f09d2044426a44e589ca3d9c490844e8bcb0834432432f865e0a022f1c9370b82163c47845b78bc62dfc2db843d1625178e0d58f928bbf177c5b681ff1625177e39381ab03fe2aea2e6c51f1ea23dac327455b8bca156c60282071859156e2f2820d03fe3042045cfcf01160ccc1968c2f00960b140898b41041a07fc6368cc91825022e1998331065a0c7c7e7804b0fea0b1408981170276156c5e78a710496178c6f1901b0cd61a9406584450e5e022c3c390c90bbe1c9a2adc33306620cb418f804b0fea0b1409d8a71179e1734125855b0bc5173602587f5027629c4196833106662f3c13182c50b9a04d418f8cad1f9e0eec5f388cd05da26222f3c727162d179659f8b2d04022cba2f1c91f0b4a24622efc04b0fea29c405581e08b9b253c49f421791ba16944674053842e014c2e6840910611736029882e89bb13746a245b79f222aca15ecb93185e06ac570418f831e0af45cb45239996361c291819a8b631d3c6d3874b1af6025c6f88e311bb516a67798056858f0b1c3fa449d877637ec4c1406797fe2b345f58aff00ce12722a5c4a71a7a086a02bc057037f06fc3fa44119252249419f8926859f0b3c0f483170e961d4c3a18d93082213fa291c59f1dad142e354810309ee427c75a450989ce1e5466a44c3817a3aba216c6a3057616da208c4af095a0a421eecf390bc2213a1c8c39117da2fd42fa8bf687230e442fc85f717f50e462d88bee8677142c0ab42fb87ba148a177c1a7162610f45ba42c9835a2ffa154c1a716e502ce24d80b284f706ac5c0427985520e4211dccad0e3d02ce0598ff68313190c2fd404d809a20940c4884682f714ac0bd422b83161cb20bcc2790985056e24d872d1d9221d4840415384762a3a025c13f0096076a06dc499120d012e025884a81b30bdc380404b8a96214464680bb091a05e442a80db101e358c07d815b05da1a8c26d84d90e261de43fd8837108a110c3a3849907fa03646ba882b009610443f88509109d036e06d8c8d017605e442a815305ee047419d8837109e371445e877882f3036c16481791ac20bec6ee884f101e10b4415822b1089076e09a87e282f3054c0ed40db827e201c42581350fc63234647884b100e054c2d486d704f60b2409a8d6102f207dc646848d0496036c60381e911720bbc3b840db817a092c60d8fcd01b509ee40385a9026a35843f1827b101d16a6428854b826a0b0a0d1c89d034514ce0fb8ec50c6a1a621e3c56f078d0bc652b8a49087a279a13cc2f104f1130e40482ef0fc910b6174880e87b7128c2d4436585ea248a17cc241141e283469842f59fe63c8c6e342f389b613644c142e5815620b2138c11f1095054e09a82f304e2054c19b8323066a201c40787e305ca2f9a179c13510a204fc161c84b050f047c3f1427b81f60b942a5426f8a661c62136c1bf0f16068a11dcb6502da317a0afc36506d210b20a9c13f02a6212a0aec15f02ba1474691421f9e0e00a41ed4153826a1f8c10f815304e23ecc4288fdd10a9087e0a9826f0fa5054e4038153043e1f8c08e848d04da1e8c26d898a843f054c069823b0d7d054e0a9813b10e5054e13d82870476091410f827d10ce054c45342878276217213dc23b1ac2087a13cc2f50fad087e09d828682a7054c10f426d90aa386c403423b827e04d42e6824504da09e413d87e3023e1f3433d8ec302060b0c4d2898512360bcc78380a50476290a13dc26d086a09ec17c84c30db6106c7bc84e71c7a1464638837289871f8c26185cd84f62142261c6a905f209b421a82c3023e) (ReplayFast.packedGroup 6 0x5436785e716f629f45a88bf5013601a401985450a52113437c81ed03261bd211ac4671285085e19681658e3a002406d803d01eb41f4367853f0b9a067a078c0f501e22f3a093c4610a2103c683e875d0d9e09fc0788f690c9503d606d875d02ce1c74012800920fa1b3c29f81171e06085c325866f1cc209fc34286fd007a330c20587c320fa2f0c1d9901681b71d7438e802520fa1b3c221812701b611143cd84550f72192c36f8e610422030c07a811d0fc5036e367907d08861c74012800701b61d72093c111022e1114318907d02ca18bc29f86cf042e1c740048031046a049c19986e70422365c0a042358f1e08d415b84b7042108d6018831f0422050417e828509e505960908111022e111431887b90896147c28e853f0d9e41f410b84430e3a0094004875d006215fc25d821109ba0f246ad84c50f1e0adc0b286290bde062e861814082cb1c74003875d0d0e062c11a816489bb0b2c27c814089771b7c25bc32d09e5110e22180a70f3e3d9c6d540db897613a43b284dd0f72146c7b68dab01b6059222ac4450c5e1d743cd8e6f0c9511363ae81670e3a009483e83b114fa2fa45a88bf50066380c1bc89fa88873d4438c43b18e3a009452d86cf152e0054004875d20fa2b0c564852b0762147c3168633157607fc04d8abd030a05cc5638aa5006615140cf8aaf0b1a064470243b1888a139c4c640e38306038a167c2bb059d0d061f183b084c30d041304097812e1de4391876919ae11447074429a03a1054079440d89ee165c733440b88162f245db81ff1649102e205840d03fe2c9c2f98b22881b2f1c2f98bca88172ee42f98bb487ff302c59b81ff18390f9e0678550854b1a5c152869487bf225444683ff110d017e1ba801f0a520ed402f43dd867e204a1e2c0cf05fa090a1c6c2c706090dae1ba852908190d7e2ff8e430dcd0d56369841a863b0ae41c6831681ef00c4002819912d219ec07b431388161004441430f8d6610aa0aec22302b90c2e294903e85c700c40a042d9803e334c38d42d389ea0f9a165c3c51ab9085e3198e18808736f436480431cf5075e455800511d90696018896a81f303e440c4139a006050207dc43709321f6c09c40f9902e102440a40f78062232c002895a81eb00c43ef8005102d03a64af8005042d02a65c78c2903562b6a002c005103602a426c82b905a612047e840a981ee211400287350fa6139c12c824501d202a400280fb05a60ae406380b109361ed43f88feb0f620ecc07a8f8281ef001440d80fb05a60ae431c8da1062e136c22a874b0ea6025c6c9844307fa21141878005051a084440d87ab0e6a02a4074866b09ee03ec85d80f51122225c1b387251116405445140f5886e13dc7d580b11e06126c7b28f39106e0d5429e83a706d20dac6cc8ca70b3d03a642a8005051a046c187830b01520ae448587450e6a079c3e9856910a1037e110865481bb0c1475040bf84ee031c40540058062001442540b39b6a08fa002c80f016602a400282c70cc6031c13b84a7022603cc01280e9029d02ce15c84290166203c0548005061e00c406f80dd0dce3fcc7fe85cb023e0b7405f883e81bb203c05482b90852037206fc30f0cba351c08f89a88167203c0548005061e0ae42f884290166197406ecd47023e214a059c03101ba1ba41638a911bca09dc33182c7018e13cc50f829520a2047408b82411e060b2c0598e4081bb198c0638277058e0bfc1af8d7703e2129c08980e9034902fe04483191f061d2c25b809701be0f7c4b140a9817e201a002c313000a02a416c889b01520ae424084d912f102a601882c70152096c18e874f1b4e0b8c4c940a98062227a002c2dd062614041ee81d7000a00c40eb889e800b001415c825b062e1d2c04b876b0ce603d408d80310a0a1dbc044898e800b0ae412d83170e96025c3b5874f1b4e1d3439d867301ee03e405d80bf006212644cd89a509ce235c2d884530cb2029405480dd000a1132280c1d7017e1086018891a87bb075c05f8031123600c40eb889f0062075c18783dd0dda351c01889a11f422692207c4e71021075e16c81d707bb139c40882c6862721e41ee82d985ba0ae424680bb04b63ada05fc0bf06260b1c40740bf848e02fc16c8d6887bb00c44a54313861e10843a3881b05b20c4c3a5809720461d4c6c982b911ca12bc1088fff0a020474428883707ba103c427442190360b64189842110a90f762f883dd1eb92086273879a8bf717ec73c481b8062212a408c4990475202e2538809822603ca401c6d30bc23782056c29b01591ffe83e83ce8ff7084439247f98d7e0f3a209c6d31bc242f434f8e4d0bc2104a3fac2df20511f6e05a83548fb318ec7d5904282ab19ac27b80c711fe129c13b89f90da639a42ec88c91afa05541f789468d63371c3548e430dca1ac22b0c5250a8a05b42b047d78a761702303cbd10c0e2f920c5c53f0d121a140c58025029d1f465f08b4d03822dda3e6cbe516a207045bd47bd8a761ef22d7c52b0b5d1f2e5bf8bfd03562b2a2dbcb6d176e06ac55d43bd8b6e0ef23e4cda504511f1629a86268f872f0c5e3848914ed116629483750a86116233ec52906f2137a330cb2b177a081c60143e189920f8433e847c87d310ec6c283e9027106960d286608e17069438541e1834a0782291c1a50a451ef60d28d188f73))) (q (ReplayFast.packedGroup 6 0x8c1c484371cbe10e425e907d0e5a15c41a542af809610dc0118e5f099211b425e846105460f343d7869b08460f2212fc02304be41f41578a1b1412082c50542af886e132c266846b08da118417581af146a289c1518019056a1a6c157828f12a10f263768a30873b41f4011425f804641f425e84cd0232132c26685a304be06bc15a84370046012c016843b08da11bc0a6872d016e34cc0b881330cba08fc32983051481097e02584bd086e008c72f84c908da118450e82a3079a1ebc34d84230dd905ee51189f1051e08544844177938a282c0d68a16829706a40d389d28047097c011814b004a05dc38e80e3084905de0118371087210ec25e8177009e06f40d980190e1e07ec0a7839902f60a5a0bbc0232151052e230846b073a008c12f814b099a11b423784bd02320f243c48177030a16042c18ca9011628241c380b31f19109650489dd041a286a1e4c4bd099a008c08c846108d60e7429a8371087210dc21d870f037a06cc0fd864f0032053c14b852b073201a481e4399937e275410389c6852f27945288207144d053e52389e1040e288a011c439086e10ec2358461005202dc011839d1da6160429a8583029e193402584370cba1d0452b425f886e10ec12f8029016e039412f802908d611841ce81811da5097e235846104be0e741cc861f0ebe060402581e482f701a40bd425f899a12f410fcfd70231052e10f814b08461094264846b097a11841e781b10dc200941ce875f0b06097c2c8823884bf14ec12f8019052e16542b8878a84bf27140d38a0a84731bb450e421f899a132425e83cf037a06d42da81bb1e0e00a42668f07087210dc21d846b08c2087c05b857b1901052e26484bd0791036606c859508b6012a06cc04b08b2052c12f82390d9e2c3c06c863488b3116411c814b04be012c3678b0f01b22e5c5c18b1f066e07fc5c4445988b208e40a5825f00961b3c58780d90c6a2afa06cc04b0d56036433c44598472012c0a5825f0d9e2c3c0d3859b17be0ca438086ab04110ed630a86110bfe116400f8b7716f20ed45be4459803e069c5ea8bdb076a2f5a12fc04b029608e425b814b0472012c3b88e5f04be2112219c04b0b5210d455e820b041a2a7211cc14b00960b143dc853b0906036c370814f0ee2002c21a81fb02f3179439c8bbb03fe2f320a5c3310672012c09a8335064a05e428d80a703ba184c30185f10a7610cc36384dd0296106c58780070e02058411c8459154508e611c85ad115108e657381c5155105e60bc856b0096069c19c80a703ba1b1c26e87710aa505e6192804b0a6e05e40818e3b0b8d05e60258325067214dc2e18eef0ad6069c19a8135047213740a586ab0a36001c0b081788473012c19283390ad60cd409a86ab0a6e170c77781a70d9e05c40bcc23902f22c545c581ff170915ae19c801c88b32ad452c845f15650ed61da84588ad30dec26f45538bea2112297c57d0f02416c6cb90af0a7636f2288cc831f71141679c87e28a03305c0d58ad489eb0de44ba801b20f112ce61b84b3182913ce38f83a50ffd06860d084d4808f11bc235843b008d13be6218a8702de305a270c55d0025137629d80290295116e29d85c6880306a456e419b83522bba039c71f0e4e01cc0cd43d99a4a05240058d28874b1e3c004891085932f7c1648acc86ab0b6c18d874b0ea635ec6c988991af10d4e1328dea84a714fc1aa412386a612ea04bc8d5099e1b4c2f08a0107e616141294089874a100416e8089012e048c3bf845b07b1130e36a8e66896719c461944b189b63f4a248d05d06351036353840c88b317dc22c415593360552074c08b01d111ce18186b08557145c2e64279855609e21b9c65f06e5117e00d867c821b05ac086437d890e130a1b0c0e30ea10b8638581b283df3cb40f741598cca154a01cc1590071094e2978eee847b11cc11e4085810a0df42718db7026e109c27d8253106e1f8c415867b017612444288e1d1b122104403836105c212cc258812485c313bc32d845f0e41021609e87d3010a1fc405d82e106fa138c6db826506361d3c6d38deb10550df636e813706fa13ec268c7e30cf62142262c83f01121f821bec6dd084e04dc09e88cf130e13ec7d0837c884f04fc40e8253084e1e0c42a8851026e3e843f144b78dee015a213c03109c21b6421387a91a2a131425b4047808e004a262cce507960f2426886f7023112ee2dd83ca896f16ec67283ca88870da42b58e48856f053c0d887c482cb01bc38b86d681b71b3c38e875d20fa00940b282b70976263406d866f02ce2c9422187b90be215fc1d984b681b71d7406d82b70d9e41f40b284bb215626340ff84c50cde059c5db8bb308861ee42f8857f076612245da44c5897642ac38e802514e912ee83782b6896f2c8c532848916410c7e51381ff13c90ade06d907d1a96192c18f82b7048a0ccc279431fa0fa1b3c3258f691e063eec6a580db048a3ebc18f80310422199c0a0416582ca03d638e800901e90ade781838682cb168c06d86cf0bbe1b3c319907d08a903c656981ff1541036e38e800920fa1b3c29f85cd033e1b3c83e821708aa18cc318821102ca03c4088803101b60adc344828505fe1b9a22ac98d1ed63eea226c9b5136613521d8ca13142a135206dc0db076216dc13d80db20fa0ec47c8875d02ca06140b9871d004a) (q (ReplayFast.packedGroup 6 0x4c018805700fe04dc2828afe809f01bc29f804f0daa127c286801300ea00c4750808d0ade23c402b822507c60402046c06f0a7e1b54750868b093e143400980750cbe00c41e9875d037e14744788935044a023464f404f809e01ba009c0130daa127c03a8eff0b7d004e36a849f011e197c037803100261a7405686a50d4e15e480e8b0e815b023c009849f0cbe1b5434e80750986357c068408f80ea13044de84c2802701bc3b1868b011e06d405686d5093e01d428680ff0c863b242df83d3076616f41e183bf04ea05cc7b38137027e197c04a801280ef256415d8938802713dc057810f09aa01dc354801306da155c36286530a0a298c54a8b0915f22c34034830a81ff1b5424f806f011e197c78680750b7e36ac2da851d0bd223c2056c6d5093e01bc32f8f0d1a99023e36a849f0cbe3c3403a85e280df3a04788818500de3c44093806f1e2201d436a808f0daa127c35484cb00de3a04788807509ee1b1419180ad01fd049e03a8395098503fe1828535044d02b627b812b0a9214d4478408f872a08b2037ce811e2201d436a85770b063a84190865f00ea3c442bb856d0f3a1b5475088f100de127c64c85bf0062015a037c9cf0a0e01bc64e407589c61b5473284271d5200c427b900f1e22023c35490610206266c86285d901fe34ac15a804f00e9023e01884e3093e1b54732900f1e2204dc09f8253060a426c047819d015903be15d880e815b06d40d783d30a3e09b2047c6d51cca197c018808f1a1a015c0148904811f1b542718e65201e3c443078f5d0d4a0f4a023c08f0fa6011c162881d10360ae412d86771036011c0778127022e033c17e84f9057210dc3fa8851093202b41f84127808e023c090c2c505c503be02382c5100e207440d808f057222dc3e9408f811e039609987e2811f011c16280051039011e407808f000a1f8c351808f05aa011c422881b216e01b609987d2808f01b440d82b909ce08440de804702661f4c2ea88bb07fa136c41b87ad1be616ca023c0a50162011c3e9408f903a01b640d8135101e1f8c176806d10a2118c646406d9036203c09a87e30dfe103c0254047857226b2011c66304ee031c25384d9090231e43bd8565087e0f54220401f82e2079200cc0ef086e008c6728019003e0484023806d0032007c0dd833108da11840cf875f02421a6c21b802319ca1664178406d803e42a2023c61705e1007e00c86f7037500660cf8439086e10ec236846f003e006401480b7198e07e408980e5008e337c1508240808f133426584c90e0208bc0008077008d0066854808f003e067c21b802319ca10e421d846d08de06e47fd806d03f2006412081ab02e227444df875d087a2752047c01f086e008c672808f21560c9a047c4370046339452284c9087612f401480b701ca04f41e789d3137608cc525815714a5007e0cf801f145e289c04781b9063e08043678a50811f007c51384bd099a28d404780190232067c51781af0d9e080412f408f946a289c0cf8a2f13a610dc0118ce5148a132425e83cf099a132c235818d02960a3c15a804b08220c445298a3f0676000404783f5149624c449d8375080e293430e893c803f132425e8437004633941e7819f099a132c093817119be00640bd82b50296085400f8a33144607f4515401f99be007c00c4215886e008c672821e82f706e454690b103560e62093c1270226132425e8437004633941e784cd099608540d78019056a05ec10fc9d11396271c1478fe682f7132c26681af056a0064236846f033e08fc21b802319ca007c519817b1455007e00f83b9043d0856093846d08de067c11f84c9097a10dc0118ce5079e0a5c15782e70d9e085417581ad040228e2175c437004633944e88919067e245a10fcccf0e221bec2d74127897a133410f84c9097a10dc0118ce5079e049c0dc90a8824f067c093846d08de08fc21b802319ca1d7c1758a2b139226e44ef8a2d07720de4055888085d70bac12583890696271a1c4c1ff042a27621a5c4370046339451189b7144a0ee41bc888085d710dc0118ce505d60d2c05581ff10d6288a1a5c437004633944f089e3135e0ee41bc891485d710dc0118ce513a226fc055886a85cf27240d68a28855f28840d689c6852f27bc0d689c0833f05f415782e7037242c47eb8a8d0f120bac14b819f087210ec235846d08de11841cc8ffb052a07e41118019139a07044e04297886e008c67284390876291414b89bb064e29340fc822306f227cc0b688ee833f0b9c0be81b91a4a00247a685170356067c00c42eb951a10e421d81fb1eaa0a5c1cc81ab00310b9e21b843b215200a469642af8dc206ea0a5c14b146a06ac4e542a3a0fa06e212fc9d5035a2942011c023086e397c12f907d099212f40de82a30f5e06e4025872d006200b42a08439087611b4230864f04721a6c69a827f18fa02dc173425f84be10dc01185411a4d097e011825f005a10dc72f84cd087634b4783425f886e008c72f84c908d611b425e846105d61a6c1ce804b04be0e7c15787af084606bc11c425f84be12f421b80231cbe13241c583cc855f0bac23684610d36097c1ce804b086e008c72f84c908d60e7c02b82af128241fc00e820b14ad097e011907d08d611841758023086e397c1e1839f04be00b421d84bd0696016c1ac80b70e1d0d2e396802285d7) (ReplayFast.packedGroup 6 0xb43da85811e2e03143344139866600c40a0800f0666028434280310dce027c67686ed0c0a1bac166863b057215647268387103a0c5c3a787750cea214204fc0a100620ccc34286e70dda181429a8e7b013e07bc142409f8142027c01883330d0a1b9c67686ed0c0a1bac27b86491d06192c02882c71e0604cc070858904e60c12050c13906660284348881b0e8221146b2881d0fa6001407241398226003c018833301421a443738d7f09ee1bb421b84e71f5633541b9828b050a119446281388143044c05040f78a560ee42d580cb99b2000a050c00f02f206e404fc00f03a21d7c06d83a902f1003e199803102f6003c04f80a1052a4064376861b0c0a39e47c4800b056d0286108809f8142089c0658fab02f60b1c018800f0dda181404f81130266383465480310dda186c67284bb01ed02860658031001e1bb4302817b03fa0a0c7cc8133058e02820fec0cb0062003c37686050c360b1c0bd8221040204cc26084cf200a03de07b87e283331f640028970819700c400786ed0c0a0b1c0bd80cb05160a141108f990401032e0cc817b058e00c400786ed0c0a027c0f382b901963bc478582cd070e1f4c40e83170e961d0c42581a5857222ec25784ad0522203a065c605025a032c100419982f6003c16380310dda18140f380cb04020b340cc885d000a21f408f887a833307f40d28199117d07f60188005063a1d2c3a188d9000a0ae445d84af095a0a4445c40cb8d721a9435e86a703ee171406540d190b2223c08f885681430c14100400f82f608bc16380a1037a1b4c11380310572044c08b909501a2003c0fb863704020b340fe826f0b063f0c02687d3103a175440d400f82f608bc16386910d02085435286bd0d4e325c0658579001e3cea10ac17b045e0b1c05080d1006207be7218140813f027c2a88215192e32d2068c1130d221a3c70680bf0aa203ca050c113045e05ec35d86c1037a0b1c36986910d021a3c113909503fa13dc1188e0d06b2045c08880a109aa07bc0688d0f072a00241a0821e81a3383401880d1028107be088854706b207ba0fec1fd0e5908c61ac80fd07ce11f4778811719fa0e0c1c28381079508be0bd86d30041089e3198cec844b030c73f421f8796121423883631db50856118855084031b4465a908e83fb160c672403d81b600f20f0c1e1153106d667e8ef081d313a41e740d181e63fc42a8408b8d121bb2010c0d1036a0084045832d20fa036c08980e9007b00f43e5820d0fb907860f08ad103fe2b7a0f0c20d040e2b3a074c2c5022e1fe2010c211036a034408980db022e41f42278021053e040c0fe80db20fa113c27980e903c213e42f5870683fb08440da80d10226036c08b907d089e008414c81ed97fa2c941038bb68043084406d87cb03da07f42f380210ffa083414a8bc9029e1f320fed07d1f22036c10887cb077a06ac1a38b130eb2081c1068d0316da00f414a80e3029e2dcc5358b4303fa1e241ec8b79042641ea0fec0e314d641f47c8852d02ce06145bc907b00fe0b5c7cb41ed81b61f2c5578a97040e083455d803d052a053c56081eb83822a920e8c1850f11053e111817307b103460da80310b2208440818113022e1f5c29d87bd0362036c370907d0d5a164c012816703a205e40c281eb19f208e40a7866f0762286422685eb0a8603420f5c4f70dd2287a0e8c211020600c414a85fb0dd2287450f879683770dec27641b586622a42093c331042101fe1bc854500fe158a010cba700422c5c0dd8a8d172a06d4105812683772e9c0108113162d008683e8b9b041a081c5c88b8701c629bc0da878907b22e8c109822300422d1c3ac854502da340c79741b582fa2dea0d4c0ab0fa503461bc8529200e0d12054c0d1000a02a20cfc4a704fe0f1a0c9c6430c8a1f241b685208323326c365858f1b7905ee023885482c300944cc415f8da608b20accb0f0e01055e5878ce8829730bc0d68ae0824f049c0a58b91035a2ac20a5c1a70801049e2808b88820311ec40440ff89b20b92035c69500d61a5a068c047103d02a602387e4811f139c3db408d815200f4046808f0b3a3f5c0688ab103522b52068c1ab035a2e22047c08d01a200f404780ff03562d140b881490a2a341c0e88af681ff2a9c0b88149054e3492047c08d01a2006c2928545006602b483d821301fe2ac40d4858d0382064456a8ad70b92023c56740ff811a0344019816d06f2006c78e85a081a300f406881ab035a2e341518b8881a300f456c8ab1054606a428040ad8e621d24395875b06f225d42d28560811b00f45c88add034e01a460b8fd70546167460f8379002e14a40468c2d2162059c0b88b55006627ec019854520f6084c0c98679180a023e0f581ed1c0902360d38c170546307c294863b011a2a340a48d25165e156c28a800700420f643ac82131a0641ec0b08b54811b0de40b3817116aa151403f85630c8218f41a287590326144a03fc3790f221c141eb40758a3213aa037cc6d0ce23192009c13f0025013e4b3892d046e22fa009c6d5093e01d432f801303ca05f4186401389c6004a022ce0d0ec61a72009c6d5093e1434009806f00ea197c018853f009e1a7403f84c311e2133c26986a50d4e193c1e98173008a057c1e784471e0d01fe037849f0daa14fc2868013006201fc74383e302b2015a03fc65f0daa)))) (q (q (ReplayFast.packedGroup 6 0xb43c4838c81930154062841480ab015402580c5000609f43c4869680ab000c46480c500aa0b1c06481d102660a9432f80a880ab032407380548193129c0018e250d2e3834080405580062324062826f094e032434a85350266037402a40c980062324062826f0cbe04cc02ac0550612000c6278c0b040e2cda062c4a7000609fc08980c50d2e37340c380f2818b044c001819f04fe129c0648e6102020fb409d8e6f00420b1c0628d990929031613f81130192000c25381011cde008416380bf1cc204ec11280c48193000c1b084a70266000c02582c71c1a01146f2865f0612031613f80c50226030e00184a70a6604cc06181b90ebe01742a540c584fe129c0018e250d2e061c08040c381b6012c329800307fd029e32f86c30d4a134c2609061045a106c3b383f7028a14fc34a82a5094e04646638df51e6208d2051c1b508f9028635f81a0811b2f441548ac08117012c06c808b20fa1bdc37081b102ce3764046879f074a0ce402580031db210cc1da87c0811b012c0d8800b0dee000c0fd81f905ee05641d2804a81171b3c319898d20fa139203fca9b01a100f606d8179014600f2001c3330005014e3219094807f13a4053402f8e5a407443a8455000e393a007c46f08ea27da002c52900fd000e0028053007e053c001800f0509000e01f8053029e000c145800f8da605ea001c08d042200fc029803104ea1b9c0f18003019a03da001c11703c60c0c33581d902ce033c07e818302e6051412180030d76325c6cc84431b09000e18180cf0cd6090c1ac800f1c86182c323808b076600bc3e880a1000629a2050c0a11581000e001870d0e063ac41bd8b4f16f207045f140a183d62aba046c0fd007e014c0078031058e371c08980a104ea1b9c35485271fe611cc1af86e51a960232050cdc7058e00fc0a7800f0516077c6ff868301420a6424783c48143044c16386e1011b0314061403f82f6014c0a786d3019210dc01f838704c219ac18180cf19ee105c07e84e703c6022c7f986d1042205146cc403f807e014c064811702260dcc0468211037a1b4c0a7800f0572028416683030196189c0ec87d3103a0c5c3a5873d0e8603e43f8848d034a214440388f7040e281207cc0311d9a200442482190fd9032e0a783fd00620ae43e9881d0baa0c5c400824d1091028601f80530192045c0898373011a08440de86d30be21b443528fbb0f0e0ecc3fd8449192e0784065855a807f014c064811702260dcc0468211037a044421b86c10c1a00fc067881d0fee2f0201fc60b0c1a1b0435d84f9001e3bc404580a1006a00fc115408d886e13e400782c71b2e27dc2ff808c819303e406483010d52042402984f9001e0b1c08b80fb0262380423785ff025e135207dc11701920b1c07c810900a6003c09480fb1b2e119c2368477194614bc097c71f011903ee2ff86e5011903e60a780530da6032418081090c960e1c1308dc70cd63fcc29380cf022e044c67b8425011503261088053029e03e418180cf1c9a0d6406440f982261b4c0a783870c961f4c3a08b31108903267788923007e19ac08b80fd037a1b4c27c800f0062022c36884cf192e00440058d8509e212a41f4897703b2189a045c4f90d761784438864680a7056c01886e90dda197c27c814f001e0ae407e8139042206f408b81e301160ff4064846908de11e409581ed09aa014c22583cb075603e409780fb069a1f1c47188451da202ac4c8880680a70ff4029804d07420e5c0138d6a8193213c01886e902b604e407e8131042206f404583fd0d82003c0dc8390811700c4374815b03c6044c09c8211037a03f4376865f09f2053c00782b90402032409882cd0d7a1b040fe81ef0722087c218819901163b142054199a12a066210fcc8307c214420f7c139042206e20ccc2b9006207f48108245103a00c415c83150e9e369c0f78199113d07be01882b90baa10841be8992819300c4374815b0402053c095813907ce078c10880fd0062050c0d980c91f1e157421781ef1039085640e825b0fa5080601886e902b6078c0f280310dd2056c08b80fd0dda197c27c814f001e092419782011de211a4237869b178a085435d84d507c623841e942158dd60f4a100c14f065e079401886e9022604e410881bd001e0ae416686c103fa09bc20541fd9146267c2ea896e83df00c415c87f70fa630242ea8ecc82b704a40ad41ed87fa00c437484cf0d761d1c1f981bd0782014a0adc1ed02b620720f6c0310dd204e410881bd01fa1bb432f84f9086e139c24c822903de044c66a8f6b03da191436884cf1b320da41ed8843079a339a0f7c6bd07c907b624c854f0a11056e0ad881a8333226c4398897090213641238409062a360427e40e3900e038c407415b829e0ae46e887d2829f04cc002c81d000a1f8a09cc021058d041e31d8fab033103de06783031c863c9c083813081c7123416740cb81961282062c21320fa038c110814f0f9a03dc0d58f9116862de4535816d018903de5528773158e2b0c52d80c5806602b470140c383da1f7406281ab018503165bf820716d9030e55d8acb040e2a5a051c29905c102861e583830c4d027e00d837900661ca483d40518b1a03da016c4a7018610a2007c11101421a143258139013e00c419986e70dda13dc27385351cf6014400784d501463c0c2738e0d02b6) (q (ReplayFast.packedGroup 6 0x1a6001805386723122028cc3b19ce397c0408d1e807f1874624403d80062f62018cc4308be41f461d402f817a428416b8dd6805b18041a8842a804f1f8c4078e11100d008613e827f03bd00661ef8313112100565d481ad1571003e0d3819a801706a442240038016012c00182450656085c00740038016012c001833101b5000e00183310015000e005804b000601cc37b8c0300060244010400f80e600f403586e08017044c0018019037a06e45ff8019037a06e4013802f005a002c01f872d006202cc43a801508aa18cc007800317022cac1dd8b53177a01a4667803301361bc2018c031000629fa01fc1b90062000c53f80b3030a06e40078003002e2e045a9806900f2000c0078b810e1a1c24379873300a601bc0ca81e90c462ef2017c0190372000c5664027805a002c00c80b302e600ba005c00b042200fc0dc8051005a00fc03a80b30a6a33bc0138214816706e40018c0280eb06e40018c030016000c03a90ab1a9642447624075837201460018b2b03fe2ef201fc00300320142016c00b042200b4089803e80a306e45e7403f800606e40488b2a805b00640dc863b0006044c01f802d04461982016c03f022600640dc800f000600b402882211702000c037c1c117cd014e83d8bf880a306e431d80b2807f044c00c81b90c76000c0288143030a05cc03a866100160d640fa81f70c6e06e400780031702044c0168111022e06e4001803f037206f431d80031cbe127201fc44b0386361457f402d8372000c5a940198422002e016800b058e040c018800f000641f43af81131632299c59c8b3d0a522a844f48019035601a45a082b30a762cec30c803f0f2d011e5498c5718ca2bbc5b4806f000900b6163802d090601ca016c00b0043000c595400b858e002c06d80530016192c33780a5058e0b14007800303be059c83e90ab131a1d7c0be8021005a011c2f880bf09120de41d9850f0f721e3415e875b03fe03c44c08c12817f00c40018a8503fe2a02023c2c7058a2a42016c003184207fc6064021800630ac0ff8c0e801700840058053017e0b1c162800303be05f401683870e8230c2010c00b00a602fc16382c50006351c01081df12ba011a005c0c509f2030c05282c70206000c50e80b3007a14ec14d80070012045c67c85c7089643040618103058e0294059829b0006287406284f90a7600f4005811719f2171c165844b00420a540c886e103f214747478053017e15fc02340c5817e0482061c2c700e6000c007907d014a0b1414680210be2077c0be90d1041a030c5d68c6d0f262bca029c0a5058e139c029907d089d014e27380a5058e03140298444818b0b1c27380210be202fc1628031000641f4047823b01b6352c252817102fa11a43af823f070e2a145ab8c2108be30aa05fc2c7004e02fc410864a817f0b140138133020e0b1c0078003175a008457981ab180631b40ef860302e2107463740b380061982035c0d91bb210d2031c16f18c9016e1d984f4806300c40018fd7159901461408027050500c6028806900621cb401288751fae00f40258e0d0006044c02d8063016602fc06183b918060b645954063804e018c035405b9fae009401e804b022600c43968875037a38340018c6518da315c5a0836b041a318405f834f01660e4c03540519fae003c0018b8080633f5c007800317023f5c0ba8025007a06f4001803116a62ffc02881c315fe071460081c100b62f9a01ec1b100e500c62f881751fae000c5a98e0d17f201a401881bd17fe00f429281c30bf22bfc5f983eb1dca10c41d9837107160d0c5f5405b837a012c018812d0282424c6e1811700b60f3478b405180062fac0d580508187000c62e820d167102fe0018bce816703b40c1828a812308345e74073801e000c5ff827b1599011e01887d3008e21144268e3710a5019612d80e2807b02445fc400f8366003c07a8064801f049c06d803d001e084201ec1b702260cb401e4065858a003e0898299000606cc33080731fae006438f829f053a00c408b89f7001e019427c8f2480d7009c001806a80eb0b1c273804b000605ec05982850162126c0998fab06e601d473d8fee8167139c001817b0cbe0fdc24c8695058e15340fb84f7009610dc0d980b3060a03f42068521022604ac0968f6b020a064c1ed84e106b502ce0dc8003058e012c40e87f717cd02a62a7879481232ffc2f98c008103119c73b407382fa051a033c2ef10890046008871f00e619b408584d480ab16542e0402d830241aa013c02d0006019c82880c704ee37943318055018a129c05f8f03071e009c1f78fbd0165019e02a80c5005a34ac0058874805b015429f80c502920b1c016404d898218c41e9402d80aa0314016868b0cfe09dc13e84a710ea001c29f8149037a105480e90b10e5a000c155813308aa353428e863102c60384088811703ae0134312862b1fde0b4c2f7404d8012001c0de872d000600c40268e59214a112c1b8809100cd0136001803102c20f2c0268152805b04ec0408055018a00b40544081894e000c06180551cd214c44fc865f1afa02041d184a71cd2000c02a85311d42032402582c702660c12064c055018a1d72061c0c30042012a061c0c9094e000c08080bf0436032c02a80c5005a1e241d782c70612030a065c0c900aa000c2538101043614c405f80c51d42) (ReplayFast.packedGroup 6 0x34050400f8576003c4a24043910a39c4449403f802600de0028140805b001425380130281003e00280770576003c49f401189b222ec6c18245048e0d5c435806e800700142538013031600140018f5f00a1000e001801109d202e2008c0050006025c251801305f600da001d00f0946126423286d30026000c54f868d005a0044307815f1eba021c025830e805b16e430080428007001480784a3094e1b4c32f8013000600442dc85bb1f82106c6cc84cf007600b2008c4a30da6004c78083d101d214e401f4003800a403c3698697048a129c24c865f03b2000c15282cd06060042025c0050026129c01d815e806f001425184991cbe1b4c0238c5300ee0f7401b403981fa129c23084f709d216ec05c800d034600fc307814d075a3d7201bc00512cd00ce00290b8803b040c2738062803700141404015900e3b8c42a4011809e21fa006c00d00123b5c03c400f8ace083c70b4005827e0054002808f00950016008833900960174029907d03ba00cc00286f7001d0056008833900960174029875f20fa0074081805f006e063400d8039151a077400a4039864a030a00dc011003a00dc66f804b0206017c19a833900ba014c3af907d0276065c00d803380220ce4025805d00a61d7c83e8032806f00dc19280bf010a04ec0cb4037864a0ab2019c17d02e207740b38339009600140c681a7001e02dc01c8037155a2b8455080d90066035402d40038006029a061c00302ad02fe00187008173000c38a40b780061822059c003031d02b600185a8813f000c25f409d800609b204dc0031f8d025600187a48127000c3cc4091800606fa046c0030411022e00185da810f000c3b0408580062c3a040c0031e0d01fe0018eb480f7000c36640798006337203ac003196101ce0018c3280e3000c61b406f800630f2035c003183101a60018bd080cf000c59a406380060462030c0031601015e0018bbe80ab000c60a404780063102014c00318710046001804b003a015c081805f05920cdc09d832900c204540318ce9098e011c014907d026a142c1588055002202da02ac003022a0f3c36787bf059208ec24b8f7b08ca3ebc371806700aa182c215816507f5019e03f826304962012031c029013a02dc13c823a80c3000c081907d0232055c27390ab00cd017e001804b01b21bdc78340578006012c1bf805701160ca4156401d83b60074407800306520ce4025805f0dde0ba4046405f8006012c0ce82e90c0d0076001801d00960afc407405597de000c5ea81ad1589011e0018176802b0014025804719be0052023c3350037012c0a5801b0b5a06b40318a928037012c02a801b035a1d7402340058096059c0c0817102fa00140a58055003606b45498c5718ca2da402386cf168207fc04f8c13042619e200dcaeb15de2bb452f8aad0a560de400d80330a8a41da02ac04b00aa06b45758aed14be2ab401980ad021a0c9457440559526011c06a86cf1681001602580d90a760ecc02a80030c122ae45cf8b93169200dc4ba8033000a1d6427a8d0304ae41ea01ccaeb034e2e7a01bcba5034e2bb2012c13f004900d635289a2804b00940098137084e13ec2688836804b20740428854800317c42ee85e1004a059c03486050c161b0401f800300022f5c5ea8bd1157e0edc01a8afb039a2d2c05c81bb14f100d600180010a4a2afc5ea8307006a2d2c53c80170ad10096001802500961b6c1644025800600943698bde804b178402f80251e4600d40018bdf169629e4302835c804b000c02f803900d2181435d86c117ae01845a5816d02d629e45df8025006e03b42c54061800617745e88afb01723cc4030800d02ba071c5b88ce90bd901a60018bde80bf000c5ef85e100721814360805f1e46000c04a80570b0e1fa43f78007026621d414584b312460b5c3f34035800600d42c3805680bf000c3f487ef0fda047c3ea813303c6203414487e705ae3052029c0030039014600186d3003900f601a8f1b012500e675480130db204dc01c8003012a13145834039826e1f8c00181371d521b6421384fb0cf6025458d8b0680630b7c16e87e48003000c0008c4906722f6200fc0e50fa500060018bd9000600e40018c490062311c5ec860d0006007c0d78b59172a070c5828001038230d201cc031188e2a443068c48806300c401c803d02e201ca018c00316b200c45ec403f8006015a018c03900e6000c01c8051150e00fc61f818118f600c2028c0530073000c0348a35146e00e4543802500a22d640ba807b1f7a073c68340518006014201cc003009200e45ac805197b2000c0d781c5172900e6001806915c600fc01c85cb17b206bc0b88d3b1a0e2e547a28555039201c461a80cf00a20c0c2eb87f280a3000c01f8c3f18f6310c01c85cb146e1fac02f865100a101a60018b0503962e540d78bd8807f000c01f8bd880a705fc039403f800600fc02981ae807f000c5ca806b02e201ba01cc00300722c140b3803d00d2077c0d781cb172900e60018bd9000600e4543816700ea34ec5ac8169182e0cd401f4075800600e45438c4309de05b45ac8cdf010e2e540e48c3480e701a40ef403980062f640018167146a28dc0398d0700723d12039c00302ce01a40ef81af172a01be0e28b5880d701a4035405380a6000c037403f807e0792037c72f189101ae00183f91891))) (q (ReplayFast.packedGroup 6 0x1f4c0078003109e004c4258cf30ea6364c63c84b1202a21147e28836801f009c4284005800e201c02180050f0a1d5485040058026212c24680d309fe135c00280131096123402184ff09b620dc0078841074e135c63c8845000e201c12882d7014a02bc3e788db0fc603bc437808a801f004c425848d09fe136c41b8c79108a3854003880708121014427882b1a92000c4284007801e010c00987e310960b7401487f1000e1f4c05d848d04ca3d5a003c029000e214402187f1001e1f8c16e866b018e000c2538277008a00b417f80ef04b2015a014c00f0fc6004c4258e1f001e1f8c02182dd00521f4c001884f0026031c425802b1ce639847f58059105640543c28755063203bc16086a90d5e0bfc04a402b814a02c44228c7909b21204281878512f2082c4bf4029801e016c009c0130055003e014885102661f4c09b800f000100a6001884f060604dc42581e3010604cc3e980cf0cd613dc021802904ea248c0a8802f101e0b440188841007e013c80a8363105500fe021880f0f0a1d540778f74806310242e88e150e6e0752017c0830cd613dc7f9809b0b96063402081d30e6e013a014c04300060c0c09b884b02661f4c0f180cf0cd613dc3f8804504ca00a4168880f1a8e3fcc04d82f506ca01043488693045211f442289ed142605b407f40298606078c067866b09ee2f045068be700d21a4c23e80ef1fe6010404d40078fe2001c337802b10960a1c337802b109619ac27b804302661f4c0148266800f19bc02182d105ba203c3f18133000d00a6249874f0ea609ac6c9882b18f213fc70a884509b60ff41b38836801f009c01b8303008619bc3a0802f101e0b443378027006e010c1818741005e03bc00786a50d42203c33584f910961f4c1348c85117600a402a85d50e961d3c25784db007e00f41fe87431b4e0a4441b857506ce081c0398a4f1055009e09e813305850006021825d0cde034c24980270062212c01b8e37108a157c42a8303005e03bc45d802900e2003c2ea84db007e00043758e7b12420ff420f88368063010c337813700561f8c7d68854804f010c3378027008e04dc0158030808f0b3406980430cde212c01b8e37108a00bc16f8854805f139c21b84f9020601ec0238d471fe601fc25c803f0bba07cc09187a6804f010c168880e802321543e98043023600444078027057609dc33180c70e8a079c025401189ce1f4c0588010805700ac09b813d0fa6214402187e31fd204f43e9804310a209a403f81e7005e201c0f9805d1b22369c3a78e5680bb02940558255108900be02182690cae00ba015c851027a1f4c1668043026e1f8c7ed880f05fe00ac403405b81a600da029c0bd0ef21df439e8da7043a080c75640519b4e4214389404fa02a31e44158d1f10890016002809e809b00144d8404b800a3cd2023c0051fe9011600281e48087001440e403f800a1bb201ec005051500ee00282848073001437340358d6e1ad42298898806704b403040018bfe0002016c00503ca0be2015d09d0eed008612c875680330014160806900aa09d40ef40118206018a007c0050d3e390c376835f00031834000400d84a20d52003c005000d002600284c1195e25cc37483f6800f0a2c1b24003800e23fc00190c3007d000e00286d30006001c2bf807d11fe004c028881d0fa601948064007800a000c369865f0032001c14080090d2a00340268f5c801b001400186d30cbe0064003828100121a546a3800d0bb2003c78680050032001c14086d30026231c01b400f8eba0272004c6d30d1615cc06f8ea0800f006400680030da6197c00384b50d2a19542f085730bfa0044750400780321a2c0aa800d00061b4c32f84f721461cb480e875d0a7e013402280070012353473388d50266382404c9003006633ec389839b0c020004282800f15ea2bf40b68a60801f00140074019801a000c369865f1cd21a643b38633075e0232008c0c1054202b4048400d8da60034001865f204e1a7413b803f0da6426c32f869d04ee1a5427b80cf06061a7c6f08803118e078c26580a30c1e14f401e839a801b000c00686d30cbe409c34e8021000a1b4c001865f204e1a74006827f0d2a053480e853f035e3dac22a836f0266147401a810300e9003e40e8013057623cc47d88f511ce022486188aa801b001436980030cbe409c34e817d0501000e002800d0006129c009800f03164032007c00d002612644c984a7113e02ac001847f0da6197c007894b133638f448d82cd11b5003e00780130006003436984991326129c44f80ab00ce043c27b828d006e00e429180b2801f003c00684a3094e126400980110b9626144bd889f13261db44c74011801a000c25184a709321b4c00990c5201a26144bd889f13260cfc055806f0056019a007c005094e1194009800e801b0014253846500260034007c8d50bc2133c0af803b07f50036369800d0d860b3473385cb005a1a7c86180030946129c24c800f00220b0401c40118da61264001800d0d860b3423f884509b23f42007c2f3001e004445d80431305003601690c30006128c253849908fe1b4c009800d05e6003c27f877b085615940238845003202ac80b8440801b134c26086d32186000c253849908c213dc01c800d009602cc4a2404b8006430c24c80390582129c7a9824504b6091c2098872801b) (q (ReplayFast.packedGroup 5 0x35e441b80510f750006002800b000e034c00088510036040c0018855100e196c02182db048a1e8c00a872111ae212c6d38203004a213c8188c9301ae20ac22880490b060d247d3883708062102005c00701a6002401b80070012212c0008851000a09d43f8800310aa010c005800310aa010c16f800d000221440c484e7086e0bf406780fd09f200141228043001e39141ed80190125003e006800110a2001413a8007048a010c00e8419014a1242006c00910960004428800504ea1fc4003824500062154021880f01de0b5435188e901d61e8418b8d6f108a136c052874f08ba20dc6d387ad06a620aa004c00110a200940044001800a091400188550086000442580251aa6213a000c0070cde034c00280010075002e4228c790f0a1d544b24001800621540218005048a000416f902a8003000c42a804305be001c000820f040a000c42a80431f3e1f8c485880f1b8e020c17e863f0cde1d040698005007a13ec01c82450916302c59b81f1044602d40c18b5d1dd62ba45458841002e354c25584de800f1f4c00787d3027a212c002827704fe201c00387f0800b000c42a800510a2010c16f800d109e0094425901f1d5601b4005400d800a214400188551f3a010a005c00510a2000c42a80430016009409e884f21161f4a005c7e3000a09c44284005800a0026427800310aa010c16f85cf0012096c18d8fed0e961d4c3f18d7b1b2604dc01a884a8013000c42a80430fa6004409e8133108a212c39f87e2800b000c42a8043004a212c002880700121f4c00884a7108a31e43bc87850eaa002c3f18f3708ae203c011833d001a1fc42bf8505023a1ecc80b400d800621540108042801701b4004c025109600244228c790ef6159426c848d01a6001440386630086096c0058d6501fe110431d8dfd105610641bc83770afe25746118621178d00260698025006e010c12d849909ce10dc00288070cc60094425800309f203f40678229001a0134054801305fa0fc420b80088027010c001885505be203c07780eb062e015403584af0e9600cc0e587430525003607e804304b6001440380251096000c42a800d101e03bc07587a109b602940408836801b033c27c82fd0b4d0016012884b0006215402180050fe2001c246800c800f010c127800310aa0044422848106a900160018855004a212c00287d3000e004442284811c36007a008c7d3000604cc00887e2800f000c42a84af095a049407240058086000c42a842d101e040c123857f0cb60b6c012884b091a22dc4fe805305820ff463c84ff108a135c26d8499106e1c4c2e984bb047a111c34d40038086001c4038247000a) (ReplayFast.packedGroup 2 0x188550086002c4038001085a203a000c001108a0014004884a800b001c243800310aa002c403865b00860b6c0028245116e014c63c40018006215400588070cb6010c16d8007000a091400087e3026e212c24688b70582014c27f84ad09b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23596 : (runProg 6 (evenMask 217) (s23596,get4 s23596 0) p23596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h72 h78 h80 h82 h87 h90 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := (R u82 Z883 82)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u23 := (R (R (R (R (R Z4824 u8 8) u62 62) u72 72) u87 87) u126 126)
  have good : Claims4 f s23596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4844 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1311 26),Z6434,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2051,(R (R Z7686 u24 24) u64 64),Z2051,Z2051⟩,Z2869⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z5021,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1460 u90 90),(R Z6838 u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u43 Z2243 43),Z3083⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5471 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1614,Z7128,Z1614,Z1614⟩,(R (R Z2459 u16 16) u64 64),Z3352⟩,⟨⟨(R u82 Z1028 82),(R (R Z5816 u62 62) u126 126),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1866,(R (R Z7577 u24 24) u64 64),Z1866,Z1866⟩,Z2673,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4868 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1387,Z6498,Z1387,Z1387⟩,⟨Z2083,(R Z7753 u64 64),Z2083,Z2083⟩,Z2886⟩,⟨⟨(R u65 Z449 65),Z5050,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R (R Z6916 u64 64) u70 70),Z1503,Z1503⟩,(R u107 Z2275 107),Z3105⟩,⟨⟨(R Z748 u16 16),(R (R Z5705 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1656,(R Z7231 u24 24),Z1656,Z1656⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3463⟩,⟨⟨(R Z1093 u81 81),(R (R Z5866 u62 62) u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1889,Z7621,Z1889,Z1889⟩,Z2731,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,(R Z6626 u64 64),Z1411,Z1411⟩,⟨Z2177,(R Z7786 u64 64),Z2177,Z2177⟩,(R u26 Z2962 26)⟩,⟨⟨(R u107 Z542 107),Z5276,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1530 26),(R (R Z6974 u24 24) u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u109 Z2316 109),Z3246⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5733,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R Z1753 u33 33),(R Z7289 u64 64),(R Z1753 u33 33),(R Z1753 u33 33)⟩,(R u113 (R u82 Z2558 82) 113),Z3578⟩,⟨⟨(R u23 Z1159 23),(R Z6046 u70 70),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1980,(R Z7644 u24 24),Z1980,Z1980⟩,(R Z2782 u126 126),Z3886⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4942,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1428 26),(R Z6736 u24 24),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2226 107),(R Z7839 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 Z597 80),Z5311,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1582,(R (R Z7000 u64 64) u70 70),Z1582,Z1582⟩,(R u109 Z2357 109),Z3310⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5769,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u43 Z1789 43),Z7550,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2651,Z3641⟩,⟨⟨(R (R Z1250 u72 72) u87 87),Z6206,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2023,(R Z7661 u24 24),Z2023,Z2023⟩,Z2821,(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4848 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1319 26),(R Z6454 u24 24),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2057,Z7706,Z2057,Z2057⟩,Z2873⟩,⟨⟨(R u23 Z320 23),Z5026,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1464,(R Z6855 u64 64),Z1464,Z1464⟩,(R u43 Z2247 43),Z3091⟩,⟨⟨(R u109 Z660 109),(R (R Z5661 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1621,Z7145,Z1621,Z1621⟩,(R u80 Z2480 80),Z3372⟩,⟨⟨Z1032,Z5836,Z1032,Z1032⟩,⟨Z1875,Z7588,Z1875,Z1875⟩,Z2678,Z3773⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4873 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1393,Z6534,Z1393,Z1393⟩,⟨Z2092,Z7759,Z2092,Z2092⟩,Z2891⟩,⟨⟨(R u26 Z473 26),Z5197,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1509,(R Z6951 u70 70),Z1509,Z1509⟩,Z2294,(R u109 Z3147 109)⟩,⟨⟨(R u80 Z755 80),Z5711,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1661 80),(R Z7236 u24 24),(R u80 Z1661 80),(R u80 Z1661 80)⟩,(R u49 Z2525 49),Z3498⟩,⟨⟨Z1104,Z5870,Z1104,Z1104⟩,⟨(R u109 Z1924 109),(R Z7629 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2755 u62 62),Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4895 u8 8) u72 72),Z141,Z141⟩,⟨(R u26 Z1415 26),(R Z6650 u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2202,(R Z7793 u64 64),Z2202,Z2202⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u107 Z551 107),Z5284,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u78 Z1559 78),(R (R Z6978 u24 24) u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u109 Z2322 109),Z3258⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),Z5744,(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨Z1768,(R Z7500 u64 64),Z1768,Z1768⟩,(R u113 Z2603 113),Z3613⟩,⟨⟨(R u23 Z1163 23),(R Z6062 u70 70),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z1991 u70 70),(R Z7648 u24 24),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R Z2786 u126 126),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4992,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1432,(R Z6794 u24 24),Z1432,Z1432⟩,⟨(R u107 Z2230 107),Z7849,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 Z604 80),Z5372,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u23 Z1586 23),(R (R Z7015 u64 64) u70 70),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u109 (R u78 Z2364 78) 109),(R Z3314 u126 126)⟩,⟨⟨Z997,Z5780,Z997,Z997⟩,⟨(R u107 Z1827 107),(R Z7563 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2659,Z3684⟩,⟨⟨(R u26 Z1255 26),(R Z6232 u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2029,(R Z7669 u24 24),Z2029,Z2029⟩,(R Z2836 u87 87),(R (R Z4789 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4859 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 (R Z1329 u18 18) 26),(R Z6466 u24 24),(R u26 (R Z1329 u18 18) 26),(R u26 (R Z1329 u18 18) 26)⟩,⟨Z2066,Z7728,Z2066,Z2066⟩,Z2877⟩,⟨⟨(R Z348 u72 72),(R (R Z5034 u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1489,(R Z6877 u64 64),Z1489,Z1489⟩,(R u43 Z2251 43),Z3096⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5670 u62 62) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1626,(R Z7151 u64 64),Z1626,Z1626⟩,(R u49 Z2491 49),Z3380⟩,⟨⟨(R u23 Z1045 23),(R (R Z5848 u62 62) u126 126),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1880,Z7593,Z1880,Z1880⟩,(R u113 Z2712 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4878 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1398,(R Z6566 u64 64),Z1398,Z1398⟩,⟨(R Z2100 u72 72),(R Z7768 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z498 78),Z5248,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1515,(R Z6961 u70 70),Z1515,Z1515⟩,(R u45 Z2307 45),(R Z3232 u64 64)⟩,⟨⟨Z776,Z5717,Z776,Z776⟩,⟨(R u80 Z1665 80),Z7255,(R u80 Z1665 80),(R u80 Z1665 80)⟩,(R u113 Z2550 113),Z3506⟩,⟨⟨Z1125,Z5978,Z1125,Z1125⟩,⟨(R Z1939 u97 97),(R Z7634 u24 24),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R Z2760 u62 62),Z3868⟩⟩,⟨⟨⟨Z165,(R (R (R (R Z4901 u8 8) u62 62) u72 72) u126 126),Z165,Z165⟩,⟨Z1419,Z6694,Z1419,Z1419⟩,⟨(R u43 Z2212 43),Z7820,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R u107 Z558 107),Z5298,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1574 23),(R Z6990 u70 70),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u109 Z2326 109),Z3263⟩,⟨⟨Z936,(R (R Z5750 u62 62) u126 126),Z936,Z936⟩,⟨Z1772,(R Z7508 u24 24),Z1772,Z1772⟩,(R u113 Z2614 113),Z3617⟩,⟨⟨(R u23 Z1167 23),(R Z6074 u70 70),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z1995 u70 70),(R Z7652 u24 24),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u23 Z2797 23),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4999,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1446,Z6816,Z1446,Z1446⟩,(R u107 Z2235 107),Z3067⟩,⟨⟨(R u80 Z610 80),Z5387,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u23 Z1590 23),(R Z7034 u70 70),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3321⟩,⟨⟨(R u82 Z1016 82),(R (R Z5786 u62 62) u126 126),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1837,(R Z7569 u24 24),Z1837,Z1837⟩,Z2664,Z3715⟩,⟨⟨Z1292,Z6374,Z1292,Z1292⟩,⟨Z2041,(R Z7675 u24 24),Z2041,Z2041⟩,Z2840,(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4864 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1381,(R Z6482 u24 24),Z1381,Z1381⟩,⟨Z2077,Z7738,Z2077,Z2077⟩,Z2882⟩,⟨⟨(R Z352 u87 87),Z5042,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1497,(R Z6906 u70 70),Z1497,Z1497⟩,(R u107 Z2271 107),Z3101⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5685 u62 62) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z7226 u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2508 113),Z3437⟩,⟨⟨Z1077,(R (R Z5860 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1885,Z7612,Z1885,Z1885⟩,(R u113 Z2719 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4882 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,Z6594,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7775 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2942⟩,⟨⟨Z512,(R (R Z5266 u62 62) u126 126),Z512,Z512⟩,⟨Z1519,(R (R Z6970 u64 64) u70 70),Z1519,Z1519⟩,(R u45 Z2311 45),Z3238⟩,⟨⟨(R u80 Z809 80),(R (R Z5723 u62 62) u126 126),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1671 80),(R Z7277 u64 64),(R u80 Z1671 80),(R u80 Z1671 80)⟩,(R u113 Z2554 113),Z3559⟩,⟨⟨(R u82 Z1132 82),Z5990,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1962,(R Z7640 u24 24),Z1962,Z1962⟩,Z2773,Z3882⟩⟩,⟨⟨⟨Z181,Z4932,Z181,Z181⟩,⟨(R u26 Z1424 26),(R Z6718 u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2222 43),Z7830,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z587 u16 16),(R (R Z5305 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1578,(R Z6994 u70 70),Z1578,Z1578⟩,(R u45 Z2330 45),Z3298⟩,⟨⟨Z971,(R (R Z5759 u62 62) u126 126),Z971,Z971⟩,⟨(R Z1779 u97 97),Z7535,(R Z1779 u97 97),(R Z1779 u97 97)⟩,Z2628,Z3632⟩,⟨⟨Z1240,Z6178,Z1240,Z1240⟩,⟨Z2018,(R Z7656 u24 24),Z2018,Z2018⟩,Z2815,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5010 u62 62) u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1456,(R Z6820 u24 24),Z1456,Z1456⟩,(R u107 Z2239 107),(R Z3077 u64 64)⟩,⟨⟨(R u45 Z633 45),Z5409,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1602,Z7099,Z1602,Z1602⟩,(R u109 (R u107 Z2421 107) 109),Z3325⟩,⟨⟨Z1021,Z5808,Z1021,Z1021⟩,⟨Z1853,(R Z7573 u24 24),Z1853,Z1853⟩,Z2669,Z3758⟩,⟨⟨(R (R Z1304 u81 81) u90 90),Z6410,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2047,(R (R Z7681 u24 24) u64 64),Z2047,Z2047⟩,Z2852,(R (R Z4839 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4845 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1313 26),Z6442,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2052,(R (R Z7687 u24 24) u64 64),Z2052,Z2052⟩,Z2870⟩,⟨⟨Z300,Z5022,Z300,Z300⟩,⟨(R Z1461 u90 90),Z6844,(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u43 Z2244 43),Z3085⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5508 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1617,(R Z7136 u64 64),Z1617,Z1617⟩,(R (R Z2460 u16 16) u64 64),Z3353⟩,⟨⟨(R u82 Z1029 82),(R (R Z5826 u62 62) u126 126),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1867,Z7579,Z1867,Z1867⟩,Z2674,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4869 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1388,Z6506,Z1388,Z1388⟩,⟨Z2086,Z7754,Z2086,Z2086⟩,Z2887⟩,⟨⟨Z455,(R (R Z5052 u62 62) u126 126),Z455,Z455⟩,⟨Z1505,(R Z6946 u70 70),Z1505,Z1505⟩,(R u107 Z2276 107),(R u45 Z3121 45)⟩,⟨⟨(R Z749 u16 16),(R (R Z5707 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1657 80),(R Z7233 u24 24),(R u80 Z1657 80),(R u80 Z1657 80)⟩,Z2522,Z3464⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z5867,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1890,Z7623,Z1890,Z1890⟩,Z2734,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4891 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1412,Z6630,Z1412,Z1412⟩,⟨Z2178,Z7787,Z2178,Z2178⟩,Z2975⟩,⟨⟨(R u107 Z545 107),Z5280,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1547,(R (R Z6975 u24 24) u70 70),Z1547,Z1547⟩,(R u109 Z2317 109),Z3250⟩,⟨⟨(R u82 Z921 82),Z5734,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1754 u33 33),(R Z7489 u24 24),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2576 49),Z3589⟩,⟨⟨(R u23 Z1160 23),(R Z6050 u70 70),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1981,(R Z7645 u24 24),Z1981,Z1981⟩,Z2783,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4946,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1429 26),Z6740,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2227 107),(R Z7842 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z599,Z5353,Z599,Z599⟩,⟨(R u23 Z1583 23),(R Z7005 u70 70),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u109 (R u78 Z2359 78) 109),(R Z3311 u126 126)⟩,⟨⟨(R Z986 u81 81),(R (R Z5772 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u107 Z1815 107),(R Z7551 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2652,Z3654⟩,⟨⟨(R (R Z1251 u72 72) u87 87),Z6214,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2025,(R Z7662 u24 24),Z2025,Z2025⟩,Z2827,(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4854 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1320 26),(R Z6458 u24 24),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2060,(R Z7711 u64 64),Z2060,Z2060⟩,Z2874⟩,⟨⟨Z341,(R (R Z5027 u62 62) u126 126),Z341,Z341⟩,⟨(R Z1465 u90 90),(R Z6862 u64 64),(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R u43 Z2248 43),Z3093⟩,⟨⟨(R u109 Z663 109),Z5662,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1622 u87 87),Z7146,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u80 Z2481 80),Z3373⟩,⟨⟨Z1040,(R (R Z5837 u62 62) u126 126),Z1040,Z1040⟩,⟨Z1876,Z7589,Z1876,Z1876⟩,(R u49 Z2682 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1394,Z6542,Z1394,Z1394⟩,⟨(R Z2097 u72 72),(R Z7762 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2892⟩,⟨⟨(R u26 Z475 26),(R (R Z5206 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1510,(R Z6957 u70 70),Z1510,Z1510⟩,(R u45 Z2299 45),(R u109 Z3150 109)⟩,⟨⟨(R u80 Z756 80),Z5712,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1662,(R (R Z7237 u24 24) u64 64),Z1662,Z1662⟩,(R u49 Z2528 49),Z3500⟩,⟨⟨Z1105,(R (R Z5871 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u109 Z1925 109),Z7630,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2757,Z3863⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),Z161,Z161⟩,⟨(R u26 Z1416 26),Z6658,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2203,(R Z7795 u64 64),Z2203,Z2203⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u107 Z554 107),Z5287,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z6980 u24 24) u70 70),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u109 Z2323 109),Z3260⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R Z5745 u62 62) u126 126),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1769,(R Z7503 u24 24),Z1769,Z1769⟩,(R u113 Z2604 113),Z3614⟩,⟨⟨(R u23 Z1164 23),(R Z6066 u70 70),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z1992 u70 70),(R Z7649 u24 24),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2787,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4993,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1433,(R Z6806 u24 24),Z1433,Z1433⟩,⟨(R u107 Z2232 107),(R Z7850 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z605,Z5379,Z605,Z605⟩,⟨(R u23 Z1587 23),(R (R Z7021 u64 64) u70 70),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3315⟩,⟨⟨Z998,(R (R Z5781 u62 62) u126 126),Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z7566 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2661,Z3690⟩,⟨⟨(R u26 Z1257 26),Z6350,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2032,(R (R Z7672 u24 24) u64 64),Z2032,Z2032⟩,(R Z2837 u87 87),(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4860 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1360,(R Z6474 u24 24),Z1360,Z1360⟩,⟨(R Z2072 u8 8),(R Z7729 u64 64),(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2879⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5036,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1490,(R Z6880 u64 64),Z1490,Z1490⟩,(R u43 Z2252 43),Z3097⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5671,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z7215 u24 24),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3432⟩,⟨⟨(R u23 Z1046 23),(R (R Z5855 u62 62) u126 126),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1881,(R Z7596 u64 64),Z1881,Z1881⟩,(R u113 Z2713 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4879 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,Z6574,Z1399,Z1399⟩,⟨(R Z2101 u72 72),Z7771,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2928 113)⟩,⟨⟨Z500,Z5253,Z500,Z500⟩,⟨Z1516,(R Z6964 u70 70),Z1516,Z1516⟩,(R u45 Z2308 45),(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5718,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u80 Z1667 80),(R Z7256 u64 64),(R u80 Z1667 80),(R u80 Z1667 80)⟩,(R u113 Z2551 113),Z3517⟩,⟨⟨(R u82 Z1126 82),(R Z5982 u24 24),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1943,(R Z7636 u24 24),Z1943,Z1943⟩,Z2764,Z3875⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4902 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1420,(R Z6698 u64 64),Z1420,Z1420⟩,⟨(R u43 Z2213 43),(R Z7822 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨Z565,Z5300,Z565,Z565⟩,⟨Z1575,(R (R Z6991 u64 64) u70 70),Z1575,Z1575⟩,(R u109 Z2327 109),Z3295⟩,⟨⟨(R u23 Z941 23),Z5754,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1774,(R (R Z7511 u24 24) u64 64),Z1774,Z1774⟩,(R u113 Z2616 113),Z3618⟩,⟨⟨(R (R u23 Z1171 23) u24 24),(R Z6086 u70 70),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z1996,(R Z7653 u24 24),Z1996,Z1996⟩,Z2801,(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5000 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1447,(R Z6817 u64 64),Z1447,Z1447⟩,(R u107 Z2236 107),(R Z3073 u64 64)⟩,⟨⟨Z615,(R (R Z5395 u62 62) u126 126),Z615,Z615⟩,⟨Z1591,(R (R Z7036 u64 64) u70 70),Z1591,Z1591⟩,(R u109 (R u107 Z2409 107) 109),Z3322⟩,⟨⟨(R u82 Z1017 82),(R (R Z5788 u62 62) u126 126),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1847,(R Z7570 u24 24),Z1847,Z1847⟩,Z2665,Z3716⟩,⟨⟨Z1293,Z6386,Z1293,Z1293⟩,⟨Z2043,(R (R Z7677 u24 24) u64 64),Z2043,Z2043⟩,Z2841,(R (R Z4798 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4865 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1382,(R Z6486 u24 24),Z1382,Z1382⟩,⟨Z2078,(R Z7740 u64 64),Z2078,Z2078⟩,Z2883⟩,⟨⟨(R u1 Z414 1),(R (R Z5045 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R Z6907 u70 70),Z1499,Z1499⟩,(R u107 Z2272 107),Z3102⟩,⟨⟨Z724,(R (R Z5700 u62 62) u126 126),Z724,Z724⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z7227 u24 24),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),Z3439⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R (R Z5862 u62 62) u126 126),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1886,Z7614,Z1886,Z1886⟩,(R u113 Z2720 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4884 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,(R Z6598 u64 64),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7778,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨(R u43 Z519 43),Z5267,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1520 26),(R (R Z6971 u24 24) u70 70),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u109 Z2313 109),Z3239⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5725,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1673,(R Z7282 u64 64),Z1673,Z1673⟩,(R u113 (R u82 Z2555 82) 113),Z3564⟩,⟨⟨(R u82 Z1134 82),Z6014,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1964,(R Z7641 u24 24),Z1964,Z1964⟩,Z2776,Z3883⟩⟩,⟨⟨⟨Z187,Z4934,Z187,Z187⟩,⟨(R u26 Z1425 26),(R (R Z6719 u24 24) u70 70),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2223 43),(R Z7831 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z588 u16 16),Z5307,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1579,(R Z6996 u70 70),Z1579,Z1579⟩,(R u45 Z2331 45),Z3299⟩,⟨⟨Z982,Z5763,Z982,Z982⟩,⟨(R Z1780 u97 97),(R Z7538 u64 64),(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2645,Z3633⟩,⟨⟨Z1242,Z6182,Z1242,Z1242⟩,⟨Z2020,(R Z7657 u24 24),Z2020,Z2020⟩,Z2816,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z5016,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1457,(R Z6821 u24 24),Z1457,Z1457⟩,(R u107 Z2240 107),(R Z3078 u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z5410 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1605,(R Z7109 u24 24),Z1605,Z1605⟩,Z2435,Z3328⟩,⟨⟨Z1022,(R (R Z5809 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1856,(R Z7574 u24 24),Z1856,Z1856⟩,Z2670,Z3759⟩,⟨⟨(R (R Z1305 u81 81) u90 90),Z6414,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2048,(R Z7682 u24 24),Z2048,Z2048⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4840 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4846 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u26 Z1314 26),(R Z6446 u64 64),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2054,Z7693,Z2054,Z2054⟩,Z2871⟩,⟨⟨Z315,Z5023,Z315,Z315⟩,⟨(R Z1462 u90 90),(R Z6847 u64 64),(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R u43 Z2245 43),Z3089⟩,⟨⟨(R u109 Z657 109),Z5653,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1619 u87 87),Z7141,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u80 Z2476 80),Z3357⟩,⟨⟨(R u82 Z1030 82),(R (R Z5830 u62 62) u126 126),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1869,Z7580,Z1869,Z1869⟩,Z2676,Z3764⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4871 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1391,Z6514,Z1391,Z1391⟩,⟨Z2087,Z7755,Z2087,Z2087⟩,Z2888⟩,⟨⟨Z459,(R (R Z5054 u62 62) u126 126),Z459,Z459⟩,⟨Z1506,(R (R Z6947 u24 24) u70 70),Z1506,Z1506⟩,(R u107 Z2277 107),(R u109 Z3143 109)⟩,⟨⟨Z750,Z5708,Z750,Z750⟩,⟨(R u80 Z1659 80),(R Z7234 u24 24),(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u49 Z2523 49),Z3465⟩,⟨⟨Z1095,(R (R Z5868 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R Z7626 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2750,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,Z6638,Z1413,Z1413⟩,⟨Z2195,(R Z7790 u64 64),Z2195,Z2195⟩,Z2986⟩,⟨⟨(R u107 Z547 107),Z5281,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u78 Z1548 78),(R (R Z6976 u24 24) u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u109 Z2319 109),Z3252⟩,⟨⟨(R u82 Z922 82),(R (R Z5741 u62 62) u126 126),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1755 u33 33),Z7491,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2579 49),Z3591⟩,⟨⟨(R u23 Z1161 23),(R (R Z6054 u24 24) u70 70),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1983,(R Z7646 u24 24),Z1983,Z1983⟩,(R Z2784 u126 126),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4949,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1430,(R Z6752 u24 24),Z1430,Z1430⟩,⟨(R u107 Z2228 107),(R Z7845 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 Z602 80),Z5360,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1584,(R (R Z7008 u64 64) u70 70),Z1584,Z1584⟩,(R u109 Z2360 109),(R Z3312 u126 126)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5776,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u107 Z1818 107),(R Z7556 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2653,Z3672⟩,⟨⟨(R (R Z1252 u72 72) u87 87),Z6218,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2026,(R Z7663 u24 24),Z2026,Z2026⟩,Z2830,(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4856 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1323 26),(R Z6462 u24 24),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2061,(R Z7717 u64 64),Z2061,Z2061⟩,Z2875⟩,⟨⟨Z344,Z5031,Z344,Z344⟩,⟨Z1466,(R Z6868 u64 64),Z1466,Z1466⟩,(R u43 Z2249 43),Z3094⟩,⟨⟨(R u109 Z664 109),Z5667,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1623 u87 87),Z7147,(R Z1623 u87 87),(R Z1623 u87 87)⟩,Z2482,Z3375⟩,⟨⟨Z1042,(R (R Z5841 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1877,Z7590,Z1877,Z1877⟩,(R u49 Z2688 49),Z3794⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4875 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1395,Z6550,Z1395,Z1395⟩,⟨(R Z2098 u72 72),Z7764,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2893⟩,⟨⟨Z489,Z5207,Z489,Z489⟩,⟨Z1513,(R (R Z6958 u64 64) u70 70),Z1513,Z1513⟩,(R u45 Z2300 45),(R u109 Z3151 109)⟩,⟨⟨(R u80 Z758 80),(R (R Z5715 u62 62) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1663 80),Z7244,(R u80 Z1663 80),(R u80 Z1663 80)⟩,(R u49 Z2530 49),Z3501⟩,⟨⟨Z1115,(R (R Z5872 u62 62) u126 126),Z1115,Z1115⟩,⟨(R u109 Z1930 109),(R Z7632 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2758 u62 62),Z3864⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4897 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u26 Z1417 26),Z6674,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2204,(R Z7796 u64 64),Z2204,Z2204⟩,(R Z2996 u90 90)⟩,⟨⟨(R u107 Z556 107),Z5289,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R (R Z6981 u24 24) u64 64) u70 70),Z1572,Z1572⟩,(R u109 Z2324 109),Z3261⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),Z5746,(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨Z1770,(R Z7506 u24 24),Z1770,Z1770⟩,(R u113 Z2605 113),Z3615⟩,⟨⟨(R u23 Z1165 23),(R Z6070 u70 70),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z1993 u70 70),(R Z7650 u24 24),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2795,(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4994,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1444,Z6808,Z1444,Z1444⟩,⟨(R u107 Z2233 107),(R Z7851 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z608 80),(R (R Z5380 u62 62) u126 126),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1588,(R (R Z7030 u64 64) u70 70),Z1588,Z1588⟩,(R u45 (R u43 Z2393 43) 45),(R Z3316 u126 126)⟩,⟨⟨Z999,Z5782,Z999,Z999⟩,⟨(R u107 Z1830 107),(R Z7567 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2662,Z3707⟩,⟨⟨(R u26 Z1258 26),(R Z6354 u24 24),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2035,(R Z7673 u24 24),Z2035,Z2035⟩,(R Z2838 u87 87),(R (R Z4794 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4861 u8 8) u72 72),Z35,Z35⟩,⟨Z1362,(R Z6476 u24 24),Z1362,Z1362⟩,⟨(R Z2075 u8 8),Z7733,(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2880⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5037,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1493,(R Z6893 u70 70),Z1493,Z1493⟩,(R u107 Z2269 107),Z3099⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5672,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1647 u24 24) u64 64),Z7219,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,(R u113 Z2506 113),Z3433⟩,⟨⟨(R Z1067 u17 17),Z5856,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1882,Z7601,Z1882,Z1882⟩,(R u113 Z2714 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4880 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1403,Z6586,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7772,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z503 78),Z5257,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1517,(R Z6966 u70 70),Z1517,Z1517⟩,(R u45 Z2309 45),(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5720,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u80 Z1668 80),(R Z7264 u64 64),(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u113 (R u82 Z2552 82) 113),Z3540⟩,⟨⟨(R u82 Z1128 82),(R Z5984 u24 24),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1956,(R Z7638 u24 24),Z1956,Z1956⟩,Z2770,Z3880⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1422,(R Z6706 u64 64),Z1422,Z1422⟩,⟨(R u43 Z2214 43),(R Z7826 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z579,(R (R Z5301 u62 62) u126 126),Z579,Z579⟩,⟨Z1576,(R Z6992 u70 70),Z1576,Z1576⟩,(R u109 Z2328 109),Z3296⟩,⟨⟨(R Z960 u17 17),Z5756,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1775,Z7527,Z1775,Z1775⟩,(R u113 Z2617 113),Z3619⟩,⟨⟨(R (R u23 Z1173 23) u24 24),(R Z6094 u70 70),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2006,(R Z7654 u24 24),Z2006,Z2006⟩,Z2804,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5001,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1448,(R Z6818 u24 24),Z1448,Z1448⟩,(R u107 Z2237 107),(R Z3074 u64 64)⟩,⟨⟨Z618,(R (R Z5401 u62 62) u126 126),Z618,Z618⟩,⟨(R u23 Z1592 23),(R Z7083 u24 24),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3323⟩,⟨⟨(R u82 Z1018 82),Z5802,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1849,(R Z7571 u24 24),Z1849,Z1849⟩,Z2667,Z3719⟩,⟨⟨(R (R Z1301 u81 81) u90 90),(R Z6402 u24 24),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2044,(R Z7678 u24 24),Z2044,Z2044⟩,Z2843,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1383,(R (R Z6490 u24 24) u64 64),Z1383,Z1383⟩,⟨Z2080,(R Z7747 u64 64),Z2080,Z2080⟩,Z2884⟩,⟨⟨(R u65 Z440 65),Z5048,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z6908 u70 70),Z1500,Z1500⟩,(R u107 Z2273 107),Z3103⟩,⟨⟨(R Z746 u16 16),Z5701,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z7228 u24 24),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3460⟩,⟨⟨(R (R Z1090 u81 81) u87 87),Z5863,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1887,Z7616,Z1887,Z1887⟩,(R u113 Z2725 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4885 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,(R Z6600 u64 64),Z1409,Z1409⟩,⟨Z2175,(R Z7781 u64 64),Z2175,Z2175⟩,(R u26 Z2950 26)⟩,⟨⟨(R u43 Z522 43),Z5272,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1521,(R (R Z6972 u24 24) u70 70),Z1521,Z1521⟩,(R u109 Z2314 109),Z3241⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5728,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1731,(R Z7286 u64 64),Z1731,Z1731⟩,(R u113 Z2556 113),Z3572⟩,⟨⟨(R u82 Z1139 82),(R Z6026 u64 64),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1970,(R (R Z7642 u24 24) u64 64),Z1970,Z1970⟩,Z2779,Z3884⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4935 u62 62) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1426 26),(R Z6721 u70 70),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2224 43),(R Z7832 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z590 u16 16),(R (R Z5308 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1580 23),(R Z6997 u70 70),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u45 Z2334 45),Z3307⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5765,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1781 u97 97),(R Z7545 u64 64),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2646,Z3635⟩,⟨⟨Z1245,(R Z6186 u24 24),Z1245,Z1245⟩,⟨Z2021,(R Z7658 u24 24),Z2021,Z2021⟩,Z2818,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z5018,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1458,(R Z6825 u24 24),Z1458,Z1458⟩,(R u107 Z2241 107),Z3080⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5417 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1610,(R Z7113 u24 24),Z1610,Z1610⟩,(R Z2457 u16 16),Z3339⟩,⟨⟨(R u82 Z1026 82),Z5811,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1858,(R Z7575 u24 24),Z1858,Z1858⟩,Z2671,Z3760⟩,⟨⟨(R u26 Z1308 26),Z6422,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2049,(R Z7683 u24 24),Z2049,Z2049⟩,Z2867,(R (R Z4841 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1317 26),(R Z6450 u24 24),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2055,(R Z7696 u64 64),Z2055,Z2055⟩,Z2872⟩,⟨⟨Z318,Z5024,Z318,Z318⟩,⟨(R Z1463 u90 90),Z6852,(R Z1463 u90 90),(R Z1463 u90 90)⟩,(R u43 Z2246 43),Z3090⟩,⟨⟨(R u109 Z659 109),Z5658,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1620 u87 87),(R Z7144 u64 64),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u80 Z2479 80),Z3359⟩,⟨⟨(R u82 Z1031 82),(R (R Z5835 u62 62) u126 126),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1874,Z7584,Z1874,Z1874⟩,Z2677,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4872 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1392,Z6518,Z1392,Z1392⟩,⟨Z2089,(R Z7758 u64 64),Z2089,Z2089⟩,Z2889⟩,⟨⟨Z463,(R (R Z5056 u62 62) u126 126),Z463,Z463⟩,⟨Z1507,(R Z6949 u70 70),Z1507,Z1507⟩,(R u107 Z2278 107),(R u109 Z3145 109)⟩,⟨⟨(R u80 Z752 80),Z5709,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1660,(R Z7235 u24 24),Z1660,Z1660⟩,(R u49 Z2524 49),Z3467⟩,⟨⟨Z1103,(R (R Z5869 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u109 Z1918 109),Z7628,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2753,Z3860⟩⟩,⟨⟨⟨Z139,(R (R Z4894 u8 8) u72 72),Z139,Z139⟩,⟨(R u26 Z1414 26),Z6646,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2201,Z7791,Z2201,Z2201⟩,(R Z2993 u126 126)⟩,⟨⟨(R u107 Z548 107),Z5282,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u78 Z1553 78),(R (R Z6977 u24 24) u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u109 Z2320 109),Z3255⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),Z5743,(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨(R Z1756 u33 33),Z7497,(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2602 113),Z3595⟩,⟨⟨(R u23 Z1162 23),(R Z6058 u70 70),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1990,(R Z7647 u24 24),Z1990,Z1990⟩,(R Z2785 u126 126),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4950 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1431,(R Z6763 u64 64),Z1431,Z1431⟩,⟨(R u107 Z2229 107),(R Z7848 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 Z603 80),(R (R Z5371 u62 62) u126 126),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1585,(R Z7013 u70 70),Z1585,Z1585⟩,(R u109 (R u78 Z2362 78) 109),(R Z3313 u126 126)⟩,⟨⟨Z989,(R (R Z5777 u62 62) u126 126),Z989,Z989⟩,⟨(R u107 Z1819 107),Z7562,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2654,Z3680⟩,⟨⟨Z1254,(R Z6230 u64 64),Z1254,Z1254⟩,⟨Z2028,(R (R Z7666 u24 24) u64 64),Z2028,Z2028⟩,(R Z2835 u87 87),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1326 26),(R Z6464 u24 24),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2063,(R Z7726 u64 64),Z2063,Z2063⟩,Z2876⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5033,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1471,(R Z6873 u64 64),Z1471,Z1471⟩,(R u43 Z2250 43),Z3095⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5669,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1625,Z7148,Z1625,Z1625⟩,(R u49 Z2490 49),Z3378⟩,⟨⟨(R u23 Z1044 23),(R (R Z5845 u62 62) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1879,Z7592,Z1879,Z1879⟩,(R u113 Z2708 113),Z3795⟩⟩,⟨⟨⟨Z88,(R (R Z4876 u8 8) u72 72),Z88,Z88⟩,⟨Z1397,Z6554,Z1397,Z1397⟩,⟨(R Z2099 u72 72),(R Z7765 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z492 78),Z5247,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1514,(R (R Z6959 u24 24) u70 70),Z1514,Z1514⟩,(R u45 Z2301 45),Z3211⟩,⟨⟨Z764,Z5716,Z764,Z764⟩,⟨Z1664,Z7253,Z1664,Z1664⟩,(R u113 Z2549 113),Z3505⟩,⟨⟨(R u82 Z1122 82),Z5962,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u109 Z1931 109),(R Z7633 u24 24),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2759 u62 62),Z3866⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (R Z4899 u8 8) u62 62) u72 72) u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1418,(R Z6686 u64 64),Z1418,Z1418⟩,⟨Z2206,(R Z7817 u64 64),Z2206,Z2206⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u107 Z557 107),(R (R Z5290 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,(R Z6982 u70 70),Z1573,Z1573⟩,(R u109 Z2325 109),Z3262⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R Z5748 u62 62) u126 126),(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨Z1771,(R Z7507 u24 24),Z1771,Z1771⟩,(R u113 Z2613 113),Z3616⟩,⟨⟨(R u23 Z1166 23),(R Z6072 u70 70),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z1994 u70 70),(R (R Z7651 u24 24) u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u23 Z2796 23),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4997,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1445,Z6814,Z1445,Z1445⟩,⟨(R u107 Z2234 107),(R Z7852 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3052⟩,⟨⟨(R u80 Z609 80),Z5384,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u23 Z1589 23),(R (R Z7033 u64 64) u70 70),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3317⟩,⟨⟨Z1009,(R (R Z5784 u62 62) u126 126),Z1009,Z1009⟩,⟨(R Z1833 u97 97),(R Z7568 u24 24),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2663,Z3708⟩,⟨⟨(R Z1280 u17 17),Z6366,(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z2038,(R Z7674 u24 24),Z2038,Z2038⟩,(R Z2839 u87 87),(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4863 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1365,(R Z6478 u24 24),Z1365,Z1365⟩,⟨Z2076,Z7737,Z2076,Z2076⟩,Z2881⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z5040 u62 62) u126 126),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1496,(R (R Z6905 u24 24) u70 70),Z1496,Z1496⟩,(R u107 Z2270 107),Z3100⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5678 u62 62) u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),Z7223,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2507 113),Z3434⟩,⟨⟨Z1076,(R (R Z5858 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1884,(R Z7604 u64 64),Z1884,Z1884⟩,(R u113 Z2718 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4881 u8 8) u62 62) u72 72) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1404,Z6588,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7774,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z509 u90 90),Z5258,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1518,(R Z6969 u70 70),Z1518,Z1518⟩,(R u45 Z2310 45),(R Z3236 u64 64)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5721,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u80 Z1670 80),(R Z7271 u64 64),(R u80 Z1670 80),(R u80 Z1670 80)⟩,(R u113 Z2553 113),Z3543⟩,⟨⟨Z1130,Z5986,Z1130,Z1130⟩,⟨Z1959,(R Z7639 u24 24),Z1959,Z1959⟩,Z2772,Z3881⟩⟩,⟨⟨⟨Z175,Z4929,Z175,Z175⟩,⟨Z1423,(R Z6710 u64 64),Z1423,Z1423⟩,⟨(R u43 Z2221 43),(R Z7829 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z586 u16 16),Z5304,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u23 Z1577 23),(R Z6993 u70 70),(R u23 Z1577 23),(R u23 Z1577 23)⟩,Z2329,Z3297⟩,⟨⟨Z970,Z5758,Z970,Z970⟩,⟨(R Z1778 u97 97),(R Z7530 u64 64),(R Z1778 u97 97),(R Z1778 u97 97)⟩,Z2626,Z3620⟩,⟨⟨Z1238,(R (R Z6098 u64 64) u70 70),Z1238,Z1238⟩,⟨Z2017,(R Z7655 u24 24),Z2017,Z2017⟩,(R u23 Z2807 23),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5007,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1449,(R Z6819 u24 24),Z1449,Z1449⟩,(R u107 Z2238 107),(R Z3075 u64 64)⟩,⟨⟨(R u45 Z631 45),Z5405,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1599,Z7097,Z1599,Z1599⟩,(R u109 (R u107 Z2420 107) 109),Z3324⟩,⟨⟨(R u82 Z1019 82),Z5807,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1850,(R Z7572 u24 24),Z1850,Z1850⟩,Z2668,Z3756⟩,⟨⟨(R (R Z1302 u81 81) u90 90),Z6406,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2046,(R Z7679 u24 24),Z2046,Z2046⟩,Z2846,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4867 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1385,(R (R Z6492 u24 24) u64 64),Z1385,Z1385⟩,⟨Z2081,Z7750,Z2081,Z2081⟩,Z2885⟩,⟨⟨(R u65 Z446 65),(R (R Z5049 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1501,(R Z6915 u70 70),Z1501,Z1501⟩,(R u107 Z2274 107),Z3104⟩,⟨⟨(R Z747 u16 16),(R (R Z5703 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1654 80),(R Z7229 u24 24),(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R u113 Z2515 113),Z3462⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z5864 u62 62) u126 126),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1888,(R Z7617 u64 64),Z1888,Z1888⟩,(R u113 Z2726 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4886 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,Z6614,Z1410,Z1410⟩,⟨Z2176,Z7783,Z2176,Z2176⟩,(R u26 Z2961 26)⟩,⟨⟨(R u43 Z531 43),(R (R Z5275 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1524 26),(R (R Z6973 u24 24) u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u109 Z2315 109),Z3244⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5730 u62 62) u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1742,Z7288,Z1742,Z1742⟩,(R u113 (R u82 Z2557 82) 113),Z3575⟩,⟨⟨(R Z1145 u70 70),(R Z6034 u70 70),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1972,(R Z7643 u24 24),Z1972,Z1972⟩,(R Z2781 u126 126),Z3885⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4940,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1427 26),(R (R Z6730 u64 64) u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2225 43),(R Z7836 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z591 u16 16),(R (R Z5310 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u23 Z1581 23),(R Z6999 u70 70),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u109 Z2356 109),Z3308⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5766 u62 62) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1782 u97 97),Z7546,(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2648,Z3639⟩,⟨⟨(R (R Z1248 u72 72) u87 87),Z6194,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2022,(R (R Z7659 u24 24) u64 64),Z2022,Z2022⟩,Z2819,(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R Z5019 u62 62) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1459,(R (R Z6828 u24 24) u64 64),Z1459,Z1459⟩,Z2242,Z3082⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5452 u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1611,(R (R Z7117 u24 24) u64 64),Z1611,Z1611⟩,(R (R Z2458 u16 16) u64 64),Z3351⟩,⟨⟨(R u82 Z1027 82),(R (R Z5812 u62 62) u126 126),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1859,(R Z7576 u24 24),Z1859,Z1859⟩,Z2672,Z3761⟩,⟨⟨(R u26 Z1310 26),Z6430,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2050,(R (R Z7684 u24 24) u64 64),Z2050,Z2050⟩,Z2868,(R (R Z4842 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23596 ok23596)
