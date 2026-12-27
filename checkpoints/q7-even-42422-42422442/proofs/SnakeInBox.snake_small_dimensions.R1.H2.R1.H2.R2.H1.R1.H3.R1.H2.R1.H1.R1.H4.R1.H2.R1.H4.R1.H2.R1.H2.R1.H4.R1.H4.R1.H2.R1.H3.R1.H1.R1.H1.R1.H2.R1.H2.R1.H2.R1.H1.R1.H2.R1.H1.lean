import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s34832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 855774099891798052) (lf 57349)) (node (lf 8191210140627843104918) (lf 1008922871206674467) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912811079) (lf 9297969747952281223198) (lf 6912811079) (lf 6912811079)) (node (lf 1892547) (lf 116009885581332) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209030) (lf 3440973) (lf 7674593222366639472676) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 8265060158517142978576) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 8265060173910305767468) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 122608298721342) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401540) (lf 3441021) (lf 8707718980185845383210) (lf 918828891648401540)) (node (lf 64325255864371) (lf 927825091357048856) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573321) (lf 9298059832039456702516) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 1098953083654176776) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 1008905279020367900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608356753915930) (lf 8265060189303468556360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549853) (lf 738678309348737038) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597587) (lf 3162407) (lf 93469226237994) (lf 1597587)) (node (lf 1351843) (lf 7526956208386795044880) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 900806794409476126) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 122608298491966) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 3408215) (lf 1098968476816965668) (lf 110512261243017)) (node (lf 1417261) (lf 927825091356753944) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 123157785346106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930667) (lf 1099008065611399276) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927820697673220230) (lf 878304191582781456) (lf 129754989428792) (lf 927820697673220230)) (node (lf 134152566751396) (lf 9298113859841822457880) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728659) (lf 927843783054721082) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 720654015100207116) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759301653) (lf 14228676692) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823350956091) (lf 139646432968732) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 1135019264605814860) (lf 6510321749) (lf 6510321749)) (node (lf 17114783983) (lf 936852086116188174) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 12617777208) (lf 11074117765)) (node (lf 125906229502117) (lf 7526983229984559317008) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035209) (lf 11274813480) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 1044957720103157796) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3195235) (lf 846770199574429734) (lf 13624254603)) (node (lf 15906218149) (lf 6641584554839210524696) (lf 15906218149) (lf 15906218149)) (node (lf 131405532684431) (lf 113263388508236) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598572) (lf 801728703729385480) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520417992841) (lf 1135014318682636312) (lf 1062953978281427006) (lf 88520417992841)) (node (lf 4362543129) (lf 1134993975837704220) (lf 4362543129) (lf 4362543129)) (node (lf 680007) (lf 9371900854828492554298) (lf 680007) (lf 680007)) (node (lf 2023657) (lf 1044923083876270092) (lf 2023657) (lf 2023657))) (node (node (lf 2080612379) (lf 102265520652346) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028280) (lf 116555749425180) (lf 175926223028280) (lf 175926223028280)) (node (lf 1135030266232471756) (lf 87970057707528) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326211) (lf 130852622024724) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 1062953976402378814) (lf 11208417415)) (node (lf 22542605918217) (lf 139647641436176) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 1144006672785080360) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 116010422566962) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 8707800042780114944038) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 6862999526919656341528) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434513) (lf 139653010145376) (lf 62127843434513) (lf 62127843434513)) (node (lf 139654017630414) (lf 8781388844198808289288) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7674566190327676371080) (lf 138551552344092) (lf 9002947961154144174142) (lf 7674566190327676371080)) (node (lf 105016045559987) (lf 12482723868) (lf 105016045559987) (lf 105016045559987)) (node (lf 1108007568218308758) (lf 1144026463994478656) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17114816747) (lf 103363488710668) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654419468) (lf 123158389325888) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111747322053) (lf 98966650126366) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304993) (lf 950352989259120652) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 129749620293652) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1071946882005975076) (lf 1106053)) (node (lf 88521357598865) (lf 1144030866671910996) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503794375) (lf 837756399626174494) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 116009483894820) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3408207) (lf 846770199440212004) (lf 110510650499207)) (node (lf 10994520700901422022666) (lf 9371873810140984098832) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306960662733) (lf 109963242962996) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960491) (lf 122609506680912) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789794823) (lf 3359103) (lf 1062947375842525234) (lf 43432789794823)) (node (lf 31339638464533) (lf 1134990677303099416) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 9371864822732938641460) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 1044938476770623496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910035) (lf 92363473551400) (lf 1677910035) (lf 1677910035)) (node (lf 103916399665325) (lf 918836583665713180) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810587) (lf 927851481917931592) (lf 1810587) (lf 1810587)) (node (lf 16980353213) (lf 882793497424855054) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 936842191719497770) (lf 1409359877)) (node (lf 1351717) (lf 810727101253779472) (lf 1351717) (lf 1351717)) (node (lf 99135754491495030974873608) (lf 9371873817837565493278) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443580645) (lf 127557510103144) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 1062952877159186468) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 1134990677302804504) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 13422362688) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 7010393326728413020168) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 1071961172301299768) (lf 1187857)) (node (lf 3825623079) (lf 1134990677303492632) (lf 3825623079) (lf 3825623079)) (node (lf 102762974726248130400632900) (lf 1135009369000771642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 8781289767206029213708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573011789929414664) (lf 1597552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341791) (lf 1008916274136809500) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1008919573745631310) (lf 6241820749) (lf 6241820749)) (node (lf 2089213) (lf 8560226076996030562318) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1105927) (lf 3359035) (lf 127554087092280) (lf 1105927)) (node (lf 8412526037914533249156) (lf 9371657637358869921808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747592) (lf 8264952085320225423400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040927463) (lf 116011094556710) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3178857) (lf 936839987327336486) (lf 11476885643)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 138552156323916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 936836692550746120) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817679) (lf 1335324) (lf 1062957276816310340) (lf 114909770817679)) (node (lf 31339638497305) (lf 837761893560287260) (lf 31339638497305) (lf 31339638497305)) (node (lf 581655) (lf 1144016568390123578) (lf 581655) (lf 581655)) (node (lf 8523849851) (lf 738667308461096972) (lf 8523849851) (lf 8523849851))) (node (node (lf 3959676955) (lf 1008908577555374138) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 1144037459110920220) (lf 565315) (lf 565315)) (node (lf 778271) (lf 950352988990685192) (lf 778271) (lf 778271)) (node (lf 3211529) (lf 103365099159572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 1071964474192019524) (lf 13745036271623)) (node (lf 57727112241161) (lf 837748699823554576) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 98967589650476) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 1062965522482430002) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743115) (lf 3506545) (lf 882798990016839722) (lf 95117487743115)) (node (lf 102816485367955) (lf 7822230218754297856024) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192781) (lf 837768491032854580) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 8560036922513145774088) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 13087522846) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 13825064988) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288969) (lf 1135020364117164096) (lf 6510288969) (lf 6510288969)) (node (lf 9372081034555501134010) (lf 855787292689154060) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10551960982613777399822) (lf 13087146048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 112160789856286) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 950363984375562252) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 114361826410516) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 91270202982438) (lf 1597573)) (node (lf 88521290481808) (lf 138551552344176) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503777927) (lf 918821190502973470) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 116010423418930) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3342673) (lf 846774597486788644) (lf 84122371432581)) (node (lf 10994736881380117200906) (lf 9372080975723843518480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793800333) (lf 12080513076) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 129757338894444) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 3473791) (lf 1044938479589195826) (lf 113809185431691)) (node (lf 11363716797751741530132) (lf 9298059816646293913624) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 941365585509941392) (lf 1008905280094470196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 112434676543674628493180980) (lf 8560145008904202862600) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 253975) (lf 13087752250) (lf 253975) (lf 253975)) (node (lf 103916332548268) (lf 1144016568389681180) (lf 103916332548268) (lf 103916332548268)) (node (lf 1728715) (lf 9298167929425630068808) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 7674584203072756809742) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 1098971778305130538) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1008885487810871312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614661) (lf 9371900839435329765406) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 134155385176180) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3375457) (lf 8560145024297365651492) (lf 1006739467)) (node (lf 12684992683) (lf 6862900447727854010392) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967755) (lf 15033172032) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639757) (lf 7010402333927667777544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361882121) (lf 13087473688) (lf 1071971067906097208) (lf 44531361882121)) (node (lf 4228276263) (lf 810734797835190300) (lf 4228276263) (lf 4228276263)) (node (lf 1098999269653364932) (lf 9298059835337991585850) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 747685508469276684) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 17046683715) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200551866527) (lf 1008918473160097820) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 9371954912317672259668) (lf 6241755165) (lf 6241755165)) (node (lf 17047716064) (lf 91270202834964) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 107764757299268) (lf 2617368583)) (node (lf 127004935774343) (lf 102264245534736) (lf 127004935774343) (lf 127004935774343)) (node (lf 7181279307) (lf 7822257249148155150376) (lf 7181279307) (lf 7181279307)) (node (lf 16577847527) (lf 950363986388828202) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 3309929) (lf 855787294433984550) (lf 15944059559947)) (node (lf 11611218065) (lf 109961363914776) (lf 11611218065) (lf 11611218065)) (node (lf 53331750412365) (lf 138552290541646) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 1098966279136378888) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697043081) (lf 10939269148) (lf 1098992670905106512) (lf 114908697043081)) (node (lf 34638576115755) (lf 927833887449874460) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 1008916274136809536) (lf 2023635) (lf 2023635)) (node (lf 8523833451) (lf 7674584201973245181964) (lf 8523833451) (lf 8523833451))) (node (node (lf 12550627475) (lf 1144021520219095098) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 7527028273677414498334) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 116011094310920) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 93462246801428) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3408201) (lf 1098992669026058320) (lf 22541666230281)) (node (lf 57728185999369) (lf 927820693310537744) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 112161729380396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 116011630624824) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787525) (lf 3309941) (lf 855787294702420010) (lf 112709673787525)) (node (lf 837768498751226002) (lf 837753097870065688) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750363153) (lf 900818886352961588) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662138960) (lf 7674611221371986198536) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46731190509587) (lf 900809546275553310) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276715) (lf 16912449564) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 1135023662652096576) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756252) (lf 1062952875548573708) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 88521357615247) (lf 138551552344128) (lf 88521357615247) (lf 88521357615247)) (node (lf 125908377182341) (lf 10604118046) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 1062965519932293132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 1071971067906097172) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1044926383753330726) (lf 1597575)) (node (lf 303139) (lf 684626310076760080) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 86868935311390) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 12617777235) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370117) (lf 3473749) (lf 936838887815708708) (lf 110511187370117)) (node (lf 1053944578930204834) (lf 810731499300290584) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8117504253868195217548) (lf 109963645616186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250155) (lf 1071979319612260414) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 107212047613968) (lf 104466221613112) (lf 113810124955787)) (node (lf 134702859460773) (lf 7822347312344609701912) (lf 134702859460773) (lf 134702859460773)) (node (lf 696403) (lf 1144013269855240244) (lf 696403) (lf 696403)) (node (lf 16443662517) (lf 8707800026287440527368) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671546515) (lf 1597504) (lf 10671546515) (lf 10671546515)) (node (lf 138551150149804) (lf 116553870213148) (lf 138551150149804) (lf 138551150149804)) (node (lf 1663131) (lf 927853680941187148) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 7674611224670521081870) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 936846589766008882) (lf 4630814725)) (node (lf 125905692598437) (lf 6641539514444890226704) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 94569274638376) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 122606552809508) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3490145) (lf 8781587017975575740452) (lf 5033517067)) (node (lf 95119232770189) (lf 9297870665461944008728) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 112163608428616) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 936823494652624904) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724190736521) (lf 918841536568459288) (lf 1071986461069115448) (lf 79724190736521)) (node (lf 4362543157) (lf 918821190502694940) (lf 4362543157) (lf 4362543157)) (node (lf 729171) (lf 927843785336537146) (lf 729171) (lf 729171)) (node (lf 2023655) (lf 103364831576076) (lf 2023655) (lf 2023655))) (node (node (lf 10268885128) (lf 1144013269854748707) (lf 10268885128) (lf 10268885128)) (node (lf 139650796044446) (lf 954876376337989660) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980386013) (lf 1135030259722092640) (lf 16980386013) (lf 16980386013)) (node (lf 3252619) (lf 12617777172) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 130854501482606) (lf 13355786375)) (node (lf 1035920284480454790) (lf 116557896908816) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 954855485616947240) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1044951123436044330) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3342701) (lf 1062952877293404198) (lf 24740957921293)) (node (lf 1409168) (lf 123155503644696) (lf 1409168) (lf 1409168)) (node (lf 62127843434569) (lf 138552693194836) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 7010501413119470108680) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805715081) (lf 116561319460892) (lf 1071986466303623276) (lf 10805715081)) (node (lf 11585104751532957909018) (lf 11543085084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826967) (lf 927853678659469376) (lf 1826967) (lf 1826967)) (node (lf 16980599027) (lf 765688906225369100) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164980977407000588) (lf 112161125400640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926090784102505085681668) (lf 94568603549726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 1044957718224109576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211535) (lf 1062947375842476052) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79790579942186610048679940) (lf 3293515) (lf 1071986464424575084) (lf 79790579942186610048679940)) (node (lf 15637749927) (lf 1143993478645547024) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323595) (lf 11543642156) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108474212521) (lf 129756532932664) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918813498284261508) (lf 3219847) (lf 1062952877561839658) (lf 918813498284261508)) (node (lf 1089973376418857106) (lf 8264979098121896673304) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 101553901283135817486237712) (lf 1008905279020466228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662515) (lf 936823494652919816) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 900818886352863260) (lf 102816351084699) (lf 102816351084699)) (node (lf 679963) (lf 138546787516480) (lf 679963) (lf 679963)) (node (lf 16980599021) (lf 8707718963693170966540) (lf 16980599021) (lf 16980599021))) (node (node (lf 87421577519247) (lf 1144024269602144328) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670170696942895236) (lf 810734798640676894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 116011094360078) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 765702107344224292) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 882795697656070180) (lf 90117)) (node (lf 8191210140627843104910) (lf 1008922871206674499) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899528711) (lf 9371756724247253647390) (lf 4899528711) (lf 4899528711)) (node (lf 1892515) (lf 14160429076) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209028) (lf 3457357) (lf 8560036937906308562980) (lf 79791760605869320014209028)) (node (lf 15637749897) (lf 918813496337596432) (lf 15637749897) (lf 15637749897)) (node (lf 121510062301381) (lf 8265096202707324796972) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 116011631607876) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3473789) (lf 8707800044979138199594) (lf 1171471)) (node (lf 29140480991253) (lf 954846689523925016) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858284177) (lf 9371846808334429126708) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329415253) (lf 855787292420718600) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83417800140907063963435012) (lf 1144021518340046878) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150619963546) (lf 98963563118620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810643) (lf 918844282663174216) (lf 1810643) (lf 1810643)) (node (lf 16980549821) (lf 747685508603494414) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 103365502828586) (lf 7158066364012550996100)) (node (lf 1368227) (lf 684626315713904656) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 9371846796239801221150) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 116011631378500) (lf 7852564517) (lf 7852564517))) (node (node (lf 6198790635083801870468) (lf 3424599) (lf 882808892064038948) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 954846689523630104) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 12483166266) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 720652915320127496) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927828394321764490) (lf 89619861864464) (lf 130854501072952) (lf 927828394321764490)) (node (lf 1098981675319574692) (lf 9371900836136794882072) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 954865381221597242) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 846754804666581004) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 15033172003) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 918844280247222300) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 1144026463994773580) (lf 6510321741) (lf 6510321741)) (node (lf 17114783935) (lf 1044938477173276686) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 104464342564920) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 7600770206279531741200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249747652) (lf 139649252048936) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927751) (lf 1098994318561935396) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403045515) (lf 3228003) (lf 846774597621006374) (lf 10403045515)) (node (lf 12684992653) (lf 756688304577249304) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297862) (lf 116561923440716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 87970057486344) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956873) (lf 1144021517937393688) (lf 1071961177536184382) (lf 9731956873)) (node (lf 3825541145) (lf 1144001175226662940) (lf 3825541145) (lf 3825541145)) (node (lf 974931) (lf 1008908578629353530) (lf 974931) (lf 974931)) (node (lf 2007273) (lf 1062937482385784844) (lf 2007273) (lf 2007273))) (node (node (lf 1946378259) (lf 102259078201402) (lf 1946378259) (lf 1946378259)) (node (lf 21475369022) (lf 1135023662652096540) (lf 21475369022) (lf 21475369022)) (node (lf 794719) (lf 116009215262728) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 134151156957204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 936856485370658884) (lf 13356032135)) (node (lf 57727112241189) (lf 6862999522521609830416) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 7822338313941447966760) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 116011094655026) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 8781587019075087368230) (lf 81000833945388945089052676)) (node (lf 7717953587) (lf 810731500105793560) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 16912449648) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 747672308692598792) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 139651063988252) (lf 8781695128555888640080) (lf 1204243)) (node (lf 105016045559979) (lf 524316) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288981) (lf 954876376337989696) (lf 6510288981) (lf 6510288981)) (node (lf 17114816699) (lf 882782497342423052) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 7516717091) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 102265185058846) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 950357387305697292) (lf 15101206689) (lf 15101206689)) (node (lf 3408145) (lf 130849266139156) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1098968479770247204) (lf 1138821)) (node (lf 123705863954585) (lf 123158389456992) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512007) (lf 9297996769550045495326) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 122606553661476) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325703) (lf 3457359) (lf 7010528450110397169700) (lf 92919001325703)) (node (lf 10994736881380184383522) (lf 9371954874934276915216) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 121510062301325) (lf 112162266251316) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 127557510332520) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 1098976173398360114) (lf 9961376916589078724614)) (node (lf 64325255864357) (lf 1143997876692058136) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 9298086853637220974644) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936101522781798452) (lf 1062952875280138248) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080579607) (lf 107213658521640) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021045) (lf 927843783054671900) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827019) (lf 9298086864632337252424) (lf 1827019) (lf 1827019)) (node (lf 139104664527037) (lf 1071944681774759950) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 1044928582776586282) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 79169132396560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527523827993837576) (lf 8265096195010743402526) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 129756533358700) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399558) (lf 3490139) (lf 1071960076413943844) (lf 7379454317793767399558)) (node (lf 1351139264859291684) (lf 1143997876691763224) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 100949364644900102929465358) (lf 13690830912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 7231754255613330292744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 1062957271447273528) (lf 9346855575561)) (node (lf 4228325415) (lf 1143997876692451352) (lf 4228325415) (lf 4228325415)) (node (lf 102762089264516544363790356) (lf 1144016568389730362) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 87970325626892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028832560988180) (lf 16912769148) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341883) (lf 1135017065582231580) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 9298167932724164952142) (lf 8389369941) (lf 8389369941)) (node (lf 17114833121) (lf 8707800029585975410702) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 129753110380600) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 92368640737296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 810740299420041256) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577798375) (lf 950357389318963242) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3211625) (lf 1044926379994841126) (lf 13624500363)) (node (lf 130303739076749) (lf 98966247473176) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 139651667968076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574827) (lf 1044923083607834632) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940559) (lf 548892) (lf 1044949475376562256) (lf 14026940559)) (node (lf 35737953443865) (lf 92363272028188) (lf 35737953443865) (lf 35737953443865)) (node (lf 974871) (lf 918844280247222336) (lf 974871) (lf 974871)) (node (lf 8389615723) (lf 846766899294666764) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671579283) (lf 1008913531397734458) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 138546787516444) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 950357387037261832) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 936838887815544852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133315338247) (lf 3342661) (lf 1098986071956291652) (lf 40133315338247)) (node (lf 31338833158153) (lf 9371783738148436525072) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 102266124582956) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960348811304) (lf 1098994319501459506) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112709673787531) (lf 3178869) (lf 936842186350592042) (lf 112709673787531)) (node (lf 133603213615283) (lf 8264952076524132401176) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 7527109350565335220276) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 8781397851398063046664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 945853788618670227) (lf 878300893987373086) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916399648923) (lf 14227767324) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288921) (lf 1144027563506122816) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 882808890453426188) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777367054) (lf 138546787123235) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 113260301500446) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 1004407179904008204) (lf 827459) (lf 827459)) (node (lf 3195157) (lf 127555966140436) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 103365234393126) (lf 1138823)) (node (lf 123156108132504) (lf 139651063988336) (lf 123156108132504) (lf 123156108132504)) (node (lf 8486430125394151096454) (lf 927828389891932190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 122607493185586) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454789) (lf 3375445) (lf 9002812838871671652388) (lf 92918464454789)) (node (lf 102815948431499) (lf 711652306021744664) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886822541) (lf 138550545711156) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 130856045215854) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3506559) (lf 1062952878098710578) (lf 87420906365063)) (node (lf 103915996995749) (lf 8265060162915189489688) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322190992) (lf 9298167918430513791028) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13724936101521842143284) (lf 7674728314962298044424) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10268893331) (lf 524323) (lf 10268893331) (lf 10268893331)) (node (lf 1135011022429913260) (lf 109955995140124) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056403) (lf 1144024264971518024) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 846767998940528654) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 97867272749106) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1134986279256293392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 1134993975838375966) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 950352990869733412) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 3408225) (lf 8707718976887310499876) (lf 2885787659)) (node (lf 11611234445) (lf 711652308303462424) (lf 11611234445) (lf 11611234445)) (node (lf 114912858300559) (lf 917568) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 7674485120582419595272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851340) (lf 89620398735384) (lf 1098992666072973368) (lf 1225023080250851340)) (node (lf 11437512784544570687510) (lf 837756396002066460) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 120960574963908) (lf 8265060181606887161914) (lf 120960574963908) (lf 120960574963908)) (node (lf 1040503) (lf 765699906978791436) (lf 1040503) (lf 1040503))) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819316894) (lf 112157702848540) (lf 12819316894) (lf 12819316894)) (node (lf 8389369885) (lf 1135023662652325972) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 93469226123284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 114361827065936) (lf 9597689991)) (node (lf 92370185240710) (lf 9664200720) (lf 92370185240710) (lf 92370185240710)) (node (lf 99740291179273090748661770) (lf 837761897184313384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 1004407181917274154) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3342697) (lf 882808892198256678) (lf 42332338626571)) (node (lf 11544101008) (lf 112160387203096) (lf 11544101008) (lf 11544101008)) (node (lf 62127843434573) (lf 139651802185806) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503521126143666995278) (lf 6125057697579801018376) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10805715085) (lf 13086752796) (lf 1062977068025610344) (lf 10805715085)) (node (lf 32439015923739) (lf 1008898681950502940) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728663) (lf 109958679560256) (lf 1728663) (lf 1728663)) (node (lf 8523833403) (lf 747674507715854348) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550627467) (lf 109962102112320) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 7822176178857304195102) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 122608164077576) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 103365501861908) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 1062977066146562152) (lf 40133852274697)) (node (lf 11342766245) (lf 1008885487811166224) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 113261241024556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 114354779979832) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552868493) (lf 3252619) (lf 882808892466692138) (lf 112711552868493)) (node (lf 1089973376486105250) (lf 7527109335172172431384) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 62127843385361) (lf 918833285130879028) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792527921232) (lf 7674647250169005228040) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 46732801122323) (lf 900827138461597726) (lf 46732801122323) (lf 46732801122323)) (node (lf 138001528610995) (lf 17046683676) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 1144030862041055296) (lf 761883) (lf 761883)) (node (lf 1711436586065690716) (lf 1071960074803331084) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 105014166282395) (lf 139648916504640) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172896167502018) (lf 138549069316126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1098994316951322636) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 1098992666072973332) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1062940782262845478) (lf 1204363)) (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 1134993975837982750) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 14161510560) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001391241) (lf 3490133) (lf 1044925280483213348) (lf 92919001391241)) (node (lf 1053936882281627786) (lf 83567178907672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707800064226900869260) (lf 112162668904506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 950373883738456132) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 734173610343907344) (lf 107764756545592) (lf 113810124955783)) (node (lf 103366241173668) (lf 9298086838244058185752) (lf 103366241173668) (lf 103366241173668)) (node (lf 1745107) (lf 9372080995515052818484) (lf 1745107) (lf 1745107)) (node (lf 134706483601589) (lf 8781587002582412951560) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 123151745286172) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 9371873843126332932172) (lf 2056347) (lf 2056347)) (node (lf 17114816759) (lf 103363622928398) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 1044932980823097394) (lf 9463472261)) (node (lf 99517145063557) (lf 6862900443329807499280) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035269) (lf 6862963506918730334248) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 116011094540324) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3514795) (lf 9002947946860493013028) (lf 9597722763)) (node (lf 130303739125925) (lf 9371657641756916432920) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717255) (lf 123158724870216) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307497500845) (lf 738678308946083848) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417992845) (lf 954870333587488792) (lf 1099008059235991608) (lf 88520417992845)) (node (lf 3825639465) (lf 927828389891653660) (lf 3825639465) (lf 3825639465)) (node (lf 729159) (lf 9298086856935755857978) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 855771899526365196) (lf 17114783987) (lf 17114783987))) (node (node (lf 87971199107208) (lf 1144013269854871604) (lf 87971199107208) (lf 87971199107208)) (node (lf 17047216286) (lf 1008919572671741980) (lf 17047216286) (lf 17047216286)) (node (lf 14832804045) (lf 1144037459111051360) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 107762877497364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 134153036365940) (lf 10134610055)) (node (lf 126455045701766) (lf 123154966773776) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 1008898681950699560) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 1062965521945559082) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3285391) (lf 7674701309857208188966) (lf 42333143965709)) (node (lf 1376400) (lf 10201464856) (lf 1376400) (lf 1376400)) (node (lf 44535523123217) (lf 139652204838996) (lf 44535523123217) (lf 44535523123217)) (node (lf 139654017663206) (lf 7231862342004387381256) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114909770817673) (lf 123156241842204) (lf 1099008064067895404) (lf 114909770817673)) (node (lf 11585104751532957843482) (lf 918828887084204060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023623) (lf 1008918473160097856) (lf 2023623) (lf 2023623)) (node (lf 16980599019) (lf 846770197829599244) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072873654468628) (lf 112163272884288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681079912863791333380) (lf 6862963501421172195358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 116007872135180) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 1098976173398310932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760533807327459983364) (lf 3342667) (lf 1099008062188847212) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 7527172381168909221904) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 138550008840236) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 134154579509304) (lf 15638012073) (lf 15638012073))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 1071960076816597034) (lf 7527046280383705464964)) (node (lf 1482805) (lf 837753101091291160) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 98963563216948) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 1044909887320424456) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 1008913529518686238) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109995) (lf 918833285130780700) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 139646433361984) (lf 1007691) (lf 1007691)) (node (lf 16980598973) (lf 8707800028486463782924) (lf 16980598973) (lf 16980598973))) (node (node (lf 105014032031887) (lf 1008918479804039244) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172895966150788) (lf 7527082316872943042590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 14161281044) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 801730904363253796) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 936838893184614436) (lf 90119)) (node (lf 8191210140627843072142) (lf 1008922877850550356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217785703672605851654) (lf 837756396404949022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 14161510420) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432583) (lf 3490125) (lf 8781397866791225835556) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 927820695592353808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323589) (lf 102266661453876) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 122608701374532) (lf 7315742763) (lf 7315742763))) (node (node (lf 17043571204103) (lf 3506557) (lf 8781587021274110623786) (lf 17043571204103)) (node (lf 64324987412517) (lf 1008889885857677336) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573265) (lf 8265060178308352278580) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727329415221) (lf 882808890184990728) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980840614172431630340) (lf 13087604776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 1144013269854748700) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810635) (lf 9371864833728054919240) (lf 1810635) (lf 1810635)) (node (lf 16980484317) (lf 765699907113009166) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3227943) (lf 855777398426681386) (lf 1089541)) (node (lf 1400995) (lf 711647907975233552) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 7600977379558972555294) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 122608701145156) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 936852087592583204) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 1008889885857382424) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 138550948364346) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 630578718380752904) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927828394321764486) (lf 107212047908880) (lf 134153036005432) (lf 927828394321764486)) (node (lf 134153036538020) (lf 1008889886931681304) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327672045589) (lf 1008908577555349562) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547829) (lf 7010402336126691033100) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 15033172035) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523358271) (lf 927851479636181020) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 9372081008709192351820) (lf 8389402717) (lf 8389402717)) (node (lf 17114718399) (lf 1062952875682791438) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 107762877497400) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 711647913478176784) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 936859236700815496) (lf 6862999535715749363752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927719) (lf 950352991003951142) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3309923) (lf 103365233541158) (lf 11476787339)) (node (lf 15906349229) (lf 7379454317788934766616) (lf 15906349229) (lf 15906349229)) (node (lf 8191291231262545068174) (lf 123158993305676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930401964) (lf 103364831543304) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114908697059465) (lf 107212987154460) (lf 936856487249707076) (lf 114908697059465)) (node (lf 35737953542185) (lf 11274616860) (lf 35737953542185) (lf 35737953542185)) (node (lf 778263) (lf 9298167921729048674362) (lf 778263) (lf 778263)) (node (lf 16510779624) (lf 1071944681640542220) (lf 16510779624) (lf 16510779624))) (node (node (lf 1946378251) (lf 107214866481210) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028280) (lf 1144030862041055260) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 87970057805832) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 801730896981164052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 1044942876427747396) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 810727102059282448) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 9371864816135868874792) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040680) (lf 950367285460631602) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 8781695105466144456742) (lf 81000834017446539126980612)) (node (lf 7718002739) (lf 7379508360984463310872) (lf 7718002739) (lf 7718002739)) (node (lf 62127843418185) (lf 17046683760) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 846767998537875464) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422724115) (lf 756694358199435294) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559963) (lf 13422362652) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385289) (lf 1008919572671742016) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 1044912086343680012) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960965571011592206) (lf 10939662400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 10603724830) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 116007872430092) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440913) (lf 134148203675668) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 765703206855852070) (lf 1204357)) (node (lf 123705863954577) (lf 1135030264486920288) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503843527) (lf 9371783745845017919518) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 116009886548010) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3539279) (lf 7674611236765148987428) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 1134986279256981520) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323533) (lf 116560312827956) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 127558315638888) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 855787295239290930) (lf 9961593089371192508422)) (node (lf 64325255864341) (lf 7527172385566955733016) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 8265096207105371308084) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101522781667380) (lf 1071960074534895624) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1677910023) (lf 918841537642201128) (lf 1677910023) (lf 1677910023)) (node (lf 139100906021037) (lf 1008908577555300380) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056415) (lf 954873079682203720) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 1098966279539032078) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 1062942981286101034) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 918813493921284112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485877768) (lf 954849989938020382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 130856044986478) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399556) (lf 3539291) (lf 1098981674178215972) (lf 7379454317793767399556)) (node (lf 1351139264859242508) (lf 86871619387416) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 100949364644900102929432590) (lf 13825065024) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630988) (lf 7674476113383164837896) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361898509) (lf 89620398440472) (lf 1044949469739221048) (lf 44531361898509)) (node (lf 4228325399) (lf 756691601501437980) (lf 4228325399) (lf 4228325399)) (node (lf 102762974726248130400632852) (lf 8265042167208377647162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 103363488415756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252196339615170568) (lf 16913031292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216705567) (lf 1144024264971190300) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820701) (lf 1008922872280514644) (lf 6241820701) (lf 6241820701)) (node (lf 2089185) (lf 8781587005880947834894) (lf 2089185) (lf 2089185)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 134151156957240) (lf 2617319431)) (node (lf 1368103) (lf 7600815242275805528080) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 837761893963087912) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 116009885696042) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 1062940778772758566) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 102264782405656) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 116562057658446) (lf 1712209) (lf 1712209)) (node (lf 62129856897103) (lf 1062937482117349384) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 88520417976457) (lf 1597468) (lf 1062963873886077008) (lf 88520417976457)) (node (lf 11511056563710483300376) (lf 900812289282998300) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038938879508502) (lf 927851479636181056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615675) (lf 7010501415318493364236) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579275) (lf 107214866874426) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 6346436652957855711262) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 116007603994632) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 1098968476816801812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666164743) (lf 3211591) (lf 1062963872007028816) (lf 22541666164743)) (node (lf 57728185999397) (lf 900799095143661584) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 11543248940) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960214593576) (lf 14161510456) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112711552835723) (lf 3195253) (lf 1044928579018096682) (lf 112711552835723)) (node (lf 133602810945683) (lf 810731503327019032) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843418129) (lf 8264979113515059462196) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171752) (lf 765686707202113544) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944596496403) (lf 89620801388574) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393267) (lf 15033171996) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973286937) (lf 1008922871206674496) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675347548) (lf 936852085981970444) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572064459407374) (lf 138549404860480) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 116558836432926) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 950367282910494732) (lf 876647) (lf 876647)) (node (lf 3227925) (lf 129754989428756) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 882796797167697958) (lf 1204359)) (node (lf 123156108132496) (lf 1144052854756982908) (lf 123156108132496) (lf 123156108132496)) (node (lf 1646665) (lf 954849988058808350) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 14161281080) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3391829) (lf 103365099323428) (lf 110510650499205)) (node (lf 129205167038635) (lf 756688302966538264) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960629901) (lf 139650057355316) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 134154580099188) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 3539327) (lf 7674701316454277955634) (lf 113809185431687)) (node (lf 134702859460787) (lf 918817894384107544) (lf 134702859460787) (lf 134702859460787)) (node (lf 1008921229322158224) (lf 9371954894725486215220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549875) (lf 9002893888271801679880) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671562903) (lf 1335360) (lf 10671562903) (lf 10671562903)) (node (lf 138551150198964) (lf 112155286831132) (lf 138551150198964) (lf 138551150198964)) (node (lf 1728667) (lf 9372081006510169096264) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 765690005736996878) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 103366039699506) (lf 2483200005)) (node (lf 99517413531813) (lf 1143993478645252112) (lf 99517413531813) (lf 99517413531813)) (node (lf 110514274869385) (lf 1144001175227334686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 950357388916310052) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3440993) (lf 8560226089090658467876) (lf 2885804043)) (node (lf 15906218155) (lf 7526983234382605828120) (lf 15906218155) (lf 15906218155)) (node (lf 131405666967751) (lf 16912449600) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 87970057191432) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250851336) (lf 107212584779800) (lf 1062977062656868408) (lf 1225023080250851336)) (node (lf 11437512784544570589206) (lf 86865713807388) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 134155184283858) (lf 9298077849736501100602) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023667) (lf 801728703997820940) (lf 2023667) (lf 2023667))) (node (node (lf 87971199107208) (lf 1008913530995081268) (lf 87971199107208) (lf 87971199107208)) (node (lf 17047216314) (lf 1135019264605519900) (lf 17047216314) (lf 17047216314)) (node (lf 15101305045) (lf 1144030862041284692) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 97867272699924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 127555966599272) (lf 10134560903)) (node (lf 126455112851618) (lf 109960827043856) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893214411) (lf 900812289283194920) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 950367284923760682) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3178861) (lf 936852087726800934) (lf 42333143932939)) (node (lf 1409192) (lf 113259898847256) (lf 1409192) (lf 1409192)) (node (lf 44535523155985) (lf 123159530176596) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485263) (lf 738665109437841416) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114909770817677) (lf 112161125400604) (lf 1071984267280367720) (lf 114909770817677)) (node (lf 11584834533905444192282) (lf 92366493253660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827015) (lf 1135017065582231616) (lf 1827015) (lf 1827015)) (node (lf 8255332411) (lf 846767998806310924) (lf 8255332411) (lf 8255332411))) (node (node (lf 837756402512576650) (lf 109964249595968) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 756691606333358110) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 950373879711924232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 97860293378068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3490121) (lf 1071984265401319528) (lf 40134926016521)) (node (lf 92919941079177) (lf 79172353916944) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939107644646129676) (lf 116559775957036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 127557509644344) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835717) (lf 3449251) (lf 936852087995236394) (lf 112711552835717)) (node (lf 1089970077883973778) (lf 7600896311467144855576) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62128917192721) (lf 927840484519837748) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 103363220275208) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496389) (lf 918823944785068062) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015911211163) (lf 837768490630152220) (lf 105015911211163) (lf 105015911211163)) (node (lf 778315) (lf 123152819290176) (lf 778315) (lf 778315)) (node (lf 1711436585663037532) (lf 1098981672567603212) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88521357582479) (lf 139651063988288) (lf 88521357582479) (lf 88521357582479)) (node (lf 7822338331541218279556) (lf 139648580960286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 116009215311886) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 1099008059235991572) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1098969579281874982) (lf 1335435)) (node (lf 352291) (lf 6641512492847125954576) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 1144001175226941470) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 14966816928) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3539285) (lf 1062939679261130788) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 900803493189877784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132620) (lf 113262180548666) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 1062965523690389572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 878288798419763216) (lf 114361826410552) (lf 711647915559436422)) (node (lf 1098981675319574692) (lf 8265096191712208519192) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728707) (lf 900822184887844922) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 9002947931467330224136) (lf 16980549861) (lf 16980549861))) (node (node (lf 711652314142883974) (lf 13691805772) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592315) (lf 7516717084) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956932425629850) (lf 1008918474234003532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816751) (lf 936826793187803150) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 1062947379332612146) (lf 11074084997)) (node (lf 125906229469349) (lf 711647910256951312) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455598217) (lf 774711499179786280) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 122608164306980) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3539297) (lf 8781695104366632828964) (lf 10403029131)) (node (lf 12684992677) (lf 6346436649659320827928) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 138551887888456) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127393965) (lf 747685508200841224) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956877) (lf 1008913529116033048) (lf 936853188714823742) (lf 9731956877)) (node (lf 3825639449) (lf 954849988058529820) (lf 3825639449) (lf 3825639449)) (node (lf 974937) (lf 954865383100809274) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 882793497290637324) (lf 17114783975) (lf 17114783975))) (node (node (lf 10738671752) (lf 1144021519816441908) (lf 10738671752) (lf 10738671752)) (node (lf 175926223028280) (lf 1135020364117164060) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 9372081019704308629600) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 127554087092244) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 882809991307231294) (lf 11208351879)) (node (lf 1384489) (lf 9664593936) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 92366493450280) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 1071972721200316458) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42334217707533) (lf 3342703) (lf 8781505954281794551846) (lf 42334217707533)) (node (lf 11544101008) (lf 138548666662936) (lf 11544101008) (lf 11544101008)) (node (lf 62128917192783) (lf 15033303136) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877774) (lf 7674584199774221926408) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14026940553) (lf 123158389325852) (lf 7674728344649111994430) (lf 14026940553)) (node (lf 11585104749883086422042) (lf 94565516541980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1630359) (lf 112157702848576) (lf 1630359) (lf 1630359)) (node (lf 16980598971) (lf 7010528436916257636364) (lf 16980598971) (lf 16980598971))) (node (node (lf 1279072873654468620) (lf 116561319460928) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115941660810297348) (lf 774706004842872862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 116009215295500) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 12616925204) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605864921497911300) (lf 3375437) (lf 747687701855387684) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 8265042144118633463824) (lf 11342749833) (lf 11342749833)) (node (lf 130305886871749) (lf 139649520484396) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 104466221785150) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891648401546) (lf 3391869) (lf 1098981674580869162) (lf 918828891648401546)) (node (lf 31339638579237) (lf 900803493190172696) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 1135006070465888308) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315699) (lf 1062924286098341896) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465157) (lf 107212987826206) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010609527555859234970) (lf 927840484519739420) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 614427) (lf 1144052852273938496) (lf 614427) (lf 614427)) (node (lf 139105067245757) (lf 8781587004781436207116) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014031999119) (lf 1135019269370642508) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 7822230222052832739358) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 14966587412) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 90170691354660) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 1044925284241702948) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 116561319690324) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 7527109338470707314718) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 129756532932628) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 3359055) (lf 765702100364902436) (lf 92918464454791)) (node (lf 1400875) (lf 9298086833846011674640) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 12080119860) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 116012436914256) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789811215) (lf 3539325) (lf 103366038847538) (lf 43432789811215)) (node (lf 64324987412501) (lf 83570400428056) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 9298077846437966217268) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300565) (lf 936852085713534984) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237015) (lf 92363272028195) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 102258876825628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 8265069196502723313736) (lf 2056413) (lf 2056413)) (node (lf 16980484285) (lf 103364831592462) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 872488965) (lf 3309863) (lf 882798996190953514) (lf 872488965)) (node (lf 1466531) (lf 9663905808) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 9371864810638310735902) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 116012436684880) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 1044938478649671716) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 83570400133144) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 139650460008506) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 846753704886501384) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927828394254614662) (lf 1008913528579162128) (lf 936853181466918968) (lf 927828394254614662)) (node (lf 4228325427) (lf 9298167903037351002136) (lf 4228325427) (lf 4228325427)) (node (lf 64327135043605) (lf 102262098100282) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 7674485122781442850828) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 15033983072) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956063) (lf 954873077803057180) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321693) (lf 954876378217087054) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 7674701296663068655630) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 882795696314450053) (lf 3277113) (lf 114359947362360) (lf 882795696314450053)) (node (lf 8412490009117514285188) (lf 9297870661063897497616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044945627757707400) (lf 810740296198815784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 6912794663) (lf 950357389050527782) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3342691) (lf 855775192826708006) (lf 13624270987)) (node (lf 15906218125) (lf 7822176175558769311768) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092566125297806) (lf 13691125836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413527748780) (lf 882793497022201864) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10805715087) (lf 92369915805724) (lf 1044942878306795588) (lf 10805715087)) (node (lf 35737953542169) (lf 810740295393411100) (lf 35737953542169) (lf 35737953542169)) (node (lf 974919) (lf 1135009369001164858) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 1098966279404814348) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 1008908577555300387) (lf 3959660571) (lf 3959660571)) (node (lf 21475369016) (lf 1135030259721961500) (lf 21475369016) (lf 21475369016)) (node (lf 1040479) (lf 1004392885984198664) (lf 1040479) (lf 1040479)) (node (lf 3178761) (lf 90163711868948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1062957274937262148) (lf 1122313)) (node (lf 57728185999399) (lf 9371756716550672252944) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 954855487496159272) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 1044951123972915250) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 103365501976618) (lf 81000834017453136196747268)) (node (lf 92487031319405306755432466) (lf 7527082313574408159256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 139654889193596) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 7674593206973476683784) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 10940039198) (lf 12013723795) (lf 12013723795)) (node (lf 138001528627387) (lf 13690830876) (lf 138001528627387) (lf 138001528627387)) (node (lf 5973385241) (lf 113257214492736) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 1062926485121597452) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399830) (lf 7516741696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 109961766567966) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 116011094343692) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 104466221613076) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 801732003874881574) (lf 1335429)) (node (lf 123705863905425) (lf 1144037463741677664) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893165191) (lf 900806791725056030) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 122606956314666) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111943) (lf 3211601) (lf 801730897383931940) (lf 110512261111943)) (node (lf 90068884532266470469812234) (lf 1143993478645940240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629957) (lf 123157382692916) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 129756533588076) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 3441023) (lf 936852088532107314) (lf 87420906365067)) (node (lf 64324987297813) (lf 7822320290746845429784) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322191048) (lf 954862084565925940) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13724904574675183108148) (lf 7674701293364533772296) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 204823) (lf 954855490918711336) (lf 204823) (lf 204823)) (node (lf 139100905971885) (lf 1135009369000722460) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826971) (lf 1008916275210747976) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 846766899428884494) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1071950180540858410) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 927820693310242832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485861384) (lf 9298113863140357341214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 134154579869812) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3318163) (lf 7674701308757696561188) (lf 1138699)) (node (lf 11611234469) (lf 6641539518842936737816) (lf 11611234469) (lf 11611234469)) (node (lf 114912858300615) (lf 14227767360) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016382146554406048989228) (lf 720654014831771656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898505) (lf 107212584484888) (lf 1062963868517138488) (lf 44531361898505)) (node (lf 7986470969) (lf 10603446300) (lf 7986470969) (lf 7986470969)) (node (lf 134705007206597) (lf 900822187572265018) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 738678309214519308) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10330573028832560988168) (lf 17046986878) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341855) (lf 927853678659469340) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 9298167936022699835476) (lf 8389369933) (lf 8389369933)) (node (lf 2072801) (lf 90170691190804) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 104466222415934) (lf 4764803079)) (node (lf 10847144904496058220550) (lf 98965710602256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 7527109343968265453608) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 116011094589482) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3260777) (lf 1071947978161717286) (lf 1155085)) (node (lf 8707709974640019669132) (lf 10201071640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 123159127523406) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 1071944681372106760) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731940489) (lf 102265520603164) (lf 1071971073140834384) (lf 9731940489)) (node (lf 1531963) (lf 918826688060915740) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 954873077803057216) (lf 1728711) (lf 1728711)) (node (lf 8523833459) (lf 7231862344203410636812) (lf 8523833459) (lf 8523833459))) (node (node (lf 12550660251) (lf 1135014320964337722) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 92369580261406) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 122604673761288) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 91263223513108) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 1071971071261786192) (lf 13745036271621)) (node (lf 57727112224777) (lf 918813493921579024) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 109962706092076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 104459175182392) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743109) (lf 3277173) (lf 1062942977796014122) (lf 95117487743109)) (node (lf 133603213598867) (lf 9297969744653746339864) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192777) (lf 837768494254080052) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 846770197561163784) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 29139004465171) (lf 107212987432990) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399583387) (lf 917532) (lf 103916399583387) (lf 103916399583387)) (node (lf 761931) (lf 116555749425216) (lf 761931) (lf 761931)) (node (lf 1711436586065756268) (lf 1044938477039058956) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88521357615255) (lf 138546787147840) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311429) (lf 123155906297886) (lf 125907840311429) (lf 125907840311429)) (node (lf 942183) (lf 950373879980359692) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 134153036005396) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 936839992696242214) (lf 1335431)) (node (lf 123156108083344) (lf 1144052856904466556) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259987013) (lf 1008893184392560670) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 14966587448) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 3424597) (lf 855774093315080228) (lf 92919001325701)) (node (lf 837764100167843978) (lf 10200776728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 12482773050) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1062972120357503038) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 878285499884830736) (lf 9003074055346641010738) (lf 113810124972175)) (node (lf 134702322573477) (lf 9298077831044803428376) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 1135006070466281524) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662549) (lf 8560226073697495678984) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 548928) (lf 10268893319) (lf 10268893319)) (node (lf 138551150198956) (lf 113254932676636) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056395) (lf 8265069198701746569292) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 846770197963816974) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 882803394237464626) (lf 4630683653)) (node (lf 95119098552453) (lf 86871082516496) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 9372080983420424912926) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 116009483042852) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 3473761) (lf 8707800041680603316260) (lf 5033287691)) (node (lf 103915460059301) (lf 711652311524687896) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 17046683712) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590605) (lf 74770548949000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250834952) (lf 900827138058944536) (lf 1071984262045827128) (lf 1225023080250834952)) (node (lf 11437512784544167936022) (lf 900806791724777500) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 134154714497220) (lf 9371864826031473524794) (lf 134154714497220) (lf 134154714497220)) (node (lf 2089207) (lf 87970325921804) (lf 2089207) (lf 2089207))) (node (node (lf 10738671766) (lf 1135014320561684532) (lf 10738671766) (lf 10738671766)) (node (lf 139650796044446) (lf 1144026463994478620) (lf 139650796044446) (lf 139650796044446)) (node (lf 15101305037) (lf 9372081013107238862932) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 10737877012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 129754989854828) (lf 11208302727)) (node (lf 1035920284480454790) (lf 112159850332176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 918826688061112360) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 950373881993625642) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3244397) (lf 1044938478783889446) (lf 15944059559941)) (node (lf 11544101008) (lf 116558433779736) (lf 11544101008) (lf 11544101008)) (node (lf 53331750412361) (lf 14227996756) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 846766899026231304) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940557) (lf 116559171977244) (lf 1099005865044639848) (lf 14026940557)) (node (lf 11585104751532957909034) (lf 1144006672784883740) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023647) (lf 1144024264971190336) (lf 2023647) (lf 2023647)) (node (lf 17114833147) (lf 7674593209172499939340) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279038238836817932) (lf 112155286831139) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 9297915704756752678942) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1004417075240370184) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 103366038798356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 1099005863165591656) (lf 40134926082057)) (node (lf 11342766217) (lf 1134986279256588304) (lf 11342766217) (lf 11342766217)) (node (lf 114912724082885) (lf 123156845821996) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 127558314950712) (lf 15638241449) (lf 15638241449))) (node (node (lf 774698310208405636) (lf 3187075) (lf 1044938479052324906) (lf 774698310208405636)) (node (lf 8929061900174174208146) (lf 7822257240352062128152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 101553310987325458780586000) (lf 954862082686713908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16846332147) (lf 855758700152291336) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 918841536971112478) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610987) (lf 98960341893148) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 1144037459110920256) (lf 680011) (lf 680011)) (node (lf 16980599029) (lf 7674701295563557027852) (lf 16980599029) (lf 16980599029))) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 6862999530218191224862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 950352989393338382) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 747687708834709540) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 801734202898137130) (lf 1597579)) (node (lf 417827) (lf 684626312492679184) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 7527172388865490616350) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 116011228725310) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 3359063) (lf 1071946878650089508) (lf 110512261177481)) (node (lf 1053944578863022218) (lf 918817891967795224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854107422429315212) (lf 116560715481146) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1062965524495695952) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 13087408144) (lf 127555966140472) (lf 7600770206283894702214)) (node (lf 134153036538034) (lf 954846691403137048) (lf 134153036538034) (lf 134153036538034)) (node (lf 1990867) (lf 918836583665762362) (lf 1990867) (lf 1990867)) (node (lf 16980549845) (lf 8781695088973470040072) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 138546787123228) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 9298167931624653324364) (lf 1810525) (lf 1810525)) (node (lf 17114816703) (lf 882808890587643918) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 1098976176351641650) (lf 13221568645)) (node (lf 99517413499013) (lf 7379409277394614468624) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 9371720700947792756776) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1004407181514620964) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3162467) (lf 765703199876530214) (lf 11476770955)) (node (lf 11611185293) (lf 92369177608216) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717199) (lf 139651399532616) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598604) (lf 765699906710355976) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114908697059469) (lf 107212585173016) (lf 1044939579771912254) (lf 114908697059469)) (node (lf 4362543145) (lf 1008893184392282140) (lf 4362543145) (lf 4362543145)) (node (lf 729111) (lf 9298113878533520130106) (lf 729111) (lf 729111)) (node (lf 2023669) (lf 936836692819181580) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 102258876825635) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 1008922871206674460) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353229) (lf 1144052852273938544) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 129753110380564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 936853186835775550) (lf 13355835527)) (node (lf 31338833174565) (lf 138548129792016) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772246155) (lf 1134999473396121640) (lf 15772246155) (lf 15772246155)) (node (lf 62129454227529) (lf 1098994318964588586) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 3375473) (lf 8560226090190170095654) (lf 42334217805837)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 138553498501216) (lf 53331750412305) (lf 53331750412305)) (node (lf 139654017663182) (lf 8560027915313891016712) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 14027071633) (lf 13087146012) (lf 8560226103384309628990) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 12080021532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023575) (lf 1135019264605519936) (lf 2023575) (lf 2023575)) (node (lf 17114816755) (lf 7674611223571009454092) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164980977407000588) (lf 123156241842240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 9371720695450234617886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 122606285062156) (lf 15101305041) (lf 15101305041)) (node (lf 3326223) (lf 114354578456596) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 846768000416923684) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 7600977371862391160848) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 9371783753541599313964) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 116011228954686) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3416479) (lf 7674701312056231444522) (lf 918828891447050372)) (node (lf 31339638579221) (lf 918817891968090136) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858316945) (lf 1144013269854847028) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056519836713138) (lf 1071931485487300616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 1134996726899245086) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029098) (lf 954862082686615580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007643) (lf 7600977402648716738632) (lf 1007643) (lf 1007643)) (node (lf 16980549869) (lf 87970459844622) (lf 16980549869) (lf 16980549869))) (node (node (lf 8191075032088930599054) (lf 1144026468625399884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 810734801861902366) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 116009617113108) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 103365100175396) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p34832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a478b83151e3a3ae490e91bd1dba186461f881b11b623bc40c88f30faa20b478a91bd1dba3ae401a882d05b203848e98eac9e2b46f476e8619072e1dac3898179159103864168f151de202cc3f880e09e2b20b4113829705b202bc91b4393a43a30e412e91bd1dba3c3c61d8f170c3230fc40e88af10d220b411392571e32487c77882a31d5a1e1c1c986c5062a118c2498f14a43f1a4414c4c3fa37a3b7410c921f046130ee77c827906563b9a61ccc391e0e3be48de8edd04da3c5c416925b24c10e4e3c3839298733c3c41691bd1dba30e47788f0718760a8c7568ec902a60b7261dc82d187630f41d08c3f0f520e5a61cc82d044e46f476e8c39052e0a6405f86911d5a0aa478c5263a37a3b7410c83151e3a3ae43118035046130e64168c38a4ab3c1c416925524c3496478c525f8e6e1d1292cc787072d495678792551e2e496492dd1bd1dba48744168ef9044e086412e825f1dce193c91d8eb324ae496c7788685016a0a3441788f31032471c75c525b852e004c12b5257a37a495c76e5259a4b246f476e861f243a20b410c822d102a23dc415925b1de21a14764925da37a3b7410c82d9028e4924759525b905a089c14b82990036181417c5259a37a3b74416822724ad49564168227237a3b7492a9257854a0aa4778922f1d59495677c91bd1dba09b430f819f243a20b410c822d102e23e4422834d073a31aa929c2270c9e09e412a52518abe06e2927c1950765490e3449248905b3c1c9218ef1058620b40598eaca477193c13c91f4905b490c77882a11df246f476e8219058a0b0c78c8ead0c3e1a14018828d105e23cc40c8233067608ba2f3c051043220b412785e70bda08b491d9248905b0864410882311ee23e440a882d045a17a4924524d818e12f408e924b80b61582924c0b50519491e2da8534a48b19ec3a2524385623c1a920c0c5053548fe1e4846d07bd4836906811ca47b1674060847f01fd3c5678a8f12a477476440a5239915e21a28f7d1bd1dba0a8c8f751ed8be647b291bc12901c112568f988148903120424a859ca46b1024224523384c63b9a918c6410cd148be05f8296a45b12442ce522b8816008a914c0b301cd489e1e4852707b9489611385fd0c0a096c00a82f8a447089c009801b04b617fc17c5221a37a3b7490fc0351d710a26415882105160a242f68005049d48768de8edd1df2486e1848eb884b3018c12c52198cae1582466c8f31199485e34586c0a42b074c0e88022a427012401147d391f21f4a908c6050db51ece3d98006a41f07441c047b58f6a001a906c1f71d91482e34c859ca41323b447c88ca87f70f3c24983faa40f0f24310852707bd20de247847d0b391fee47b88368f8b1f143fd52058f4a0ed2478c59709391efe3df88f0a4070f3c1fd520180c615828ffc6490cf947f643391fb91b623ba8fcc6f50f77219c3dd88ef0e1d47de11080410592090a8fac05d04ad236612a864f1e2d1f0e3e188d8a3e723dc41048d58442011431c8248904b235435747b98f722092463c5f10f86231a8f8c3d100be13043298412a3df470c77851ed8f4a1b6a8f5c6bf23d31a34347859ca3cf1a2c36d51e580360a4c17b51e384421be431b824b001a0bd28e8c82311f220b28ded1d1044246f413991e3048e002412951e3a37a09cc2f9822104a94786139822123c2091c2f98254a3c3002400582570bfa0a6a8ebc691053546f677391d11df2475c779832b1e1e46f478351dfa3b21f428dec221062646f28eec3cf008a18e41fb51db879e011431c83f88fe304a416c47bf8f7e1fc28ecc8f71055475e1948ef8a3ab16f41cc51d382a63b22250c5230e25126e25085850935474615e8f06a39f1f54432c8f310c9473637c82f6a39708840228639048d47264798818a38f187c01a8232a38b1a6c065829ca3870da478348c38f72230c2f851c18d2e0a6a8dfc6af105623dc46a51bd86c20bc4179800d0bee092a363c5b50bc91b1636285f50d8d46ee10e8051049d20364858808824b153440688f51145048e091801302493fae853830f1fd546e60268641049d3c561e4803907be0f6c78a841b0a4e3ae278acf1d08363c528dbc0cb0b3946d606180c70b3946ce0628691053d46c62e5850d0bc946be2e591ad8a3615828d5c5cb09fa115426251858b9a46128d4c0bf056603da8d3c4330ac137ae34b86dc9bd337a46f58560a34b1a6414d51a3a3321b628d0c7670eca183a8cfd179040e46760e68022a3371024205825aa3331a54349859ca32f22cc336c8ff112919ae33685e70cd546560e680cca32716b429581d9112e23d440051918ffe463e47f88b2a31b1174265518b8442088c14251898b9e15843cd859c993332641d88cbe8a8b152c2a28792a30f1734203845509f613128c2c40709911b8634b829e8dbf1b842fe86dea307202448587f2a3031e4c8bfc8111176244a8bec1c706b1223e34d859c86ff218c47c888e86fb0dfc2cd837ca2f718fc34486d2a2f306640e58206a2ef1ac435b860ea2eb13b406d8132a2db17240e0916ca2e71acc35c860ea2e3073c100516f86720e74170833286230b84188516d8746459a8b5c6e70dca454a8b4c5c30ac616842ec51678322079a8b2c5a309d611c27a7c56b0ba9030605e80c10b393b6e10c822e9d573b6c018802b1d553b6e7a780271db5) (ReplayFast.packedGroup 6 0x4b9a471c8f511c54c4e10791b0a6230cfc1e24ef183023bc2987c3d708494c360c081da8f7b001c45787bca617169c0e092b18b924ac28e0c22523814c261d383c0a60f074c982c4590b39459e2e483af22cd4c0e3ff87e2913722ec44d47e990be1fa2980cf1f1dc2098c77548879216221a8ebc03b01ed06c611291d6834f06c429f81a6a5ff15fc2b881daa5fb06ac97dd2a910ad14d628d8534a52b146c94a52f981b61354099482b8a3620aa472c8e711c94bde0c792ac8a630f9c29852f58a361c7c2de92948a6b1c7c29a52cd8ace4b32979c51b0a694bc60ca8209036d22e645c88bb10b60f1a977c17903b530fe2e48c3ea5db486c42a52b78b6605dc95b918303554bae1d691818b8e460292bc5c724ad4ba62de878ca5cf036c0ec52e588aa1672971c599093d4b262e185a50e924b22970c805117624128c0d18103cd4b7e2c3858907014b7625c8122a5b730f41e152d9813a06ea96bc091010a008a425c8ff10954b5628c83d70a5120fe485883e913f242c44f854ca5a71cec39e860ea4bb15fc92e485d90be2172968c9111117239c44552cf80e606ba966c17903554a962e483af25494b2e28d872d0a694b263c992690bb14b1e1ce83c0a58b0b848be52c38ba20ec48b845d58ad213bc2ea52c1822e461a95fc51f0b394af6327867ca577030401152b98e92497295bc17703b54ad603981a89e2718b4122486983821d241d681db10d23c4a952c749254a459a959c56909e2175a29ac5bd0a694a0e485890924c549662d392589013214c42d890b1176202445c928303cd491e28d9246a56349640c588bd03ce204e42f8812a55f16dc28585e4908323d442052ad8b4e15ac92c81ab255722d4954c8f50fed4a9e39c87350c1d4a968bf925c987f30fc0f348fd91fe23f43b952a390a6216c48588bb101222e40f385730bb14a861d2925524c530f661e8908a513171c2d39288a4ef49dc404529f8ec21d7c307526b8a3e1d7c37f45378a3614da408c81124d60f0a94ec5cf0ec60ec43d3529b822e131294cc51b0b7614d294bc51b0a694a561f08530a52713fc22a8498a523214c1e1528f8c4e1b02946c51b0a614a2e45d88b8a51315ac93785d8a50f071c0ed528583b6460e3ff87f4979b07040c58bcd03cd02b68c181aa815702ac00480aca50714fc2ec52818e321c94307527f82f23bc628c8ef0a4fb1d343b8527b85c2443293cc33d066549d62e39274a4ef242c4584f138b8e3c4a93ac5d91162242c789c80912123c4a78ac5b31e2949ce0e6810f03fd3c762b385191e3949c68b4926f878249b645c926b9176216a930c5a124c149a6458926792162422932c12b03b1498e2e38733074a1e4a930c17b238949762e38733075e1e4a78ac3a71e29496e2b98770a4b315ac2ec52578f264956484890b24a7214c1e0523783921d342e4819105c20ea41ac884b11fe202c0f351c38e660e948e1522f880e1122910ceb90ee1486e47f88fca43317241cf81c903cd483648088970a5947be4599168a3db226c45d89050ee1474e06d86a51e8522562178871912a23fc43851c78ee23ae48b4489791ea225a8e2c5190ac614b48cb9168a387171c3a48c3b0f26463e47e88ff12193c7629681ab1e33225447f87f49e2b171c3a48c3b11fa23fc405890d1e27079c2a587929de314b4773c89711ea20040ed4eb9a31e23f2759c51b0e4646643074ead8e021dc26ebc7150e3a183a6eac8bb10211ffe47f87fe98d30e8c8b68c3f8782202461ec90b10a530ee3a48770987307048b68bcd83b62af6404886992161ff2416c19522e11b1e2e586c6845f00e4117482b8b760f84299482180fa208447b87c68caf1a5c36d42598446195c12c48198e7248623fcc6050c1205a417b439391761fe2144c6270d85040609e80f681c348748de8edd05123ab4018810101c220b410c8393069e0dc48f78ef1045602cc40a881911ee23cc41587d5051e19fc34286891e323c6c43484630fe20392434d1ed0d850e4e78391bd1dba0a24756882d044e08646ea8dd71d720e4c78c82a9238e205447b882b072e3b243bd878910d23bc48e2829711df03242ce486985123ab48de8edd055220b4342925c872720b492c4289820220b411391bd1dba0a2490e922f1de20e4c1528f071e320e4418a92631e3a207475c88af006a21a4764815301fa118c24992071e250e4e113882d051248bc778921d020246f476e88ef1e360e4c05d8eb30bce488c77348ef81c20a249024393844e20b4144922f1de23c1c90e8101237a3b7410c83931d66490c4178c6911e620649314393905a04f41c9800901ed0e4e070813d24190a2607083611e0d040677c91bd1dba097c1368ee724a63c5a070c0e1051247bc756882d237a3b746ea8dd71e0e0da41b6836b1de20a9478c848123a603f607e800b02010a264168f0f05123be41c98c3d07460d045e68abd11b306540dc43939df2089c8de8edd04be09b446c8ee6851303841a78ef9237a3b7410c825d07263bc44778ee7051223dc40a921b237a3b7410c9221045523be12e8279237a3b7478b861907263bc4070882d069e3be411391bd1dba0864477825b0caa3c6c344828b18da20bc19c88f3103208b2477cf0f1bae01740308c6d07463c1c5ec836b040d0e4e8e180e19e0e3c3c61c8c3b04ba495490e882d0726)) (q (ReplayFast.packedGroup 6 0xf9c94653c988e64f1e4418802a7534ea496653c58cf619dc1fb53c380a602929e0c7590b394efe3a48790a77b00fc01d849aa777115c30753b98af61e429dbc57f0f254ed6406926724bb49748b353b386f616729d8c39b275f073c10353ad87fa227a9d5c7630b394ea63e28914a74f03148e044bf8e024a5a230d199097e11829d2c40709894e8e1ff84a8a74300fc1fa539f8c5e1d129cec4570b39465e8cb8528a737169c2ec81c1273322c440681e4a72b027c9ca5397a4d217629cac67b26b54e4e29593918cda22cc2ec538f87ae14ac237888311314e36295866d271722cc2eb48718b520f5c438852aa713066401153878e921e4a9c2c205270707fc0e783b4a7034bfc3b8537f8d4a1bba9bec67b23cb4794223537b92021dc29bcc65b0e894dde31a83f6a6eb1b249b9c45509854dc61ff84aca6df15f4254536d8c323b6a9b5c19902d54da68cc86dca6cf0e6c10352b381c246f418e52ad8c560fda951c6e3094d49fe2d9927c9e333c640d452498d4a1baa91fc0450c72092a90fc44f094d47e633d844923cb156c3a247b78f6e03928e3c455098911e623c859ca38b1b3c25351b98cf6112a8cfc62b07e51ede3db87d49e9f0d0c7a75193807e14ca759c0590ac10fae1f5928c979b134c352846f094e221c43e490b8e2e3aca47fc68b0d8523e62d291c690d316cc43448f78b864ab247ac5c3254523ce2e48bcc91db16b493f48098b862022473c30123f123762e8919e91b714648c948d38b424712462c5c3256508be312822e918316cc61d48bf844a487a45dc21b249122be30e923e915b00748f2485f84d246e20f4c5c903d117762e185dc85cf087c173424f8436093a146c21d05190a3e10e828e851708741454291843a0a421edc3c907b50f761e483dc87b30f241ec43df87920f7a116c219045908ce10c823289531714254452d8a3214b2294c5190a51176e2e185da8f27171c3c941ed8b9207b20f2c5c903c907ae2e481ea8f2b171c3ca47918b8e1e423ccc5c70f3112b62e284ac894f171425344ab8b8a12aa118c219046108ae10c822a909f217c42748a39176228a43cc8bb10f1201645d880490eb22ec43a47b791e61eda3f6c8f30fd91f2e47987ca914b23e445247b591f21ed2450c8f911d9218e47c88628fd723e43f5481791f2205a441c8e711051f9e47387e68a9b23d42a6483d91ea20f243dc8ff10f521fe47f887e906b23fc41a486d92162282424c90b10912146428886c9157214446e48a990a2234a448c851112121ae428886a88a722bc2294405915e10123eec8af0fb91f3645787cc908f236c42347ef91b61fba2f8c8f70be11ece47b87b28faf23dc3eb45f1917e17c2453c8c50be1229646085f08b0322b42c048a391561602450c8a70b0121ee45485808a9b228c2a64879914a153243bc8a10a99114e43c845290df21dc229486d90f6114a202c86f08091f064368404800f1f0400347b78f6e001a975c75303924baa2eac5c30ba94d960c881e78b92079a2ebc5c30bad4d8e1b882990c0a0a5c00d82f6a52b16ec94a5361832a08023cbc5c70f2d14c62de8530a55f172c957482d8ba220b2903c037240d490e10e9242a483089492051f5844647d28d9c2252365473611391cca3c70c5c8f1519b8446466a935c6551bd5469611291a4a31b17348c646e1844a1b82125c22104950926110824887e70f3c1f943f9879e0fe237fc51f0dfd05ae290816a848b088412242478442091a121c2210485096e111825a852f089414b45e58b96179212bc22304ad0956111825484a7088c12945338a3614ca230c3d308c10fd61e783f487ef0f3c1fb44c58b9a1312209c3d108250a7e112829e8533089414c429d844a0a7214dc2250535131e2e684c68987173426144c98b9a1322265c5cd09951e9e2e787a69dbb46f476e4ef381c23bca17bc22705ed0be611382f885eb089c17a42f1844e0bc2179c22705e508162e8820483ff17440ff51718ba245c2100c5d10401080e2e882028e771cec935523b844648ea8f0c2af23c145e62e89178a6bf064c0da42078ba2081a9aec4090ac14d6e203850308914aae227846e9e9f063c2b585c3035e4aac7a7535988aa1272298c51b0e5214c29abc5cd080e15829aac7010e894d4e32d842ea6a30c341879094a69f212c40552738ba249ca21cc4390ac14d3622680cf09394d2e34f849aa41b1c2490653498b9616dc28385e4a5ef170c1a192f6a68f16cc9434ef18e123bc2471c1c1254921ce37888e310e54d16482888591762212906c5190b6648329a1c89b120948363b88181241921c64388424a4b3170c92c5341821e044c0114ef18b663bc299fc195258517662e185d8a50b4a140d3533d88aa16dc27e8496a677172c105882ca67317240c581e6a66f16b40bc92869e2708847895335a55206ba999c85d077d1d663ad87590c1d4cc62c4859b0f194cbe47a8872a65b0ef497d81ae8fef1fdc47a885707814cae45e9287100f217c40352d9832a082496c490992162424994c7530b8e0eac3998792a64f169c3a981c7075a49d693a93258a7e14f48c053238ea60eac962529b8ba2101c281929aa6430f5c21740f181e2008a295c5190a554c7e06d81dca63b05e478e531b8ffe215298cc8df0de11f9643988f50fc94c5e1ff842ca62b221c3f052e78b62) (q (ReplayFast.packedGroup 6 0x3b6676c826d04d63c4276cd0b104e23b62a99c03307b6473c071553180563b6aa97c06300ba1312a96c691056a4902a95c0311db554a643587ce869305dc1a488f6aa4f083c95755258df20bd2a74c03b027253a26c4cd891b06135c6cc4d7f89d235faa91c4d309b236026bfc4dd09de35fa6c4c4d109c63622a90c68b0d7d547e2de871f2519547608c9194a78316fc9e0551b887e18ac01f83f8aa3315a426b85d6a9bf15a4a6f55178ad21772a8ac05d0e7932769948c9caa271374367950f0f2214f42a385d72a234fcc253550f9222244c445928b094e14ec2eb53e38d9e471439993e2aa1b169c93785d8aa1719dc3a250cb8e8a06e4841c03f0c5610fc1fb4efb829a056c24c4ee982f24bda76fcee92136420c1328ede9dd33bec12f826b1dd13bee77d82612195542647288b6aa0f16f42df9202aa0b003c00e80f6aa073b2c80c8261200d502e85282a31ed93d2ea81940b1eb60a947a5540b854e502aa81cf7121520a8c87c5501854e4532a7fc13d02ae1312878d14121e20a9c7b454fd802e006496954fb8c66091aa7cc7e9117951fe2b1947ea9ef036c09b54f58c6e0912a05c2a921114e2e3fa87ff03ad442e8c881dca1271ffc9c5508f8d2e0a627edc2a51f7d3f5613e82429f8b3f547ed9093061a3f127edc30b06123f6a7ead10b1faa0c3c84741e18caa502a0ebc1d70ae60782a76c55d0332066ca7684c4a9e7168c2eb54f18b4613a42eb54ef823653b608c8022a9d7010ca74c0bb01f1539e3809294a9cb011429954e38c02181c36e54e18bea1b7239ec25b0e7a19543d35465a8ca1762a6fc5a50bad53762bd84a6a9b7460c9a3517f875e45fc8b354d98a2a20ac2895493a2f2524c10388dd0b32103c26254938aba066c262947188ba008a9a0c0430a654676a6393410127531c102820303364672043c093010e008a453c0412925114605d8120880b13b4a38404f8aee113c228889f114e013c20254d78ad61762a6ac66729a722a440f54d18b2e125aa67c1cf040553362ae8446a8bf14242255365a8be4d92a65c40f022a1312a64c6191db6125412752c98e664b229a7d34f06b1531e0e581990401531638488d2a72316849c85451a8a20f6a9b5c1cb26d5530e0c59484a983199c03e94bf8f9a2342a5ec8b324b152ee0c79484a973072c2ce54b78972144aa5ac18f11ed52ce26894b1889e12aa78ec17b1e394e3e0e882f4a713066c9c451c589ca113c1ff91c4a547139422792a3271d02b60bc8567038202b2991d323109624349944a898b8e1714544531d8b5a063c98e54af8d3e1dcaa56c1c1267152ae3528772a9531a94a53c74d0ee551ae0bd946aa94b181436154a385c20ea488648a39146241278ec5ab1e3947b68f6852ca943049c282811ca93f47243ea549d8d561dcaa4dc637049552661d583af17c502b60c580ad2671525e2b885d8a4d31e5c93485d6886f10dc2b0464b8c9a192c2b054958b4214b2a49c6330596092a0d5c18f035552461eb852aa8d716aca35548f852a183aa46c18f2599522e0e385b303b9522627a85daa84f169ca1354878746064447a83c0a56f0cf495b548582ee23daa41d1d9051951a60bb9468a9034aa4966547fa4ee51828f7c7ff23dd51f60bc88f6a8f74fcc256546b831e1c24a35547980160292932c18b0382159c0bc85ad1e3214b4449889d101a201c93281e4a8ef486c3b8400790d6001aa3ac04101ed51ce062802290df230c43748c7918e01a400354718d4a11caa37d34728db464492c546b867a3c72a34c33d0355519e05f829aa8cb4ed4458546387a61672a30c5a10bad517e93b9168a2ff45fc3cb545d901a4faa92ec69b01960a6a421c84310823754487925ca4eb07241d6875324e919e6020824a8ce719cc33c860ea8b71a2c30754598ec60e02a2bc57d08e5515608381e4a7bf07249ef4b5b8d4a2d6aa29c2470012095aa28c86b103d513e36b86d50c1d51360e6811903fd459e0e09166a7cb1b3c3a4926727ca1e54081839b0409512e0e081e6a893104c2b0544783224baaa22c74d10d9510e0c892b928831ccc2a6890ea87f1a7c1ea849ea7df4fbc0f2543d818203da427c359109e241aa1dc459093d50e6a1391910bb150de94585d8a86b065c0535433817603daa18c7630f4d50be20384c2a85b022c0cb81b4a85722cc9c0c7ff24364e02a14c57b08e5509e0e081daa84b2414a11d28b0bb55086045941f832e06e2a0ec44f10d9506e39a86fea833010c1fa54178abe06daa0ac5990939504e31a83f8a823041c0f4538d8b42158c27183d72719503e08a8022a7234e44296540d87f218c424e540b80ba096aa04d3d10f19501e3ae838b0f1920962f88824a80b1a0c4365403a4ee175aa00c09b03794ffe04d81baa7fb15740dc53fb8e664e1a428c851000d4fe633b860ea7ef18e490153f58abe06ea9f9c88b116d4fc60ca81baa7df152425453ed89a2487a9f5c3a903924d929f4c73505e54f9e36784ad095615242be81e4a7cb499c44387490d9e1e442a384aca7c7222c4888796a7c3192436e489587ae16a444a852aa7bf0eb499c53dd80860fda9a1d3430ed921e62e3818f0e6621e44898790a7b7129c9688790a7b31f144834f199e3214b29ebc6cf27ab1b7c83c53d38a9206ba9e8c597093d4f3e2f18216a79b00fc05253cb8e46) (ReplayFast.packedGroup 6 0x2062065c0cb053d584e20591aca94b17dca5255b3ab66240a956c43b25595846259859cac1f18c434786beac1b17f435f560b80a6028ab04d6052095581e31b82bf1d2d58167df81a31d99580e16086c4ac0317dc30286bea88b1724a22550faa1e1e5aaffc40b089157f6319824aa81f0444a0755fb85260e0aafcc637049157de20784caabeb173420391acabe73ae493e52a3880e4a8aaf8c2772bdf015c053519789c60f5c8cb85d6abdb173c3b191b7070557ae110831a836b464c0da4c0d874a0e7460655e9877e4bb43b754a98b5e52a4af3d2ed07855796280922ea27b413c2f1913cabb3576482055e3874e30fc2bf9256abc350a43b955dfabb6415aa14c57128515776352876eabb7178c8a655d98bc64472aebc3d10a3a1582aeac6a90ddd03be07480ef004505ae174819302d5574e2a981b6aba3065c03249598c56480a4abc90d10960d62041c5190b5221ea040c95712b2008a000c0810002020aae7c6cf0f2e4b44a58544583925112ae6c32506361be417c497f92fe260401155cb8a064e92ae4c5010bc9571e10185890bc9571628285e4a92316a4a4855c38b4e519278ec7091e3955262d794a8a63f16c498f5469831e51a244ac565112923e638488f8aa471a44aa44d899afe3622788c4dd2a451f061868f1088a70f3422943cb87961f0278ac1c11e29569e2e795a6ab831d24931551d88ba54727eac03d1fa956fe0628296845f086411755bd856a22fa457c033115d56ee37d86050bfe1b7437e87a6ab730bac39d54dd8d9e53743ca55a9830256a2adbc81103d151c626484c7081e51c2adac5d509de22dcad9c8e50de556c626b83ff094d11862ce80c708c12f3622785af17993bc6778857f241956be0e785d10eba16fc2ce55ad839e07faad5c209032a06ec93992d6ab5316842b19438ab4f14741e887370ac1544e3a99512ab4b0e744cc55a38abe1d12ad0d12122b60c2c85451ed8e1247b2980c5b525193f961e9860707a218042828fe49e3f3c7c980826904de42127f2c6db09853f367e28fe505fa3f32acfc6db0995439613e8246a17b26a436789b29e3f3c7c8728261217956761e783d1088d566ea6681baa817502c87a5599875a565e3c995958a96079a1bac3750b3950461d69410ab270f3c1e8809d088956462d0910b28c1559e13f958aaac306540db547fa8fe079aaa4c2b50d8530e60c085ad18714fe67da83051f5d4a8e088845d098921c61ff85b10ada0f5c0bc852b10e2224c44392a2a68716ac9a1852ca6ff13b49bf43578b6a14ca1aac3570afe0d52476c67127f11dd62b388ec8edf1dbc2b88774aa8b1a9c37754538ae215fc958517b902624543ca4e2187f2125a1fdc0430c620fea63fc58f0b1a31fc710839b07065512710d0b11c4245ecaa486cf28a555265ed85cf196d514e5ed8cb2a2f72f6c2e68cac935726ac4d6860e9c43552474c4e178c9e09cc316945298ff31fc70b8bdb22f6388263fc5cf0ba20ee4ab3956097b731fc5ed8e1cab1f089c1128384866f1ccc19b4bdb97b6054cab14de98d3a183a63fcc7f1bd1217e10d885eaaa7155ca7dc77f0e89390602094fa9bd32f6c6f48e410b9617441099552ab1b02fc14b5553aaa63882ac5c62d1d2f01041234de98b9615642e88e97036d377e45c916897b7385c6ef8bdb1c2e55247104bdb9c2e37a45ed8e1d18ff0e2cabf4bdb8b9e17445ed8bdf073e31fa5edc3a707422f6aac4c1470245561e3278254ab0b1bd417347ed8fda20baab7c62d050238e601e82469b9f09ecab74dc79b8e373c71c4e779cee207270bce172ac539de3e680789b9f373c1378e76ab0701f4ac0c7cd103954ee2fe86c29c2f05642e585590ba254ea6efcddf1c3a5604ac1838b1c2d560e7208e209c2f56047108de9072e560c1b48e13064e385aac1c58f0b1a383c1c382a30626382aac0c5cf0ba255fc1c583b8aaff173c2e587b0aafb11040534e97842a05340dc4e81982a0f5c6074e5380ae095a71fc685051937a62e885cf1d020e241dc82a105f615542ab85592afa390415882bd05860b147298e3f1bd23a5c059868500620a3441791c90c3e08caabec5cf0b9617445b18cb1196e2f949938c96aaf71b3c66855798caa0952abbc6cf16d155ce02e8252a2f7173c2e8917b196d3a06aa495731d0155d65f28cad020e294aab9c5cf0ba2551e8bd954717e945ee1d783a517c939062e785d11c82329c1d38be29c83173c2e8839f07422fd26ecc4a522f5371e6e3827104d639026e3cdd904da371aab8c05704a555be02b956d8c9e095aab5c12b009601e2a23c733288d143e20a850eaad31254aa555678b9e17441b883b8aacb15a46a755638b96174410a55618b1e16342e785d107760e02aafc0190c1d557664b8be5075a32daaadc809078555660269542aaaf09dc02b95558caa095aaa9c5cf0ba20ee2aa8c1290245553e09480f8aa9b1c843d8554b80a2550aaa4c5cf0ba20eeaaa3c3a3196d55162e79545194e551caa283a7192d551eaa285d117c555162e785d12a8a551c1d08be4aa8f173caa285d117e955161d6839f196d550e322824eaa83054c10a553f8d6a183aa9ec0c50dc154ee0dc8212a8c3158ca3055398cce54de4548828aa6b014c08f50b18b9a173c36f50ad8caa47d2421c03104550cde0c883af10860cda788c3092159)))) (q (q (ReplayFast.packedGroup 6 0x49f2babc8fb2d2249fabaac4c3098e103c08e575380ae09d405457519f8e0c1c850574f90325122ba6c73306695d2e34c8298ae93168c27585daae8f237c47488872516176c2ee856f0a76129a98ac5c50b46507297cd31525f14e0e28d851f0e5d1ed6105819527061ed2ba2c67b01425792ba1c4ad0956151c9dc5741a4b222f442e973f87420f0aa4ac117292a08342c28589098a15740ff47b5832a082c10240d38792208c41388630f6a1f341ed80d300f95cf6013861308da4f5e21083da98f304a4b708d5109e635d2639c3a525b65702638c3a3032207044084c6f98e21ebc63d8c790d8a1a949eb906d09ca134c6378c73272a0b529ebcc7918e21a9463e82d90a0a4f5c639573b91725222b9cc05704ee095ab9bc5a70bb15cd690a92e4ae6703f47a148f382f223ca0f4c3a703d15cc619c83bcae5f19d4337929ea64b07243a993250bb907a6933880d03d15cb669586cf1a4d5b5e2d285daac1f22cc90d95c58b4a5b4a1f5c72307d530361d18c0ca92b0834ae254918ac65252912c5632dad488e23e960e8d371594a4840cb8d36032a2bac3712446489414f404f8aea013ab95c4e10de14ade0c792b6a887171ca214f198ace3c62438c4d310e1554eaa9957eae53242c94a5429a85212623ccc5470f315c9e22b869cabe71694af9964aae4b0c5cb91c6f90e5d56660e49267101a1d4cacc52bf8b9e4afab90c6550cad46060c89180accf599c45e5709a76a5c22b8fc27905b51516a8d803f07f218d43a241e983d207ac2bf8544aa2f13c4a8b571d868a0f1ab8dc3af196d5c6633797178812110ab8ac67b245d521e19c9486a8ef51dc42a5595901a499c3ca87970afe5652b89c6370e5d5c461d3885310b623d4933928b292e1512b87c7492e1b0ce4950570b8cc256d2b84c8b10bb549de93b85daae0f1d943b388ed23425c1639c8744ae070f4c1e7849eae031d243b956ff8a42147c17a56fd8a9e13122f8c5f10e155bee3cb854729b95be62b58341290d4ce63f992a9101a22d499c56f780ce4df2b7ac40d09895bc63f981aeabef1154afb56c5ad8a135c6a956c589de5b12b73c6a72dcd535e03896f0a673535c2b99338a3031ccc8c056f3a846244a7a7c0771e9d5bc61a181aea6df221c406810703d607a42a4936eaddf49b42ee52a38a064a8aa66d4cd03715bb611a831aadd7116406656e994b213d466b56e789ba1bbaa31c51d28c55b9627a85dcadc35b8453684f51aa55b8e32986dcadc313c42778a74abd7089caf556df811a06e2b6ec455098d5b6e35e878cadb31fbc43356d78b4214a2b6ac5210a3e0be2b2dc4552cb6132ab69c74d2da31a9c3b956cf80ce06e2972c5cd25c94fbe443880d0afe15ec9f756cd87da14ca9f3c10727cd5b2e2ad8064ad93218c46556c788aa13eca1752bf88aa1b5c86fc60f23424afa85ad5b11acd135e27784d69e2f3c5c85a826121bd50e62d39438ad8b13746a652bb8aa6065c95d56c3881a1582b60c6cf172d14b60bc852cad7f05e4a1356bd871e5862b5dc0c101fd5ae62328082ad6f1154a6556b589de13a46a544d789ae359ab59c63124055ac61529022ad5f00ac30f8230ad5b495cb4bd69707815aae30f822cad5321741e356a7901a5a8e27796a2ad4b13bc2ee56a39162545ab50c8ab10514fb61ff95171162221c9f65437a86e216ab4fc5bf01e61af4b34509784c2425ab4ec3a716e55a6e0c883a303d55a668b48b6aad2f21543ff92fead2b49dc8b65693aa121bc2b48c701248d417e3d2905ead1f089c112837ca5d31cb4974568d82f62de29d5c45903a64eaab45c8b30ffe509ab44c6310c5e4a32a14c6310d814f1eb43966f278e50a2b43c5b30d5659bcb42d2e10ee5471e27f91c6ad070b441cc56818e0214da958c3a9256151b6a36948aacff17f4360567d91aa127a8f6c5ab23d9492e02f924aa5631694958567b878659e698d81dcacef036c1eb88daaceb00ac118416b83a205aaa06d40d093159ce04b81bcace3142c36345f18be223aab37c5b101be0772b36c2df06b159ae16f8320acd3115427f849caccf21741e1541183925042b32c46d153d4d2e067934a846718941195663a5f60f1ab30c0d903b9597e02e811c8edb11bcb19876ca3270fa48c9934129ca011a408c81103cd597635285b301b613b40ee95e19006201c44189072bc1517e1f0809d28bd596e2a7859cacb303cc24d565788ee1672b2ac74d2bce1dc2b27c5b72c9d594e08395b6aca349b4b25564f89fa1792b26c50d0d8d592e2d285d8aa230ffc26b9510896b12d42b056498b5e1dcc2bd846eac8f239448153c981b64f2498f564596be05e45655613832e584ab21c63107e5590605081b8ac7f16bca4e54a9873e52a2b1bd63711c158f647086f288eb4d1423a563bac6611d2b1cc4070a021112915c3d1245558de90d876e9f173eb42f18f8aac6b178c751563387aa1c0498056318a0a1b1a8f6c17b23d958be3a4874d1a5558b642f804d104158ae42a857f11f958a61dd83828e531ca435c878cac4f01dc0d75625808257e2b11d095220e0c0c7ee484f909e49f2b10c5910995587e12d840d0caa132ab06c5f32c19567e30083d10c0e0f4cacf561d8176586e029811ca7ef01149fb435f843a087c1af5619846a0c92b0bc0bb023958562fd86090d850956129825500c2) (ReplayFast.packedGroup 6 0x13c403c44a1854a0aa4799861f15ce506435584a0b08f5e54903902908c65e4ac21d82903460c2403381bd0d3e5ac457686a70f062bbac1bd83b200560a67fe82a5204140f615094f50c6e526c33c825d004a011401e9843306e3c4c1399847205a3efc83398292c12406c10e80b30792013403f87c70f6605948f1903cb08f0a9c7d990272056408480684212e7a068c026984590d61f3c03f584384ba0a847958f431e7a3a8c78982730c3a3d047988f370842190402681a300fe1f243e7984190c622a41ed86a90ccd609ec138f38b07f40c4152907ab07b38341528e2ab077419c15290269fb73f6c7d95839a0560a9483956b1ad62415a457cfb3203e408429388e7115d60de76682a71d7d439601e90e4b06b009c23493d6b067408c1518ffeb0631e1c362582f8cd252fc03f5537aa6e19a2c16c77f30570a843625829a0e610848335827a0ae0a9c81156c9ad9219aac12c2a101f9608e20a80a4b0431bf417b4d9b8632526a254c4a91b3510b642b932f255210b4967581f868e5212c0ec1c13037169caad5819a39614da885c5a7038e036488585daae87204c48a880f1116041c3679742918f0174090406f80de231ac0bc217042a06549d740ad87460d040565815a7121582948c3a72b324a42c09c1c9102160461ff84db09594ede9db9460aca359441e1580f838220441e1854b10a6215493387ff2c7f4bfc3c9549d8b6652729dcd3b92b6153e62d380d929f158ee0bc852aa68b4d143b948039006201c44189070ee61dbc2bd963aa76759bc2bf963e86f30de49d9452d8b5a14b29bdc8970afe4deac05c177068e602cc06c1d70ffe21541e3580b82624bee1e392fb034d60262bf81dc90c303443d9886107bd601e3939298b00b00ec052801301f1600e2d6817903b1600633d8448afff1cdc92257fd832a0824ad657fb8e42501abfcc5bf2cb55fde3939296afeb0df41c181d12a495fce325867cafe354943a254f9a9f2176abf7d6cf02695fb6081820707360f0abf5c09b03715fa629f964aa81316fc35e9408afcf121ca7557e589721b7abd4c1952f514f5e30b93d6afc7073c3b183b1070500163228689000917b68f991d9237617b445d57e1afc242041348f16afc308a41378f16a5f3113c97c84a89d5700b475557df8c4e1afabeec0a103755f6e0c981b6afb349bc92c57d7802e007409057d588b20482be9c73d05095f461138225070d11be28f82f6884b11bc3718424909f1c2442757cf818e04825f1c3a3073a2f8ab71c39d181159fe43587cf00f5473e8e780e6aa671084a995675832e3acab08c5f32cfd56de3119674a577325c1d48be49e2b15848cc96e298ef064c95d4c7583f65842637cc7718de31d4564820f05b131ee0e095b698eb31dc3d68c7d18da1ebc63d8c6f0bc22d642d997cf17b20e9c78a88f30e024a5c63a57cf98de083416c4c6f98de4abc16c4c6f8f5a31bc16c57cdaf9a45ac8a586e322995f368a791550dd24562be5c153027a07fa0d6c34300e206b2be4c1cd03fd4d46135826520fd44967ee935122493c4e13f8f12abf7008c90a95faaf8f0ce4634530d8b5a4c32be2c209267d501e2df86bd280d506e30791a10e320baca0d558983ee5622be1c0290c2a108429383dd2f835b2433457bf857a3f52bdec61f055254aaa2bc195041656b2442c5b301b65c044828805110a515c0ee537f8d9e13843a4937f11be5eee4439267243e5ee62a38790ada316ccb6857b789d2176abdac72f0e8953ce8c795489d733ae4a79546f82ee51ba4abc75307560b844ab9328a2fb1d348be57b3a86e0f0abd8d27f05be1c0419057af8e925e9abd6d39d0c1d5eae27e96dcaf53082c0db577b8e660e94b56575b80c6095ab88c5a50ad650dcbbd484f8e9a0b8442753b7aeb622c2404c8532e222024933853d276d5e9e1a092a0af4b30f49945325a64a566445857a3868e15acb7783c0af43154c0dc579f81da03d4011531589a253cc98a88b0af3b1e9436f579b8c9e47d26f4c51d0a3e16442c98de8af333ee482d830d20811c4e3108712ae5f5cbc3d357978c560fe2bcac467083a0f6a8fec43b07e51b0e15086c28e27149c91391fd0e251eee29387bb244d5e4e0ab80fcaf230c0c183900a86a3413c1a89022af1f17f433e578d8c9e096412b80610ac155a6ab48230af173cac3888f34af130b1416e57878026002c05357858026002c051578382ca0612bc0c623061e00d41185773805a5dcc03e577f816a490c08687dd10615df630c8230849f097c1184005849e0014146577b86824b1a0d5c34103554b3e2b692ceaef30ebc9f14145832a06ecad581452b9f072c0ff48fd8d4a16cc3a491c511fa2222a4ac505292950d60db943503791efe26995ce8e23059429386f5030a1efc38856d9830a5b641ef577788b6132abbac015003604829ccc1c12732176abb9d581045d5dc62d885b31b3d574612a95d0aedf08348d8576dae9253e6a7c81329d5b3ab49235529aa520f6abb5c03d0c5a0922bb4c6f905e5424e2d780db2126522abb3c04b004e04ac03e57658c26190421186e90ccd5d8e30b885f07b6218c4115761818a0a7abafc4df2dad15260058120885b14fc2a4842caebb073c3b1929d274e0e0aa8ac73d2a2a066c103429d8d320a72badc88724ce5d0a78ec3471e395d662d9921b2d22)) (q (ReplayFast.packedGroup 6 0x581c17d831310ce053c09e8157037a198c22584a1016a3b0c8238fb7206600b4025800690cf0a841694007af2a059400344a189423f0c76881a304e22b12250c7131d6a3ed437a84a08cc73e343898f7e81f717bc22082a700020a8479788671fee22bc32d80fb04ae195433140fb87aa0024009805701f6055c802844b08ce32e2331cebf2012198c23382d7a00a055c16b46638c3a198c1ed4ebf805a3aec0a780fc8cc718fc37192390cc522be231844100020a842f782a71e5e22bc7c08ebf0252053c75d802d00964f5c43587cf00fa09c47fe4ebf854217bc16948af827a0b4a433c00110ce3aec3ddc2690f75219e433800108820a9c797814f1ffa0a9c797803b0c820a841338f33237650cc7c048678c82000422082a71e5e18741508025005a3aec0a794331f0260a413388668bdf187422082a700020a8412e85ef004a00b475e8641115e3cbc75d814f2866219c7c048af9d7a190412e861d054e09f44578867aa6e46ea2f7cebf0c8217bc3be8441054e00041508ebd10ce09cc8088f310082366c80e84a1061a3ec2433c00108820a9c75f88670c823af4025825d0c3a0a8479798291f660f6cbca84632f2640127d9c86b0f9e01fc7c1c1a31f5d219e31f864104ba187475e88671e5e3e047fb9009027a017422884b9200a1ba4b64979490cf190415082731e62219c7c14ebf9f663afc12e861d08820a9c1508fd504e63cc47c18669008202ec09e88cb01f6218c7ed4fd580023ecc22082a705423cbc7c0813d05b13ece12e8f330c3a11041538001054246ec7d988cb11a2218c3e683db08c63af4025807d02523f5413980fd1e5d3f5607e8f309f67097430e86689d7b3ecc75e82731d753ece13b827d1fed3cce30e8823308220a275fc25d0f7611041538001054222bc13e8f2f1f023abe01d814f286522be1508ebb1d463abc433c04102011df60008fff0efa097413e827f04e63b1482a90130f771904210802d0c3a5d8c42f86a92a711df634f80011ffe609c02082a10486562cb0390551f72416c17d82a10efa1c4e01b861d115e1c4c3dd92390d4e17bc331c8d10cc51df620a8421017a3b12250c61d005a09c425083db0d561aa438592090cd51286433923923f6234438586a70cd51106810877d204e1874220841500023fe434f82a11e663f5481890230942090c122803d0c5a3ecc75f959b20560c3413881a315813f56150903d0c6e12841238041304d3cce811825d0efa409c30e8441082a00047fc869f0542128481e8f132f7e09cc818902b1d7e403432097c31f6522be01b92268943128401b8fb28efb40840008ff90542472c3be827320191df60008ff9008a0a8431c824b0652407c1899022888300047fc877d04e640348108441204e01141508639049622bc1fc8e0fa5324772457c3170652407a220c0011ff21df413f902b0882184c34f90231d7e108401684a1207a22ba250c3191f6640c425092268efb00047fc869f0542472c813861d0efa40ac789958b304e3ccc18c846d1f6640c425092068efb110475f80011ff20a848e59027084200b430e869f1f661df4c138f332e7a1284a7a88afa0623ecc75f9021037a068c1868ae489430c64818852709411df68e590270c3a0104b0382432062149c913902309430c4c80f88e7204111060008ff9054255bc8158613007a1a7c7ea90e504fa18dc31c9031204e02f4c138f33062622ba05ec14f286900061528001006a3eca000c4a105f608a4c1482a500023afc1548f330c3e1a7cb5882a11c1e207440f923911521104c1c826d017a1054814877d0ccd40a620a82a500023afc30f869f0d521ba41ed9029087a60ea05ec14f0076561405e80a5204b004c07b40bd84ee40340a7803b01ee02f405d83290656407c8128361249e07fc1d95585829e00eca1ad78701ed110630f82a505523ccc0008ebf045260a425082fb1c1e207491c814f00761a7c1419585286a0a940008ebf0c3e08a434f8415087e1104c1b902908ce0f6aac2c03b054202acbc28415087e03ecc1b8fdb88c60f6a707c231049e09b48068dcf2055128611484a130511df631e86412e724032250c69f0c3e0a941548f3300023afc250814f0076383cc1e96b1054203f407b877d092203043bd83988efb0a941548f330542000475f814f01fa00ec07b84590d3e5ac424b85bf073112867ed814f0076383cc1e96b104520a84250983f01fa03dc23184870916006c06098370a4e481c473901f06da6082250c14f0076383cc1e96b1054203f407b848b01821df41cc4001854a12840008fb2894308a4c14826b0d3e1284c1b802b054a0aa4799861f05420becb57881d24725e54814815705b14af613c92bca7bb118c07e4f85882a121c9ee44a18d3e0a947c284a11fb6068c810541982ca5612250c2a51f660a941548f330c3e128417d80008943010c01582a1094208c27c2c26b2041128640e87cd094201e4094804301fa50cc2438f85025e40a2250c04b1f0a040605d8100800308a4c14826b06125abc40e87cd2472019c0de81a3006a0a941548f330c3e1a7c1509843307e611cc1d8043094201fc000804b025250cc7c244a1854a0aa4799869f0542187c01a8309034609acb57881b103a48e4c1f98473076010c56087cd23f6105425084872052108c81582792f2e4034923804d15d6) (q (ReplayFast.packedGroup 6 0x3ef6140976a9f7724243fe4fb38b2616342b04f499e923d641528f669a930e7c6a44fb1857a1fea7c6c5bd25193e0e06f95909eff22ac41940378d0200da7a0d1e9251d2f361ff83d717993cd692c817728553cce31b97249e6307dcb0d486f855e4392341c4f5221510061ff840110dd1976486921b0b565b4c48888e510961d4c2e38519038e45f493f835f10f655243b9835b0dea1c1c1e6868301720a3441788311186114c368865d2e551526004854888e3220c2384f2f8ffe522a772d64b0a7a4e1a768d5bb05e93b262df92e49d8306549ff4ebf89ba1b3c9db4ebd874a37049294ea382ee4bea729c44908960f9491545f18a5a58ec31085f0957b1d4c55e4e25831e0b8493c4895912a5d22705c0db2e9246440eb4dc58e4e491a6e0d267110e1b3c27096fa95df134c35287492e021b3c573d7bb11f5228e4519548958b06541da8200910b1a942768884957b4b6c3ca48f38ada4ad2473d4e52935235e2e98c6e919f16b497748cda4025d3a464c341263922be0e09427157a079a450c521297122568c8931e911f223c1c34847a03209b47fb47fb863253d23f5d18303511df641f916e8e270d1c7db47118682063c99b870ba3064b32356c02d27ad067600c8021033a575a335d3511dc9198e284849c8bdf15aca3445258ad612060c794d68883007c01081d528c50db603b817911290d4e2d688f285a70e7493d41a181b64e2c967418386ca0d9c240410b80a246ec08587dd104d02f60fd80c3000f5d5409140018542000405e8fff0306001c1cc40fb890e4ab2003c1830002110415380bd1e5e001c80198291ffe0a847058e0907221d7407d8789008648f207dc36b06ca03ea0c1c00108820a9c05e8f2f000e400c02198291ffe1a1415082d7200a060c094814f027a3aec7c08353069e0e5c3b581a105a6401c30986e908461e241b680ff08c61ab446b88cd0cd50db67058e0906d90b4e094814f1d7604f47c0804306a60d3c1cb81a11c163824315950705a603fc1b6c77b01810b4e021862b2a0e053c75d813d1f0204a423f80eb069e02d47058e090ef61e0c2ce82d31f5e012c0d1832100f205a43e381d50fae078c0854353816a012c34281a106a61f1c8ec829086a70b4c7c1807885a700a47d741a184ba0b520c1c00108820a9c05e8f2f000e400c02198291ffe382c70482a101fa03dc24880c103420db41b380fb9ff60c9c80040bd800e110415382a10bde02f479e904501f6418c0ab8183062640dc194901504e60b4a0c1d045054201046cd906b02ae3eec1868e251c465efc76381bd03462bb435486a715ce2bbc245877b287903ee15082a71e7a559c83286e90082366c83590450c363eec18680fb23ee091c18985f3206e060c7638e53065240520c1c271030503ee15082a71e7a559c832825d04fa09cc76380fb202902f62f78441000202f20c1c6f5084619ac46488cb0ff62284a0c870b069e1dac1cb40bd808a0a8431c824b0626472c1538273017a060c16b8f371e6a0ca47984183a08e40e41949016817b0a848e5827304fe18e4022824b062602f481d90490652406205ec2a1239609cc31c90e5008a092c18982fb04ba366c15386e9017a3af47d8901d201e4044211866b034600a40b288c91196233c3fd87eb108e0c9ca0c818503060d341a985252cf502f612e80fb1d8602f476040fb81f65d922f7c0070d3e0a84c139051208218e48e590e504ba09fc1398ec520aa404c02682d720a6108cbb288d10f9a3ee420fc1a3005201fa16bc157090e03f207dc8c923e6217a01bc6e50c8a129408686d311561f7a003c037000e11041538001054203ec7979829200e3ebc0d1841f1fee09e491d8f8105ae012c016861d083a5e54097967e883f3ebc0d182a71e5e00b430e804d04ca105c802841d308a5e5220bc15707bf0a8416c41a18ef60e5a07dc037000e1df422082a701f63d0415080411b3641dc824802d00ce0f547de81bd03460c3429381a120760c4c57491d525190686293861d034103ee01b802d0efa187422082a705420f2479b8f2b1e26068c17d831906263d1c79a85272f16059407d43c98542559a0d0c1650e2203ee35596d8806f001c3be8441054e0a8401b80fb1d46559c76540fb854255bc01e8f412092366cbdf814f20ee0c4c7de83c9207500de0008ebb0002001c80382a108820a9c7978283029e0b72003c0070842105422082a7000200dc7d78eb51e5609f401e814f0bdd02f61948ebc806f00042208037000e106c21082a71e5e0a8407d82d8806f001c20b841f083610843be83d508820a9c34f82a1006e40f405e8527017a5efc75181bd1d8637146e091f701f619e418683df0342198c52c81372a161f84398889e8cc74a342dd80fc87bf14dc57440bdaf7e3b4201bc007084210543be8441054e0a8418c80371da202f47a34037800e108420a8441054e0a8401b8ec31e6e02f613e803d017900de293877d06260bec01b80070836108420a861d08820a9c3318ea31e7e3cd413e815d11ce02ac1ef819f0d565e2a331c04101f60f24760827d0bdf029c05584a1832e06da1e4c527006e187415088e727ba0f7a07dc14f02ae3b22003c5ef0efa110407d82a70542001c1e482432f7e09140048ea30be6095c3dd8f3087930bec18c8f2b0e263d1a003c65b0c3a0f541e4821d23ee) (ReplayFast.packedGroup 6 0x213c49e8081133e181c00f8601003227a436c86cf1232047c492810709c23e2a48cc91912424c4ca9389d52ef2276a48cc3cf07a60f4426684d309b217944ed891913a924863678979126a254c0bc901c92333bec222484f927a213c4d9894d0c0e182c30085f922da204c48a95c10f5e26aa427c7ad127911062709742810325744d389e1010224844278441041624fc4af90150682063c4e68a07259a1fcc93395c112522842427c921041640544f0884f133e1eb449c86cf1256296448b8919074a1ccc1a0818f27521e5a495c20b125624c249cd01512c628244a189bd0ace24de1a09663035524a62dc900e9243278442780810f5e248449489370f5a274485089430682063c49c8fd50e8e258c1e39039136924e650b80110c0e007c2fc85b712c603e435f91d313fd24de22089298f5e02044948c73139d24a63c789210f5e267c3038601214224a436c89371256250249bc01100324dfc49c9349014a1b3c27083cf20d23b3c4958937074a10846e09318927324e4495c3411d7924a63d78a112f5e24fa490c7af0102248449490a1122e1eb4bd7892a93c3213c4f08081138a27ec850893512a640544ee81791f8127ee492899f13d213841058935202a254c4ee817913d2267c30386010f5a178c4fa86d90d9e3fc24f0c95d13c1213e4cc895d0102267c7fc884f127a1ebc4d489ad139716bc577493d92ba269a427c3d30a3a213c1068209139627ec49e95af2f5e2832427c9a70f1e1ebc95789fd217a0e9448a885d2f5e24e4988884ea073520442b495d92ba40e47fcd0651ff226ca81cd039133a267c26885a3089e465c399950f0d9e26a28cbc3a5133145be26885a30a7a151c2eb93f3243d44a604e81b8a1bb174c3d850a1832a007c00c90a0a17b57044ff506b8e6641aa850c1212b593ad60398179042e3ad27e0c99f1ff2538c85e8fc0a0ef1b3c3998790a0d71b3c9dc5039a07241960408990a0c70e94a6e505b82be054c24c50458cc24c5a81cd03912bb25744b4503d879e40ee2dd853292bb174c4ae899f133225344d4916d09ba49da81cc6070c0240e439b86dd253940e62e983d30a3a56bc3d8503782f206aa4fbd2672b8126f60bb89f713791cc63988790a067169c977501d9f8240662f18ff09f9b125c24c80f30d813f161e785329d830e74b3d442589ba518445a932f116621fc2d0856907fe113c1eb842527d9284e168839691471d342e2844f1145283e1069670810302044cc4a0b8ac6465a4fcc72725291e66083875309c21e624fbc3cf02f23f6c50449b79f9a3f1418083052ea1263686e83292251260eb7993289303028433d959c92ff500ca254961861240ca4aec97d12ba16cc2d6896092fb16944fb49458392071c4a2497b841a4aba4bcd01513b9203e3d689f48f33204c48a880f11161b3c1d68799095924be3a685b329164d1c3b9802f016603948ef8e3e88831eb45094081810240c4220431183222042040c08106220e74497893f2f52282a49dc7ff250d24be0408311133e17144bc893d202a24bc49d81c70a3216b44bd8917041a4abc3d789391282113c3a688a292f724bc80a893b0b5a071c1e1967b10a6215406780db1b82486c49c89430b6e1ea4b8189410d3e529a4bcc08120525ea450792db265125de1048ec092e715942a6484f8416549c760898c8e231ffc2d5c85507851106040897b0f5e02044a28019003e0044010897f12f60e744be901512f20d3c303860b038e16acaf3954908821eb43b445ab8b56213a040c99f010227e44b983cf0e222604a8f897922d222c4933897d12021ea44c1490187424062388c99f010227e44b983cf0e2225dcad38187243220344589169120226dc2ed951f203924062d389008e230e7c4cf808113f225cc992927509ba1684388497783920e7c2e983cf142e547c4bb497392e640c60c8902a92e70e74b3385a52a32176cbaf8973099a564c48e502b873e604a4fcc311126102061888081205224c2040c311133e020449889f9117a2174546c39d078527e68b485a52a320f3c2ed975f099a2a34495959313f12a360ca91c30e0214dc0db820914b102061888081142e25049948913251626dc4fbc5a70b4224024dbc99f2a3227dc2ed84cd09be1374ac98a8c8103267c1e7951f0022008400f8019205602044db85a72652244c945901d0bb540ae1ce966722d140a60ca95a68e230f3c503951f14210c461888710a03f063ca209328a03b137450350198ea61b3c3ca4977941e4d945044711929a25dc38889b70ea626d4ba08960936f0f3c504951f142d25861e7896092ef25dc3a689b52f5e5c4450749b5a02a5e9c50449778e2225324b5d2a9035511064b5897712f62f6c2db844092c32834a8f8a0492030f3c0088021003e0064040951f12c10c4618887ad136a240499b87ff116645a43d48a0c936b1eb41888567129a4cdc3ff88b32c96269a480c7a912c120f630d883b8e1e520c475431193421cdc2e783cf2a3e575c0c387ad0a6614dc80c859f0e021c9c41d874d24fa0c444828177251649644da483b936e0cf4a428a0c86235c441a0839d136a0c44170883b107a2124480925b06b140661e7835712c25c444ae5015879e0d5a807c75d1fa940362b391ec9ff31cdca71929c9fb71c9c29b4fd58ba2073ca314fcd9f8a3f3417f83032141))))) (q (q (q (ReplayFast.packedGroup 6 0x391402b82770cca09b4ab68e588ccb269c72282772aae378411185910a36160c70681591c02199472c864f2a365e246f48e55093e396c314846d1366318a332c9a71c8a555c72e82770cca5e2472d466580622684bbe881f115218fc30c86649367149c72f49ad935a372470080351342269c72295571cba373c72c861904da5df431f881f115226cc4c28e5b0ccb1b8c33249ad9c0226844d38e450aa6019c13581a303722b044d68279136715443a249ad9342154c03381b91c02068c1358ac1006a269c72289851cb65abc40e87cd135a37844d98df7009601fc03c812f1cae0b0c13c82d71cb2108472a49b380ce088c28e85210a9e017405d80230086395491d8e59088e108457249ad934209ac4c28e5b2d5e20743e68e010346033c7208df7135a18d43c19382935b395431289a11bc200c41358231103a48e44d38e451cb65cf491d8e58930b1e2c4c249ab834638024d3c9a70652392c28f852105f20d8472749a98b22146c2c1940d07e9269e1958e5093430bec17e96ff1c9513e670281a31ba1093e130802b0612068c73b824e86ff0f6c1bf84f8806f04b401b499d8c8a552c369d6a10da5266e2528999aa96209c3ee810c817b07dc05e83ba932318fc015826f0846535476d40bd828e07dc10a85e30bc256243d180bd0b9a1644926445d88da3a6a05ec1470f4a02f422e49858c5e4e0a22ed5890f3e12f43d2814703ee178c22e84c293031a94613497d8be617d436d494d88d63a72498c4f109ea360a494c60706c226da48fc56525a92216050922e8fc71f8c27684e914f91f8e53d84f51b0112f62e6854f097a16723e0c0c50239182e1e28c3d0f29181e89287c11f920c2c7f7445d8b22117408e805b00be17343d185608c0300ac11585f9ab0201fa1bac6892ab2474414641e986ee0dd201bc051016200da052c7b10e861e3200cc1cf28b1004600887ad03d100464cc808103d20f441e986070c021b6c2618501133627ec48f8019002217e449880a500e6020427e899d123e004400f894d01f2036cb1a45f992fa1f9c42c87e30ffe1f8442481e913f626a44d9808107a20f4c30386010db6130c280899b09fa267448f8019003e27f408e83cf0022182c2fc819f0416253407c80db0b62221479e8f4513560b642ef83d70d96403c1508929132125f60f489fb135202041e883d30c0e180436d84c309fa267448f89fd020645d44a641e9935202041e9860707a218044d3897d1332260436d89fd1366130c08181170a0625a44cd81e92d4526063d489ad12fa26a44d3808107a60f444c08969022e4a6c26584c513361b242668fd51f82537a4c0c97d010226044ce84ff1f9926064d489a7135a25f44cc8981133613bca6f88b711ca22c4406808107a60f44352898509961b24377498582065a6a4c0c08107a6140cae59593020624c42b5818b273625324bec981134225344be901c930326044cd891f002200644a6897d1262029475a497d8c0217e430389a90c16269c4cc8981133627344589267101a25f44c8808107a614741e8916d12d240a436d89b30986570428b95af135526064d389991ff226848b488b1117a203442e894d207226044c2916d262225a41d29029136540e64cc89a71ff226848b4894d116a4aa42b1903712613fe64d3891f133226a427a83cf2a3e26b4b6b88bd10ba3fe480ec3cf2a3e26b448f89a90022181c00f85f9129a40f410b899d0d7e03e48e94ff9930226147f2c33f078d25f64d3891f135213d47f28ff912fa176a7fcc999123e0f3c1e888bd10ba1fa47fc8103026a019cad28447262219ec4c24ff99166486c4d480810c0e182c30085f913fa461c4ce95490f5226aa7f2c9a71352266c4e688bd10ba2664ad283c29f9b02041e983d1098a045c4b485f90c0e269c08183cf1f9a25342dd89a10ac606449cd4fd5810213fc4d486a513393f0645b88e50ddd0f7621083dc918f02ec09f84b9118d20261d388089f172f8c95d4f3187625d7277dc02d2ec53af62d393989d5713ac849495f8072257a720c0272ad5047e2b1811e9c4303147984dc18ace58ea50bc61d2f29282e2d18a0a94231a2c9474a0d858a60c2504c0671d5504e609c961c8a5b159c2964a07807a5d4a4ffc5a72ee127f6acf808093f73f9404049f1857e559a4f0c2cb1c810fae2dd83ea809f0f3402749db8daa4afa4eac4e127cd27462e6965a939f074caf649cd8ad25a924dec79125a260424bfc5a712fd26d6275976c933f16c44cf857d0af65a1498f499f8b62036c23993c9110615fc481877292f316bc3ff921b263e15fc7564963838259824b0c1c90b4a556a4afc62528a208ba4aec7a52fc9254e84d826920f9250e1f483e50b8125062dd96cc927f17442ce8553040124f6112800b003e0314049461f8c3e54c249cc30312c124d6b3885b726923882495d2c30abe4a72494c1c70ea60e8494381dd06b20d6c1e0802f02ca034417f828d0fda06123dbc20d0a16571a084c0b102121eda492c55b089124862b1920c923316b406b817f03b1213e3a49686901f169c79a454781b204ca08fc1792721020ec0b94ce810302044b4893d109e203c49e811f0b6e213c4cf89db0106134c4f44083909e24f408f85b513ba254c0e0899f0b8a16e44f887490b6e276c2278083121a22244f486cf243e151c9df411f8f1e) (ReplayFast.packedGroup 6 0x419eacc87fc9c6b0c0471a50118c6e19e2803d07320ce106c8364847a00e211c8085007a126412412f9006a127098c1338ffca11719849905087836e064cae6507d8b6e17927dcc7cd1c8139768188e5d208240d417f8fb8a0cb04648c650398bfe4842818d0411ffe0c247dc502b8eba40762df96da9ff316642c482bf2cf93fbe482880503ad3976bcc91cd001a39727f3c1972dbd3f5617586fe98a7142435e849a904b186c4124c51a9e64ca23cdc79b179d313e2d2954909d25092623c39d258a3604b984c45909645f23cdc1e30f3606446238c4518e2316a622c1c1188a40c462e93eb101a22c4405921b075207042d99549139a4d9493e8c5718aa539c62c4961873e2582623cb4920562d2a622cc4d074645b4406936511623144b6b9807189e13a4629479b8f3631148188c468f373f543cd8b489fab5f1c91b8c4c9f9b48547a64fc589da1a942394fc189d249227ded2ff0ee53de604f937c9ebb169cb3083c329f206fc7bc474b8e9650143b94099832a06e40338099011a3d727bcc10326cd3d7609a83c302060e6c46e4f4f837206f40ca82149d7b040c75e4f4d8ec60e1a77dc3c310a6216c933928b1dc93ae62d984ed01b61a94239931e9d6b59e41de4ea18b4e3a7e995916885330a6c92e829903a6167274ece9d1d3e422c1538f4c9d3f0aa41528f5c9d3b3de485982a322013a6e7a482a70552421a4e7c299139e0a6a73ec6b7093d39de2d993809cbf15b499792a927a6109a00cc3b10031397618b95f89cb7187401983da9cb3031409049a9807e26a265fccbf074e2f9a72bc6330582439424282c123b6472c13f84489cab18641378eda9ca32a942748aa69c9f0a8c71d4e4d8be654ea719c2691c651c5638a86fe9c9716fc24e4e33804e58b2228c13d08a1383624894ea85db0bb437f4c3999622fbc6478cd518722db26c1c5bb25c932e61fc8b318b764d62574c62d04fe19f252aca55198e13bc65c4a5589c613ac52a49218b7e126247cd1031ef60a8c85b4821809a217c2118029104111ce2be857f268a11ca3e1c1c72cb91d7ebf481e686a30d4481a46af81e61272229c4e91d72552205cc6af08a61f0c05c875f0eae1d8c1ca8ae911f21eb41798cb10f3e0b84a51874712421e7c886879d0b66165c81a8caf1c4a22cc88385db2c960cac266856921862cc460c8c0f09ba50bc6094b318446161c7e285930b9e065410488192dc24f2c94f4aebab8a24beaa4892e95d31eb43e188f90d5e114c05c8cb128de2b3a570ce25297923e605c8c868f8702e43b18c968f3748dc59646cd89de3d3a357c0b916c51a1e0e492b088a71d5c05c8cb4849b0034053421f8ad60d041ce950c81731d5c1268c93049a1d5c3b183950ebe166c3a382f311f21e6c3ce879f26c208241058b5f191e3214527839d228639f488685ab043e071c2d285c30ffe212c90d887b2cc24c7c1ad87710ee60f3434380b9051a1bd430d882f106220cc46184530f861b34357479b8ec609343cd824d15c231c45f04ae18ec609345ba8b3103920c4247cc24d11f20d0456548f98ec609343d688f915c2360c54c8aeb258e49c442a8e2515d1360e3b1824d0f5a23e45709711191d2b865ba8ae119da2fde1a097d891f30e74642479b873a0e8c5fb424d8ec61d7c17987570ec60e54126879f1c1a443417f8fe6866305ec55242d38e8a3ef4303424d8eae1d8c1ca875f05e60e6c169824c84b306541058200849b0e6c719824d0b36081c0ca83390ec61d5c1ca8fdd16c205dc566424d86721d8c3af82f30eae0e5412c824d0661096619c88f91c66392c0fa87570ec60e543af87610b36165c2c985870b9e1e6c8c495d7218a088c40c82591b06183a725c7630eae0e548204331a20e0cc48624e338ec62f8a6c1c7232a1523e66c187630e8e1eb471988f919413916a3b83c69c671d8c64f4e258b661d1c2c3921b097e1dc270bc339223138363cf9118927724ec42a4e018f5a084a6fbc147042d37a602e881904ad3786a1486c49b9351a429e8e249b071d8c3ab83390ebe0bcc1ca8ca505c2441a6c0c84910a511be290846e929b1a94ad9954888bb253422e8e9e98c707dc0a48214987b0e946724ae588da3a0a560c34f236529f631591fc94f710f49d049fd9c0e3a842938e9c9367164428d858327ee476c21d849c8a3b089428f851d0d2218cc30749ab871231b24a6c46912991fee40a91d91c7d18560a0960a82cb059471989ab02ca38cc30a89b30ff6393a4d9c1651c6618541398e451c9a0ca48f18e4a8c2b397c72689b31b92380401481651c66146c2a981a3037227f412e827304fe391472c804d0c821854be18e5523b61054c1749fd936637240d181651c66146c8e58e550a4e2b1c13282711c8a385c72c49b382ca38cc4d581651c661544872956f135b18dc3a249ab857a393a4d3c03f2d65268620a80aa862b192418a416582ca3932332c4211df517ae0a9821682cb059472743158a3e1474313945a84331a2c36e41659c1a0594161815305b105964d689a10aa2378401886651b9209ac0b28e592efa20743e68e01034639046fb8e0d017a086418a8744843339441938e4a82cb19946e4826b1bc200c44d689a1134e391491d8df7009602c40b289ab1c81059610c87c70f92205c11895b70bd6397c3d983151c9605947004665934e)) (q (ReplayFast.packedGroup 6 0x40a42e786c9032a148c0dc94212c82025c2a291f11976008c2b081190176160c6678515179a031c24c8cc490a321449b0934498973974820833f18954d864b587a926c24bc45f88ca312c2338a9b0d7c526b7158c2d685d9116220348b68bf0a68b3374428c96b10a24d1497885630b5a176445e885d17c60f0a9a6c5630b5a1764458880d22da2f849758bf2a68b1ea4be285630b5a176445e885d11624d14406935aa68b4d34be285630b5a1764458880d22da1c042b185ad0bb222cc90d88b1101a2fcc3b786a705a24d129a6d7c50ac616b42ec88b711ca22f442e88b1101a4d349adcfe5179f45b45e7534d8e6e1d1432d97c50cf61cdc1e1839b28621b2437884ef18e22f9a9a2d16d17b14cae2c481fe8e970e3416a435f8e960d7a61cc52318714c960ae849a90a325ac99587a9268a337c09485ad26490d7e42481c10b5a14643a694a9288a0d7c1e68850a64b4c946505345a5e22fba995cc712f8a2fba93cc76f24f21bb2575c1c715d61d341ae51f7867247da992c39f125d0c461d18310925f1d340e383c310a6215442487ff24360d6cb69892ea6430f1c73b885497af1e6c5eb52eb830253124b5c7ad12d52a36b2386ee92d74c5c975931712d62b6410b85630b5a176445e885d151a073c3b183b12a2a158c2d685d9117a21741e183c706560ce48098ad515954c76986931b2e612b561c482d892d71eb44b54ac98c0a1b724b5c96b262e4c74564931715b52b262b185ad0bb222f442e8ac9151b2a345664ad1873a4b42564c5630b5a176445b88e5117a21743d48abf95ba1cdc94e86c915920f1c19f82d1157d2b2656483c72dce551419f8ad509de2afc9ca8ad0a63b4c5c56c5319839e45c4101855308c1471e08b91c6a62f159c0bc8936a08b05e42b385ad03563ef43fa869f0cda126c1ea8dc09f7b05e42b385ad03561fd43ff921b1f7905260a4849a8b83136482244618b8211824b5c7ad12d64bae55681c107464baa859c18121651c461cf81c10e22076a4b5c7ad015a05e42b38bef24b225ac45a5313991e1c2466f5303af8e2b2a975d36515b14b8627486ee8fef0d043fb81aaa5b74f643b952d58e025772968d7b122f94afe39987bea57707041cf967aa4f722cc3ff8e3f193d019608980649d83071c7604e3f838e077241dc3b101051fb671f87ed2f051a8e2d981c70e9a0e7493d92c7188e214c42a88490ffe486c8be835b291649fc3b982e50d0a02cc351883aa56b16cc72f52b18d3e4d32943d7af1b6106262798188a4f716ccb6992ed078d116e22d869ca4f31c049bc4d8d89d2138c6c6519d80224672622cc451219419e833948a936b040c4da527589a2134c6d6484f8382213a92dccdb199a1b3c66b52538c06182436e524f81b626d2926d2a90901267e35284ed133d013e321804ea493486c3ff93b2a47b071cb3747998f32504291cd6d12c8e551291bc1d7260604da913c5b32da24b84b3051f7873a0b846c083be9b4f566445896e50a7e14f49754d819b020d620a2c1450b4e32bc1ce8da714b2482466b4da7a3ee4bc46d3521f8f4a416290cc5a72911484606c967aa3ef2fb40a291f7195d483e52c9209acce5222903c5870b2e12628fbc39f038e606a815d3271ae5209627f849a8da3071cb3046818da21a044124efbacda0c7a772c7530e9a36da6d3c14515ae087c657414596d6327c8fb8cc3241205124c7c38d205505162d385d3028a32bc4c78ee514b22fb466b96e9032a0ec40419489020622f43f497ee910b369c33d88849dcb5f145f6498f99b63b9466c4145828a0e2c9038efb131e0b6277dc38b240e0b52772c3a51df505160a28caf1dca2fb4be2920e9dcb336c64683a506720f04429885b24ce4a2c7728cd8828b05149078cae828b32bc0a2898f05a905161c6902b0e860514907ca59191a169c66b8c6786725cea0a2c5bf0d7a1ea4079969f2e061b7c6468145131f25dc5f64145828a0d14820911f2242448c10486e3185905165e98c67131e08240a297cca41b508c42d49ad8c5a26b2687d7c71a1d482665783a33039481e390902aa4030d1c1e351fd91665cda8fbd1f715ad47ee39b87a6a3ef47dc5b540f181d603c28fbd259117a21744308caea3bf15749d74e5facc215fcb68418d874a0d040c6486186820f1a216c3a5078906362b591df078a15c4a1b4189878e21643f38857255201cc21692cf034e04dc72f865f031206340ba88608efb0ce41ce950d258e14fc29e877d10a547b604e935aa3bf498c1a09254a3ab0f0c92b88570a9614f499a442d80e610b41e351d3a2a6429c1548f6ea3a309bc77a4ee384c63b8a2bbd3db0aee21e23b6c6cf0e9216bc352844f2f7621f447d876ca08b15b403b9044a37755ec67351b384164fc28cbc5b725c912f602f854f0b3a12f4be7518d9e5a3fb41538fd29dfb0a9c77e514386720cf45614f49a99611548a14e9b9d3643bc7a482a3213945d628d93412d75450e004801301fd44960268641298144363ae8384a20f16142c480cca2071084719510187a20f4c2618080a1870ba4907491f8eba5d2a2d4c5a9123d42f601c90b78c4a55a2385c1c103161c2cc01500b861a402a816c001205942ceb228c8ca14303240ff509b8b7a48fc4738f8ca1270eb41a9507382d207523fdc0b30ff65ef207bc01b001a03da1a4c18b0691) (q (ReplayFast.packedGroup 6 0x15148b488bd10ba22cc3ff88b1109202b439080c70b5a0044978809911ee0e3c48c871114a124660e3875307423bea47bc8f709ea3d749a68c6a91ef5cfc5284099a2d222f43f4885d11661ffc39085ad0a46329c53089af038e1a0c71f84f5244231f40678ccb071e0c9404c91db28111c5605685f10a8a031c97887150ea345a445e885d206d1c560ca9169117a1fa442e88b30ffe1c8453084f51eba31f4a038ccb2d9e53da2a2c5450be202b40638ce10e4216b49788a5b0e2a32840e383a10ea2484416f8c6f071e0c7a38ad2f114b61c842d683a50786214c42a92670ffe498c2bf9211263e31bca038cc48be302b43b580c70b5a24642f883a50e2a2b622f8c1790682063c47b89a5134617c248ccadf02f20d040c788f719c1232632991a28fcb31c46014751838e1d4c1d08d808e2316b41d287110e2b158cbd94711871e1c841d283c310a6215493387ff24c64ca42bf8747263e4074699435f86be071c986932914cd0d7e5318bdf14d505fe27495d482e31d7439a82eb0e2904961c7823f064904162df9292815b02b44648ce2815b04943a880ad018e16b40828171194a071c67383a114be2af41e1967b2af6214c06d959919922fcc105964e82e3031c6528ce707420f0c61c8adc820b31cc0928751018e3ef40b88ca7020a2fd20b8d7a9262d04160e385ad0a321724388839f257605fc0b883c318f6594c068885310aa041490d835e866f4b4424d849d07c64eea092c8c919c623240638125066d100e1d38181301d0cde9ad8ce6824b031c0568751266e232416d825d14be339cbd482fb0b5a14641d2873325060eec1508389046a2fcc0e093b522fe1ff4abd89192e8a32f42b284f3024a5bb420182df066e550c4118817045640042f190ae885f13b42b280750cc20f5ca7b87e5085d4dfebee82daa6f713f49b948c998e623229b3c56110325d6a7dec0ad018e2982464c0c70ea24cdcbd48c7117e9191e2d693668be3171c28c818f0ace1ccc7de87f3113e0e941a0883f2e9a191c46483330dea1fd433692670b5a2f7c2f89262a66f4dec99b8adca5070e9446b83c32422214c2bf9282a66f4dec0638ce7074a4cda9bdcc7326f53fbe06c8fef2da14dee0639316a6cf1dd49bd852ca62f4c5c56f52fb869601c497d531d83024c729b0c3a119494d6e5ef8c92a69b0e8490452bdaf4a4c42950c33f25412bd657d8ab1292a083457a92af15de2bca773c50b2cb1334695794950f6a4cec081839b19c6332439987bf19a12cae773869a8f2f189c95e41258e66171c8b38191024902b63a880ad018e2cac6738797276a214c81bc3a507852f7e0c093448f2f2fcc10787b502864fc2056c0c71656339c67180c70ea21e5c5ef80ad15b91e5e39983a5292a46ec3cb890f25522b747dec567206d2f7e1d2933715712cae3a88c73018e31c459592f117e92cae5ef820d255e3ef45958c3d266d3ef666586a51f7a2b7a822d7af155d2f7e61a8abb1f7a1a943538c2717be142c07990448ea3031c3d845f18ea217c29a2c3392ef54cde0bc85670fed4c763848e76927724ec1e14d819b020f0a98dc5652ced4c4e4058bcd90962f32968c6bb2a7d4ad6105933ea44313ac06d9590a1671ffc90d92b4a14316dc72ec4fd26b10d5642483549c8f05640a194ce997745e417a4c39a6364cda5eccbd925392f761c497e297b30ec42af93ae97ab0ec40e7838695931b84a9e90a0891711ec245859c92d700540c9944890a3148c859432da442592a063c7ad018d048e2ff8ac8818f21444b580c702460cb49ad4bcfa2da5b8a568d16d18662f746048bd5046a2b42196c32d0ac616b42ec88bd10ba0f1c19c8c90865b158c2d6832d0bb222f442e83c30a9b0e74651432d832a158c2e187370b9e16b428c81cf0ec60ec4a8a85d9116222f442e83c3078e0cac197832d113e0ff42b08ad51c91048e063885112d630e410a81230f524d32091c5630b5a1764458880d024628dc5f1920882471ea4bed87370ac616b42ec88b1101a45b445e885d146e22cc90d87ff116a170c2e785192e7648247f2832f065a2f3c0088bf312ce1534b3992b51d720ff45ec8be9071208d470d81230ac128de8b68a369873031c428896b187232ec7238e5c997706542b185ad0bb222f43f483b10106040c65d8e5d8f52293c9758a5e987325ac42880c70ac616b42ec88bd10ba30e472e8e47832a158c2d685d9116a1cdc28c85c30b9e5cec9048327065e0cb4195839b0a9a0ff47d985610a42147c2ca82f92a2a391a72ec3c3073a294261cc1950ac616b42ec88bd0fd221741d88083020630e465dc4f52fdd30e661c8fe5149530e61d88763039e5f440b5808320523d3c04580970046031456a97e2818f031c66e4bcda4364b42063c85112d6031c61c8e5d0f5232ec5e64e5d832a1cdc0e783b10f524a740418e5d00323d3415883989cbb173cb7f856109825dd47684cbb991e4c4c0c083392641312619f833918912f366a28d13038e0e7498e40c790a225ac063854482471d8c2e785530aba065c011921505261164076859d070a0b3c06682eb0d6a1aec24481230c1e1b5c261454598e22fba063c2db0f52065439b85ad018e0e741e1885310aa212490d81b919be0e74b2a8ad10e020a043a240c799420ec404182db0f52337c1d88763039e5f440b58737253a) (ReplayFast.packedGroup 6 0x51ea493cd971b3e367427084ad11122234859885d19020f1c5ee83391a091ef63fb883b042e1ef44ff8cc515a60d04b9d8cc6922f0fa429b47bd876245c40cd81cf0ec65f4439b929d207a1ef23fbc737253a1b241d881cf0ec65f4441d81030a3617443fb8195205215841fe84c10ca647c441c89ff15062a0453f84dd28f6176a41cc5bb2e511fde1d881cf0ec65f4439b929d1076085c8b8818703361fdc41c89170f7a288241cd81f14ae601c52747f7876245c40cd81cf0ec65f4439b929d1502249c3dec3eb0b7624fc4ed97d485cf0b9c3d48cda85cf296453589ff1986036c173874f1b6e36bc4da883a85cf29645358cc301b60b9c0e785d11b5a36d458f84eb0e6e20ec3b1929d296e11846f794e91e9d1d3e06d8fc52cb917be16182d885cf067c10b834114b229ac4ff82e71b625cec6da42e78ba21cdc1d8876326324a720c6c0990bde06343a782e70fee0834b26897b292a1ebc41c87bd25e22ca23ded2f10f7a2c6a41cc1e30b665704486975925e22bd23fbc0990bde06344bd94950f5e330c66c85b119ae2bbc666474f92f60834a4a87af0f1e0b9c3a7964d18e6334458d8b290f7b2c5c58883a527c51d3e173820d0f5e1e3c3a78c7319a11d3e6398b2085cf1ebc58e820d2c9a25eca4a87af074a0d04bd78dc507820c8c4298177110e345c6858d07238a34020c6c5ef01320634173853525e231cc56e43338b124a5a0c6c5ef031a0cca201c78f0f610c8eb4b8322866702642f782e72f5e14d466f42e785ce4bc456b42e799aa0b9cba08c9e8647495c1e0854b0a7a4bf2173c323074a0b9c5358cc319aa2b5c06385b1191a3334625973086470b9c1a083a52512299a173d2f115ae100c3908a6b19860d041d292891402280c502818f0e661d740e7838b2b1e0bec2d8834f2f4e0f04b56857f0e9e214c42a817502da20fc3ff83332cde077416f82e719060354191936b221a20e411f829324261ef2201cb1d08064bc45904403874a29ac66185b10f1e1fdcae084032592244c2b4928b0bb613449788b19158e4e545874b1daf5e3362533cd0d130705dc9a247f7a5e24a1c58e45ef94ce17bc3d79495041a1eb464d8ccb0b621fdc65283951c3233ac65381c72eae1d344c18cd299d70834a4a8dbf0dbe46ec82c4ca58bde371464d47f7841a332cb2687af039e37143fb8adf041a1b1c0a59456987b146cb4491ea8fef339c1a085b50a361744923872323d6412c3528d931a3230f42b681770fed326e2f7809915b71eb466d45ef813217bc56d853519b5312e268920c98930e746e44af7a7e6176a56dc5ef0f612afe27485db116621fc90d8d808bdf1ea455f8a6715ee2b6c1ca89ff0bde312464d8ca515da25dc1048c4a994b13a474f820920a605749f84c9b99361df46454c4995b225dc62483c710aa331466e8cdf2436552465045ef8bde3d7492c8ced116632945fbc87f24362fda576caed0efa2bea5fbd2d519c517be77d9259116a4aa42f7821f19d52b6e97889ff17ee3ef456d92f115a53ef69788ad897ef1c9c7de903717ee329610f8ca497ef4964459921b10fe338c2a68bf6a06f087c64d4fbd9df63d7666e8cdf06823284aa492ed258d3bee6998d9f0d46367255fca67157d2b6e56d8e9f89d2176c459887f24362b746c0d5dd0e0232f2676d259116a4aa42f78c90993b496445a92a90bde322a621c4c501012afebe289ff193a310c6768adb2f8a13a42ed88bd116e21744728abe99db5f145694ce389d232f6352964907aa14da64ed7c519be2b646628c7b86820f1c42c88e510aa486c66e8737253a1b24352927887cf0f9c29b4af794ce026463d8cc318fa4bc457b92591166486c66c8c9f2a92335a57bcb1f1642313c57b4c7d8132335263dd7c519aa310c56b4c6f8d4a4b82621d25910c322f442e886094cf25ec5334acb868252d2533d2f10132299c29a8a6a94cf299c2318c4318de2b64c038acd0efa2b2a637c4631886601c63781aba4b222d4954856b035605dc10f8c8498df118c6219807072a31bc1a08fdc98df05dc6768d110d46344a635c5092e31310e04c8a628d4702641a086a294cf299c3d84c39b00e32525fad1e90d812f7e0a28b1c94cf02645334b2b828a36ba535c46314c5299e3b181cf08c61744531851b0b76167422c87370ba2146c94e83b114ce073c2dd91990dba194c2b0876301025f444a0938894cf045c8ef91c694c7051466a49af828a36c24d2c5ad165524ee1ea893a93474cac2f249838b8a507249dc44d092d138e271930e92335fac10a81b691ef0aa479c47518b06164424f47158b2a081a388cc7319bd17c600880228a8b0e6cbd944038e924a821afc347297502b69aa811e813302b43d78098818f045cbfe4099813233748b488bd10ba031c61e83c281330d7c04c80c70a8a100c2b185ad17be51945f04403991e100c5f74545992a3384ad48bf486bf02642f880c70a8a1c4438a916911661ffc45892670b5a0ed43a8835f09ea2f7c4c18c848ea3065410482050206045c75f8c9c8e2b16b46478ca103020e8449d47118b5a32546708ca703023a7a2a2c5f10132031c0e785450e22158c2d683a52f651c465ef8c8e8a8b065464a8ce122d222f442e87e92e3a310c4bb8a6109ea5fb4bf740998132031c2a29169116220343a8916d17e9026638a85f1032a)))) (q (q (ReplayFast.packedGroup 6 0x15165f892591166486c43f872719c6601c5f44511843e169c25e8ab1156e0e7449744bd8e4e496425e8511116222cc1a5880d10fe486cbec8ce3179d087e55c821f181514463939259116222cc406884910fe486c25e8ce324922b4225ec727043e4a64603419d97e61c9cadc8bdb0e6e06743a28aad0e6e169c2b584bd0c921514a1844bd97e249644598333243621fc6718967127e2fa2259c4dd241a3f92254c2e306e603e43d887370fda061c0e083a3102103e607c8ad886e7017c5f74367a84e22bc3ff853f23f90c8e2038444831b0c8c0c68d0e8647063461642e798565f1c68642e38132017c0d041b5985e36bc5958db30b4e06ae274927722d9068666b818d94c6336466a8bed09d25a54b6b4119828a2f7c61580f9868231a202fc1ab0f5e06acbd48099031a06ac02f80f90232068456e93611b8a0c8c64941a18f5a339a08cc1ab01f202640c6805f034206d408c81a1159a37141ca8c85068e602caec41b58f5a06d4bac885519ca2b7c3e183c719960d1c61c41b58f5a329a0d0c7ad14c2294408cc3a12eb216aa07cc09919b202640c681ab00be31cc04c87ad1a822c8c3518db480bf17440e781a10a3616d402f819504164ceca2b81b50d8e0b8c08c84b3096e593cae48c7501f207a48d78c3d06ce609c39f88d72602477416742e3a6fe0626beb80810d8e13342da851b0a220fac2f791af119a12f41b98367206a404c19495d880bf068402f81891b8a2b744c18c9285235dd48bc421b881a46aa0d0c05f18e633620c4cc7300bf1eb40c48cdb14c2017c673933b07361eb41e188550ffe339475c8cca80bf515c99d820b0d8e16d44ae8195036a146c0e787ad069e17441f598072692593c04097d72eea17bc2b088cd00be12f40118e5908260dcc1b380af0c7a192c8099023206a415482c821b0d120a446728c99192a26c4417865f05c6230a0c4c7ad15be2b6c6e282e7202a073c3d685d10312285468d8177068e0f1c751885500e61ffc6ca81d709be036c6d24189839e1eb42e88341031222e40bb81a10e22602c0bb83410b6616d41e392fb126e1d3c751885310aa14ec6328067110e1ffc493867b03ae579409584a8917316cc68c874f1a1106860c783411172368c0d08d92917316cc49b874f0ada36120c4c82b08c60d0445c8177137626e468c81891a0522e61a092470e024c82388cda301b6603226fc50707c24a5438b87432e2e24fa173c7ad14c106ae0c6809905ce06ac29a84df0b4e29640a280db24f65d222a6d2cb19a9137e29a8cd48357100c0d544bf8b7612fa191c34702ee0c8a26ac5b323850b9e0d5818d01320b9c29a83a514b233540a296672e910b9e0d5818d01320b9c38881cf18e613542a683a50b4e146c649970d06725cc43a389db10b64a2c46285db09be33242dd92e51056362a2a6cfdb300e0f542a68cc889ab31cc52f42e794b233540a297491162499cae08cd88357063404c82e7035614d452c87a9135e36c46a081c7112906ae17384d503561ec241fd749112a1534459857f07aa486cb4087708a9b036cba48895116615f443f9164877b0d1c45c41ab831a0ef439b81ab032a1fb441f87ed0b4e15341ce877d241232422a6c5a7138e15346778d472e625ecc42d8569251634bcbaf95f51a71271eb9d8339190920fe528877d149d06ae2d3883f03560e7490489c7043e2bb24e3c83f0356169c1ce9209043e601c58a80db1d8106ae4e381ab1599271e2d39807138e0d04b9d8ca2938f169c57d8e9f15e520fe528821f0efa20fc3938a1c907f29442d3821f2532288c74f8a20877b280404c83bd19be067c0688ca08fdb1c9c4ff8fda81af420c3a240d1873a1d340e385b31d82484462383c301a2035c429885510921ffc90d917d06b64d1c3f68772877b28044e38d45164e071c1ce8341031e0ef4429885510ae20fc3ff92a9263e31249678d9f1a2627e46c849c78b66271c6a18b250a9a071c3a683411d6a0ef406d88531b3a212496298071a21271e2d980990e9e271c1ce96550e024a6477d8b12938f16cc3a789c9138e34cc57c8341031220ac6964a01831a296a4ffd807219513561738099031a296426a8c7c93b749bcba444d5828a036c2d3974911661ffc71f81dd1a7e3f1469e42e7831a0264173853509a926d602f84c11cb124fe28d83eb0b761ef68d097ac8bdf1ce495391a12739135604c818d05ce1ef42d884d50bde24fc06d974911661ffc43f921b263e15f42bf916507aa14dc38087270ee2346c6338dbe927f16c45488abf151d17be2d88a8b1b761d3c6de44d58a3606342e8873710764a7408186c909aa17bc0ca85610982493c2d889b5127e2a124dac4d115ee52ca49fc5b109d2176c45888b3110e21fc90d94b31b022a1a2f7c46310761cdc94e94b703c2040c10b924f14ba13a482f90170656411a26ac737031a20ec081929d0a3617442f781950ac20ff42608a5b127e36a426a92f8927f16c4276874f25f236aa2f7c18d08c620ec39b929d296e085c52d80db0bde2c9463d8db88bdf13b482985ef1e7d1ef617387bd0f61249e28d844d1c4a16723fbd2e50ece468495396c28f7b146c0e785d10e6e20ec1d88763253a040cbe886c90fee1ef40ca90290ac20ff4260865323e237ac41c89ff124e24fca4484f51162221c2568cc0927f36846cc975f09be) (ReplayFast.packedGroup 6 0x2fe212cc3b500be09640df8cb7192e255c64347bf80be2bc457193231615062602f8be500be246c99d945704160e6c0818189292a4abc49a87bf19f633fc67a92bf19e524d66bc8d7d1ad24afc6af47bf84165254a2b933b125e4abc081839b00be4fec399890d263a24d46b78cc30f7e358a49ac14b0d8d24be02f8cb683134cec1cd820b032a515c0e785cb00be321c65a8a53196e32cc2d993fb0e9e2434655931d2692593c0c48cae923b017c5f2491b80be2b3a473cbcd121923367dc881c9173002c45c48c58e925b42461c5ad0b62330a45cc459281922bea478382910b4404a3848578e4a542a401c5bf1cf91fee0798c528fcb0a943fd43dd8c2e0f723e1c6e71bb11df613497648ee31d8c5ea472380563952351c46d1cb516ae3b28fd48af70504710454d8b5a37022a2c02d142d03ee02180fa8803052c96e40d3804e034a1e6c3cd080114462d795e089ab142c49a44bd8ab231da259c7372e5d042e05a810a8953019cbf044758b9a5fe2214c5b312c50d5e3558356880712944ce437383a6116486f435fa652499cbab43578b66037c401966e85cf465c2079214843f16cc90d8eac834f0d1c0d341ab896e15820d0c72d2d790266b1995dc81030924167405f8102026402f81a118e22fc40d587af17e506d6107963083571eb42da97f70ed6491c38084d518060ce40d5821f036906ae2d985b50e9e0f1c72284b310a6215442b857f0af6221c3ff921b265e07743b780cf0d3e0d5c41583d50356308a10fd527041e12cc82086a5141a412a0d5c1ab1cba30a20d5c4f307fe4e8c253812b0dc610a20d0cc7101021ebc040805f035606843d686a28343017c0d580990102087c3d68c03157630dc19c81770b660f1c49b88550ada1ffc90d8e7718464bfc380929503410b8e04f91b8843f0b8c55c8983180106ae0408dc5013106864c087728133017c04c8c7117d906768d397f28103017c04080990a6a06743d482e70b4e05140d081ab1a1d068661883a5028a169c6168bfd09d2239a0cec5350f5215342d38145033a087c0d08cd6843f30b46188bd309d20e949069310833b15343d481450b4e2fb41d1930b033a06846da9709099a49d44428d8c8343169c0d58144833b2c8c58f84e92e1106360388ec28233046452c40d1a43612fc3b8408181a2017c0408099033a06346388bef03421a8c2d381b524125cec1d283390fc906d65248a472e1e28e20d0cbef0342169c5f083392e762fc20d0c0b90e6e173c5f785a7148a291c51c85ab0efa290451d81a11162203451b41a18b76246c48e851b0bb6273426e8a3f1486584c8c99734833b31c45f7819d0b4e068455b8c67155d06862d3834115965cec0bb8bfe833b286c1af8a38823322540a240d18806017c0408215013203440d080d78e4e601c7ed81bd282e035a068cc7100be020404c811906e6034461b819d043d0346068819d0f61034628884bd01a22ac208cca59036a04644cf8c2c85c75c3c82240f98d56037cb43949d0afa11d2040c05f05c612a407c854501021c8cbe38c908e471c8cbe38c928e4716acbe38c8b105645b4b538c888e2306442b484ef12fd020604087b08d472ffc61a970f186516ae2d38abe8967309cb878bfa81032fc45f98be101020e541d98be31c2d02065f088af010212cc2d5809d0a061d0c91745ab8f861c8c38b87010e6e50c43a186c90b561c445f445ab89fe25a4a27896512e20ce42778661225912ce2d5929917d102064578be10b4e1a8c380808111720e6c1e188552436577441584b291731c0439b85a728621d0c364945f09661c4635284e9151a5772040cbe1115e1a8c38b8701010202e439b85cf0a361c441cd9431118616ec45c86030ca615840c981972a4a23141cc8941242a008c1498f4c918b065c1c08941242922e6040896b0dba37ac30486950d16466446281d307324b5c45c48c38b4e12cc6bf94252bb922e62c480f3093a057c0de46a38e6e169c2d584b3252a1d1439b8711073650c432486a2915f2f8404d88af119a22e43e187230e2e1cdca1887430daa1b5c8c5955f1185233604d8be10e6e173c2d3867b2c26230c1cd88cd2336112426688e78bb622f442e9730919b026c14282d1247e5332461c0b90e7a230a462c37d271e0e0a45cc73717c21c441cd9431115e026c3a188b90caa230e14282d10732239c8f192de9173173c28d896b2a4a1e946f5968306f922be5f096830e6e491494c853723ba181a351c7370b9e146c4b586a328621f0e1cd871197ce5cc493689cc8d471e9436e8deb0c0a0bd41998f4c896730942598bd08a8b017c5f784a92f8e323a07cc2e30952017c07c85452df24c0a2d5c5a70d45151607c8bf30a8a2ffc1af8ab68a8b15143808aad0b4e3cd45f04545955a4964459887f2436338c94c8c9c81f303e45f744a985c6017c25485450f6231c42d546a389d2176c459887f243632f22d5cbf30e4e169cc038fdb252e1cdc3a287ed0326065c2d590830b0e2f8c1d9873d0d462f5c19f90c722323bdc16a82bd212d1a8e92291dd14260c922d5cbf10e6e18acadc865b0b12161c1e785ab0b0a0f3cbd983c30ad2216c94585db09d213744ba8c1f184a250ca0795ca8b570e6cbe887a717d2513c36484e917d65d1c7e045458f620b8c02f84a918e206745f9854515622adc62798071569)) (q (ReplayFast.packedGroup 6 0xecaf74adf84be4482349c6930db52b7632486df0db625f434a93a523fd2b6e32984c495b30c2c8a847e389e61f8a335cad90cd6431256ccad904c24d4484a4ad99dae097c77a4ad7869e5da2565c4552a5d2aee55d8acb223e097c8534a5180122942228c05d08a12b4e569914708463c12569c41b083a3c2255fcabf22a52b46568909105fe3f22568c2fd06123f5a565cacb15752ade55b914c959b2b348538ed704e24252566cacd04d609b47844acda3a2447a565c26704c64252563cfa51e460aa47c74abfa14e0a9487b4abba1ae41fc13690c49573453485282a91ed92ade87a82a521492ad634b93e0948302c40958a40956306cc2b04aaf8c92195a556c013001602a2548c5d130292a3e9c48206951b283c5974a8b88da2bfa543c041008a127a013c02700f92a1674a8e830a4e3812541d1d9000915ee8a0857b20ad2a0631f864521ad1256aa58495045d29fe20a83f6823b04a408e46d38c8a1b4caac4a5f8546297a535c68b056a22fc14c875d0ec625f43604a678d2e09ea531c04b025e0432530ca5f293e54aa52fc031245109ee159946682a309ecbcd405780ae09ec0a84a5d82ae0b1c07e4a57aa1253c20a8c03b02a255f2498c4eb126129462f98256949f5d9ca5f8666949318cc16090e4948f00cc8e783da9487057428b4a418c2611b4a994a3b8e66578a51cc4b91bd528de5ca8ba1172e4f8c5c94a23ad822e82510cb63073a2d8250ecb6314372d841d08b72942f55dc5b94a159e22361c2728d96935f26bc6704a0f944e041c5b447f98ff21672506c5af2e01281660886a51835280e5068a051a9235ea1cfca031ac20e7c69b4a0d983230d41d08c08940b0e9c1d68d2694070e9c1d68d1e91af235c5ae8bb30d562f2a46bca0311ae1aa45da4a038d4e2d6a500c0cb241527fe7958f3d0a4e3d1a4fcc6990ed1279e02f85b10b66357a4f1c05f292a22bc9ea484f80be35c4661884f1829276e9528d5e93ab3a04608432f87aa019c1a1832f18c221dc8dc84191aad2226a4a897b1ad2357c22786cf09a622224e4c5852996503c01180ef0562441a43ccd2110f2271e26997ba9377071c1d789b09277017c6618c511add160628c854d12761602452c05f0416238c60241df82f214640e385b32a9223ec482886d100a226c0ef84650a990f2e28c85b30ffa2004403886d112e241c226854d287e1dca034c733031e171c449889d24ce227c3e290770f22190c0d488f30d96229403483ca9373063c24081a911e63184033937d1aad26c602f8c1918a230424c0d3290756311232ed32907561972473d3290756239a444c5c710f6222448697b9094d25c602f8c051a4e29a46948d210382110247bc00120ad062602f81890f5e32c2382cf61212a0a8c873453ba0ae23dc7ff4189831214ec4a087b100be321c4d8817700be26044dc89711ae61c146be49b9925e25ec4dc49818542260c4c049b982ee017c4dc80d903ae200440392a9120e26ec19e948d1ae126ee02f87490e0a5b446b749b980be29dc3828a58936326c4497897180be2f940bb8970936324bc150805f07be283ca4a89830d8a22bc36f9158935f1b3c66749418a76096415087af0731062612c892f03121ebc4a0499da1520bf4889498393061a9c3548d5e930735e43558d5c93031b147f6497f80be036406f8a6e92f342ac7b982a321f525d62dd966892e307041d793b50ffa4bfa29dc2590f5e14ea1d7c3af23011e6669187991ac525ae02f8cac92cb34d469897791a7514ee4b2853a92d356646914967ab325d5a4b2c92f1283017c493c8e31969152e2db82c505863972220c4410d9e51544ea854b111624449df453b928214ea457ccb30d9e32b243cd72d1a4121c602f8c968fef4684457453b831214ec12c476d89b215da29dc91d0a761efa2bbc56d0e6615da29dc05f02ee24bc29d876d1ae21fdc53b9495041a4abc6b48d5f1af2134c36788711aaa14344b247f78a76017c3b68d710ace146449785c702ee017c0c7873328d21fcc3fa9267113e1ffc1fe92ff03ae1e4406d86c91abe4dec6b486cf1af11db64978749201a1a0602f8cae8a7714ec2bcc05f196914ee49785b500be14ec34089370af25dbc529457980be15e45368d4b292a35343b2c4d30ed915e63a485b300be15b42bc94950eca29ba2bcc56d0e9216cc02f85791ab21d96a3486a525b515e62b687490d9e0ffc43c8579256d1a0602f8a0f1056259c53645778d9e0ffc2bb453b8b66017c29d89370e9e32aa29dc92f0d0214ec415805f0eca4c8c68e47658ada5a440bb8e770fea51a229dc3eb202a16d428d81770b96017c0e7882b0a76465cb2787670eca249c3fb893f0db6274c27990188fef593c22a84fd039e172c301840d0fee07d4262492789fa172c3649373132a15743fb453b839e1d242da85cb00be259c6a6873320ee1b3c270890d121e249c95493db0a7651a24b3c7490ada51a410f87f492cb1b7c7f846818e92171c0bb805f13ce278c0c787331056354c2b688f3256e1fcc340857924ce227c6b3879107fa258e27e93748e0b159c77846818b661fcc3fa9267243639dc4bc87910ee61c14340495d9002243cb1f4189831225063d78258897712ec2b0493780be32ca49ad32318391efe02f8c868313062412cc05f196106260c4805f0f7e09646028c1d2646) (q (ReplayFast.packedGroup 6 0x32d2420cdc51ae11c3e3d78c4919690e4e0e085c90b661d349f5880b0ffe486c43d81dd25621dca10fc9c7072631243d6821f2a4e2b3c4bd850b0b6e1fcc471870e8fe730743f998071ae51fce0c585c9184605e4966918325fd1c3e4bd8be48957308c65742e58e92171c60282cd1829087e3d689c7043e0e4c2db8c4905ca12ac9a485e52c9e13342c0870f14f229b45448a71147a601c39992b903220ffc52c890f0a3225ca387c70f071231b43f98c1d1ad6070421481070ffa4fbc91347f38e92231491c88fb0d9e20348b38c128e1f0edc3878c1d1a560ea4821470fa932410a255c7ad1892178c2c082110e1e12ac51e470f8e1e0e246368791183a10a40c887fd101a5c6ca2547918e92231491388fb0382499c9fe90770e66304c4b187908e1f0edc3878c1d1a560ea49f591271dee202c0988f2e8e1f16dca4c8e6f114a186e3a485c70b66071c994890d0ffe486c43d948b25625c022c0d1b3159d12ae4718a78875701cc6ab84411a990b961c982e518920eaa1e5cd1d0aee34821d5ca272692300c76142e585ca0b621afc7491fde05e419acdc5195d0b962f187ad138e087c1c985b718920e24b1782e514f229a42e39329059a499c5f842e58712178c3d68c4905ca34ac0c783351ae616044158d56866b05e4a6d92cc85cb31243d683892c5e178c2db85c705ca0cd42c08d1d06be353a19ac389059a160468e42e587120a842d985b705f620ac1e58d23038e1ccc0c7932913020eac486890f12220b943ff884b2436210444581dd06b62304b808335019e186c387869f0d42397424e88eb1ac611348ec86cf09c222ec25543cb8b8e14642b381790c8e0b343818707137e270c0348733031e153496683d50fe64eb422242cd838e16cc0bc934712d20b341e549c798922d8a2c0c4f300e63be210fcc49173a087c60c8c490f5a238c6bd421f98921eb46bd87490b8e2e741c9897b236629d4583858118da03640c789c71ade20ac10f8d530fea4b3a4e3c17927164b322c0c5b30b6e0e2469381c7300e35bc0bc81db250a200440383cb00e6225c1668d530a0e16024b4cc1f25dd0e4e4e38c7118921eb45b183931ac207043b589da87270e4c5b189691616267c6348a7892d330c447d870ba4ce4ae21c9c39319550e7e6b0839f1a3e0d4c4b38cc2872716bc3528b6303820e4c1c48c6d01be5a1c1ab870b0e9235ca1c9c18b2c5e1dcc47d890507264b346e289691ae531c64e38c49173a319662487ad1aba35ec6328b0718e231a453a4c718e92070406d968720ce31b41c48d2698cb35ec3a481c103c65a1c63683891a4e280c4f1c96706a635ba4e3c937138e31243d689e318ca2acc634c20f037931968d9949516162bfc4e58b0093c731245b185b313c630443a78a3c93c716cc8d98aff0e9e287a4e3c93718921eb463289c713c62f920efcc110e92171c0ef8a0d9b8a30524f1c76b10f20e2463686a7196e0e24362820d13c521e66e28cab2c5e52542d986a50ee623ec50688791a552836a4a85b3038e28346b58d730a32228a506c5c703be1a024e3cb35172a2e84a4a86a5141a1d245cb8a23138e23ea632cc4918ca2d8a633c5b318a21d3c6b08d1f031e4ca4487926725525d5c966893a98a329e45378c5114d1319665585b30e9e289a622cb392a922cca408c6a7078631144084c538d9e2a82622c5732c55026690d80991889313e02f8b73184e525402f89cb16d1312e4fb88fa98931eb46038c73185506361a5818c988f017c5db970f16f5311602f8c312bba2e143848bc498870f0c61ec05f2d390266352921b013230da614c5cb08aa39746f0868b185247a261cc3d5186f21fc90d9648986b1d0c1424c338d9e1384aa24c318d4a2832617c6a5121a486c5064c2d89c24dba615c7af180130a62a79372984f017c5b34c2580be2dba611c1790b6607040ed8801100e225c48394af0b01307e4008807112e1602605c1c10e925a1c4ed4c0980be2cba603c05f16e5300e0398ca897fb2ff47524c0180be2dc25ffc3a7165d2ff677e8eec97f7017c5a24b6580be2d925f9cbef1e5204c47d64bf1aeae29625f7c12f02563df25f4c18b0ad64e6a52ec48d14b92b4e5698be881fb45cc07e4be79f2e0a8c7c749df97ce3a9a1eec02d07b9256e4ef895a97db0c2488e44cf9b12363c6ce84cf1b512fae0b382f097d3452c7838421228928566bf8a1497cf3bbc1518ed693bf017c4ef4be38332573a1e9c3d107a6310a5eec69117ba22fa5f0c01328f12f7e02f8d6497bb1d7414c4bdba69e079a5ebc1651c9e379a07ed50522ee03f25ead0a71ede0a8c87b4bd3b0663ce258dcb1b1d892f462439148979f3dfc3e14bb3801240925aec2a1053517b615285ec96b7157cb654b558ca62ac230fc61f009a560a15cc0bf057251d2595c0731d892ca687a95011ed92c9e15f9474964b105428b4b23828e415a590c15f20ad2c7e8a080bd20ad2c760a99056944f294c02f8a268bdb17b440a861e96373ce40958f86926f24dc5b74b1980aa3aca01bc0371f35009e0268026962f3d547b082651d4d2c567628f390262414a56dd25d0dbe195c9d38ada91e3161c4784b138b0e4f42588c58928292c3e0ca820695f7317402f8b5495f311fc9164af799622bd602f8b6c95e718b48ff4aef9dde3c2c1538ea689f313e47364aed829e) (ReplayFast.packedGroup 6 0x2d7a1e6c3cd00be2da21e6c4e1079911ce2db80850796017c03480672c9e1794266956108e62d0451983cd177911ce239805f18e62d0a239c05f00ce11cc514970f146911ce2db85e5099a593c02f8b69079b041c09a87e1187a30b21e5c085073f2d8c1c9c5d30f5a0622042c39300be02143d78b7087270214bd487910f5a1ebc6be8d29288e306a042c085016f1eb4048cc07196d02166e283cd010a0e24978820f2a4e01a404e876b0122235c23980b70bca167c0f6cc4b2e0102de0ae806881231e3c3b5805f18da302c2c04085841e5f6c6e292f10ed60e5c0349527013a4e84107809101361e3c4fd83b7010a287405b815d0bca07b44e4894f257a251a0f6cb4503da272c95e8b8a83db4af45c440b7972a2e6451b8b9307ae1414272915c810b1e3c1db876b072e083c03480852a4e0274048809b13f6017c1e5955d016e179438588fb1862150468f89c91302094c36f8a89131902de0e085b300be1d243c785c70ed61334282839312ca064428c890d1226486c43d8dd518622304b8081ed13ae352c35080b7073d0f3656a83cc88e72e54617882c879b0f34105874908e631cc32e856513751976a238b348acb118c1058c730bc2178c60f43cdaf520f322a0c9d900be25521e6c473079a511c288cc1500be2cf21e6c4730a220f344d89329231e31121e6c47326920f32288d44708e711cc602805f166511ce63988e3170d0f36a238473079a28f402f8a2488e7303c02f8b36879b31cc32e8b34873f1c1c38185190aca0f34a2143939ae61d246b98cc31ac61b3c5738c30866b1d2461988df24ce41da10fc5c7203d01a66248b630f5e01a207cc0f1093501a63d680690a8208342f085e30726087c62485d303120e7c1c48c6d066a32d4624898313ce174c0c485111832307460887490e62037c07c847307aa13942698c0f2c72304a288cc491306174c0c481c118ca1cc46b080df06ae59bc6b985110ace05e44d288db09a6355c1ea96391ad51cc64f39701120a20140ed81791b8a213a19accb50ba606241c48c6d0b660cd460c8c1d118a1d2447d890524ce201444d8a0d1832172c0bc854d03b6075c1ea81bf019e30a424c849b1826164453686cf0e610cd62d985d303120cd4197c32f06a737146b9432f831607042e485190ace05e41a981db10021ffc954889703520cbc2a643358b921d246118334873f174c0c480690a8208342f085e30726087c624879513ce077c40988410ba60624624962f18ca52ac1cf4813838223ec482880d100a52b40ed81791b8a29a46b94795996a2f94b1785d3031217246118cb7192e16cc43493df075a56644b381a31016204c47d8d6f179a2454b8091bd0dca1e522a0c39300d2087c62485d30f5a1ebc0c492af0a820e2463686c513065812323c6df151241e22a0c069255e1ebc3d6839318920e5c323949510e635e46be8d291abe35a444487530d9e113c269854090e701a41c987af072e191c95785d30f5a06246248879126d191e3d792af0ba61eb40c48c4903be191c420cd7d0eeb34a484988408c8f4abc2e987ad03123124632839f0d4a0b14b0441df8ba6062460c8c1d1836077c602439380d231241c98c49037a2b3a2c0c9e7183a30444ea874901f10f2e60e89b118090e4e1078ace80d3271c51385d30f5a062456a83930f5e01a41cb43278e4e32ba034c5d30f5a06243d7821f189216040348d791a4e35ec1a188e7046a3172034c5d30f5a06246e28068859b1d3c6b040698ba61eb40c487af043e31241e585e30bc20b3469489bf138634ac691962f0c8e063c1a187330a32159c0bc87030e0e3134034854d07aa46e468e807309e623cc77992a9064e2572166c8730aee35f46b9962f031e0d0c1668c6918c217140398d6b2e2a355a2bbc5771ae20d0c473823518b115de0e385ad02f224421e5c3cb099a13b42f285b71a3e1dd466143cb8aee34a469585b32c5e1d3c68f93492c9e0f2a2bbc57710e71dd46b9893b1ae11dd64f381c70ee915de9a4964f10e635cc6a78d631dca15da439c1c70b5a1dd62b381790eea076c38087fd10024aa444b854d07aa24244dc43aba6522bc21c9cc4916c6276c4e3870f1892294c2d98393033e084462483ab18321d3c3d68c11183a4d24b278c0f182601cc36785c18dbe3b3a214c66110e617021d5c393033e084462481c103160eac1c48c6d08521ff440694550f5a1e64632964f1acd1e662148807120e267c4628d612c9e35aa1d5c393033e084462487ad0756349c50189e31af50eae3b5899f073e4d24b2783ab12e234aa1d5c1c10756062c6348dc50f3235ca634c56702f21fac9a34791871632d2220c1c118090e4e3878a27088208442f085e318921eb449b97f70b661d3c3c8838918d230746b98d611a5614641c94c6987125fdc60fc8e3180a305460885190c351e466368cb70b661d3c3a4922703821e4460844418e1e31242d987ad037a2c1c5858ab3143e1d3c0e08aff0882593c5804c039822593c6094bf1af2240fc1878ffa951322bc65b4965a6524ae44b24a6d9e824e7c5fa4a69982a0eb4691482d8e664e1c95c839b105a2cd210fc9c7043e276e2e989738f5a25024b4ce590ee124467dd81da91770e2c64b48a595fe20ac57e454380ea3b2a2a0c5410a864f6a444c97b13ce071c3a98888843f087c387488b8f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b4581848109d205fc57f4481a8c25424aa2417f89de13743758afc82db1cdc0b641758d9a1cdc199817518be34a45cf8d7925ee0e2494e925902f231b436488b71ae22394c03817f1abd05d62b586cd00da1cdc19980d507124a7463686c902ea2e745a5964b116a22dc95488e50a4a551451584ef09d213745c98481172905d639b833302da0ada06ac5a5170e349c92c817501aa22cc393882b0a6e347c1ea84e90d4a30da366c6cd159d1bae9608b008d9b01b439b816d0e1512069608b9682db1c9c3a2406d959e01b432d8737066605b42b28d29173e35e4a5a8389253a49640bc8c6d0d9222dc6b888e5300e260c376416d80da0ccc0b682b7170e0e2416a42b7a4b222cc3ff921b02ea0e246369249028a05e497f96d125ee31720bacc4d1dd2348a0b6c06d0cb61cdc199893716c64964459816d1056325c1c48c6d249232aa0b6d259116e23942d280d507124a7463686c90dd5035662686cd1a3901b6567834f072e0ccc17d856b056e27bc2b28c5f13d62e7c97b818f0b4e071c92c817902ea05b445988b51ae21ffc9548727300e4a5c29b81dd090206bc6af858514ee01b403b8d7909d203543d98d5511d64a6c21d8473226639cc98a87550e190ade15b8b630fd715ac92c88b30ffe1e543f542b796c61cdc393874d0b4a4964a368ae11166033c90d87730d3e601c94b85370b0a0f3c31587f30cba0e6c3d28bcd06260adc8ee873b0d3a19bc307465d8c560f3c28d85cf0f4e19248ff91a70876245c2b5938929da37ac8ca810f0cb91fce113822106411fae3cc84531add1f8600888ec8f331e540a2470b8e162d8a199c069066632c23cac1c720651e46008929e86670ccc65a4775838240ccb378d710e63601c6af4333959e15ac1998c6d0e621c04b25876d9166486c3b786a7126d1d3e3b183b1039e1d0ca8a82851c8e0b62398c333072e31b439b92450ad6592c45988b724362394398893726f2169435386eb0ee61b24a18839b28a62f92398c56b2c9622dc47288b30ffe22c44438737248a56e43b185cf0762073c94e97d10d921cc43a2865b0cee1bac5ce8d531ade27a4819944f0afa42d2398d2450e8a196c33886eb173a27a4924893f1ab91bae35386eb09de32a2199cb63196a0e2464b8333159e1c2e0e3925911661ffc4678cae86670e2464b87370e4e491416896e100d2085c3a2865b046a0e2438588b3116e0a0c3ff8bcd1c4a23949a3833307363e2c3d3820325320c8436494b701c21bc482381a3160d1c2e92c964b0ad22bf2384c06915e91a861c48c968cbb32ac7558a2684b301a412c461b8b66186a323c5af1145186e90c88b30ffe486c72f45c9ac1e49622c0c74d0b0111c644c857d08e116060e3886c8aff2f2c553946b170515de1a196268acb0d0c62f454b86820ce454c44df80be32aa255c1c9170d11ce5de805f1ad10f2e6bc805f17950efe60d805f16810d7e606955c86af1d243b6435387422af219ac66115290cbe5118b9c810b063c04242e580b246aa166d3291ac1077e01895688133015402c91ae80d324dc3d787ad00d230040348c73180d01a6034888a810b159c0bc87eb03ad01a65b185d312e602640ef838900d21eb463686a70ed62f94106949512f61b14323406983be0cbc3d6838918da16cc034897f010a075c4038907118a0b3453c40858b6605e46e28cc30e9e2962034c08501320e2463682e5039e01a403385cb066a29e44f980d9031e27d41a98fef246e15fc27983bf1aae137c6b9435382f20d4a19ac38918da0d7c51342e58b6628f41088c1d066a1d3c60141df86ae0cbc3d6876b01320b9443c81de85cb1dac1cb80990b6e25ec2858c1d1b8a0b921abc32f0f5a16cc1ab83cb18ce31443a783cd8686315a1e5c069010a0d5c055876b07960e5c03385b70a0e20ac64b876b0aee063c994861b121e14e499a43578ed60e5c1e58357192d0f2e03480671a56071c0c783bf06a50e7e2b3817903510d5e11a88e6865f021456741b580be2d8204cc7ad036a0cbc6158098865f026402f8b732f5e02620dac09900be021454b40998f5e0e7c5b180990f5a0e24636808500d2019c0da8a53065e32d40e083cb161635840c58357077e35ca1e5c9830382078c3a487312d0e2bfa197c32f19690efe2b388cf02f21faa197c50b0b6e078c2d983bf16160cbc3f943bf8a1616dc2e487491b8a12ac56741b598da078c09480d9042206d436289832e6506d60f18129042231b406c93492c9e2f84a9a91d71e42041c3cc8d6881332d8c3d68395010a01a403380991afa2c2c695818b18d20d4a04cc395010a238c3ba8b08810b1ebc04283cb00d20f3404d809d0f5a3004a93805f189e0efc0da8b2d166e026459c43bf80be2edc5ab8bad01331a942728661013258f20dac20f2a4e0e9c2398505036a17942cf856500be2dec5a78cc3068a1c241df92ed187511ce3a4805f08e6272c6188b7d16a2241c1a2933288e7017c5bd8baf169e1b3c1a2860a879b02141ca83cb079a1eb402f84731802152c51a8a2d0acb30bcae0454b80be15945c28b43176e4cec2a5839b10aa5cc22b2cc472b82152c4864473944e017c5b88c4310aa017c2a58473176d152e276809888e7017c1d383c310aa486c6188b66879b1eb41e5805f08e6082c5978a2700d202141cc83cb00ce152c1e6454180be) (ReplayFast.packedGroup 6 0x348a388d2591166486c3ff805f02f21e5497f96d11a511c3611d83248e1713aca7b46f58e020c922c0c5b30b011bae03695cc8d9b01a4aef46c580d2576a350c0692bb10f4e1e994928d3b01b4959454b80be152a2f6c2610bd9133e50a84ce8d0f04a43f1461b80da25022f7c06d2c3114fe7a48bb28a4b09dc57644b3a596426a240c06d25d10c7e036831e864b01b4192431d80da0c721ccc06d07310e460368390872b01b41ca445f80da261220cc06d2f7d0f4603695ea879701b463f41098aa217ba083c10702110dce00e837285cf0f4417342d385f60b4a1d4c06d2c510e9e1d092bc863701b418d439d84d244921cbc767111d0e3e034913c8717395c9fb438985823fe21b2c2691041093e026824e869b16ac4768744863313ec9ac406d80d22bdc18c87a900d90c66036831900be0e2c50d83c30a6a216c945969886332d8c1b2831900da4b2c1c78c6d069a35746b791ef24790d36036838f18da0d340e392cb06320e5c99387a91ac20e246b9439798323044288838989d23e0a18cc06d0f524b2c2318145069a45a418c88b128ba307218cc06d2596118c0a2856306310d36036838b069a325a1b2c8bb00d90d361a681c700da4b2c2d3838f18da04648b488b30ffe1b44529434da5e20d321add23d0a6a1e621acc51902f2153444f841903510d36036838b192e2b3c29a870a8667325c18cc5a706310cb649b8cb7195e3afc65641eb874e07aa190c8b11166499c3ff98090f250c669cb932886272d0c02f8c1c862331b402f8b5885bb305c02f8b3e85b3162497142b780d22bda0f5c8531012203493385730ae2565a06ac57916e101b603680690f6101b606a870900d905b60af8b11040d03560b6806d00be07ac15b8b4107960e8c0c88311078615cc42d88f52516158c2ed8bc309d2035215bcc09074624dc2d2805f2f6614fc4088b5883d701b402f816d16e20e2402f8c0912c22d820c1c56b152d05b60b692f105b20e240b6806d00be1cdc0ca87ed25e2060c5c78a3307962f0c1ce85a12411060e2d283890e6e06543f6805f14424bc4bd98563241e2f020b6c06d0306017c55483cb0ad60d041e3885b251645a4a78816c8307017c0c18a968393394454f41838ad62184b25416d97860356c038bb480db01a4658806d0712060c16a406d82da01b411089ed12da270415b895080db05b406a806d03060b6a06ac3cf138a25144b78fdb075207aa036c73700da060c0b6806903921d1438087190e4a1c9c18c834d0f360ecc7c580d5289e55e4423815902be4ff476c912708925b1206ac5cf0f4e164c3a3929f04aa035432c840903cf158cab241c982da3e2c199839700da060c3a1832d1f16192415082fb05ba08fc579831322523f9c33f81870326008c0578be5192e16943a681c903ce202c406884b243622c41ad835924fa1dcc8b486f510790b767c582dd17ca325c3a681c9064244a416f818717b50d3669483bf07520cb2189c24106261cec3074333872e05b41d98f8b09661d0c19682bd05bb59ac16e432d973e34a46bc83bf27d6169c0e0880d26ca22c46b885db300e13a46af42dd85ba2e1c6938c050e22347216ec74d05ba07241ac884d251637543af42dd98322cd46078bcd09de22cca6f418380d2060c65842b787520ada0c1c06d05ba060c111822113da27944e085a5071231b44a886a70c36248c04d82850cb619ecada89d2830700440c141eba6ca27720c1c33305b201b404d8737066631b40b6832d0736060c3a287a50e021c9ca0097eb27fa061c0a3815f09921124b6281eb0eda5b5a0f5cb9f077e35c40e0947e83070ccc1cb832d06c60d941cd806d01361d8c0b5816d0b9e19ec1a68319047656e4bf594212f42008c47687a5030e117c34e859d0d8a060c2cf91070206503cb6285db116220340f58be4869b0ccc1cb832d06c21d0c190432d80da026c39b8333072e1d8c196874506325084be9432d86660e5c39b943100da1d0cadc88ed0d2e0cb4189823b28423f32196c333072e1cdca1887432b7223b434b806d10ae513c50894010cf65b14636815f04f2054c74d832d06563a72199c6a105bb0d3c0b683b305b90cb684090e105523d5a16ec2dd069e01b412e816d033e01a417d8397042a0a8411a80d71f16410c800834d108a205c421822f2d563cec82e83fb20c10b761a78a12856f4c4c9f5416d80da01a40b6832d25e20adc692838905b90ade036816d25e20ada196c069196201b40b68977056d05fe113822502fd0ade5b18cb5192e24dc52983890c3631b20bfc771138105b60348cb102da01b497882da82db32d40368737032a1fb40b6856302ea0a0c0dc41758e8a1c04af9416d80d235b45cc81c725e2046206ac5a5065901b60348cb1066601b406a8b0915362acc5618b07038206442d2873702da2bc41c48c6d0d4e5c2c57e817515fe22940a2856322d24d949cd88b70736040c4729431230e1b24b738b0082eb1a9c06f84e9278d05b60e093eb0752202c9b2921b16065524c038afe81ab01b406a8b9f077e496498588b307521ffc6948775135503565b1806d0ad6592c459833302da035415b838918da4924c038caa82db15acb2588b3243622c440685a50e9a1fac3b9980702da4fac60c416d8d0e2812036c73700da1b340ba8af116122a6c1c4929d18da2c1c364861b143e)) (q (ReplayFast.packedGroup 6 0x1cdc41d817f253a46b408186c907fa47c4260865310720b4c6bc82911ab90b4e02f84f5243222c444384ad1ad2267c6ac42818232076c06380ad0252174c41d802100be05fc16987a905010b4e39b929d032a569c036816b00325f8c79882eb05a653bca27823f02490b4e72c80530371031e063892e859b1ea465b41e7935a04963928324818f0c6402f8caf00be031c0f38125190e0604705412583b602b41668011018e079c06d84eb22d222f43f482d3032a169c3998125275e0e6c1904125815a040c092835a83cf079c26f42cd80be32bc0f380c70252076c2d3805f195a32ac4578cb322de0b320f3c0c703ce076c231814505a60b848c3856300be32cc27a835c85c3017c6568463028a031c09481db0b4e1ccc1668cb283cf1e3c0f3853521b9079e0f3835900be32a417087f0865b06049c642e180be32bc6598cab085e282c9c68c410e0206042f78c86824b073c3ae838d2b1e1c840b5812529dd079e02f835905c2076c05682d30b7e1d740e7832d08c605142d381e7032a0d744e893af0d920e6c399926886bb1d740e785bf25ca148422a900f0b4e176445e87e9116619b4056819502060d6c4c786bd071a1c0429483d52b1e127ca77803b03710d6e02f854718d90cb62e98c7885c30c6402f81e703b602b40ca85a7065a040c9d7873307360b82196c05f0f1e0cb21acc0c7063314d4169c78f21b9031e3c780ad00be076c063805f14a6076c05697fd02060b4a170d6c5115e49a2169c05f06590b362b185d31d7e1b3c26e810324d20e6c04142918b4e20fa063c0c714a50a0602f8caf190e4bac65a41db80be008464b41758e4e3f6cc0391dd0649046602f853914a5020627484dd10563562010c53900421ea40ba82810e6e071c1a780ad032a169c2e9805f072a076c44a8291023220acafa94d919e6357c6ae874d05c21a0c90c84f518da22c4459910f10921ffc179976906ba07742fb9601248a245c14380cf01010a46140873702ea017c2b1835b19fa57cc380924505b5076e0e380ad032a017c5328a7514ee0d6c08c882b2bea29bc1ac8a7082eb0a0439b87a90b4e017cb7085db1166486c3ff88b11092071c1488895069e0e542d385db116a4cbc459921b015a06542e8805f0372019c0ba91ad07fa076c380927f1aaa357c2b4842707aa40ea0edd29905a633ca0bac5a70bb622cc3ff81c703b622d4997805f03ce04640c08cfd19e257cc0ba852726a50a4602f8a6514ea29dc1708aea85030a0405681952c820b6a140c0ad032a1cdc3f687a9069e1744140870100be169cb7081e70bae22cc90d865c850306e4192874505021a12010c5390042437429a81c700be1d3c08c8181190d008629c90dd0e621c84056834f032a17440dc831f2daa10e42e880ad032a0d3c390831f2daa0ccc1e883b525961d1439a82f900420a440e385a700be04648b488b11166499c3ff871103ba1b4444a80cf18da0b348b985bf063110e63a084388e9f169c0ed91ef02311cc6056834f032a17442d3805f2dc2176c458926721ba1c84388910b18da0c9411a86848e234ca453c468583720c9418f803d014e005417c851f0e6a59d232ed27f1969191e011922b00c917262ea84ef0cc25a4a2e1c721064915961048ac48a734bc4056446581961672199c73926b902b6056891b24b215ac199428f8d0a46fc14743cf8a36360a1e6c2911da10d6e0c08ea086b3191c29c8452866722d49549468815b02b43df43238b7e471c2a792e48537140c19140ad815a1ea4056891b24b222d495488b30cda22c42b585c300be14d43908caf02f24bdc02f8333196d02b614d835900da4374bf1829300320bac3b181cf076254541a7805f02fe246c2e885d3015a085c41d892b2586016c72c89b5030e154c25c835b08ca1c9c29b83cf27120fc4a27435ba4b222d495488b30cda15ac02f81790a9a51f40d483d500ce1114b70905f0656405a056c35921ba017c48d80ad196a1cdc94e86c924b222dc472805f300e32cc6378caa815b0a6c1ac891b21ba0d3c02f817f00da006417597e3052a1cdc94e835b195e063c0bc92f705a215ac92c88b5255205e40d4806728fa22cc336854d07aa047c38086c9116e239402f8c5d015a0f347e0938d0cb6479462a40ad80be262c92c88b30cda15341ea80f3015a192436e92d1104911962e9846108c60512199c33318810d661ac805f2596119464b419d8c560672232c29b0f52246c390806d00be32dc02f8caf0ea64964459866d0ffe071c2d385c300be1464c01854d10f6033c1ea8465281232aa1acc87112360d642bc435b80be063c92c88b5255235c408f817928fa1c042b297ff1aaa23cc1688a7686b3071c92c88b3243622c4424829b00da169c02f874d28da49fc3b980cf0e021fac34f8e25300e4a5c29b858521ba1cdc1ac822705be45f41ae839b050e0b3c11a865d0e890d6692c88b3243649fc380831e85370a6c3d4853505aa246c02f8cb724b222d495488b30cda22c42b587210b860cce02f8caf031e1ccc0bc854d06b206a41ea96f719510a6e19982d500be43741a7806d00325f8c39b929d02fe1a5c14d801f069a1c9c799874e8667017c636891b0b921ea42b5805f24b222cc3ff835b066634aa2e4c05f18da246c49b925911661ffc02f8711192e48f42e487308e231c4402f8d710b92) (q (ReplayFast.packedGroup 6 0x273e35885bf0ba20c7c4e7859d069a5b524e7c1cf20b60ed48ce49cba3b616ec31c97f7128e0b44124487b8bfa115c43d49c988ae271e44c91ac938b03ac4e1c1cd2dd5270632c860e937f008465849b99e664daa450c5d1114203c611085f101e226e24ddc5970b0e01044dcc045093126c630b8421073926aeadd87f8934b154c14c4839a7d21d12150c2a11071247e150891e933f0a8490b4311aff60c4232ec2a10cb91ca639483108d5f1abc188471b8e360c42126c24d0621008e0118310931f3b9c188435985420d62460c8c10621007e00f8310866f0cdc188498d854258424c5c2a115b526161508bdc93030a8471c44b3854212ca46bc2a111ad25fe15091748bdf17bc18841a183420c4244dc89b062125ce1508bf483630a840d8453f854214fa4b8c2a11c9925be150901092db0a84a3a438987120c4214cc2a10531259e1508eae8ff71fec18840f7854203da4b2c2a1139d2586b5e831092bb0a849474955854256324a8c2a11bc1253e1508d9a85130a841444101854204024a4c2a121c90b5e15082d6928f0a8491f4945a8120c424a0c2a11e2519e61508678853b0a8414e493f85425d2a49dc2a124b924e6150949a92630a84afe48bf854222fa497c2a12949248e150961481df03bc1884915854255ba489c2a1211d244615093a6921f0a848e0490b854256fa484c2a126c523fe150924091eb0a848e548ad915a0c42479c2a111fd1ad635a83108d671acc18842cb85960c42160c2c1062108de11b8310847f08fc188424b8542092a15ec2bd06210b261648310871b0e3418842bf857e0c42161c2c306210b1e163831081eb03d418842bb85760c42157c2af06210ad615a831085670acc1884295852a0c42158c2b1062103b60768310846b08d4188424585420912123c2a1048d090e150824285ab0a8416a429785420a5a07fc2a101fd1aee35d83108d731ae4188423984720c42120c24106211b0615086c087330a841cc439185420e42168c2d1062103a6074831085270a4c18848eda03a0c4235ec6bd062123ae5e0805f1add03ce079831091cf5f242f848e38fc2237644c874486630cc45c048dba3e62a0a462d5830461195e34b860e8023004432b471b80221c6a126c0110499008e008802291830044bcf48bb802253ba323c0110c8d0cde0088336869b00441a640fd802203f2457c011152122960088a8e8f7b00443de437380220dca451c0112b55226e00892d08213004408440f1802203c244cc011254d021e0088086912b0044a07488f80224e2225ec0110979222e008941a91130044b8340ef802203ba43dc011278121e60089214812700440494673802219ca439c011289d1d66008875890e3004494048698022375a430c0111215215600892d2909f00448d0484d80222372425c01122ed183e008860e90933c1c3738f08908b154c0dd44df8022137a421c49f02ae125a420c14f264903e600880f8907f1e1c16244b18f4e12c4add483d85f6062241cd1c1047920b656c90a486770cec8a148259822017c59c4821882a19f2409d6c51aa2359426c8d7490231cdca1840ad815a2044184900a902341341878ffc8523204449c829090233ed47db82fd1f5d02b60568fc290170ce419d8b4a90135b8463c8a72858b0b141cc4805900a38dc73d83051cc120164028e351c85201617e830b1cd51fe6a6382f50ee11fde23787f88fe732fc65447f1857e09cc74b461f8056098430f430186021fc4884830722751fc6180830d05fe445a180cff51fb20c047f047ed86160c3c7f047eb84f2561a3f1c55b088e1214224433380220ccc6eb47bf800241b23d9c73707691e6e4ca805f12911e664c783108f2b17cca70478f8b0e53423bac011044a51ca3b7c7bf16bd1d7e77590cf04d642120d7c1910746158c3af418b8ad6062c1d18341267206ba3b6ca5718dd0b3e3a4917a834f05ec0d3423d859e3d2c18841eb83d64c22092c23d024910b61a585630b42176445e885d08591d9e19e94c28ebf23d49884755a77a394a040c0810ea71d34269874f97be2eea3a6cd5b00be2ec2040c4dd010213a402f8bae8e6313742748cc08e5316f4394471b844a523a388caf700422d7a37ac0eb08b2392a368cbfb18811a1e0108af68d0b057c2f18516895312a478b92331db902b60568fb68d070004803465d818a49748d2859c86430c5c19045778ad615a454e456d8ada15da126c0f30b7609322a3c66d0ffe600cb5c854c86db1394330836c87a3151c1e846578b26163432587588baf2e140108d148b532354a7295f925190ebe2b883ae8a8f24c43438d8f09ce36720d6c18f035914e637a85a88a53280414f4527811e57fa011d1a1242a008c1c082ef0fed13ae0c78f18887310e4bf944df8ec648541c144bf80420622256d329249a243a217c4e9176d109e26284c7081a195a1e8ca5514b50d762fb82f4803f007c009800b00360cda1adc4dd09ea28ba1acc72702ea0d64b20855f24890d66c0c8324866f5a3cafd43219c1e14da18cc71b2b710b862748fc12a125b5a169c4e90d4a5b5c459921b0ede1c0461c853685233fec17f8ffc850312fcaf9424d87c24a5463585090e2e0cda0edc015049905fe7d987a6823301b486140ad86163eba010c1db039e046409480ad032a00842e885d300be0a0406395a70f52) (ReplayFast.packedGroup 6 0x2041c482dc896b2fc49fc8fc2894f020459744799daa3adc1878f0088cb11bc402442f9596096a146c031051910b62e684b4851b02cc52f87d50fa247248ec8edb0bd20a32214d071208e0c2c80243bd891211e2178c06d06d605a417843a387463f2c85d830d21310e8e1d18ff306163f7a1d1c309061e44ca182d161215e0c1488a43978b265bfc1c34389871213d42788c20871328fc2778a4486470c8c6b284e114e50c8e27a84dd14e105160b695a902890b8e409805f05c508ee7048dfb060638420f5c2c300da000413d85f50cf20b0c0b6800105220da44aa41a7a1da44d41538f64810305b419c81a7010207ac60341a7810205b419c819100be01a451d8bc881031c241d1816d067206441e0885b251630fc2b981bf0bb608ec036816d290e15a405c805f00d22dbca4484e909ba020417183cf1745020603680b9034e017c3cd8069064628bc126808086470f3c5b3423b874606440b683390782214ca43856910b64a2c61f85730bb649c4406969b0206017c5d38b6f09d2137466191871771069e0d387a90731069e0b683390e1207ac0c883a300be0e64a438c3f078249c42b4857310b62f145d6928b25ea176c217893682e3017c555416d80da1dba09dc3b10f3e119207ccb7500be33a2032cd2500be2e3200cc0c70f4a03e4032801902760e240d3897700425f8c5108333223104ee07c813b07310066488891312764ebc1918553003256bc1cc4065818e1e8407c822100da019434b891300320c5c3a281e70c92222a032c0c70f4a03e4110839702da0e2411d919d077a1a2c09f81710dba194c32a806507ff051c8bc43bd8442031c3d2806d071208ec8ce97e301f2069c0108a2102a643c21c4c2d501f105b6110803d02b24672032c88f00ca17c207cc0c701e60abc1608389047e1e941108397111e03e40b6919c872f043c4e24389818e0b4416080f311aa0e2424d815f02961e9410143358afe2f02199c54b15360cf45bb432fb00e476a191d3af22f2157417a91c7024504ee3c380c70f4a05c409185bf00da02e42e88391128e073c09d9179275e0bd42a9877102930e5c14c413b92221fe409d8148834f031c0d387ab15ed069e06387a5034e0c8c09f80f9828e044c110919d298e01140a580f88647031c1108323008a2bdc160898e86471e948ce820d15ed069e06387a50f6e2bda0b8c45509fe532c06385bf0eae0c8c0e688a0827f18cc4cf40ebaa4a4432063c97b0f5e05c44bd80eb008a547c0208105001a16fc11088a3018e01b43c384bf0936127c266844d126e04fc0d38bbb175205545528b8107fe0d1c25396a91119069e25f8577117a21744dd81a7153a48045bc41a7897e22c445e888710ba56c436785d6827f27545cd8b9717260cbca889460818f0884075800d114605c44bd80450082041449b813f00be031c4098b051aee35446b286cf034e10a462d41a780be08ec41e8cf8827f25ec075893702e20114a8f8041020a0b8c09f89d517362e845cb8b9328c222c4443926720d504fe42c865b12f603ac0228041020a547c0b889370ade0b8c110800d114624e409f81a70e421abc458888724ce0cccad18335169a2eb42168ba6866b19845a88b5707fe1b3c9b8890129ba040c9d88b4886670cd454e41a7877a0414171833315562a8455186cf034d0ef65bc8661168d0cce1de8332827f01140208105126e0b8c4bb823b13962dfc551813f2401272e1719461117a21740d385d70d9e26ee550920116f9175e2eb92011555069ea3088b5255222cc33688b1110e16fc377869f093e2c4c226878d0e02524491281a72d1a2a720d3d5b108422a840d38b7c927325ec07580452a3e24dc42c8171177e2ea43308b5312ee08ec552833117020d1c7ee485992f603ac0228041020a547c0b889370ade0b8c006822112f616fc49b951f020a1bcc378869f02aa2c4c3c687010e42228c42c86cf16fa2a849308bb890b3175c5559261178915be17188df110e499c2b78b9b17922eec5d483ff20c515be474928b11be221ca308bc517722e9c36785d50ade56c2357c2e304764bc41998aa328c22a92199c2e30aee0b8c5dd8ba916a6055421442e3843e2eec26c8ba8843f13bc26e8ba482e325ec07580452a3e0104082803d001a002c00485bf04421424bb792d90ff626ec07c88a108961a7c319844d0cb619bc33d8445109609141fe8171043e2874171421f80be031c4ea8d25160a35dc28c8567043d0b8e49b89390786216442d88e525161bb4379815522d213745dc415597921b3c5dd40eb92f603ac284833305c61c840aa88f5013e47e20aac50905c61c8411081551ef218cc12342e3928e0b8c12143338a1216fc11085d10d7a03cc35786f511e2164422b888f06660af4476497b92f61ec2075c9cb044216fc07586bd01e6055458982bd0f1a0b44afc4939926e27545c38b9b17422e5c2d095128aef15dc2ee413f8aee5bba075c9cb0b7e08844e78155127204fc22c80eb093d04fe09f85bf111e275c24f849b0b32052c447815f03fd275e1c881cf2f9504fe2df813e82ab16fc0368721027f1e34998878f162604fc0aa80eb13a7223c0ff49cf9396088431986b10efe1de449882471132273c2cc845913ae17c4089834d13a5275e11089310c66091c358889905da238a4eacb99018e35b24e9c3b51149)))) (q (q (ReplayFast.packedGroup 6 0x59413e814f2f0e2c9a0b2c45d02ca054c1c580692f42085a0b2c45d05fe146c06f91db0b22153c2c1845f092e17940b294ff099e389a22fc45d02ae059622e82bf00820bfc0b288450a361e2c8d489c488bb0bfc0b2851b01be476c2c88583093e330c22e845f11d611b4bd0878b0bc6582435287af0d5511b62c1851b01be476c0b282ff0b22127c661845d04fa057405586852ba5119e13982da88bf037c28d91db05fe05942c88583093e330c22e851702be290c422878b2c12388c2368ddc88bb11746f68df108ce37ba17fc2ff14920e2e0b2851b2f4227b211dc27f05a9059611d816505ff01b416085511282117c3a2423b85fe0e2c0b282c10b2a154c27c823b2f960ecc7c58e1e89f305941e482c087170594160851b01be476c2c8858307161264c168a848717386c0b2838b05810bfe70d816505820bfc1e4c15307bd0bfe0b282c10c660bfc479851b01be476c2c8858309320e2e0af83de85ff059416082ff001606c40b2851b01be476c2ca8593070a2a143bf8f3285ff059416086330b2a164c2a785511262091c13f82730cb214741c283170e8905960b2851b01be476c17f838b062e2a121c5c5210a3e0bd40b242ff82ca147c290806d05e90bde4b782be82cb059473c82f70d1605b217bce8f02cb0bdc17f91e102ca09cc1c585910b06146c06f91db093e13e41e48de689f3478413980df0a4a281c0ac95d28793146c06f91db2f420f2474184f92cc90f2628d80df23b6017cbd08e8309f22a2a1c5c16d057a3ec415389e885ff0bfc20c838a85ff16442c1851b01be476c17b849f05fe0af46f382f70b22160c28d80df23b6127c17f82bd09f2160cbd085910a36037c8ed849f1d0611b419eca9f00be2bfa17fd7a10a36037c8ed838b00da05b44a082ff1ce237946e68e031cea11b4210817b16190bfe19e82ff0792378a17fc2ff065237fa1e4c51b01be476c7328dcb1cce11b42108b0c8717392473183291cd90bde15f80410a36037c8ed838b13fa253c17b438b85ee01a420c81eb2f4217aa17bc51b01be476c7368a851cc618dc3f883291c910b2603689470579037e06f851b27ee164428f85210aa6160c1c5806900da05b44a382c9107e198c24e843d07920e3417b81b9042e19e21e4c0df0a360e2c0368947059220fc4d986390a3e1544bda438b87921d0c1c549158c7225221c5c54f122a112406f86391292037c48a838a935b26bc469925a922b037c28d93f70a0e142421e8553037224521c5c51b27ee16442a7858307160afc24e43c981be0f2428d854f07163a3a1e4c0df0aa20f2492288f487931a7c06f8551057e26cc3a242cb80be2ed206fc3c90aa6037c0dc854f088a01b470d815f279d037e06f863712920f2403682351c36056416d40df81be0b2c2a789f1057e111c0a7982481bf0f24036854f01be1114223827f13591aae5e1805f1ae1037e52483c9059601b406f82350a361aac66189f31be227bc22e49f395ca379a355c6ab079127be0ae82da8d5701b454240df8b26160c3c680df150a146c6618bc30d563a3a06fc51b150a330c06f8de693db13e43c549e99bb637cc1838de28793153c1e48447088a250413f82bd135b386c0af82da879300f413e82490aa226b2165c9e9059614242c8854f0b060f2424f89ed1492111a4f6c27f10cd0f264f483c9059627a4284854f088e27ae13e886693d316442c182bf0582127a48ac2171c350b2e2c8854f0b06125c24c844508862454165478b9606017c55142b98a822b8a11dc23b0572229c0368e1a8477382470d816d07220e6411d8dfb06d20c3c0008e2f0f1638aa15cc2b9000238aa4f3cfd305463f224f2c4e909ea28b24f1c169063d27766298aaa8c3701a430d8b6c93b740c43b749d9898a131c20686da93af181c3b749d5a98e22ec04949cf8dd21b9c8ac49cba2420a9c7b0498f88421ab4016984486b7263c1ad84e1177527160009608937733743548cc4936345c449e888e931f0d6c518497ba096406c1328ecc92e709c489045258a4a57bc01e823c927f2f9c79148ef8ef225ca14bc93b03d224ec49f88ef052d25b62a08b7686bb090c122800d06b9134626892aa878b0e941e2885310b6499c945949724c525561d894ce9273168cbdb4087a4e62f8c0434889977e14d45e348058f362222306c60d1009138e2b484e2851b0a8c146487b8bea21ea493c2a314c123763cd88dc8ff30ec43fc491182522a32480c7d116c5228e01689b08adb063c2b64233807208ca367c2230d9d175e11285d69143089c37c860e85cf153c17341098aae0422446c06d210d221650b89368eab002c007800d0ea91526094854890b32eac02f8d54907b03044b6480f82ca3a3c1528e3a9013014c3ba41dba30a076c442480590e216aa3e8c05f17fe2dca3dbc6bd09351c26141814305b51b3e05d805d0be11abe43c83848d1739a417f8e068caf073c1c845d78c92195a1b7c3330f5212fa0a4c36f02910b9602982e481a3169406843bf80da175c1df868b2fb654921dfc4a70f062d8c0348af70e022b3c0b6880f02ee4964b4583be870f213c38d83868d170af40b685d7052119e670a8e1105fe37ea2ebc0690aff0b4410a4577996e249c5f244a780be129a054c41501510dfe20d80330c2e11a41bf456f8f221e9a2a5c01300c622ba1c4c0691012) (ReplayFast.packedGroup 6 0x416187870f121e0c0c1805f078e216c94585d90bba168c266929719864d645dc84dd11d505262538001071a05b40a687a9010606945c340838f52017c000838d0f0605b40418001071a017c0a4408383024bcc04141a592ae2e820c4c05f00020e3450e81891849019602f8001071a05b4034806517920e8419c92552651062602f816d24120f0c2b9857110a6216c933928b2dca14f43c991f7172105260368189097e05b41af8367126a3012041c06d00d22e646918d6d097e19e2000c0010f0e1dec3c4878301ba01b40d281490106034c1ef820906dd020e32b85d1072205b40348153304a085c433829b1252020c4b382852f424b94228429b82ca20f20a4c1a50ba20e443bd87890f060a6c0b2814885370da431641a580d2000410a815904261e0c06e92510e8900061c8829b00020594704400180020da43bd87890f0605b40a48e131bfa0c1c71840018002069214dc1a5054a1e1c1c8829b0f0608a425a816c85370da481641eb81364fd43a241a58f0e1e0c825907b02da0c347df417bae1215cc1d74155996200845b1414d829a071c220414d89562cd20a2c2611dfd03de42a87a681bb1d0c332806d028a05540a680f70f0e1ea414d838d06d203740ca84bf066607241b18e9b02a607aa06ec29b06c20da41c681670aba19ec03680690bf20bd414181bd042a054c0af81471d3a40e406e84c90fa2186c26b87f281ef05540a6816700da0bd433287430e82051433d8155029a0e541cc80690f6205ec20c86c906c20dac07b88050ab2154c0b6865b05a208541c48429096216742cf89370de223a494585db15ed05ee0ca82c4829b05540a2867b0e821d0c332806d00d205341ca957f0f620d8420c817b275e47c4b7f8560829b05540a287410e8619943c4877b034a05ec1c6814d0ba2158433d86710f360b14a1081b912ee104c04b82c902d207342f842c982da01a42ce8ec9095e0f441d142c585a207260b68069042e02b20d2c06907220d840bd9171275e0a0c0dc8df682f701a448c85f882ab1d0c332862c829b05b40368464828b03dc33287430e8205141ca87890ef61ea40d28937072205b403680690a6a26dc237829b029a174425f84390c9606e433e9357234e10dc1d1835b0ff61cc40e48bbf02aa05ec7f18347059105363328743028a0a6c036816d136e11bc1ca8535126e0e4407b80690bf206dc0dc82152a36053421c815b22521edc2e68a1507450a6e0b689b700da2faa0d2c16d00da19244db846f034a0a6c5f584ba853705b44db806d0c0a0bca0d2c16d05e226da0a2c14500d21d2c3d841458e821d0c332816d028a24a4a1841458f521d043a1866501ee01a43d281450d0e47fc0e7806d0732192417783970b9e5e343b882c502da202c17082c305b65f1472381a507fe531a0d2c129039e105436482c500da1e6c0b6806905ea048ca8e8407022e471c14d88a503920e1c23c83e902f6069419a8bbf19861db45e142ef8e360da439d42e1839e173c0b6806d05621dc41cb978d05b60b840a3811713550b8672394cf02be11ca0a2c0f723fe19243a186650cb61ea41cc82c30f3605b403482db05c21cec17781230a064a8c2fc83a31fce24dc04e85f10536245c1f2861f01020514658461f85ba13a4412414589d22e540a28c10870f11e47e78fc70c3e3f82170c7a50d921ea416283990f3601a4307868b0d2a0e1c2c48663126e129c57b8cb505c232aa345c06d05ea059c89485f889771b642e684bb0b391a1602f8069137d19e60b681c70cf230548b49191261919e60b695a92055199615e806d128118b64db816c81ef18b431480f70cee01b42fb816d0cca064c17a89b68ccb0b6c0dc8159036d03de314862d0bee03dc0b6806d125219e207bc16d01ee19dc19d40f78cca18a4313862d0bee05b434289b7072201b41b48cbb1d3604f407b82f48d0b01b433286290c5a17dc0b68069056226dc3428cbb071a1ec46fb87f88d0b18a431685f702da01b433cc2f3136d1996314862d0bf305b40348213015917ae27e85258f5a1b7a239d21d21d6432484c8f9d0bda44ba191c35b00be0c8a238c7630f6110661b0881081bb23e420c82a901b910667a88f7b054a3d7a1eec0c9236d0d8e0b6909d0f061fb489d414986c60da40a443cd81b616c498d869b07ae11c21aed0fd05463dd2180c02b0bf254c2164cb9d172a134c5cb429d9306017c46b427188e6136442c4267879a1dc2122c75d0539090e3bb8768806f44747b09123224200dc862421d84d23fda0d3c8f5093505ce13382711da5037684682a71ea1034e74d81a701a603745fe84191ec20a9c87340dd81a6037474d802d084205cc10e82a70d4642fc43590e704e61f3c036816d048a3f442f991f51f2a04ac0258a4102ee01ea10ecf5304e63d84036824514a2090a0b9c0d30f76037674d80dd054e43a416490e681bb3a6c7b18f590592272a069ce9b21de3d9c10e912102da10641648bfd2256108430b80dd22763ec412e82731fc24334026885f1046034c431817307b9037689082c92256185c0b6806d0e0203741ae830081bb108412e8273219a190433484211196234443187cd0d5a0374013451d842223da27cd1530cca4522236c71710e5117e3b7845d95a2588a181ce631c760c0c702438baaea017c50742ff80a617c20b2c0df08ba)) (q (ReplayFast.packedGroup 6 0xb6a162c001058a45248a990a91ee200bc1648f0b0256012c21083df2ee50b2601782c904ee0b6a183c02f05b50b2600090a922a63dc4018802f21b2552c411881707be4db2162c0012152454c30c8f710062448413682c51e163fb413680310612068c466977c858b000489090a9005e00fc21e95f103b74364ab480e586123fb2028c001044a3e947b880b10d9200bc8a6812d094a014478580e522a65f341bf9149007e4484136806321b209dc086c1db1499039600080511e163e947b8914d025a02c46e780e521b101460008fa5229a3dc409680b100a2454c000914d021a0974130958721b104360008fa500c61fac86c40518c3218fc373826f0846293a017c001067601448a983071f4a0b24785804b02520bbc0af914d066a3dc421197670f8e1f5c058810d00020b2478583071f4a0cd47b8833b00a2454c177815f229a108cbb387cf115200bc8548619047a128c25291591bd618f43344051800200bc85480511e160b1419cc26b22410b1600082c5060e0cd401780511e1618ac8a486111ee242a40188fa506720bc620e84692a525d9a028c001005e42a41838fa5066a3dc4058812902ba373c8a690d900a24564072cadf00c5014600083071f4a373c86c805102ba4534162862b0506452419a8f71005e42a401881290f2a128c23480b1021a1f643e982d501c90b160008335005e08f43f590d9058a097489082f122b22abc3d2835b86564502178c001060e3e9419a8f71016204a41ad42c580020b1400083071f4a1fac86c802f21520cd47b880b102520984178915906b7018c19c42f1800200bc85487eb21b2098419a8f71060e3e948ff84152ece1d0c3e4915b2b42205cadb41f980a22662017c001005e3fb2031c051133500be000833b06b609ccac3802f02ba555cbe68afa805f00041ad827323c2561c8a990f9066a3dc4017833b060e3e9405881291d223c2c177815f05aa45340fc842322b25d9caaa87c900c2018c3e9886301ca60d423182f122910d6e000833906be0b441ad435f800243641648f0b02520b5413f836522a50d6e368833b80020b14000833b22a60974ac390d904ca448219dc00112e50ce6590914c866b000458e430780022c8a182c05f17450bfe13d90f885e347749fb892523590b161628f0a85df000482b42e18002105421083f722910b2600082c582b2415a161d0a11622468a15ec0010aaa17347449801099d03462a880d0856f000471d8e831bf23a4c85e8e488563000482a42a580023b1214dc00111ed0a3e0cb8b190371099e000853a84b30004c13421f88ae210a102c6d508b5020e0418edf040a3b8c76a420584de254a05dc03b01760bfa0fec14f10cd07e65e79242818f084c06382168393155432988608357084c81841a58bfe17dc3ac88ec833708ec16041998cee18ea0c4c62f03071a4436041738dbe25e40b6ca8900be22120a6c2e90be105263c2898481bb4fdc9a491da81030c94036c00113ad01a62e681aa80cb38ac71486e31c5900060a4806d0002037403480810f621cdc0324081829a05b4040833a829b0b6c0a482bd05620b0c41f80dd029a057c0ae8f37209240847fe8ec304de1f94825414d8002052415882c300da020406e814d00d20e54109834f1e6e412481090470c2602cc374846b051d053641f80690426412a0a4c001073103462a7851f1381020e76f826d02e501b6041806900021ec41ca8399076245e439b80dd00da0ac4bf8877081071a1403480010f621cdc040806d01ba05240fa8199033603441ca839906664a740418737253a1d148239525097225a2041c06d022e048c04140d182921a1403480010f62020406e818303fa07e40fa8553030e1cdc036879b00d20e541cc80b9253a20fc0a68cdd0312045c09180d083131334518835b09da13cc4ea874d0eaa2ea20a6c937073220fc2e8879b02da01a427a814d08c2062450c8a591e3a28ca0c4c4cd022e46743aa821e829b01a40c48117029906261ad83cf13c9060e0a481fd03ea1a143cd80dd00d22e745cd883f099a13a426e84f514a6045c8ce88130eaa35620a4c06900021ec404083951bee4b0a068c39500da07d4041c2b10ff1020604186850101020e00080690f62037400083990e6e019416d8001010615e404040838102020c0e080010732017c06e816d00d216cc3d889370e6e019412c814912d613742ed88b111661ffca1381dd02fa05bc0c48bf70306315c4c4898701a2041c9f7418982da56a43404183810216cc2ed88b300d200043d885cf00be01b449b80dd0a362fdc12a8cab0b7616a4423815902be12a20a6c79b00d20b8c1268730829305b4ad485b3038220fc02f91ed195e32a42ea88b30ffe2fdc0ee8cab019e25d2041c91d01032d8c0408b2f00d22bdc9788083000206545b1816d02920534513818310b64a2cba4951703122edc4158bac83135c3c5b8418387820e945b9414d8ba200041ca806d00d202e439b83b110761e9c8d689b50982099a0a4cb63067205b2041cb6302da2dac19c8dde80cb0efc3a2400181062d8c3d48001144e06240324001829205340ca805f00020b0c15e838d0f0e1e0c0b68209126e0adc3d48a1d076a159410282f10296045c1828b110e6105360348af70f0600040a68ddf00be0af40b68347068a07241688a94829b017c036833300be) (q (ReplayFast.packedGroup 6 0x5ea438889370dbe0c8c02489ad1fe102d600086bd047a03cc03f87af042d01fe00089da808300043cc87010d7a08f407980410a6a01fc108903112da0ae42a08a6517f2499467b407f80021e6402086bd047a1e6c460875d2fea03cc16d942d00c70eec3d5954080af1ba40014049800242940008bec808300040e780ea807700041cd837d1f1500e630c8263246100d6a8d9807210500c63438a20805f0a7c42a929c800f00047aa82a72181000e0018334800b00c49b640038002000c7d2800521b2415c05e8038800700040038f71000a4364017812b1e16000c13e82da800700040019159047a448419591410652444c1b89204800f0004177800322b2299c87c800521b20c2415f90a9000e448401d9141017a00d47d2403b80020cac890403581ca179a003c00115bd0016000800322b200bcaab8f0b0612001423380071f4a04ac7b890570002000c8ac95571e1600bc23380071f4a012c854971f22a6186416d825d006a085c0cf8301082a10845e88516806b13343624007800219544638a3904790016000800322b2555c785914d025e07847d24003805e001401a800304e6219a001c00121b200d40178867000201040248f0b00764534003800504fe454c8b5842300ae3e9420180630bd2000c1ce4057800200ec8a680491e16001413f91530846010402b8e331ee1015e0008035000a01040248f0b0076453413f916b22a6228c8a480450201010600080491e1600d401d914d000a04c40978f711f4a010408040518346076a024c035000a00bc4f54035800200ec8a68005005e3a3c74880491ee2014401a81311e16415c13e803d017a582c8909141036637a419590d8806b000400280351e16001c017827d149500d6000805721b2000400282af006a43e202bc007000a00bc1398a4a80a300040248f710076453400380050d9200bc7d280b1094a04b40fc90d900a23c2c025977f055e43e2028c221007a09d40864049857e001201dc00500760c24157403b8002001c002830704fa09fc13991211e16454c86c8a81009a556441388290f9a22a401d80492292185c2108668809300040038005008a18e4170841f1fd900ee000800521f20c1c13e8f0b04e643640039559104e1f3401a827f15020bbc017846309f2121c7b8803b017a3e94095810b1c82078c0cf851c8077000401cc35b224100d60008007000a0afc1ba80b31ee10016002800784ba0c1a002c039000e0c2400240078002191431f8006800b000401c800500fe454a002c001007200ec11e80c5006a3c2c00290a9005e3a3c74886190e46205440f91f3115219a420a84212292014428b848308ee012402b859d0a5256bc2384057800207c482b40498002031401787c12cbe0124aa190d880a3015c002403b800200d47858005007242a418480510566205440f90f91152236c86c923b22a6186431f803b0cd1015e26686cc8077000401784212fce452201ac00100721c248a9802f07be000485486190072448405a802f045a205416d827721b2236c195857b21f10016000803921524484002826d04be001e8a9923b21b100160009121000a00d400080071e1600e40a890d9065615ea01ac001000a42a47f680350072001c7859121016a014c8a686c9005e454cbe686190c7e5df43b7881b103e0c943f788a90cce105420d9149007e18d41fc93cd0eea148c0cf81630309001600090a91fda00d43cd8039000e3c2c89080b5229a1b24017823d007602ec0b1800522a65f3430c863f2efa1dbc40d881f064a1fbc4548667082a106c9e19149033e18d41fc8523030900160178005050620544338056800b00048ec91f3007200bc87c923b050643644338004816b000407290a880af000489080b52151001e00080392152001c02b807fa476436403f9120816b0394115407f800200e41958b1e80af00048a686c922a65f3430c8990800f00048a680071ee204c419a40078002453407d80b51d2200e4747890b0d9200bc062893b000e073c32e923b21b201348548261005638348a48625083a448402b807f0f92205c195823122820bec484899c816b0004854803924764364130802b21f202d40edd559104e1f34344804d00fe01e426d84f30da503ee00090a90056453436491532f9a186431f826f0846199c46588172efa039489040b5a242015e00081a31fd901460008723045e454c07d9148807300040288fa5215200bc05a8f0b0076076c15990f9248620bc8e487b903fa453416290d900ae57c48a9843d224218648a4826d00723b6a162c00115be552a0fec001016a3c2c02881db056643e47d29243106622ac3e182c922a5076e00086c9016a3c2c0288fa503fa076c12e827705064534be690d9080619fc34482fe83b7000405a8f0b00a23e9485482d703fa452412e8277224200e431281da816b00040288fa5215200bc01580b510ce609412e846306720b1416b91532292186431f84212f821ab2162c001058a3fb219cc0011f4a1b24017914d2dba04bc2528a7100be28ba05ac001056643e405a9243105e20c48e487dd0e46454c19c822f229203ec8a6833b894a298a19cc00106710c2601783de858b000412e827901f6448486c9149061242da028c0011f4a42a47b8823d00a20b14785812b066b00bc51342c5858a0b26017828305b50b1601782c504ba) (ReplayFast.packedGroup 6 0x4fc3bf82d6827f0a8c1379781103a1f34bb382ff02960f7a093c3fb024e0b5411880fd0c62123c24986fd027e461c22481510b9e05ca224c493044a1a440c18b5d117e11243bf93070aae4912118c48f0c62124c07e8a2710ce15c4ab18151106e08943488448824f049c2c785950c620fec247849304621ac414c822a846303f43188127126e060c4cf84f90cd21b9c32581d18cf60b5209fc9372a5a051c11591b1133e5b1c34a82d4824f18c41fd83e508fa03f4110824704fe1f8c257813f03065b1c0e880c3248a149c72989b9024d07460e883de83a704bc095836883a309cc110816103a246540f781cb0c8d0746094827f04e6088420a81d31ca6074411841d3882a09cc13f812903a608c61d98f8b06fe08c423c8e33094512be13f87e30efe4912249c5930b1a12ba0a8c6fd02a220da224c54f0a3e19cc22443fb81fa18c4479982b0d86548c9fb868f09f250bc49b87af0ea503f6318849307f660ac4b8892f12461e143ac80fd14ba25fc3ba85cb0579111e22383ac8ea71cc43a947878e8609123c1c5bf086d0b2e1658982853b1ebc14e44af8b3623ba239c4af08e610841c24439871a10e421084aa8ef7142c3d7982a848b16fc12284368a77055c1ef82be88df0a94158842108bd0c0e23588a309610a5e14b853a82cb059423783028c8347ec3d84263809a190413194c88eeb24dc0a9814f054a1b443bd800302ae061437482b113e21dd23bdc9e10eeb039413580ba8837061422f841b05611dc65f188e68313053c0a1815d02b20b440f08267030a24ec0fc84270e6e1ea40c440dd8d8e03723b6c4490759023e04783ac8ed30b0424d47558a4222ba3a5c40707591aae26684e50d551cee609805f16751ca639b86d50dae21c41a64723984e32aa388c14f04791c2610585e4879b139c1e6470585d6184a10ed50304de087237ec94701be0f2c41b40df8a36037c8ed40ef8be221e4077829301991b6604e83ac8da71bdc37e831e8d9b19f4362c44b07591b0605083ac8d5f4d241d646ad88aa1aaea1783ac836b06d464b46458d4a000a1d6cb6519510b3e9ef83ad059d02fe06080bf01be19120ebc1790ffa075a1e6c17907990bd60c982f48d37054c0c2410d82be043234ac4f90cd207e4373867b0c9506260c4950b03051a2e0b191e72db91a260c981b8860b5ad427484ef06091a1e6f5823c8d0b17d4bc7421b935220da0d2c221027e1b7c81c821b1095000600081a48cfb00045694173800205ca0d5c001035500de00080368cf30004577466b800224fa334c00112f10c0e00083028ccf00044f3466580021c1232ec00116510d76000835c8caf000455d464b80022f52322c001101d18fe0008ac68c7b00044e7462d8002277a30fc001157d186e0008ab68c270004357461180022c5a303c001128917e600088ec8543000415045f780022b3226fc00109bd17a60008ab88bbb000442445d98002487a2d4c001105915ee0008b2a8af300043944573800219aa011c0010045007e000801e866f000419b457180022c522b2c0011635156600093308a8300048e9453d8002463229dc00112c9029600080a486a300041a84533800260ca291c0012fc51476000968e8a2f0004ac7445d8002117227cc0012815136e00090f089af00047f544cf80023d5225fc00120fd12ee0008e3c896b000472444b180023dba257c0011d1912ae0008e8a894f000474a44a3800244fa23cc00121a111ce0008e8488d700047b5446780023e7a232c0012235118600090f288bf0004828445b8002451a220c00121a510e60008e82886f00043c6442980023e8220fc001229d10660008f0c882700048aa440380023dca1ffc00120b10fa60008fc887a3000471d43c7800242aa1e1c00121110f0600090a2847b000411e43bf80023b5a1dac0011e590ebe0008fd287430004888439d8002443a1ccc0011d110e5e0008e86872b0004827439180023fa21c6c0011ba10e260008e6c870f000470e43858002374a1c1c00107050e06000838086ff0004781437d80023c221bac00122ad0dbe000911e86d7000486a436980023db21b3c0011d4d0d960008f3886c70004852436180023c1a1afc0011f250d6e00090128673000488e433580023e8a191c0011f1d0c460008f22861300041c2430780020df2180c00121e90bfe0008f9685df000481142e380024302170c0011eb50b5e00090fc859300047cd42c580023e1a15cc0011ec10a9e0008ef484db000488c42618d4e000a118c0011ed108b60008e7e8457170c02041fd8002452a0fcc2e3126d0786109810c82c71154b7a4041926e1ebc0008041047a1dfc4eb404180021dbc02087770c0d010600081e10082058c0ab8ab70f5216fc0528057157d07863b780010efe181a0c2c00120a5058e1ef804082a300045eb410d80022f4a085c0012f990406000860681f3000422f40418b86000402086bd047a040407987af0f52085449b80fb0a82299407c8bf919fe369c67c4101800201043d7871108ba5da430340fb800240c2075d131226e1ba489c404186220102072c0011ffd02ee0009040816b1eac36f40638002386a030c4110ac2018432c40418002276c00086bd047a01040e8875d0706018c00080b50b7e1af411e804103a21d7429080f32ac6167423f853309164b943cc87012fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x193432484c88057017c5494029909e0ea2013c5a12725001e0038027005627c4014402b804e00b4533802b00f60f2414d407b8c4e01f2016c027005a0f7c0a983fe805b00b41ef802702a60a92016c027000e00b41ef815308be009c09e8153058a061420e84a5075a4614025c96b16d100b620b80268057001c0138029882e1b32013c007005600b45048027005203fc09f83c1064605240a886cd09f2189c03e866908d21074058804b0256129419d87db0fb21f7c43287cb0fa622441ed83d900f6038c27b8621023d054609f802d029200a401580ff064604ac0a88a26829300a401580ff005a04fc191812b144e0f4425d80270d3e0a1c155883511c2074426689370ef61bcc32d81d3029260aa0e8c0270d2200b409f83d10976001c366814912b904fe16a83df03a2009c003813f0d9a057caa9877b03a660ac3c28063130904fe0e8802707be06c449d88bf027e1a4407f802d000e257414482790f0a247c0828921156a057c3bf81db070e4c1a0edc2b707120c2c25341d38d22001c2448509075a11cc21c8985052e1ec20e8c13f005200ac07f802d0cd604ac51382a3000e11843128a0905e213e40a8c15f0a6503fe013952d005200b41ef81470a6500a601480bf82520f7a03ec8f30456267a014ca2701fe00ac003846b0d9a0da420e81d10759009e0158007005a282400180bf02a21b342f48545083a21ac3e7802703a600a431f804b027e01f20e9d23b05aa0f7c267825d0252013403e40278006151443587cf083a0aa409881d30c7e48ec16a84bf04ba009a0e9c61d027e0bc20a8c02d024f076c1ef40ff82be0d9205fc46b05520f02016c0bf000e03fc1ef802d0d9a184413f86d0805b133411481270d3e03fc156883511c200ac05f84cf009a001c235802d0252052c188819b09620c0c210826900fa1f1c8f9954b0ddd03fe01580bf024e03fc0cd80070d9a0f7c094814b08ce0cd4881835e81ff00ac05f80070256289c0a886cd02be03fc1ad812b1c660ac207fca27000e03fc36641518336049e01580bf000e08ec00186cd024e03fc1ef4127824e11ac220845b07be04a4719412787be04a40a581270d4621ac3e78151066a0d7c134802682a31a8c43587cf2ece04fe12e82d4824f12c43dd84ce81ff057c23740d382be0a6a05fc27305a900ae1ef80bf0c5a19e4003802b03361b3205fc0bf0d2203fc069895c81ff02fc00386cd070a0e341ef81b1117e1dec069982b0f6212249d540d3870a0e340a440bf87be0d9c0018007017e00ac36640bf855208ec1df402b82be0a92014c12f02620c4200cc36103a610a2003c3df005624dc003804302ae054c00c86c701ba00a4315895908fe135200cc00702a6055c0158937003227c40858a6705350066003877502ae010c0158003126e1aa43538019059600a431587430cf64a641fc40298006042c533861b0dd2187a00cc0070eea04f40ab89370056000c01480190f0202fc37a822b121e1d0c08540bf808600ac07f9377057a02fa014c5970eae1d6c48f89d90456186c39889ba8033010c49b8783086e03fc2de950712b20fd42f985f502164a8c36e40078056001c00c802900f224dc00187a9024e1e0c21b89bb0b0a16f406985410dc604fc150800b12fa541a069c95914fa467c00585e908660a84261873080f323d4022863904fe541c01dc4370eb62372014c7af003300ac00189370d4e1aa41658007003200a40ed823d000617a437486e50a8204fc3158649054237ac00592a3197100a647a827f00a100660158003126e1a9c35482cb0b9616dc850850b093a2c442c8893b047a197447a827f04e2042c91a9368800f00ac00189370c6a001c11e803b027e1a5c16a80190df222842eb8655050900660158007047a000c49b80190d4e1aa4165803b027e0a84064891303b600a201dc6e30e861502003c02b000624dc35386a900320b2c4a388f504fe0c5c00380790076042a03cc90f0192244c4a3802900771424197402991e2262c3d28380800f23d412e8947062e09fc13980450056000c49b86a70d520064165812901a619e429e8007034600a40268079300e1f3ca098329115214241ce877d0741006631a8937005605444a388f5008a09fc18b872d2a0e504c90185092cd2198c085979d1276006401d84da82a31ddc3d4815083b7057c1334151805624dc3d7823d00061e0405285410bee1b8c36882852e4204fe20182a9078d049e48f823c8057049c01587850efe4a5a086c10d09f103f6110816101ba22540fc4051a4be1ec2015c12730560fb42428631133e04fc07e802b0c5a1064123827f0bba24da015c12730560f841d683ed091e12143189223131a04fc07e815115d20144014802b07d105460a898070495054627c84230c9504fe09386312a460f8423e848503061e14a96851b130a172c2e78985084e07e41cc412781fa18c409391db07f20fcc0058025090a123c23e81b100a30eb427c822b0c5a108c4a8899f0c961a1433487970cca09740288151027e068c33383b482a30b8c15184ce827f076c17083af0262093c311874305ad01461f483c300a212fa093c0fd0c62049c242843b2d664fdc012813f07be057c072413fb056548c316864b082a1864137813f076a0f7c094814b0cd61dfc025835d061e231209fc64b0c5a60ac20a86670546) (ReplayFast.packedGroup 6 0x147426f41a1808e068212fc04712c1032601080c882cb0bec0b24079808601e2102c7610409000602380008307011c0c14259808e1eda127c0470c0d0936023899e849708c47254247808e1e62122c047305508ee02385f88467011c4c64231808e1af2053c415014d08a620a8514843f10541f9421b882a0fe2107c443075907e622283ac83df13ec1d641eb88760eb20f2c43d075907861f083ac83bb0f941d641db8a120eb20e9c5030759025604a83ac83a310d41d641b188660eb20d3c4310759027e04f83ac834b0f8c1d641918cde0eb20c4c675075905f621f83ac811302241d6408d811a0eb20bdc40b075905d620483ac82e31e6c307402b80562aca0b7cb0100be2a820b5cd6100be2eda0a9c17116150546499805f125905264cb805f129504ee2e7813a820f472411940d7800608f4371827f06f9032606b805f17ca03242bb8cb7008e1c7c0bd89370f3213a439140c980be1dbc3b38acf0322169c3d4873701aa24dc1698cab019250c41cd944b101a20ac45885d5075903262e7805f0f52035449b82d3195616ec3b1851b260e0fac083800707be03244cf890f0e21041e02f87a901aa0b4c65581c1132a052445888b3101a1ffc08381e48293169c90c85d5144e09341d6410780be32ac1f581c1132e264c4ca85a7284e07740be816f020e4a64236804a81af035c077d2cb01a9035e0a4816b00be174c3b5857707962f940c889950a360d647ed980701ae5fdc39b893702ea250c39182150b0a0a3c2748ebd01dd052602f85d30ed615dc18c876317ca2654567821326160e6c0a486d10e4e1cdc8fd834d2a1605444cf86970535054602f8be50ed615dc3b1831902921b44567930b07362fa44ca88110e520b441c5414980be2b3c92c88b5255222cc43f930b073626542d3856d075a20ac391872723f60f9c29b893710e60f5435284d1009505162a79620826319ec1d6412f875a143451341278ebe049c7708265213d049e12f81448137026c513410d84321a1a055c507075902860508ea9025a3ac2050c12f02623c9204ecfa71eee04ac7874039a9a600e2036d3f70e3e4fdc02286392a0e4a5a024c049072100ee01f803b0c6a14d4901403b807601b404e80a105b501b697993a0807700fc01d80ab0a6a480c31a806c820b02b43b740ab821a00ec01f8047079604141fb9377274215e42ac851b0b7a1d7405582d1300a2f84294823c815700fc1fb85f5155a02ac14f8710820b00ec01f810524061cac1924105821a420c29884810eb60412086c9a7008e1ae43599083020900ee84180470c724fdc01d86b3020b1c7c46e403b807e18e4a8393f721061c7c01d40fd8ef223c2060c1ef0181034e75d84212005032604d898080fb1214b594079890e480a023c3df008e01f403c80c903a21972064c04700fa034a023c07d008e03241154047808e03265248006818307c40f9884c808f01f402380790f5e03040648a5d0d35032603c804700fa1ebc08680c1b04a144c27c40878aa61c5203ec07907be0544093891f00fa001c348952d05aa0f7c112815d02b209f404f809b0bca06242e889a5010d01f616a83df00f2001c0ae827d0bd1011e1ef804702ba001a023c3df008e247c093807d0286001a03ec93b0b9a109c26284c70daa153c14c4047808e0f7c0ab815300f20612023c3df05aa01e4023827f0219011e1ef82d500fa13fc281814b02ba057c28280c1047a248c3bf81eb0f520784a8e80c9008e14d4b2140c9911e4e12060c3df00fa057c0a584ff04b2088449789710c6623cc30797770ab653ea03ec2d500f213e413e800680f30f7c03c81db075a24dc272872280f3133403e86f5018201e448780c90292150431e89368193133403e86f500f209140ed812701fa126c10f827a80f30304266807d03b60eb411580c904fa04140a9868303b603f403c410584560eb4093867d11e203f421b40c9845623d442086cc8183133403e86f50f0e08ac13f89f1034d01f63d780c10d6e076c2668127020a07e42e681a50192058cb6e859515d229ac03e41a5aa5a066c11540c18d6e049c24980c0820b049c35b849281831dfc06040fda3b61cb44a340c99d921154b7e40c18182032400340f189b2012a064c1db099a053c06487af03f103262e6821b0209030609385950b1e030452489850455030606080c9036208aa064c0c10b32076c26681270192054c45389e301e214fc95781f881931ac406085990b1e165435b81d303b61334093892123b6251c02288f504e6278c07880fd2d6e051c0fc8b5b0f56069419086ff00c2183a060c58f0b2a049c0ed84cd0182032445c84b30455076e1ef82d5013e001a0e9c221044a08aa09fcb9709ba2e6a093c5850b7e16e409384cd03a624dc3a9813f2b96101c0a1980105a9074e2de85bf03a64fdc09384cd0b72289c0ed83ad10ce09f413f844a83b713c4273874c83a71e04040413f875a0c14272874c824f04fc06781d30f0a049c0e9800702ba27aa0e9c785027e033c2f4800704fa0b5209fc5bf027e0524c1241d182a61efa0a4c14f000d04fe1ef8149126e16f42df86a9198616f42df87850f0204fc4ff93f704cd05460a98157030905260a4878502be3dea0a4c7851e8504fe0af8368823f14041d640ff841e289a071c5e306c101ee307884f0e09008e28e8022805b)) (q (ReplayFast.packedGroup 6 0x264c0c780ef196e1ccc38785c70ace05e406d85ad0a321a943a493430e061c1c027857d038607140eb840524ce227c44093bf0c864aa4365806f073d013e3a485c70ace16b428c98030a8e1ff43fa890d10ee21b41cf804f277d03be3d6802081b3021407780d900be2b3c65783cd1955036606c8701248e008206cc0ef010a0364071cdc50041036646180e2810b056c06a8085004203642d980ef1b8a038e02f8acf195e05e402f8acf195e01cc27540d9926e02140bb80ef0e02036427985ef00421b4415e80e281b3001c1e382bc810b00840d181a90156056c06a80ef00be1eb4340808507aa07740d280d9030205e42b3854d1126227493387c50f3632dc39981ad27f64efc368839b100a046454488bb05ad036601087ad00be03643fe880124ce225c2a683ab02a503660da81c700be0762042c93701de056c06a80210f5a068c0d48681010a146402f8189036a58bc0e380d903b3233c56740d9804216dc05585b30ffa201c48387730d3e4cf424b804b089a17142c0408580be001c06c806703b21d240428b0a83b3017c7f78179159d06260e7802101560bfc2db81890d6a1aec137817083131e3c24b851708ae222c0c4830a8353078498041a38346017c19341a38e020084055805f0a321eb43a1818102f214b42b38893113a1f1465b818f0e66171c0d4889f00ce0cd20d0c0a30ed90606077891a82ef00843d7893701de00842db835d20fa13f406a802100be2b3c02587ad00be0d5c65b40ef8042017c10580ef20fa02acb27804b02b603543d68cb70f6a05b43998749020626f20adc7af004103be010870f00be32ac06d893709da16c40ca8021041603bc025844f080a21f444193e5120632dcaa492b5036903be3cd81950042082ca2682b72ce650b4bed85f081c701d407140c982621d12008c721008e08ec192875b0482004446e40638b0a165c21b4027832e0c3a010c05f196205545f280ef1956008465780c9036a4c9c65b80270f520352013c0c9036a0a042b481e12075008602f8cb102aa2f940778cab0342019c0108acf03021dac2bb8937004e08540ad82ab09de05da013c1c1004e1dbc8b488b1101a4fac0da93650ec6018c1cd83cb0e6e0a3c05d873d06560d6a0c0c05f196205545f280d50ac6017c1664027a2d222cc3ff85a703024bac0ec80d5019e009a0d0c32d00be32c42b18cb51de21dbc003802100be2b3c0aa8cb122d222c44068be503460684368432d80be32c40aa856317ca0b36ae182cc81df017c65880ef05a713a449b40ef80be05545f28cb10b4e176c458880d01de32bc06493eb036903be02f815517ca070465885a70bb622cc3ff966f01de1b443368021159e0b4c3b782350a721b040d142d383020cb497382ab0ac6169c0c0832d11a614ac098870107aa1d142ad8446834715fc0de40ef80be32c42d385db01de019c49b805f196205545f28021159e068c65782d3047f14d406a41a391661ffc0e0966f11622034986876f03430f2c2b1825d0382017c0dc97a10d12065cae193eb26ca095465b81b5073615cc3b1823f066d03be02f8cb10b4e176c45e87e90e1603bc0c2817782b20d82077c93700be32c42d381550bb622cc4588be501de32bc06481b517ee566416680d481df017c65885a70bb622d499785632116017c0108acf0556057c152402195ee05dc368805f00422f941a4876f24b222cc3ff856b2d7e32bc49b80ef019206d402f8453050232aa0bbcaf7033e0084109925911661ffc2b5802100be2f94a1c96bf02ee32bc3b780c9036a068405d8cb5034657cc1528701078f09f419242f1899a13cc17880a189c2012a04ec0a101390f0e10883c1a7fa1db21dfcfa7215e43fc2f390da876b05d43b642bb8c66060c15d43af890a29fa1d6c64910410e8614182b687332084326864926e50e4627a8af6871741f43d8438982f62c643b643858c6a086c393876e81532c64054435186a20e0618381b486fb1d2c0e981f885ff064417f4367868e1a821afc631049900ee107803b0ed90d7605585e485af115416b4359848a000a1a6cb190ac2029c0e8433b8e96074c264433587fa1db2198c6c90d590c36186846481ff03fc197c2a920f90c8e02380f304950c8608787708633043c2f843118c6a086a187c17b0ac10c2e12081a50c75009e46980270e020f541274305813606ea181c5d907290bfe0ba820e85e31d2c26442e3825e1792170c74b0ed90b6e0ba879085af1d2c26241298252608a053c129014d0b460948b24845304a411440a38252028a165c1290a2504860948120857b04a44d042158252085215bc12905b5085e0948216842304a410842ad8252219a0b0c161144d076e0ed8a2683a7074c5134095812a289a04fc09f144d02260448a2685571b6451340f381e6289a154c50b144d0a8e27f8a2685371414513415f82be289a0a5c14b144d055e0ab8a26828f051c513415982b2289a0adc15b144d05760ae8a26829f053c513420d841a289a14cc2d1144d044e0898a26822b04545134117822e289a087c10f144d03a60748a268413082451341118222289a0a0c141144d050e0a18a26805f089401742978aaa232210ec06704390a263cd88e284f7214419840278ac6009a018c0311f15090e37b824284e308944d8413d827a585a137c7350c1909a6304887a84cf) (q (ReplayFast.packedGroup 6 0x5360a580f3028204240228221029a05d415783830c260ba418c83ba82eb044c15783a8829b0154084823502ea017415783cb01be20dc36889370706051c0a641758796037c0848837046a1b4402a8937055e0e0c0a38253029b25ec0c286e50bb101560a1810901e605740ba80450c72088402a886f00b3184cb75814c80ab0f2c06f80450c720884044805500b2086c2dd89c90b3905d6079814185822c42084c2350796011431c80df0442161c3a3859b0ec6213c11b81e102ea068407981db11e20aec12186af01fe08343688109032215843b68389030e019c0a096eb235617c41748307073608ec123833f0c16054c0d185672659091e65b8be5159e32bc2b3959506865bc211dc93700422a241a5932d23aa159c0d141a1847618e4110884f046e05d42cd8587046a0f2c02280df04861abc08481910712158406c81a084871d74238424189ea13843a7423b846e1d743b180ab0f6108de31c80450457601c10d420f858223c20eec2d10261076613f82b683af00740904021804227720e4c0210519071e0108926838b008419941c3804224420e0c021148d06ce0108a20835b008450e40e78042039a0d4c021152d069e0108aa4834700845e2418f80422daa0c0c021165d05e6098828482b746243d8413f84720ada051c5ff0be6000409f872f0b761ce40518671270624dc3cd8177053205e49a080ed030222bc0c7815b03c2083a0adc4f302b5063e2fe85f30b9a058c4e3818980b604720c0c653021505e60518001126e05dc14c85ff0be604fc39785bb0ce24e0c3cd8b110936127459883ed03c21164279815b0392042a0adc0210e721e6c4579551122210a209fc0a30bfe17f43cd87e12e0902a63aa85f08147008449b815b093623544b686d1014602a4027866102ea1db415b8159015902a605187390da200040ad849b11aa17fc2f9879b27061cbc2dd83ed03c212742c5845904aa020c58c80a7015217c40ac97da81470084326873912da056c24d88d50bfe17cc000813f093a162c080872f235a028c22e413f8bfe17cc00085bb027d056e49b800102b605de13080d482b70adc079413f8e5e040208cc2150309021627980488083011c042403d9f5a3ea43718faa800300f43d78937008e1dac0208001053200844b68217030a13d45cd8889154a09ec38940eb89e6029610b81848003008449b804100021c7429a896d007a1ebc3d485bf0462011c3cd942101d6165c22b80a510d2046409f804909e60a6209fc047046e086c15f825882331b041da40eb8a6a16fc11880470496125c07a88c10436064c030c6c103710006010896d008e1e6c000824704761d6c3f08839051208e44db404180421b444b6803d0f5e1ea449b85bf0462010412c80fd26b2235405286df009204fc1a2816d01d5010601e82310082589446a878f0475010602382b3008100f6023803d055e018407c40ef91b2085201ec5bf0462011c115803d02b604640318a8701de08e410d82bf049d05a60108b6281df16fc118822b0232018c0774119807a08ac2df82310232589446a849f0da2115449b86610f521d0c0b686df08250466115863702b600f40238237043604642df82310f5e08a422a82f7093d056e115871f04763e343ad81498c72235413f88dc8233011c14c403d845608c4023879b007a000411d80630eb6046411c88e2823316fc118822b01df2a1c023824911aa0afc401403d8eee07bc118879b0f5200f443486df2e4d00f63a1822b02ea03bc022803d088d03be0ba87430e7e1ea40f7822b2bf209cc36f865881c705d47d9406181c61ddc08c81db0f5e01840a480ef2dfe122a030c0e3014608c42df8061093e115c2c5859101c604643cd815b02ea21a20adc73f0ac1028e0b3952480c301840718777023207bc0ee8477034e1cfcb7f80210f52011c37c8041115a16fc3cd88af01465da41b890b1120205b474c40a38b3a0de4839406181c6056c030814902ed01860ad816901c618dc08c81ef03b61be43cd858b08ee115c30781750f521cfc3a186df0ac2111c32c806105ea00f413a80a282ef05a407186370eee046437c85bf0462011c3cd8a87093e1674afc81a703d6155c13982af21625c9c4e041698b7e08c42c880df093d056e17b80e28233038c08c814982d2549208cc0e302321d743ad875704850466b7f80e30e861ea43d78ec90452011c0af82990dbe05b436880db20e903be2e88215070d038e3cd8001048e0bca06dc661126d013e26b83748043013c1c9802081b315740d9876c81331f9c472813326961bca042c2b3057e08aa037c0990251017e22a93590d76126401f821a809f03bc010870f00be013c5f281c1254a32da027c021009e083406d907d00be32ac49b804f00de036c042802105321b4406c85b901c5036606c8021041a017c38482e306da2b3a06dc06f009e0084154812f053624dc010805f1956036c3d580e38c8a035206dc04b126e008402f8cb711fa1c3a037c021009e017c03782a9025e0a6c49b87ad0f5e012c06a8cab11fa32da037c02100de1c3a06cc021041a1b1c340406f809e01bc01087ad01b2012c3b5960d126e017c655821902da134c20f40d9841a17942c28117098a15744d1408580de008414e835880df0084106832e809f013c0718680809f021439180d9126e008402f81810292) (ReplayFast.packedGroup 6 0x1dbc027862b255a1d0c94c821a821f0334192404f85f6013c8e6845c8027002c06e8013006e00441688229090e11dc11e8293018a0adc0878113025203ec446876e82270044b0f8284821f18ac10d80fb300e1dba07fc21d054903f612b808281bf24dc14c815d0da2198412a950281bb18c41d740d98c6a0c4453f872d000100de3d78037126d0336393831080df014c090403782d2035426683d5006e0aa414c86d10cc21c8c3528c372c79015e00186a50e4500de2f1802b006e00fc53d8a7f0b6a18d494b403781aa00ac01b80030d4a31cc3d6816a806f15ec3188a7f0012002c0218565294246cc0d4402b89fa1eb436f816d0bc60ffa008c639008a004446a802b019a015c01b8a7f090a121c15482af04fa01bc06bc073035101be49b80d70bd6106201bc057099a033400880370ede00ac055811f27ee1eb449b80d500de0b0400186a506ce0cf2037ccb719561d946564057819a015c923805701b2033401580450f5a1d0c39f893701ba13cc0d4807300de46f206ec057019a037401580d90422178431c80450b96004401b88d501be08840f08389018247ac07e827d0ed903f649b874b052e042a02bc0cd01ba00ac06c82110bc218e402285cb002200dc46a80df04424fdc10d813100ae1cfc799971307124dac37b80c1260a17c202bc0450022235431c821b026203349fb80dd0bc2237430286b500ad0366008829911a90336008802b019a004446a802b042e0a62066c1c501750326158853b05320b042b28003080201de37183fe80ab084c0c2402b802201dc02a802b0192057a015c02b0379032646a8215032a031e13e81b8811b08542e880c10b390156046801111aa015436081310192156c3b6405580220154160808d0c72011410d85bb018e181402b40c780220522046c2c1002201540228639011a086c2dd871700ad023600888d50d8204c41e0407780aa004446a80ff00ee1b0435780ab026246cc1e1407780aa18e4022821b253201542db8639008a01dc10d80110e2e0b0402bc2bf0146015c24e4077802223542f1827d0379015e22b817080ab004446a8045278a015400888d50c72011453f86c1037a06e42f180d880ab004446a8639008a29fc3608055026206e40ca80d9042a057a02ac01111aa18e40228a7f0d8206f201bc00100d900ae008827d11a90046008806d01aa1c8c49b86a50582000a008c077002201540da82350796037c11b80cd011a1b443d787ad01aa031c01b834b00564a440a94037926e00dc35082c100ad031e5678be5196e03f406340378f5a03cc05586af0b6e0dbc0c882c1028e1fac161803681fb0b3c3a58962819b004403b82370d5e08d436881e1008a01540da87ad019a2b3c6578cb70ace12b2066c2350da206a4038834b0d420a9c15f8615057204b416440c7959e2f9454482cf196d0236154820d01b901de00880450c72088403b81410426023410d80c70226043c2f880fd2531031e0088141018e1cdc0088141042601dc079814d08b2073415780cc829b050403b80f3029a0b040af8b10829b0114008814104260884447804501be08d41e5808d0c72086c2dd814100ee03cc160815f126e05d45988f150215023603b81db0022050410980c701e608d41e5804504421cdc49b808d05820abc58896eb114a223c3d281750215023602283cb01be0884089810f03ea17c407e808c828301540a083b303660e520a0c2af00ee03cc02282210282223c0e6810f2dd5050611a807700aa03cc160815b044201140a68639030e03f42f8811313a608ac0a0418787961d140bac0df0339056e2af815b02962c443d9820082b7088402287b301250536009832081fb0c5c9b5408d8e8a06c42b04011857e08840228175002208dc04682ab03ca18e411a83cb01be03f40ca834d036e226406086b508ae23c42ce40fd802208dc15580fd042a004411b817503ca053422c82c1093903f631c8045045600440ba863900aa0f2c06f822103ca1abc0e8870915621ce407e86d31136061a07ec3cb04421cfc18f86fb1136183c22b859d093a03b4839401182ea015400880fd008a18e4115804501fe037c11080ab23660f2c3d681b9035a0edc3448197097a02748da85f081fb0afc0088639008a08ac055820e8023068411b822100221bdc34481bd0372065c0ca88c1042a076c47880d90322226a008c1a10b36165c11b8175044200442af81970326230431c822102b603f40f5874482b71ec43a281910f21004606f801102b606c40284011844200420d0c2bf046e05d402280df283e0f2c11086890be211642ce80c3039a050410a85648283076c0a04187857e23c20bac639008a16ec10d82350da212442c4805502ea01dc15582af2dd6043cab981b307660dfc23c826504d905d603b8639008a16ec10d82ab09060f2c06f82210d1205d42f8414dafb605320bac02702f61d043b6414d808a088425085f08213120cb2b405580aa01de11a82b680ab053408482350796011406f82210da201540ed848308ee0aa40ae859d039e21e4a0f821300b30a9403b81a880ab03cc08482350796011431c822105820abc02a8b11070601640b081750b6e16ec10d817b030e084c1d880c6830f037cae8417596220c241758221008a01641e5863901be1ef420895d1162205840ba80c7041a0ea20bac5231c01)))) (q (q (ReplayFast.packedGroup 6 0x126c315804480cb002c02a8627008b024c1cc400b80161b34005805502b2106a005c45500aa02b40058143007e13142ad804516620c443a2404580aa24dc005804505321b44330845502865b7426283fd0d92019c1ea80890d3e1bb44748875085615a457b4045808a050cb6e803f00aa02b4032835f166101961888080808b2454008400b80160114318807b08aa0194041824d05321b44aaa80fe810702b40b085cd26e615742a780830127001c14c40838da237a407f4045815a002c0b08111126e015459880830436011408580ad26b2167c044893700aa1b2415082990da2172457b4083815a05842f985f50c7208f447f82990da247d407f400b828e002c31c80072dba11540328082801702b40498b31028e5b7422a806500aa086c00580450542020a049c1472dba115403286310125022622a8065015a16dc85084990c62022483e81472dba024e126801101070a643689555010502260ac85e480f7001c0084055816a05640a186af05ae01ec92980950556050c0ac89372f3a024c02a804b95ee1374025407b816a050c04a8089015a027c07982990da202ec12c849b240e0bfc06a869f0d6a1aec15a80df02d21cdc8fd839b0f3601ec3b783452bd21c04040407b8c1e01ec43882ed0766270c2f840df816a056435780de817702d4056809f053205f407995710cae1b4205ac0b50d5a02ec07487ad02d903a605a80ad013e03cc14c80e881e700443b440e98da203a4077c743010103a63b683b51e3e05ec12b40bb81761b1404f801105321b4406f85cf0e6e1db42ae854f26ce020a06fc7b10646000411880d98e42018a05dc09f015a0a6405d801101b1037614a81b481b31b44ac385728177126c05182c10da207e42ae855b0aaa4d9c2b940b5813e02b405a807d0d8a004405cc3b5021901f63ca81230c92175c10c807d093502d604f82990da20b5c856837d002215ca04fc09f05a902b6079814f000d027e04f80068147160c2c8849880fb004411e4077852606d2032c40f022a131202bcb19025100d63a686ad0e9d0096315803502fa420c0518820802721542b7400d801a004c49b811f0156009403286df0f56015c06a4065801a004c0f580250bc624dc01bc2b100ee000a012c00d0026047c0558025016a00da012c0130bc60ad4163869f001a004c09782b704ba24dc08f81eb03ca133400880250f5605b4377902f20ea40247678f4511be18640958887038e52c402540258c62009400680130156172c91186bf0d1a01942ef859c80f324ac0da4065801a004c0559601056a0b1c097811f03ca1594aa8801503f6073c17c8350804b0034009812f023e154c28d8595004a01f4004800b0242178c0ff81c31be90096009800d0a36047c05581eb03ca00440328795240601e4012823d07a212ac93584b504c60e32032c9370bc60192009c00d03ca004c05680ef03ca06f2056c1690026085c05d83410351013e4478188802b030c00a81cb023900de31895208027004c00681e503d6057c008829901fe1b42009c01300220202009c299001a076c31a8013240600241294013801a0a640f581e50022146c3688dc704a90036006815f0026003401b804381de085a009c00d006e08542e88011007e03743cd80810c6a0c442978f8514fe146c11e847700260314404805303e214a49b5837b0119004e01f8011006e003410b80810c6a29fc23b80dd1f0a08f4188852f042a08a428d879b007e06542e882b70116213406081e90ba2146c94c83cf0a52036437b89f900361bac05c400d80260044006804301ba08f40ab84872a9d010e49b800d006e00440048043007e08f4318848505a2087c14c85350da2583433082571042540a006c00d052a089400980370022013c004803f015a037c241847707de0fb407482990452047407e8105111619c408941058ede0004b91829081fb17bc08240e9926e1b4415b8661054603a43b78101000204b437b9383024655fc0f4864081d30c943a182b081bf013c01f8009126e00dc00882d105321b4433080df14fa087c2f982572a05037e01b82d10022013c287800d0a6a0fc407487b10a360a642e688110dae208406f40e986e203a2056c04f015a052c00681cf0ba200fc00480112b5a080c2a9829906e20ddc368825301d2042453e808281d311743b78727063902b600681cf0ba200dc00882d10452120c23b80ad097256b4101855303d102b649580fb0ede5534192404f802200dc006804f015a043c3b740ad88ba0beca9280ac809f013c07482e902ce1dbc0db81aa81d30a443b780cd0639013e138837126d5003600980370022013c0068521053e1b842fa869914fe086c24198070a6a1dbc07e87b101d219040e5813a81fb003400a815d2fb604a2074d35f0355013e027803f0012004c01b801101d20b44114848308ee0fbc1f685cd053e1b8415b86050d3203f409685c3063619042ba8c34825b000439740fd8bde1dbc3fb89b681d30a64368829f0bea17f441080fc809f03a40088037002608942f881d5111e2b240a0812d05320a7c2fa85fd14fe086c4109807009e1dba0a0c9370cc21b4414c812d85a208a408d95f681d3004c008810f0ede05940968937006e1984368829905a208a414f84830d324b92009c0110016006c06e8937002603a411e829905261b44330812d821e) (q (ReplayFast.packedGroup 6 0x3cc013802b8e860e8a013c0270ede1d043a1879b010e1ad400587e1056d009e009800b0936004411e82b701ba18ac4788b1100b604c433880af010a1dba000c013000216fc118804101b21272010c7e700f5004e010802b002602d406a80cf099a002c0138217042a065403a81b8804f1e6c03e800b0026011403480b5091a11ec0138229057e0acc3d880fd0e6e08143a181ab0ede049438c887110e6103432c84cb04a204f2013c013008a01a412e81ef057e009a03ec013008a03d407681b70326065c3cd85f080d302ec9f88013008a03d4076879b111e004c022800b01760afc05a80d501ea020407d876f00d202cc0f7807d08a205e203ecbe300fa014a059c22900e6275456781a7073615a4b2840698026011415f825d08f603d4059800b08c63b1c6e18ebb0e7e257c61a854b045201a4b0f40bb802602d406a80cf099a002c03ac067026e1f9c03a40b58082004a059c045001902c64aa81b4805300a40da40af911606d2018c34f006102b613381b481571c6c0da4023804606d200fc01f0369027e1a781b2812b0d3c0d6409386e606d2044c2e70369021e2d581b481070d3c7c5407d869e1baa02ec51d0369016e28b81b480a756b40da4043a67e06d201bd29d036900ce1a795bc804b0d3c1dc401b85d206d2009c04500261aec00582b7003608e411e401b808a004c00686bb0036002c15b80c5055e066402280130016003435d801b006e010cabf80330ea21cfc9258121023a13f494e8024806f12e43ca40338bea5d8409f823c803700dc2f18037008a004c35d8033047a003416c85f50016085c10a8b0f056e00943d28bd90f460a7c00d819910ae549407c40438e56000201bc04500261aec019800d006e18ec392807e806f002c33b82b68067004c022823900430adc0054013802601141b28033016202cc16282ef055e01140098021001600dc08e805300ba020c15b4037815e00ce005802100260114006846308be0d9401980e70faa4724006845f126e0adc12e822f01ca076413e80c88043004c02280430042547449e944d0526157490290648043016c021800b03de004c022800d0042076423740218026016c005802102061592010c4cd008a003401080370016010c49b801300f623943f3805b056e09740f78463026a04cc043807d0589021e34f82b50de6108432f80d3038e409a03ec043023612e4009807d00b6002c15b8045047a00bc2fe825b010730d407e407d806e00843d8405b806e00843d880430042004c01b800b056e09dc13e806704ba011400684cd00b606cc03d87e7026a117c072835b092a0c0a03dc0d500eb22dcb6b8af680b7255425c892a8087004c0108365008a003422f800b08c608a415b825d0262257c15880e50c2e0abc0e080b305dd00de0108045001a009400582b7008a0034118875116260b647648021001608a42df849f28760004009825d046a08f406580272586255402d8120804f0114006800b08c655440e18f8112be3e22009c021008a003400980258f62009400040138042004c0058229042e009c021800a804f002c36082b68027004c0058021042a174402281ef08aa009c1cd87a50f461e7c1d881f32bee051423a89d1077a06d4b0f80d50b3e00dc03a82b705061d14380965502a901d615b8287055e06d4035cc3502021dbc18e82df15ee545c1aa88b0806f085c10a8195006d009e0058217042a0654022800d010e2c3c2cd82d9046219043d0842c802700840058217042a065463181f10026115425b84b9004e161c2c99188804f1e9c32085511d91004e0108c630016085c10a81950ba20114006822900261d8c00f85230242009c14a94fc8027002c0328012804f002c0328121004e05ec0bf4065802e075a009c0210016085c114821503e2318c0ca85d1008a0034032801316261e9c07b86410aa209a2009c2310d6a190444c80e3002501960d9879d2a7a019411683bc80cb002c01bc23d018e0ada013c00b024201bc0bd8027088e160c2c88315093d00862f18021006e02ac005806b00e6097449b84fd008a003426684630f5a05b436f8065131e41a2032c1690f5e035437888df00b327dc0484037806e13f43d6816d0b81008600580ab006e13f402c85e30f5a1b4403a8065075a24dc20c857b0041019649b86d10cc2150a02cc0370bc606f201bc00b056e0a0c27e80370462011435a893701aa1a7c26687ad11ba05b438096370ddd00de00582b7050624dc2f185eb006d015632f81c6808b02fc00540258e42093a005c00b004a057404940258da2002c0ed815d02be06f402c400b815a015449b800b004a01140cd862700ca13bc26c874f0f5a01ec0c1817280cb24dc012823101aa0114313819b0cb61a7c02a80ad0de623a494594df00ca2bdc03dc045004a189c02a82991042193c36880ad001601f40cd85b70f5a17940b68159024d01960c184f8808b05a4005893700aa03c4012800b126e0154056804504ba0a6411980070432050c13b809b04fa107c0fe833906d210a41b581a906c6197c1a381de808b24dc368866103f9009602a800b004a011449b86d10cc203c40fe4045926e0a640238176804b009414c8283000d0096056849b0c56009402a88210c9e02b416a80f30ae61b42005c055015a002c02282830732189c315849a808b002c02a80ad00ca) (ReplayFast.packedGroup 6 0x56005801f05e2008a004c005003e005400d8013001600ac01085cb0b6e009c03486ad0d8a1db40d2854f02f6002411e88f1093a0f7422b8121005e0bc401e816d17de3c6a004c005003e0084013801320fa01a4356801700361db42a7855b0aba1b141da85b70b960054005847d0b3a00243cf81f702da0bc45f98f1a802f007c00a8013001607c4178801880130114013801b0016166c103806511361bdc3a24005803e005c0108017003e16dc00282e50049001601580050e7e0202002c5cb002e00ac13b825d002a006c00987ad0e8a0014004808f163200440514005803e002c0b6803301420054022801b0026458c85c8f7d21c600e40024033802a011400d80130016118c279812922c642e47be93bd0cbe071c15a9104804b0054022801300161154356805f09320fb40944017802a011400980f304ba1b0401280130b6e1c2400b907d04ee00ca00bc01f002a428400b40338102004c00584f300921dbc18d86f90f36000400f957f002a011400d84630d761ad444d82b501a22264558840d2aa2070c7d48f911f32015479340258026002c36084f30232025c000825d003e0054022801b0f621cdc92f80370022126c012823500660054009846306d20d8c0e48300804b005402280130ede2b5c19c839d01e60bf41b14011808a004c0058011010a0e1200fc015008a006c0008013001642c400f80250f621e8407982b7006a1b0404b874509e60464ab0879b00921dbc0f38719019a21cc0518b55021900d600f801300160e440524025803e004c005802509e603ac46c8118804b00ac00a801b00260092015c015008a004c079402585c202e2011c01500260064005401f8a4a16dc00985e5004602f400f40238026005485087ad0d15007e00f85b70026005422a8499008a4284012803f05ca004435a90b10016130456082b704ba008c36d80950c0619440158035009a54740134023898216dc009801508aa1264850800b0f3a1e84011879b0069008e02286bb003a030c439851f106d007e2db801521420094172801308aa126401f80230982179485880bd0b6e004c00a84550932011485086bb007e179417286b50016017444c803500ee007ca8e85931562009a01ac0a90239008e02286b50d7642c400981630d16024c3d28022804b004c2db802502c6179405e8045002a428400d80130b6e115424c8011004a1954027800b09e6015c15a86d70bca12a41c0803501c2551c039820b0351015e2db8013004a1b5c2f28045002a115424c80110016013c279801b0caa12a40b190a1158202f404a8034809f006c00982e0806b011400980150b6e115424c80110036002c04e802b09821db2015c0150036004c005846309e6457c7bb90ff00aa42ba012c045002a428435a87ad0db50086009800b01d602943568240802b005401a40178036004c005955103860bc401e4015802600842db801520fa1c2402280f5002e5e7405e87a508aa46ac0b189d90d2600943048088802f00842928021002600542db8709008a0afc076801b0016115400b82b7023a04e4a978284802f01140108013056603b407a91ab02c6103c00b80ad12fa008a00bc021126e002c00982d709e646ac20780150b6e1c2402282b3057e03d400b9557014e012412e8083077d005e01091ab0aba06e400ac021126e172c02280f50026002c00a802720fa005c8d597ab05ae058c2ad854f09e6015c01583d306c201cc0a8402b83e61e943499196802f01140098937058e006c00b810a804f16dc00980270015005e2928020802b011400a802b057e03b400d800b056e01bc1424015804216dc02280ed01ea004c00580150c06103402d93730bca148432888af0421005601080150a421e6c02d4015808a0b1c010933d126e172c076801b0026002c00a805b002e047483e81f115f2013c085405b8b6e011407a8013001622ec01340158042002c02282c7267a172c00a8af9006a013e3ce8692806b01140098937058e006c085402b8042011407680f50026002c11184510d9e013c290842f0b962062010c9370026002c01584f3023200040758195019e06e40338021026d00ae00582b70026118c01584e109ea09044ad80350e96013410b801305ae011407a801b00020e2c3d282e113aa04e2026c01b00261b043b6402b8026061400582b7008a03d400d80010026085c36086c5076a1db40d2849108fe153c0bd87b10f361e4404640278422179200dc0710036004c013802b0b6e1c243d68041812a00941c7402b8036016c0038071033e0004009802706c20ce4005893700820d8c135802b0da209e41b5804d0c021dbc32d87430e82215cc03870d013e086c035807b0bce0262013c00b004e24da038c05b001601d4368807d159e01c41a182a680fb24dc03a86d100b6006c009807d06720d84020826b06c501f600586d1010e004c27084f300fa054c0b7833106a5021e1a58071054d01f600586d109ea1eb410b818d034d01d602d8937026201a600584f30026035c1b0405b8742002a00dc01b126d0106009800b13e209fc15680f28037006c005802789e604c415b401b808a004c19c801b073a0ca43f5836a8037009c11382bf00561dbc00d88c1058e000c009839706c60ce4159830107961d0c3a08b1924961a74214826b0bda1b4413c836a8057004c01540278026))) (q (ReplayFast.packedGroup 5 0x1ea4001c00301a900be1e28168800b138c002402d835e05a2015c3a702d100a60158004804f5e8c0b440239416001200fd38d0009006e1eb8004802f168c0024015869605a2009c3a502d1003e00a80048017000c11f4009800a000402382990da2002c00a80db03fa000c0058001008e0a6406a800f001217d4313862900c61ea44ec400f800a002c0008015028e0612005c0030002011c14c80d50e9600ec005814306fa0124077400b800603543a5803b06761ea456e4009805a2082003c70f000700140b480030f5a02442d7801b03d9000e002800900361dac0018013000e196c3138027003e19fc348868f002e00bc005830106721d0c160828b11c216a41b1882f020e003a00bc00505a6005c0228cce80272bdc00280070cb6006c2668012800f00143b580510e0200cc482928b000d008615593f0803b00f400240138016004c4744019800a168c227802080274a2c01e4011809e0612007c01b186d001e01e8af6800305a4000870f000e1dac02382b7004608d40078001000a004c01897a9003201042fe85f50c0a02ac01481bf00224a940c04019856e011c0118019003a18bc2f7401d80ae001200cc0050ed6006402b400f8bf6007400782250c12012c00c823c804700c4002801b0ed6000c01187010066016447d40238ede008c08040318f5a0002003c1a9000e004605b8000800f001cbd780d4800f1ebc000c2b70002085c10a819503722bdc0008217042a06540308025117a1fa442e801100ce022c04b81350f360304bf6400195ee00440c28055000201343a58047001a0adc3608131088d000657b8011030a0154026874b008e003415b80010262111c033818115ee062c0d44001856e2bdc0088185006200043d8800704fa0204390807e80632bdc008805b00621ea406a85a50069011e023800901a9001e02a8007009a00343a5844680b7029410b804d016212e403c40578c8a24da000c00103b9015600082d0809f0004287404d80020b2a025c0012a9d00ee000803a8093000403640458d5624da01fc04b126d00f649c89368073172449b4037ae1624da01ad209126d00ceaee8936805f253449b402b884a24da013c0012fbd00964e6893680470004b014021aa2624da00fc0012a41006e35289368033000435f401789a624da00ac4e5126d004e2768936802313d449b400b8de624da004c001126e091413040058e46000649b800b056e007c0098005001200049fe937280030024002801300160054aa880010b6e1c22000c0090016001400a9551032a01942a48001003e006c009801700a21cdc0dd81f70d9a19040bf80110c6a0b6a00bc0010f61) (q (ReplayFast.packedGroup 3 0xc0ca80010412003c0048005001a0c14a8f86d1006200ac0d1400f801e0004104801080170064007800b0022011c001800b00320b74004800d000a547c28840058006002401288b5265e005c00080230e02007c36880db007200dc00286c90d3e0ff4031814b0995007e000809b0379002e00c82dd0002002c28880290e76057c004401d8002007a00cc003000200743d4801f00320b7200fc2090041006618980190e7500760e980088037001c00d8af70062007445881e30122551c0b695948037001c023800300120034a8f8af7031e011c0018009001a00040e9801f0046006c380802d0da2097c186876e8063) (ReplayFast.packedGroup 2 0x38af7008e000c00486d100021c842f740018002002c002876f0026009a005c031012100260008031002a2bdc04880010ad600ba002c4cd001200fa000c1a90036001c0028181000208240ca80530086045c00e803f0dbe05b4027906e800b00640058af7008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34832 : (runProg 6 (evenMask 217) (s34832,get4 s34832 0) p34832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h64 h74 h78 h87 h88 h92 h96 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R Z7299 u16 16),(R u1 Z3 1)⟩,⟨Z773,Z4673,Z773,Z773⟩,⟨(R u43 Z1792 43),Z5245,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2513 113),(R Z6182 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z166,Z3674,Z7405,Z166⟩,⟨Z1031,Z4878,Z1031,Z1031⟩,⟨Z1979,Z5483,Z1979,Z1979⟩,⟨(R u49 Z2682 49),(R Z6572 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3876,Z7608,(R Z299 u78 78)⟩,⟨Z1311,(R Z5014 u96 96),Z1311,Z1311⟩,⟨Z2080,Z5623,Z2080,Z2080⟩,⟨Z2946,(R Z6846 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨Z1515,(R Z5122 u78 78),Z1515,Z1515⟩,⟨(R u45 Z2312 45),Z5791,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3196 128),(R Z7053 u16 16),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7322 u16 16) u92 92),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4743,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R Z5281 u120 120),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z6264 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z187,Z3718,(R Z7451 u92 92),Z187⟩,⟨Z1095,(R Z4914 u78 78),Z1095,Z1095⟩,⟨Z1995,(R (R Z5537 u23 23) u87 87),Z1995,Z1995⟩,⟨Z2736,Z6694,Z2736,Z2736⟩⟩,⟨⟨(R Z349 u87 87),Z4008,(R (R Z7737 u30 30) u92 92),(R Z349 u87 87)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5045,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5710 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2985 124),(R Z6885 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z568,(R (R Z4400 u23 23) u87 87),Z568,Z568⟩,⟨Z1576,(R (R Z5156 u78 78) u96 96),Z1576,Z1576⟩,⟨(R u45 Z2330 45),(R Z5833 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3242 128),(R Z7139 u30 30),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z67 65)⟩,⟨Z927,Z4776,Z927,Z927⟩,⟨Z1882,(R (R (R Z5330 u23 23) u87 87) u96 96),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6332,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z7492 u30 30),(R u65 Z227 65)⟩,⟨(R u88 Z1134 88),Z4939,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2041,(R (R Z5559 u23 23) u87 87),Z2041,Z2041⟩,⟨(R Z2782 u120 120),(R Z6768 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z384,Z4116,(R Z7772 u30 30),Z384⟩,⟨(R u27 Z1419 27),(R Z5071 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2216 43),Z5742,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6927 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4514 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5179 u78 78) u120 120),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),(R Z5965 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3327,(R (R Z7185 u16 16) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7373 u16 16),(R u65 Z128 65)⟩,⟨Z992,(R (R Z4825 u23 23) u87 87),Z992,Z992⟩,⟨Z1939,(R Z5381 u96 96),Z1939,Z1939⟩,⟨Z2647,(R Z6494 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z268,Z3827,Z7553,Z268⟩,⟨(R u27 Z1255 27),Z4980,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2059,(R (R Z5580 u23 23) u87 87),Z2059,Z2059⟩,⟨(R (R Z2838 u87 87) u120 120),Z6790,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z401,(R Z4184 u78 78),Z7806,Z401⟩,⟨Z1493,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1493,Z1493⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z5767 u96 96),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u109 Z3145 109),(R (R Z6992 u30 30) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4572 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1768,(R (R Z5222 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u128 Z2477 128),Z6050,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3392,(R (R Z7253 u74 74) u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7304 u16 16),(R u65 Z19 65)⟩,⟨Z808,Z4692,Z808,Z808⟩,⟨(R u107 Z1818 107),(R Z5264 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R Z6234 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3682,(R Z7414 u30 30),Z174⟩,⟨(R Z1063 u23 23),Z4888,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1983,(R (R Z5512 u23 23) u87 87),Z1983,Z1983⟩,⟨(R u49 Z2694 49),(R Z6580 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z318,Z3880,(R Z7693 u92 92),Z318⟩,⟨Z1321,(R Z5019 u96 96),Z1321,Z1321⟩,⟨Z2088,Z5631,Z2088,Z2088⟩,⟨Z2965,(R Z6851 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u43 Z516 43),(R Z4275 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1550,(R Z5140 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2317 109),(R Z5798 u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3200 128),(R Z7061 u16 16),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7326 u16 16),(R u1 Z37 1)⟩,⟨Z883,(R Z4755 u78 78),Z883,Z883⟩,⟨Z1860,Z5297,Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R Z6274 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z191,Z3735,(R Z7457 u30 30),Z191⟩,⟨Z1114,(R Z4919 u78 78),Z1114,Z1114⟩,⟨Z2018,(R (R (R Z5542 u23 23) u87 87) u96 96),Z2018,Z2018⟩,⟨Z2750,Z6723,Z2750,Z2750⟩⟩,⟨⟨Z353,Z4044,(R Z7745 u92 92),Z353⟩,⟨(R u27 Z1362 27),(R Z5052 u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2176,(R Z5715 u96 96),Z2176,Z2176⟩,⟨Z2989,Z6898,Z2989,Z2989⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4408 u23 23) u87 87) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1584 27),(R Z5160 u78 78),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2334 45),(R Z5843 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7158,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7357 u16 16) u92 92),Z88⟩,⟨Z933,Z4783,Z933,Z933⟩,⟨(R Z1888 u108 108),Z5347,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2602 113),(R Z6366 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R Z7525 u92 92),(R u65 Z237 65)⟩,⟨Z1138,(R (R Z4952 u23 23) u87 87),Z1138,Z1138⟩,⟨Z2047,(R (R Z5564 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2787,(R Z6773 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z388,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7778 u30 30),Z388⟩,⟨Z1427,(R Z5077 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2223 43),(R Z5749 u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3108 45),(R Z6936 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4535,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5186 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5978,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3352,(R (R Z7193 u30 30) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3639,(R Z7380 u16 16),Z146⟩,⟨Z999,(R Z4849 u96 96),Z999,Z999⟩,⟨Z1956,(R (R Z5418 u23 23) u87 87),Z1956,Z1956⟩,⟨(R Z2652 u60 60),Z6518,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z276,Z3831,(R Z7590 u92 92),Z276⟩,⟨Z1286,Z4985,Z1286,Z1286⟩,⟨Z2063,(R Z5598 u96 96),Z2063,Z2063⟩,⟨Z2852,Z6801,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4200 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1497,Z1497⟩,⟨(R u43 Z2247 43),(R Z5772 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3153,(R Z7001 u30 30),Z3153,Z3153⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4576 u96 96) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R (R Z5227 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2491 49),Z6070,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3399,(R (R Z7259 u30 30) u74 74),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R (R Z7310 u16 16) u92 92),(R u65 Z23 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4716 u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u107 Z1830 107),(R Z5269 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,(R Z6250 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z178,Z3696,(R Z7435 u30 30),Z178⟩,⟨(R Z1068 u23 23),Z4903,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1987,(R (R (R Z5517 u23 23) u87 87) u120 120),Z1987,Z1987⟩,⟨(R u113 Z2714 113),(R Z6588 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z3884,(R Z7700 u30 30),Z330⟩,⟨(R Z1330 u30 30),Z5027,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2098 u120 120),(R Z5643 u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2971,Z6858,Z2971,Z2971⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4380 u23 23) u87 87),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5147 u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2322 109),Z5809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),Z7076,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z7330 u16 16),(R u1 Z41 1)⟩,⟨Z907,(R Z4763 u78 78),Z907,Z907⟩,⟨Z1864,Z5302,Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R Z6288 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z7463,(R u1 Z195 1)⟩,⟨(R u88 Z1123 88),Z4926,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2025,(R (R (R Z5546 u23 23) u87 87) u96 96),Z2025,Z2025⟩,⟨Z2768,Z6740,Z2768,Z2768⟩⟩,⟨⟨Z366,(R (R Z4068 u23 23) u87 87),(R Z7756 u92 92),Z366⟩,⟨(R u27 Z1371 27),(R Z5060 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2202 u108 108),Z5723,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2999,(R Z6918 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4419 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1614,(R Z5167 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2338 45),Z5856,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R (R Z7174 u16 16) u74 74),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R (R Z7363 u16 16) u30 30),(R u1 Z100 1)⟩,⟨Z972,(R (R Z4815 u23 23) u87 87),Z972,Z972⟩,⟨(R u45 Z1898 45),Z5367,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2612 113),Z6418,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z3799,(R Z7531 u30 30),Z249⟩,⟨(R u88 Z1239 88),(R (R Z4970 u23 23) u87 87),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2051,(R (R Z5570 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2804,(R Z6777 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z392,(R (R Z4150 u78 78) u96 96),(R Z7785 u30 30),Z392⟩,⟨Z1477,(R Z5081 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2233 107),(R Z5756 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3119 45),Z6940,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z663 109),Z4552,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5200,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5994 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3372,(R (R Z7217 u74 74) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3653,(R Z7386 u16 16),Z158⟩,⟨Z1009,(R Z4861 u96 96),Z1009,Z1009⟩,⟨Z1965,(R (R Z5423 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u124 Z2663 124),(R Z6542 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z286,Z3848,(R Z7597 u30 30),Z286⟩,⟨(R Z1301 u91 91),(R Z5002 u96 96),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2067,(R Z5608 u96 96),Z2067,Z2067⟩,⟨(R (R Z2865 u24 24) u64 64),Z6812,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z466,Z4218,Z466,Z466⟩,⟨Z1503,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1503,Z1503⟩,⟨(R u45 Z2300 45),(R Z5777 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7005 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z752,(R Z4584 u96 96),Z752,Z752⟩,⟨Z1777,(R (R (R Z5231 u23 23) u87 87) u120 120),Z1777,Z1777⟩,⟨(R u49 Z2505 49),Z6086,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3418,(R Z7280 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7315 u16 16),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1841,(R (R Z5273 u96 96) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2526 49),(R (R Z6257 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z182,Z3712,(R Z7447 u92 92),Z182⟩,⟨(R Z1090 u87 87),(R Z4908 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1991,(R (R Z5533 u23 23) u87 87),Z1991,Z1991⟩,⟨(R u113 Z2725 113),Z6620,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,(R Z3980 u78 78),(R (R Z7733 u30 30) u92 92),Z341⟩,⟨Z1351,Z5036,Z1351,Z1351⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5649 u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2976 124),Z6870,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4384 u23 23) u87 87) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5151 u78 78) u96 96),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2326 109),(R Z5819 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z7101,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R Z7347 u16 16),(R u1 Z45 1)⟩,⟨Z922,Z4771,Z922,Z922⟩,⟨Z1873,(R (R Z5313 u23 23) u87 87),Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R Z6312 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,Z7476,(R u1 Z213 1)⟩,⟨Z1127,Z4935,Z1127,Z1127⟩,⟨Z2032,(R (R Z5551 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2778,(R Z6758 u74 74),Z2778,Z2778⟩⟩,⟨⟨Z380,Z4092,(R Z7763 u92 92),Z380⟩,⟨(R u27 Z1414 27),(R Z5065 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2210 43),(R Z5734 u120 120),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z6923 u16 16) u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4465,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5172 u78 78),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u109 Z2358 109),(R Z5864 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3322,(R (R (R Z7179 u16 16) u30 30) u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z7367 u16 16) u30 30),(R u65 Z118 65)⟩,⟨(R Z986 u91 91),(R (R Z4820 u23 23) u87 87),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1925 109),(R Z5376 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z6430,Z2626,Z2626⟩⟩,⟨⟨Z261,Z3817,(R Z7535 u30 30),Z261⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R Z4974 u23 23) u87 87),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨Z2055,(R (R Z5575 u23 23) u87 87),Z2055,Z2055⟩,⟨(R Z2834 u120 120),Z6785,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4168 u78 78),(R Z7791 u30 30),(R u88 Z396 88)⟩,⟨(R Z1489 u30 30),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2237 107),(R Z5761 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3137 109),(R Z6961 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4558 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1753,(R (R Z5208 u23 23) u87 87),Z1753,Z1753⟩,⟨(R (R Z2458 u16 16) u64 64),Z6012,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3384,(R Z7244 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z162,Z3668,(R Z7392 u16 16),Z162⟩,⟨(R u88 Z1022 88),(R Z4867 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1972,(R (R (R Z5427 u23 23) u87 87) u120 120),Z1972,Z1972⟩,⟨Z2670,(R Z6554 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R Z295 u78 78),Z3868,(R Z7601 u30 30),(R Z295 u78 78)⟩,⟨(R Z1306 u91 91),Z5007,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2072,(R Z5612 u96 96),Z2072,Z2072⟩,⟨(R u113 Z2928 113),(R Z6842 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z472,Z4232,Z472,Z472⟩,⟨Z1509,(R Z5118 u78 78),Z1509,Z1509⟩,⟨(R u45 Z2308 45),(R (R Z5784 u96 96) u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 Z3186 128),Z7012,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z761,Z4620,Z761,Z761⟩,⟨Z1781,(R Z5237 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R Z6134 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3437,(R Z7294 u16 16),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R Z7300 u16 16),(R u1 Z4 1)⟩,⟨Z774,Z4675,Z774,Z774⟩,⟨(R u43 Z1793 43),Z5246,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2514 113),(R (R Z6194 u74 74) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z167,Z3675,Z7406,Z167⟩,⟨(R u88 Z1034 88),(R Z4879 u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1980,Z5494,Z1980,Z1980⟩,⟨(R u49 Z2687 49),(R Z6574 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z300,Z3877,Z7619,Z300⟩,⟨Z1315,(R Z5015 u96 96),Z1315,Z1315⟩,⟨Z2082,Z5624,Z2082,Z2082⟩,⟨Z2952,(R Z6848 u30 30),Z2952,Z2952⟩⟩,⟨⟨Z480,Z4252,Z480,Z480⟩,⟨Z1516,(R (R Z5123 u78 78) u120 120),Z1516,Z1516⟩,⟨(R u109 Z2314 109),(R Z5792 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3197 128),(R Z7054 u16 16),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R (R Z7323 u16 16) u30 30),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4747 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z5284,Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z6266 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z188,Z3719,(R Z7454 u30 30),Z188⟩,⟨Z1101,(R Z4915 u78 78),Z1101,Z1101⟩,⟨Z1996,(R (R (R Z5538 u23 23) u87 87) u120 120),Z1996,Z1996⟩,⟨Z2745,(R Z6715 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R Z350 u87 87),(R Z4010 u96 96),(R (R Z7738 u30 30) u92 92),(R Z350 u87 87)⟩,⟨(R Z1358 u74 74),Z5046,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2155,(R Z5711 u96 96),Z2155,Z2155⟩,⟨(R u124 Z2986 124),(R Z6892 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z579,(R (R Z4401 u23 23) u87 87),Z579,Z579⟩,⟨(R u27 Z1578 27),(R Z5157 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2331 45),(R Z5834 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3244 128),(R Z7140 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R (R Z7354 u16 16) u92 92),(R u65 Z68 65)⟩,⟨Z930,Z4777,Z930,Z930⟩,⟨(R Z1884 u108 108),(R (R Z5339 u23 23) u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u49 Z2587 49),Z6342,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3769,(R Z7513 u30 30),(R u65 Z231 65)⟩,⟨(R u88 Z1135 88),(R Z4942 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2043,(R (R Z5560 u23 23) u87 87),Z2043,Z2043⟩,⟨(R Z2783 u120 120),(R (R Z6769 u16 16) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),Z4120,(R Z7773 u30 30),(R u88 Z385 88)⟩,⟨(R u27 Z1421 27),(R Z5072 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2217 43),(R Z5743 u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6928 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4515 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5181 u78 78),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5966 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,(R (R Z7186 u16 16) u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7377 u16 16),(R u65 Z130 65)⟩,⟨Z993,Z4827,Z993,Z993⟩,⟨Z1943,Z5391,Z1943,Z1943⟩,⟨(R Z2649 u60 60),(R Z6498 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z269,Z3828,Z7554,Z269⟩,⟨(R u27 Z1258 27),(R Z4981 u96 96),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2060,(R (R (R Z5582 u23 23) u87 87) u120 120),Z2060,Z2060⟩,⟨Z2841,(R Z6796 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z406,(R Z4188 u78 78),Z7834,Z406⟩,⟨Z1494,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z1494,Z1494⟩,⟨(R u43 Z2243 43),(R Z5768 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3147 109),(R Z6994 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z724,(R (R Z4573 u96 96) u120 120),Z724,Z724⟩,⟨Z1769,(R (R Z5224 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u128 Z2481 128),Z6058,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3393,(R (R Z7254 u74 74) u92 92),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z7305 u16 16),(R u65 Z20 65)⟩,⟨Z810,(R Z4696 u120 120),Z810,Z810⟩,⟨(R u107 Z1819 107),Z5266,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R Z6236 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z175,Z3684,Z7415,Z175⟩,⟨(R Z1064 u23 23),Z4897,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1984,(R (R Z5513 u23 23) u87 87),Z1984,Z1984⟩,⟨(R u113 Z2708 113),(R Z6582 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3881,(R Z7695 u92 92),(R Z321 u23 23)⟩,⟨Z1322,(R Z5020 u96 96),Z1322,Z1322⟩,⟨Z2090,Z5636,Z2090,Z2090⟩,⟨(R Z2968 u60 60),(R Z6852 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4276 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1552,(R Z5141 u78 78),Z1552,Z1552⟩,⟨(R u109 Z2319 109),Z5800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3202,(R Z7065 u16 16),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R Z7327 u16 16),(R u1 Z38 1)⟩,⟨Z904,(R (R Z4758 u78 78) u96 96),Z904,Z904⟩,⟨Z1861,Z5298,Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R Z6278 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z192,Z3739,(R Z7458 u30 30),Z192⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z4920 u78 78),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2020,(R (R (R Z5543 u23 23) u87 87) u96 96),Z2020,Z2020⟩,⟨Z2754,Z6724,Z2754,Z2754⟩⟩,⟨⟨Z354,Z4048,(R Z7750 u92 92),Z354⟩,⟨(R u27 Z1365 27),(R Z5053 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2177,(R Z5716 u96 96),Z2177,Z2177⟩,⟨Z2990,(R (R Z6901 u16 16) u74 74),Z2990,Z2990⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4414 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1585 27),(R Z5163 u78 78),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2335 45),Z5845,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3293 128),Z7159,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7358 u16 16) u92 92),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4785 u23 23) u87 87),Z934,Z934⟩,⟨(R Z1889 u108 108),(R Z5348 u120 120),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R Z7526 u92 92),(R u65 Z239 65)⟩,⟨Z1140,(R (R Z4966 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2048,(R (R Z5565 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2789,(R Z6774 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u88 Z389 88),(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z7782 u30 30),(R u88 Z389 88)⟩,⟨Z1430,(R (R Z5078 u78 78) u96 96),Z1430,Z1430⟩,⟨(R u43 Z2224 43),(R Z5753 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3113 45),(R Z6937 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4536,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5188 u78 78) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5986,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3353,(R Z7196 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z148,Z3641,(R Z7381 u16 16),Z148⟩,⟨Z1003,Z4858,Z1003,Z1003⟩,⟨Z1959,(R (R Z5420 u23 23) u87 87),Z1959,Z1959⟩,⟨(R Z2653 u60 60),Z6526,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z277,Z3842,(R Z7591 u92 92),Z277⟩,⟨Z1287,Z4986,Z1287,Z1287⟩,⟨Z2064,Z5600,Z2064,Z2064⟩,⟨(R Z2861 u64 64),Z6803,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z455 u74 74),Z4204,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1498,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1498,Z1498⟩,⟨(R u43 Z2249 43),(R Z5773 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3158,(R Z7002 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z749 u16 16),(R Z4581 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,(R (R Z5228 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2493 49),Z6072,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3413,(R (R Z7260 u30 30) u74 74),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R (R Z7311 u16 16) u30 30),(R u65 Z24 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4720 u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1833,(R Z5270 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z6252 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z179,Z3707,Z7442,Z179⟩,⟨Z1076,(R Z4904 u78 78),Z1076,Z1076⟩,⟨Z1988,(R (R Z5519 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u113 Z2718 113),(R Z6590 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,Z3885,(R Z7701 u30 30),Z331⟩,⟨Z1338,Z5031,Z1338,Z1338⟩,⟨(R Z2099 u120 120),Z5645,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2972 u60 60),Z6863,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4381 u23 23) u87 87) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1567 u96 96),(R (R Z5148 u78 78) u96 96),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2323 109),(R Z5813 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R Z7086 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R (R Z7343 u16 16) u92 92),(R u1 Z42 1)⟩,⟨Z908,(R Z4766 u78 78),Z908,Z908⟩,⟨Z1866,(R Z5308 u120 120),Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z6298,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,Z7464,(R u1 Z200 1)⟩,⟨(R u88 Z1124 88),(R Z4927 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2026,(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120),Z2026,Z2026⟩,⟨Z2769,Z6742,Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4082 u96 96),(R Z7757 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1383 27),(R Z5062 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R Z2203 u74 74) u108 108),Z5727,(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z6919 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z596,(R (R Z4420 u23 23) u87 87),Z596,Z596⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R Z5168 u78 78) u120 120),(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,⟨(R u45 Z2339 45),(R Z5858 u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,(R (R Z7175 u16 16) u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R Z7364 u16 16) u30 30),(R u65 Z115 65)⟩,⟨(R (R Z983 u87 87) u91 91),(R (R (R Z4816 u23 23) u87 87) u96 96),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1913,(R Z5369 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2613 113),Z6420,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z3800,(R Z7532 u30 30),Z251⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R Z4971 u23 23) u87 87),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z2052,(R (R Z5571 u23 23) u87 87),Z2052,Z2052⟩,⟨(R Z2810 u23 23),Z6779,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4152 u78 78) u96 96),(R Z7787 u30 30),(R u88 Z393 88)⟩,⟨Z1483,(R Z5083 u78 78),Z1483,Z1483⟩,⟨(R u107 Z2234 107),(R (R Z5757 u96 96) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3121 45),(R Z6949 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4554 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5202,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R Z5996 u30 30),Z2435,Z2435⟩,⟨Z3373,(R (R Z7218 u30 30) u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z159,Z3654,(R Z7388 u16 16),Z159⟩,⟨(R u88 Z1016 88),(R Z4863 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1967,(R (R Z5424 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2664,(R Z6545 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z289,Z3854,(R Z7598 u30 30),Z289⟩,⟨(R Z1302 u91 91),Z5004,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2068,(R Z5609 u96 96),Z2068,Z2068⟩,⟨(R (R Z2866 u24 24) u64 64),Z6833,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z469,Z4220,Z469,Z469⟩,⟨Z1505,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1505,Z1505⟩,⟨(R u45 Z2301 45),(R Z5778 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7006 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z753,(R Z4586 u96 96),Z753,Z753⟩,⟨Z1778,(R (R Z5233 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2506 113),Z6094,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R Z7281 u74 74),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7316 u16 16),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R Z5275 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2527 49),(R (R Z6258 u16 16) u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z184,Z3713,(R Z7448 u92 92),Z184⟩,⟨(R Z1091 u87 87),(R (R Z4911 u78 78) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1992,(R (R Z5534 u23 23) u87 87),Z1992,Z1992⟩,⟨(R u113 Z2726 113),Z6630,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z3982,(R (R Z7734 u30 30) u92 92),Z344⟩,⟨(R (R Z1354 u74 74) u92 92),Z5040,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5652,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2982,Z6871,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4388 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R Z5152 u78 78) u96 96),Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z5822,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3238 128),(R (R Z7128 u30 30) u92 92),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R Z7348 u16 16),(R u65 Z62 65)⟩,⟨Z923,Z4773,Z923,Z923⟩,⟨Z1875,Z5316,Z1875,Z1875⟩,⟨Z2574,(R Z6314 u30 30),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7477,(R u65 Z221 65)⟩,⟨Z1128,Z4936,Z1128,Z1128⟩,⟨Z2034,(R (R Z5554 u23 23) u87 87),Z2034,Z2034⟩,⟨Z2779,(R Z6764 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z381,Z4100,(R Z7764 u92 92),Z381⟩,⟨(R u27 Z1415 27),(R Z5066 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2212 43),Z5736,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),(R Z6924 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4467,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R Z5173 u78 78),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u109 Z2360 109),(R Z5865 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3324,(R (R Z7181 u16 16) u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R (R Z7368 u16 16) u30 30),(R u65 Z125 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z4821 u23 23) u87 87),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),(R Z5377 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨Z262,Z3823,Z7540,Z262⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R Z4975 u23 23) u87 87) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,⟨Z2056,(R (R Z5576 u23 23) u87 87),Z2056,Z2056⟩,⟨(R (R Z2835 u87 87) u120 120),Z6786,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z397,(R Z4170 u78 78),(R Z7792 u30 30),Z397⟩,⟨(R Z1490 u30 30),(R Z5094 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2238 107),(R Z5763 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3139 109),(R Z6962 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4560 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1754,Z5211,Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6034 u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3385,(R Z7246 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z163,Z3670,(R Z7393 u16 16),Z163⟩,⟨Z1025,Z4868,Z1025,Z1025⟩,⟨Z1973,(R (R Z5429 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u124 Z2674 124),(R Z6562 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z296,Z3873,(R Z7602 u30 30),Z296⟩,⟨Z1307,(R Z5008 u120 120),Z1307,Z1307⟩,⟨Z2076,(R (R Z5613 u96 96) u120 120),Z2076,Z2076⟩,⟨(R u113 Z2934 113),(R Z6843 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,Z4236,Z475,Z475⟩,⟨Z1510,(R Z5119 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R (R Z5785 u96 96) u120 120),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3188 128),Z7023,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z764,Z4632,Z764,Z764⟩,⟨Z1782,Z5239,Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R (R Z6170 u16 16) u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3439,(R Z7296 u16 16),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z7301 u16 16),(R u1 Z8 1)⟩,⟨Z775,Z4676,Z775,Z775⟩,⟨Z1807,(R Z5258 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2515 113),(R (R Z6198 u30 30) u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z172,Z3677,Z7408,Z172⟩,⟨(R Z1039 u92 92),(R Z4885 u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1981,(R (R Z5510 u23 23) u87 87),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z6576 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z305,Z3878,Z7620,Z305⟩,⟨Z1316,(R Z5016 u96 96),Z1316,Z1316⟩,⟨Z2084,Z5627,Z2084,Z2084⟩,⟨Z2953,(R Z6849 u30 30),Z2953,Z2953⟩⟩,⟨⟨Z483,(R (R Z4260 u23 23) u87 87),Z483,Z483⟩,⟨Z1517,(R Z5126 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2315 109),Z5795,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3198 128),(R Z7055 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7324 u16 16),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,Z5285,Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z6268 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,Z3722,(R Z7455 u30 30),Z189⟩,⟨Z1102,(R Z4916 u78 78),Z1102,Z1102⟩,⟨Z2006,(R (R Z5540 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2748,(R Z6721 u92 92),Z2748,Z2748⟩⟩,⟨⟨(R Z351 u87 87),(R Z4012 u96 96),(R (R Z7739 u30 30) u92 92),(R Z351 u87 87)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5047 u120 120),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2174,(R Z5712 u96 96),Z2174,Z2174⟩,⟨(R u124 Z2987 124),Z6893,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z580,(R (R Z4403 u23 23) u87 87),Z580,Z580⟩,⟨(R u27 Z1579 27),(R Z5158 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2332 45),Z5837,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3246 128),(R Z7141 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R (R Z7355 u16 16) u92 92),(R u65 Z71 65)⟩,⟨Z931,(R Z4780 u120 120),Z931,Z931⟩,⟨(R Z1885 u108 108),Z5341,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2588 49),Z6350,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R (R Z7522 u30 30) u92 92),(R u65 Z232 65)⟩,⟨(R u88 Z1136 88),Z4943,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2044,(R (R Z5561 u23 23) u87 87),Z2044,Z2044⟩,⟨(R Z2784 u120 120),(R (R Z6770 u16 16) u30 30),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z386,(R Z4124 u78 78),(R Z7776 u30 30),Z386⟩,⟨Z1424,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1424,Z1424⟩,⟨(R u43 Z2221 43),Z5745,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6929 u16 16),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4516 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5182 u78 78),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5967 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3339,(R Z7191 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R Z7378 u16 16),Z139⟩,⟨Z997,(R Z4828 u96 96),Z997,Z997⟩,⟨Z1950,Z5396,Z1950,Z1950⟩,⟨(R Z2650 u60 60),Z6506,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z270,Z3829,Z7558,Z270⟩,⟨(R u27 Z1267 27),Z4982,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2061,(R (R (R Z5583 u23 23) u87 87) u120 120),Z2061,Z2061⟩,⟨Z2843,(R Z6797 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z414 1),Z4190,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1495,Z1495⟩,⟨(R u43 Z2244 43),(R Z5769 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),(R Z6996 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4574 u96 96) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,(R (R (R Z5225 u23 23) u87 87) u96 96),Z1770,Z1770⟩,⟨(R Z2483 u108 108),(R Z6062 u92 92),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3394,(R (R Z7255 u74 74) u92 92),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R Z7307 u16 16),(R u65 Z21 65)⟩,⟨Z812,Z4704,Z812,Z812⟩,⟨(R u107 Z1827 107),Z5267,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R Z6242 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3688,Z7417,Z176⟩,⟨(R Z1065 u23 23),(R Z4899 u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1985,(R (R Z5515 u23 23) u87 87),Z1985,Z1985⟩,⟨(R u113 Z2712 113),(R Z6584 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3882,(R Z7697 u30 30),(R Z323 u23 23)⟩,⟨Z1323,Z5021,Z1323,Z1323⟩,⟨Z2093,Z5638,Z2093,Z2093⟩,⟨(R Z2969 u60 60),(R Z6853 u30 30),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4284,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1554,(R Z5143 u78 78),Z1554,Z1554⟩,⟨(R u109 Z2320 109),(R Z5803 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R Z7066 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R Z7328 u16 16),(R u1 Z39 1)⟩,⟨Z905,(R Z4760 u78 78),Z905,Z905⟩,⟨Z1862,(R Z5299 u120 120),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z6282 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z193,Z3741,(R Z7459 u30 30),Z193⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z4923 u23 23) u87 87),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2021,(R (R (R Z5544 u23 23) u87 87) u96 96),Z2021,Z2021⟩,⟨Z2755,Z6725,Z2755,Z2755⟩⟩,⟨⟨Z357,(R Z4050 u78 78),(R Z7754 u92 92),Z357⟩,⟨(R u27 Z1366 27),(R Z5057 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2178,Z5720,Z2178,Z2178⟩,⟨Z2991,(R (R Z6908 u30 30) u74 74),Z2991,Z2991⟩⟩,⟨⟨Z589,(R (R Z4416 u23 23) u87 87),Z589,Z589⟩,⟨Z1588,(R Z5164 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2336 45),(R Z5853 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7160,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R (R Z7360 u16 16) u92 92),(R u1 Z91 1)⟩,⟨Z936,Z4792,Z936,Z936⟩,⟨Z1890,(R Z5363 u96 96),Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R Z6410 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3795,(R Z7527 u92 92),Z244⟩,⟨Z1141,(R (R Z4968 u23 23) u87 87),Z1141,Z1141⟩,⟨Z2049,(R (R Z5566 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2793,(R Z6775 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z390,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7783 u30 30),Z390⟩,⟨(R Z1439 u60 60),(R Z5079 u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2225 43),(R Z5754 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3115 45),Z6938,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4540 u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5193,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5990 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3357,(R Z7200 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z149,Z3644,(R Z7384 u16 16),Z149⟩,⟨Z1004,(R Z4859 u96 96),Z1004,Z1004⟩,⟨Z1962,(R (R (R Z5421 u23 23) u87 87) u96 96),Z1962,Z1962⟩,⟨(R Z2654 u60 60),(R (R Z6534 u30 30) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z283,Z3843,(R Z7592 u92 92),Z283⟩,⟨Z1290,(R Z4987 u120 120),Z1290,Z1290⟩,⟨Z2065,Z5603,Z2065,Z2065⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6808 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z460,(R Z4214 u96 96),Z460,Z460⟩,⟨Z1499,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1499,Z1499⟩,⟨(R u43 Z2251 43),(R Z5774 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3179 u64 64),(R Z7003 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z750,(R Z4582 u96 96),Z750,Z750⟩,⟨Z1775,(R (R Z5229 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z6074,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3415,(R (R Z7261 u30 30) u74 74),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7313 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4730,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1837,(R Z5271 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3708,(R (R Z7444 u30 30) u92 92),Z180⟩,⟨Z1077,(R Z4905 u78 78),Z1077,Z1077⟩,⟨Z1989,(R (R Z5520 u23 23) u87 87),Z1989,Z1989⟩,⟨(R u113 Z2719 113),(R Z6594 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,Z3886,Z7706,Z333⟩,⟨Z1340,(R Z5032 u120 120),Z1340,Z1340⟩,⟨(R Z2100 u120 120),Z5646,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z2973 124),Z6867,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4382 u23 23) u87 87) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5149 u78 78) u96 96),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),Z5816,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R Z7097 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R (R Z7344 u16 16) u30 30),(R u1 Z43 1)⟩,⟨Z920,(R Z4767 u78 78),Z920,Z920⟩,⟨Z1867,(R Z5309 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z6306,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,Z7474,(R u1 Z206 1)⟩,⟨(R u88 Z1125 88),Z4929,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2028,(R (R (R Z5549 u23 23) u87 87) u96 96),Z2028,Z2028⟩,⟨Z2770,(R (R Z6748 u16 16) u74 74),Z2770,Z2770⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4084 u96 96),(R Z7759 u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨(R u27 Z1385 27),(R (R Z5063 u78 78) u96 96),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R (R Z2204 u74 74) u108 108),Z5730,(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6921 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4452,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u96 96),(R Z5170 u78 78),(R (R (R Z1620 u87 87) u91 91) u96 96),(R (R (R Z1620 u87 87) u91 91) u96 96)⟩,⟨(R u109 Z2356 109),(R Z5859 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R (R Z7177 u16 16) u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R (R Z7365 u16 16) u30 30),(R u65 Z116 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z4817 u23 23) u87 87),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1918 109),(R Z5373 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),Z6422,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z3810,(R Z7533 u30 30),Z256⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R Z4972 u23 23) u87 87),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,⟨Z2053,(R (R Z5572 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2827,(R Z6783 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z394,(R Z4158 u78 78),(R Z7788 u30 30),Z394⟩,⟨(R Z1487 u30 30),(R (R Z5084 u78 78) u120 120),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2235 107),(R Z5759 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3124 45),(R Z6950 u30 30),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4556 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,(R Z5204 u120 120),Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z6006,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3375,(R (R Z7238 u74 74) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3658,(R Z7389 u16 16),Z160⟩,⟨Z1018,(R (R Z4864 u96 96) u120 120),Z1018,Z1018⟩,⟨Z1968,(R (R Z5425 u23 23) u87 87),Z1968,Z1968⟩,⟨(R u124 Z2668 124),(R Z6550 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z292,Z3861,(R Z7599 u30 30),Z292⟩,⟨(R Z1304 u91 91),Z5005,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2069,(R Z5610 u96 96),Z2069,Z2069⟩,⟨(R u49 Z2902 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z470,Z4222,Z470,Z470⟩,⟨Z1506,(R Z5116 u78 78),Z1506,Z1506⟩,⟨(R u45 Z2303 45),(R (R Z5779 u96 96) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7007 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z755,(R Z4588 u96 96),Z755,Z755⟩,⟨Z1779,(R (R Z5234 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R Z6106 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,(R Z7288 u74 74),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7318 u16 16),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4738,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R Z5276 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R (R Z6260 u16 16) u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3715,(R Z7449 u92 92),Z185⟩,⟨Z1093,(R Z4912 u78 78),Z1093,Z1093⟩,⟨Z1993,(R (R Z5535 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2731,Z6638,Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),Z3984,(R (R Z7735 u30 30) u92 92),(R Z347 u87 87)⟩,⟨(R Z1355 u92 92),Z5042,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5708 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2983 124),Z6872,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4392 u23 23) u87 87),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1573 27),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2328 109),(R Z5828 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3239 128),(R Z7131 u92 92),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R Z7349 u16 16),(R u65 Z64 65)⟩,⟨Z924,(R Z4774 u96 96),Z924,Z924⟩,⟨Z1876,(R Z5317 u96 96),Z1876,Z1876⟩,⟨Z2575,(R Z6316 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z225 65),Z3764,Z7480,(R u65 Z225 65)⟩,⟨(R u88 Z1132 88),Z4937,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2035,(R (R Z5557 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2780,(R Z6765 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u88 Z382 88),Z4104,(R Z7770 u30 30),(R u88 Z382 88)⟩,⟨(R u27 Z1416 27),(R Z5067 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2213 43),(R Z5739 u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R Z6925 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z4468,(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5176 u78 78),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2361 109),Z5868,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,(R (R Z7183 u16 16) u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7370 u16 16),(R u65 Z126 65)⟩,⟨Z989,(R (R (R Z4822 u23 23) u87 87) u120 120),Z989,Z989⟩,⟨(R u109 Z1931 109),(R (R Z5378 u96 96) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2634,Z6438,Z2634,Z2634⟩⟩,⟨⟨Z263,Z3825,Z7543,Z263⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z4977 u23 23) u87 87),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2057,(R (R (R Z5577 u23 23) u87 87) u120 120),Z2057,Z2057⟩,⟨(R (R Z2836 u87 87) u120 120),Z6787,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4172 u78 78),Z7797,(R u88 Z398 88)⟩,⟨(R Z1491 u30 30),(R (R Z5098 u78 78) u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2239 107),(R (R Z5764 u96 96) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3141 109),Z6963,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4568 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1755,(R Z5218 u120 120),Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6038 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3388,(R (R (R Z7248 u30 30) u74 74) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z164,Z3671,(R Z7401 u92 92),Z164⟩,⟨(R u88 Z1027 88),Z4871,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1975,(R (R Z5430 u23 23) u87 87),Z1975,Z1975⟩,⟨(R Z2677 u120 120),(R Z6569 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3874,(R Z7603 u30 30),(R Z297 u78 78)⟩,⟨Z1309,(R Z5012 u96 96),Z1309,Z1309⟩,⟨Z2077,(R Z5615 u96 96),Z2077,Z2077⟩,⟨(R u113 Z2937 113),(R Z6844 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z476,(R Z4240 u120 120),Z476,Z476⟩,⟨Z1513,(R Z5120 u78 78),Z1513,Z1513⟩,⟨(R u45 Z2310 45),(R Z5788 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3191,Z7024,Z3191,Z3191⟩⟩,⟨⟨Z767,Z4644,Z767,Z767⟩,⟨Z1784,Z5241,Z1784,Z1784⟩,⟨(R u113 Z2511 113),(R (R Z6172 u16 16) u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,(R (R Z7297 u16 16) u92 92),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7302 u16 16),(R u1 Z18 1)⟩,⟨Z776,(R Z4680 u120 120),Z776,Z776⟩,⟨(R u107 Z1815 107),Z5260,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R Z6218 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z173,Z3680,(R Z7413 u92 92),Z173⟩,⟨Z1042,Z4887,Z1042,Z1042⟩,⟨Z1982,(R (R (R Z5511 u23 23) u87 87) u96 96),Z1982,Z1982⟩,⟨(R u49 Z2693 49),(R Z6578 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z309,Z3879,(R (R Z7688 u30 30) u92 92),Z309⟩,⟨Z1317,(R (R Z5017 u96 96) u120 120),Z1317,Z1317⟩,⟨Z2086,Z5630,Z2086,Z2086⟩,⟨Z2963,(R Z6850 u30 30),Z2963,Z2963⟩⟩,⟨⟨Z512,(R Z4273 u96 96),Z512,Z512⟩,⟨Z1518,(R (R Z5138 u78 78) u96 96),Z1518,Z1518⟩,⟨(R u109 Z2316 109),Z5797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3199 128),(R (R Z7059 u16 16) u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R Z7325 u16 16),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,Z5291,Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z6270 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z190,Z3733,(R Z7456 u30 30),Z190⟩,⟨Z1105,(R (R Z4917 u78 78) u120 120),Z1105,Z1105⟩,⟨Z2017,(R (R Z5541 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2749,(R Z6722 u30 30),Z2749,Z2749⟩⟩,⟨⟨(R Z352 u87 87),Z4032,(R Z7742 u92 92),(R Z352 u87 87)⟩,⟨(R u27 Z1361 27),Z5049,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2175,(R (R Z5713 u96 96) u120 120),Z2175,Z2175⟩,⟨(R u124 Z2988 124),Z6895,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4404 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1582,(R Z5159 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2333 45),(R Z5839 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,Z7146,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3585,(R (R Z7356 u16 16) u92 92),(R Z87 u74 74)⟩,⟨Z932,Z4782,Z932,Z932⟩,⟨(R Z1887 u108 108),(R Z5342 u96 96),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2591 49),Z6358,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7523 u92 92),(R u65 Z233 65)⟩,⟨(R u88 Z1137 88),Z4946,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2046,(R (R (R Z5562 u23 23) u87 87) u120 120),Z2046,Z2046⟩,⟨(R Z2786 u120 120),(R Z6772 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4126 u78 78),(R Z7777 u30 30),(R u88 Z387 88)⟩,⟨Z1425,(R Z5075 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2222 43),(R Z5748 u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,(R Z6930 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z628 45),Z4533,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5185 u78 78),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5972,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3351,(R (R Z7192 u74 74) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z7379 u16 16),Z141⟩,⟨Z998,Z4837,Z998,Z998⟩,⟨Z1955,(R Z5404 u120 120),Z1955,Z1955⟩,⟨Z2651,Z6514,Z2651,Z2651⟩⟩,⟨⟨Z272,Z3830,(R (R Z7588 u30 30) u92 92),Z272⟩,⟨Z1279,Z4983,Z1279,Z1279⟩,⟨Z2062,(R (R Z5586 u23 23) u87 87),Z2062,Z2062⟩,⟨Z2846,Z6800,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4198 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1496,Z1496⟩,⟨(R u43 Z2246 43),(R (R Z5770 u96 96) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3151 109),(R Z6997 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4575 u96 96) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,(R (R Z5226 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2490 49),(R Z6066 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,(R (R Z7257 u30 30) u74 74),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R Z7309 u16 16),(R u65 Z22 65)⟩,⟨Z821,Z4708,Z821,Z821⟩,⟨(R u107 Z1828 107),(R Z5268 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),(R Z6244 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,Z3690,(R Z7434 u92 92),Z177⟩,⟨Z1067,(R Z4900 u120 120),Z1067,Z1067⟩,⟨Z1986,(R (R Z5516 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R Z6586 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z3883,(R Z7699 u30 30),Z328⟩,⟨Z1327,Z5023,Z1327,Z1327⟩,⟨(R Z2096 u120 120),(R Z5639 u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2970 u60 60),Z6857,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4290,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1563,(R Z5146 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2321 109),(R Z5807 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R Z7073 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R Z7329 u16 16),(R u1 Z40 1)⟩,⟨Z906,(R Z4761 u78 78),Z906,Z906⟩,⟨Z1863,Z5301,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R Z6286 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3756,Z7462,Z194⟩,⟨(R u88 Z1122 88),Z4924,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2023,(R (R (R Z5545 u23 23) u87 87) u96 96),Z2023,Z2023⟩,⟨Z2757,(R Z6732 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z360,(R Z4052 u78 78),(R Z7755 u92 92),Z360⟩,⟨(R u27 Z1367 27),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2198,(R Z5721 u120 120),Z2198,Z2198⟩,⟨Z2997,(R Z6917 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4418 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1591 27),(R Z5165 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2337 45),Z5855,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7173 u16 16) u74 74),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R (R Z7362 u16 16) u30 30),(R u1 Z92 1)⟩,⟨(R Z959 u23 23),(R (R Z4813 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1892 45),Z5365,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R Z6414 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3797,(R Z7528 u92 92),Z247⟩,⟨Z1146,(R (R (R Z4969 u23 23) u87 87) u96 96),Z1146,Z1146⟩,⟨Z2050,(R (R Z5567 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2795,(R Z6776 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u88 Z391 88),(R Z4146 u78 78),(R Z7784 u30 30),(R u88 Z391 88)⟩,⟨Z1466,(R Z5080 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R Z5755 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3117 45),Z6939,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z660 109),Z4548,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5194 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5992 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3359,(R (R Z7205 u74 74) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3649,(R Z7385 u16 16),Z152⟩,⟨Z1005,(R Z4860 u96 96),Z1005,Z1005⟩,⟨Z1964,(R (R Z5422 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u124 Z2662 124),(R Z6537 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z285,Z3847,(R Z7593 u92 92),Z285⟩,⟨Z1299,Z4989,Z1299,Z1299⟩,⟨Z2066,(R Z5604 u120 120),Z2066,Z2066⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6809 u30 30),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z465,(R Z4216 u96 96),Z465,Z465⟩,⟨Z1500,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R (R Z5775 u96 96) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7004 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z751,(R Z4583 u96 96),Z751,Z751⟩,⟨Z1776,(R (R Z5230 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u49 Z2496 49),Z6078,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,(R (R Z7263 u30 30) u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7314 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4732,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1840,(R Z5272 u96 96),Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,Z3710,(R Z7445 u92 92),Z181⟩,⟨(R Z1089 u87 87),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1990,(R (R (R Z5532 u23 23) u87 87) u96 96),Z1990,Z1990⟩,⟨(R u113 Z2720 113),Z6616,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,Z3976,Z7728,Z335⟩,⟨Z1342,Z5034,Z1342,Z1342⟩,⟨(R Z2101 u120 120),(R Z5648 u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z2975 124),Z6869,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4383 u23 23) u87 87) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5150 u78 78) u96 96),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2325 109),Z5818,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),(R Z7098 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z7346 u16 16),(R u1 Z44 1)⟩,⟨Z921,(R (R Z4770 u23 23) u87 87),Z921,Z921⟩,⟨Z1869,Z5312,Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R Z6310 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3761,Z7475,(R u1 Z207 1)⟩,⟨Z1126,(R Z4933 u120 120),Z1126,Z1126⟩,⟨Z2029,(R (R (R Z5550 u23 23) u87 87) u96 96),Z2029,Z2029⟩,⟨Z2777,(R (R Z6754 u74 74) u92 92),Z2777,Z2777⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4088,(R Z7760 u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u27 Z1386 27),(R Z5064 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R (R Z2205 u74 74) u108 108),Z5731,(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z6922 u16 16) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4464,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5171 u78 78),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2357 109),Z5862,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3321,(R (R (R Z7178 u16 16) u74 74) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R Z7366 u16 16) u30 30),(R u65 Z117 65)⟩,⟨(R Z985 u87 87),(R (R Z4818 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1924 109),(R Z5374 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z6426,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z3813,(R Z7534 u30 30),Z258⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R Z4973 u23 23) u87 87),(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨Z2054,(R (R (R Z5573 u23 23) u87 87) u120 120),Z2054,Z2054⟩,⟨Z2830,(R Z6784 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u88 Z395 88),(R Z4166 u78 78),(R Z7789 u30 30),(R u88 Z395 88)⟩,⟨(R Z1488 u30 30),(R Z5087 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2236 107),(R Z5760 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3134 109),Z6953,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4557 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1742,Z5206,Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z6008,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3382,(R (R Z7239 u30 30) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3665,(R Z7390 u16 16),Z161⟩,⟨(R u88 Z1021 88),(R Z4866 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1970,(R (R Z5426 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u124 Z2669 124),(R Z6552 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3866,(R Z7600 u30 30),(R Z294 u78 78)⟩,⟨Z1305,Z5006,Z1305,Z1305⟩,⟨Z2071,(R Z5611 u96 96),Z2071,Z2071⟩,⟨(R u113 Z2924 113),(R Z6840 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z471,Z4224,Z471,Z471⟩,⟨Z1507,(R (R Z5117 u78 78) u96 96),Z1507,Z1507⟩,⟨(R u45 Z2306 45),(R Z5782 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3185 128),Z7010,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z758,Z4616,Z758,Z758⟩,⟨Z1780,Z5236,Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z6118,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R Z7293 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R Z7321 u16 16),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4741 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1851,Z5277,Z1851,Z1851⟩,⟨(R u49 Z2529 49),(R Z6262 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z3716,(R Z7450 u92 92),Z186⟩,⟨(R Z1094 u87 87),(R Z4913 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1994,(R (R Z5536 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨Z348,(R (R Z3996 u23 23) u87 87),(R (R Z7736 u30 30) u92 92),Z348⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5043 u120 120),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5709 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2984 124),Z6875,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z565,(R (R Z4396 u23 23) u87 87),Z565,Z565⟩,⟨Z1575,(R (R Z5155 u78 78) u96 96),Z1575,Z1575⟩,⟨Z2329,Z5830,Z2329,Z2329⟩,⟨(R u128 Z3241 128),(R Z7138 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7351 u16 16),(R u65 Z65 65)⟩,⟨Z926,Z4775,Z926,Z926⟩,⟨Z1879,Z5326,Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z6320,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R Z7491 u92 92),(R u65 Z226 65)⟩,⟨(R u88 Z1133 88),(R (R Z4938 u23 23) u87 87),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2038,(R (R Z5558 u23 23) u87 87),Z2038,Z2038⟩,⟨(R Z2781 u120 120),(R Z6766 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z383,(R Z4108 u120 120),(R Z7771 u30 30),Z383⟩,⟨(R u27 Z1418 27),(R Z5068 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2214 43),Z5741,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6926 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z618,(R Z4513 u96 96),Z618,Z618⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5178 u78 78),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R Z5871 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3326,(R (R Z7184 u16 16) u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7371 u16 16),(R u65 Z127 65)⟩,⟨Z991,(R (R Z4824 u23 23) u87 87),Z991,Z991⟩,⟨(R u109 Z1936 109),(R Z5380 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2640,Z6442,Z2640,Z2640⟩⟩,⟨⟨Z267,Z3826,Z7552,Z267⟩,⟨Z1254,(R (R Z4978 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2058,(R (R Z5579 u23 23) u87 87),Z2058,Z2058⟩,⟨(R (R Z2837 u87 87) u120 120),Z6788,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4176 u78 78) u120 120),Z7803,(R u88 Z399 88)⟩,⟨Z1492,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1492,Z1492⟩,⟨(R u107 Z2240 107),(R Z5766 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3143 109),Z6965,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4570 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1756,Z5221,Z1756,Z1756⟩,⟨(R u128 Z2475 128),(R Z6040 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3390,(R (R Z7251 u74 74) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z165,Z3672,(R Z7402 u30 30),Z165⟩,⟨(R u88 Z1028 88),Z4876,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1976,Z5463,Z1976,Z1976⟩,⟨Z2681,(R Z6570 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),Z3875,Z7606,(R Z298 u78 78)⟩,⟨Z1310,(R Z5013 u96 96),Z1310,Z1310⟩,⟨Z2079,(R Z5616 u96 96),Z2079,Z2079⟩,⟨Z2942,(R Z6845 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z477,Z4246,Z477,Z477⟩,⟨Z1514,(R Z5121 u78 78),Z1514,Z1514⟩,⟨(R u45 Z2311 45),Z5789,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3195 128),(R (R Z7037 u16 16) u74 74),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z772,Z4648,Z772,Z772⟩,⟨(R u43 Z1789 43),(R Z5243 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z6178 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,(R (R Z7298 u16 16) u30 30),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34832 ok34832)
