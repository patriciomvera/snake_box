import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 882808891795603516) (lf 57349)) (node (lf 125355601207428) (lf 819738703521300504) (lf 125355601207428) (lf 125355601207428)) (node (lf 11658630518499183001628) (lf 837765196658720814) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12986944728738600517712) (lf 6936615357632695353352) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268778631) (lf 3408207) (lf 846767993437683750) (lf 10268778631)) (node (lf 1417261) (lf 102258474123292) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 1116992771602710582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 8781587002582412951560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114359947870348) (lf 3219847) (lf 9002857882564526833714) (lf 114359947870348)) (node (lf 105015105904783) (lf 819741997895434270) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 1004379691844468744) (lf 113813078204559) (lf 113813078204559)) (node (lf 15973843152) (lf 9002857861673805905932) (lf 15973843152) (lf 15973843152))) (node (node (lf 14563877001) (lf 107214866481210) (lf 14563877001) (lf 14563877001)) (node (lf 16577388723) (lf 954855485617045544) (lf 16577388723) (lf 16577388723)) (node (lf 9076798002143725928598) (lf 134155385176180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 137455329968316) (lf 846758097833033748) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 1204363) (lf 3522863) (lf 8707610890496253411364) (lf 1204363)) (node (lf 127005875364007) (lf 1116976278525280280) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705591) (lf 100059853537332) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 855771899257929736) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3408215) (lf 846770192460939306) (lf 11476770955)) (node (lf 59926672416781) (lf 5100797980) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135164195684672269221896) (lf 1008908579568877626) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016041) (lf 9002677717688710758412) (lf 16712016041) (lf 16712016041))) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 7674728344649111994430) (lf 29139004497941)) (node (lf 11215908654132681343016) (lf 9150485867354883948574) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573321) (lf 1004392886252634124) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724904574675183108148) (lf 1071944681774759950) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 33537051025429) (lf 1117002671837872200) (lf 33537051025429) (lf 33537051025429)) (node (lf 136351657033880) (lf 94563100688428) (lf 136351657033880) (lf 136351657033880)) (node (lf 15101272265) (lf 1004396186532397094) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 7231979442191768993812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 1044925280483147812) (lf 10000343173)) (node (lf 57727112224777) (lf 927828389891653660) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015844192414) (lf 116553870311476) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315693637) (lf 7010510420318724866056) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3539297) (lf 7231979454286396899370) (lf 11610988677)) (node (lf 846771849111306380) (lf 113258154016796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 113258154016832) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8560027917512914272268) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910035) (lf 878304192522305566) (lf 1677910035) (lf 1677910035)) (node (lf 102816619585683) (lf 783718697629237288) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 1062972117002059788) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 801728704534691860) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521357582479) (lf 136352529105016) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559979) (lf 1116987273641459756) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 1062965521945559082) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 1044925284241702948) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 7674701308757696561188) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 94562295316508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55531042054213) (lf 100060658925622) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449944167) (lf 7674647250169005228040) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3342701) (lf 1062952873400696880) (lf 96217938911367)) (node (lf 34637770743847) (lf 8264916051025648255006) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827885064449117683724) (lf 1117009263874179148) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324303) (lf 801717702841729036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1253401) (lf 1008913530458210348) (lf 1253401) (lf 1253401)) (node (lf 64325524299813) (lf 819747499614322728) (lf 64325524299813) (lf 64325524299813)) (node (lf 974871) (lf 116009483894820) (lf 974871) (lf 974871)) (node (lf 8523833451) (lf 8781388850795878055956) (lf 8523833451) (lf 8523833451))) (node (node (lf 417827) (lf 6420241640352802766872) (lf 417827) (lf 417827)) (node (lf 9224227823600260169882) (lf 9150539918246993887276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 1004407183125233724) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 1044928582776586282) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 1098981673909780540) (lf 155655)) (node (lf 30239321546759) (lf 900803493190172696) (lf 30239321546759) (lf 30239321546759)) (node (lf 35738356244535) (lf 954858784151830574) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714698912) (lf 6051198663690790535176) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13490004101) (lf 3539279) (lf 1062940778772693030) (lf 13490004101)) (node (lf 59926672416811) (lf 123151745187868) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503843527) (lf 954865381221597242) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 720657313635139596) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1543675923) (lf 3408255) (lf 7674701321951836094524) (lf 1543675923)) (node (lf 131404458746023) (lf 837756396404949022) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 1004393985495842824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255348851) (lf 7674728317161321299980) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946378259) (lf 13086851136) (lf 1946378259) (lf 1946378259)) (node (lf 12282290327) (lf 954855488435683368) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 116009482977316) (lf 8120901717) (lf 8120901717)) (node (lf 134156258083004) (lf 1044916484390125588) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1089541) (lf 3260721) (lf 6936741473815424745508) (lf 1089541)) (node (lf 1035923583082487942) (lf 8265096191712208519192) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 34638307647519) (lf 1008908577555300404) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990887) (lf 6272631650169745866760) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3359067) (lf 1044928579018031146) (lf 13624270987)) (node (lf 59927477723149) (lf 136347495432220) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035271) (lf 954873077803057216) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 801728703997820940) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 1116999920173121560) (lf 9002947961154144174142) (lf 46732801187861)) (node (lf 1369129474381430824) (lf 86869874933790) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101206735) (lf 1004396184787566604) (lf 15101206735) (lf 15101206735)) (node (lf 16712114405) (lf 6936741461720796839950) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478164998020038606868) (lf 136352529055820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638710399027) (lf 819749694476828716) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 1004407181648838694) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 7674728321559367811092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 7010564478907416199204) (lf 11074117765)) (node (lf 128104447402149) (lf 86869874556956) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592317) (lf 113258154016820) (lf 4362592317) (lf 4362592317)) (node (lf 6778560549) (lf 6936741458422261956616) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 8707746001783609655338) (lf 9961448981879698046982)) (node (lf 1062952877763625100) (lf 1117015860944044060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893197963) (lf 1117015860944044096) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 747674507178983436) (lf 1941613) (lf 1941613))) (node (node (lf 2080563207) (lf 1008913529518686238) (lf 2080563207) (lf 2080563207)) (node (lf 102266796662930) (lf 783718702595293224) (lf 102266796662930) (lf 102266796662930)) (node (lf 102762974726248130400632852) (lf 122605076348942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1062937482922655764) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 954846689523630104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001394393267) (lf 7822320301741961707564) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827019) (lf 116011093688368) (lf 1827019) (lf 1827019)) (node (lf 3326221) (lf 91270202916902) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 7674728330355460833316) (lf 11208417415)) (node (lf 102816082665643) (lf 1008900880973791260) (lf 102816082665643) (lf 102816082665643)) (node (lf 97926681115943859833552900) (lf 1116992771199598646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 7231970428395444469768) (lf 7449927751) (lf 7449927751))) (node (node (lf 10805698701) (lf 3482023) (lf 1044939574134423600) (lf 10805698701)) (node (lf 61027123585067) (lf 783713200876404766) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 136347898544204) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943791) (lf 936825693676109836) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330573011789929414664) (lf 1008913530592428078) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11363716799950764785684) (lf 7600896320263237877800) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777863) (lf 14161281072) (lf 1777863) (lf 1777863)) (node (lf 2056427) (lf 6936723450620822208532) (lf 2056427) (lf 2056427))) (node (node (lf 88253503491431971867082756) (lf 9150359763266782461976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026781) (lf 1116987274044571692) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305045) (lf 1071986468652433516) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 103364830920752) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 1044949473497514064) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1008889885857677336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 900815591442022446) (lf 35738356211759) (lf 35738356211759)) (node (lf 942181) (lf 8707529810309797806088) (lf 942181) (lf 942181))) (node (node (lf 110512261243017) (lf 3342673) (lf 7231970444888118886438) (lf 110512261243017)) (node (lf 33538124898317) (lf 100059853537308) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 8265042167208377647162) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 666609713886167052) (lf 16712016103) (lf 16712016103))) (node (node (lf 10134659219) (lf 3539327) (lf 7674728343549600366652) (lf 10134659219)) (node (lf 1071961176664260774) (lf 900806791725056030) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 936823494854443016) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 8707908114877520871436) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959644179) (lf 123151745310784) (lf 3959644179) (lf 3959644179)) (node (lf 9076653868811560468630) (lf 783720896652492844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 950363985986175012) (lf 6510288921) (lf 6510288921)) (node (lf 115457101795695841518534718) (lf 7010564470111323176980) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 8560054952304818077732) (lf 4630585349)) (node (lf 26940786663461) (lf 1008889887871205400) (lf 26940786663461) (lf 26940786663461)) (node (lf 96114251527134608856891438) (lf 5100798004) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1990851) (lf 7010501413119470108680) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3539291) (lf 8707664936990316838954) (lf 1155085)) (node (lf 130303739125925) (lf 1008916274136809500) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 113254932774976) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 1062937482385784844) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 13086752796) (lf 9003074071839315427408) (lf 117108257235077)) (node (lf 63225610018867) (lf 954849990877544478) (lf 63225610018867) (lf 63225610018867)) (node (lf 1712329) (lf 1004406080392364044) (lf 1712329) (lf 1712329)) (node (lf 1117027414004498644) (lf 7231970431693979353102) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1302559) (lf 113262784921678) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 8264979109117012951084) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 950357389318963242) (lf 761883) (lf 761883)) (node (lf 3326211) (lf 747687708834709540) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3195197) (lf 7010609514903689986084) (lf 13221798021)) (node (lf 11342749833) (lf 837761893560287260) (lf 11342749833) (lf 11342749833)) (node (lf 565315) (lf 1117015860944044084) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8560054936911655288840) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706443) (lf 3228009) (lf 846774590507466800) (lf 13892706443)) (node (lf 26941189349391) (lf 756691603112132638) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 109959619117128) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194458083372) (lf 765688905688498188) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 10268893319) (lf 107213658521640) (lf 10268893319) (lf 10268893319)) (node (lf 1089973376620322962) (lf 954855485616848936) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8117540287063797563540) (lf 87970863112212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130805) (lf 6272631656766815633428) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805829785) (lf 6346391613663047041048) (lf 10805829785) (lf 10805829785)) (node (lf 105015911211163) (lf 927836086473424940) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 116011630624816) (lf 2056403) (lf 2056403)) (node (lf 3227925) (lf 1044926383753330726) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852209157) (lf 3408201) (lf 8707800041680603316260) (lf 40133852209157)) (node (lf 129205167038635) (lf 837765192095219740) (lf 129205167038635) (lf 129205167038635)) (node (lf 1026937276696404162) (lf 1008906378532192310) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 8781496930589865377800) (lf 16577798375) (lf 16577798375))) (node (node (lf 14027071631) (lf 3309941) (lf 936856480001851440) (lf 14027071631)) (node (lf 61027123585039) (lf 9150368773764572102686) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465358) (lf 1008919574685155406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1076488969238724782) (lf 8560090967907697573900) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805780631) (lf 116561319460916) (lf 10805780631) (lf 10805780631)) (node (lf 11437260579116744491030) (lf 927833887450071080) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 116011094507580) (lf 2023635) (lf 2023635)) (node (lf 16846332141) (lf 765693303735009300) (lf 16846332141) (lf 16846332141))) (node (node (lf 88255274414894044026257412) (lf 819738698689445912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221977645) (lf 95665967759406) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 6272523563778688778248) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 127554087092272) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 6567788577942053109796) (lf 1597573)) (node (lf 127005338443943) (lf 9150485864056349065240) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956079) (lf 954858786970566702) (lf 69823350956079) (lf 69823350956079)) (node (lf 942187) (lf 765699906710355976) (lf 942187) (lf 942187))) (node (node (lf 2885787659) (lf 3473749) (lf 7231979452087373643814) (lf 2885787659)) (node (lf 26941055082509) (lf 1008908577555300380) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 927843786276061242) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 7231790286609372577804) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013756563) (lf 878288798956634136) (lf 8560226102284798001212) (lf 12013756563)) (node (lf 26941189365801) (lf 1008893184392560670) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 1044957718224109576) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 8781316789903305113614) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 109964249628744) (lf 12550660251) (lf 12550660251)) (node (lf 16711491737) (lf 9150368781461153497132) (lf 16711491737) (lf 16711491737)) (node (lf 15101272277) (lf 1062965521542905892) (lf 15101272277) (lf 15101272277)) (node (lf 8120967233) (lf 7674692292762348781588) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 846766893926055972) (lf 2483200005)) (node (lf 57727649128487) (lf 819741997224149020) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911243935) (lf 136347495432244) (lf 105015911243935) (lf 105015911243935)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 8560136020396645777450) (lf 9887797121270128132100)) (node (lf 103915460010125) (lf 123151745384476) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 8456339520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 738667307924226060) (lf 15906726091) (lf 15906726091))) (node (node (lf 954846693886673028) (lf 123158389325852) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92487031319406406334308386) (lf 774711499179786280) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1745107) (lf 1004410478438940684) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 738678309751390228) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777367054) (lf 116556688949315) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94905178124558541550665770) (lf 94563100786732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614427) (lf 1004407181917274154) (lf 614427) (lf 614427)) (node (lf 3211529) (lf 846766900637040676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 8707709969688055742500) (lf 2617319431)) (node (lf 1044928033423917192) (lf 1116985074618007580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630403) (lf 8264979114614571089974) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 882780298319101960) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 3178861) (lf 855787287454646320) (lf 11745353871)) (node (lf 61026184060967) (lf 774706000816341022) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132458639373) (lf 9150593976835685220424) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 7231889365801174908940) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546503) (lf 94563100622883) (lf 10671546503) (lf 10671546503)) (node (lf 29140480991253) (lf 7379517376979811090472) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 950352989795991572) (lf 974937) (lf 974937)) (node (lf 16712114393) (lf 7010501419716539875348) (lf 16712114393) (lf 16712114393))) (node (node (lf 123156108132504) (lf 9150296712871999160344) (lf 123156108132504) (lf 123156108132504)) (node (lf 9224227824150620029098) (lf 8265069181109560524844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 127557509644336) (lf 2056347) (lf 2056347)) (node (lf 3424537) (lf 801734202898137130) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152082650513412) (lf 3375437) (lf 765703199339659302) (lf 9740205152082650513412)) (node (lf 1053944579064430763) (lf 954858784151683100) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1026937276495052932) (lf 8265096208204882935862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 8707718961494147710984) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027071625) (lf 3424633) (lf 1062963868517138480) (lf 14027071625)) (node (lf 91277957943849737030778894) (lf 1008893184392462366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967755) (lf 1117009264277127252) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906709713) (lf 7674692288364302270476) (lf 15906709713) (lf 15906709713))) (node (node (lf 10268876937) (lf 13087260724) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544503480342) (lf 92367432974376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826967) (lf 122608298491966) (lf 1826967) (lf 1826967)) (node (lf 16443613373) (lf 7231889370199221420052) (lf 16443613373) (lf 16443613373))) (node (node (lf 125905692565637) (lf 1116976278525083672) (lf 125905692565637) (lf 125905692565637)) (node (lf 95507501207548606221221916) (lf 9150404811357684154414) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1827023) (lf 7674476113383164837896) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 846774597218435122) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 936852087324147772) (lf 90117)) (node (lf 125355869642884) (lf 837753097870065688) (lf 125355869642884) (lf 125355869642884)) (node (lf 12685107373) (lf 900815587818078254) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714764496) (lf 7010402333927667777544) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11342520455) (lf 3440975) (lf 855775192826642470) (lf 11342520455)) (node (lf 26941055131685) (lf 4295393308) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893181639) (lf 900822184887844922) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841))) (node (node (lf 114359947870344) (lf 3416479) (lf 8560145031993947045938) (lf 114359947870344)) (node (lf 131404458746027) (lf 8264961087021922041886) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 87970057707528) (lf 131405532717199) (lf 131405532717199)) (node (lf 15973810384) (lf 7231979437793722482700) (lf 15973810384) (lf 15973810384))) (node (node (lf 7969714099905612644488) (lf 1008913531397734458) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292327) (lf 1008898681950797864) (lf 12819292327) (lf 12819292327)) (node (lf 1777753) (lf 1004393987374891044) (lf 1777753) (lf 1777753)) (node (lf 137455329837244) (lf 855765297221992468) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 1597579) (lf 3178801) (lf 9002758795676143108132) (lf 1597579)) (node (lf 127005338427527) (lf 83571340050456) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576082975) (lf 1008906378532012084) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 936836692550746120) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3424599) (lf 855777391849898026) (lf 13624254603)) (node (lf 33538124849165) (lf 113254932676636) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877768) (lf 1116994970625966138) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638012073) (lf 738678309214519308) (lf 15638012073) (lf 15638012073))) (node (node (lf 46731190542357) (lf 107212584878104) (lf 8560172060188781084734) (lf 46731190542357)) (node (lf 11215908654132681343016) (lf 900806795349000222) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027448521) (lf 950350790235832332) (lf 14027448521) (lf 14027448521)) (node (lf 16712114419) (lf 6936714440123032567822) (lf 16712114419) (lf 16712114419))) (node (node (lf 33537050976269) (lf 109964250038344) (lf 33537050976269) (lf 33537050976269)) (node (lf 136351657033880) (lf 1008900880973856812) (lf 136351657033880) (lf 136351657033880)) (node (lf 16711950553) (lf 122606686961702) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 7674701299961603538964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 1062939679261065252) (lf 11074084997)) (node (lf 57727649128457) (lf 954849988058529820) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015844126878) (lf 123151745384500) (lf 105015844126878) (lf 105015844126878)) (node (lf 7315693605) (lf 7674593206973476683784) (lf 7315693605) (lf 7315693605))) (node (node (lf 94567463469188) (lf 3162467) (lf 8560145027595900534826) (lf 94567463469188)) (node (lf 1062952877763674276) (lf 1008922871206674460) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 1008922871206674496) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 8707601870102859120652) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080579607) (lf 107212987432990) (lf 2080579607) (lf 2080579607)) (node (lf 133603213631667) (lf 783718698434543656) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 1071979316256817164) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 846764700808478740) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014166282391) (lf 774702701744455704) (lf 105014166282391) (lf 105014166282391)) (node (lf 138001528627387) (lf 94566456229932) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810635) (lf 1062972119015325738) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 1062939682751217700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 8560145024297365651492) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 900814488306286620) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 46734412128261) (lf 927841584031465526) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 8707664918298619166728) (lf 7986815079) (lf 7986815079))) (node (node (lf 113811198828687) (lf 3162479) (lf 1071960072789655600) (lf 113811198828687)) (node (lf 25841409253391) (lf 9150359766565317345310) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 116556688949324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 846753699786522636) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1261021641035644936) (lf 107213927465004) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 64325524299797) (lf 837761893963087912) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038938879508502) (lf 122606553661476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833403) (lf 9002749779680795328532) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 774702703086764056) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 954857687458938924) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1004417078730031164) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 1062942981286101034) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 1062953976402378814) (lf 548871)) (node (lf 56628540203047) (lf 83567984508952) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 1008901980485582894) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976446263456) (lf 666607514862911496) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11342651529) (lf 3211601) (lf 1071947978161651750) (lf 11342651529)) (node (lf 33538124898341) (lf 136347495333916) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 1008908577555349562) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 6051198665889813790732) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812111379) (lf 3441023) (lf 8560145037491505184828) (lf 1812111379)) (node (lf 131403384938639) (lf 8264979101420431556638) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 950352988990685192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 8707745985290935238668) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378251) (lf 113262784528448) (lf 1946378251) (lf 1946378251)) (node (lf 16577388711) (lf 9150593959243499175976) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 122606552743972) (lf 5973385241) (lf 5973385241)) (node (lf 8523833455) (lf 1062930883168043028) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 872488965) (lf 3309873) (lf 7010528450110397169700) (lf 872488965)) (node (lf 1035927981128999046) (lf 9150539907251877609496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 69823216672815) (lf 1116994970222805044) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892547) (lf 738665108900970504) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3391835) (lf 1062942977795948586) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 8456241180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 1008916274136809536) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 846764700271607820) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371454885892) (lf 107212585287704) (lf 8707908142365311565886) (lf 83418980840616371454885892)) (node (lf 1369129474381414440) (lf 8265069173412979130398) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1712335) (lf 116007872364556) (lf 1712335) (lf 1712335)) (node (lf 16712114389) (lf 846754799298150414) (lf 16712114389) (lf 16712114389))) (node (node (lf 10478164998020038606860) (lf 13087260748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638710399019) (lf 8264961094718503436332) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 1044957720237375526) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 8781532965983954173972) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 8560090981101837107236) (lf 13221601413)) (node (lf 11342766217) (lf 783718697226534940) (lf 11342766217) (lf 11342766217)) (node (lf 4362592305) (lf 1008922871206674484) (lf 4362592305) (lf 4362592305)) (node (lf 15906709733) (lf 7010528434717234380808) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593105863866925062) (lf 3342691) (lf 8560226092389193351210) (lf 9961593105863866925062)) (node (lf 1433647) (lf 123153758814236) (lf 1433647) (lf 1433647)) (node (lf 1053955576127045770) (lf 123153758814272) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 59930564993069) (lf 6936723446222775697420) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3691241495) (lf 1116979577059827742) (lf 3691241495) (lf 3691241495)) (node (lf 133053390700723) (lf 837761893560385576) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510330671253) (lf 1004407180038225934) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131113) (lf 1071944682177413140) (lf 8121131113) (lf 8121131113))) (node (node (lf 8191210140627843104910) (lf 1008889885857382424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399583387) (lf 8265042159511796252716) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056415) (lf 122608163455024) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 801732003874881574) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8560172045895129923620) (lf 13356032135)) (node (lf 96218878664843) (lf 1116987273641295900) (lf 96218878664843) (lf 96218878664843)) (node (lf 125908377215173) (lf 100064014368822) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 7674692286165279014920) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026924173) (lf 3178869) (lf 1062953972912341040) (lf 14026924173)) (node (lf 61026049810447) (lf 7379481342685233922078) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 8265096221399022469198) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040911055) (lf 1044912086343614476) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261056275853262856) (lf 1116999921649516590) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11363716799950764670996) (lf 8264979106917989695528) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023641) (lf 14966587440) (lf 2023641) (lf 2023641)) (node (lf 2056379) (lf 8560036929110215540756) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414894044227608610) (lf 774702707247513624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064504365) (lf 837765192095268910) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843421) (lf 5460866824533992112136) (lf 1843421) (lf 1843421)) (node (lf 3522845) (lf 104464342564912) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1062977066146562152) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1116976278525181976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211743) (lf 1008901980485681198) (lf 35738356211743) (lf 35738356211743)) (node (lf 827459) (lf 9002677715489687502856) (lf 827459) (lf 827459))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 8560136018197622521894) (lf 7379454317793297612932)) (node (lf 59927477723179) (lf 1008906378532012060) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120453701) (lf 900822188511789114) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 6567707499954620760076) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403094675) (lf 3178881) (lf 8560172059089269456956) (lf 10403094675)) (node (lf 1071952929991475342) (lf 86866519392286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 950373879711924232) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 9003056020057410568204) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959644171) (lf 123158389325888) (lf 3959644171) (lf 3959644171)) (node (lf 12282306713) (lf 783720897457799212) (lf 12282306713) (lf 12282306713)) (node (lf 8120901705) (lf 1004407181514620964) (lf 8120901705) (lf 8120901705)) (node (lf 8523817057) (lf 9002812830075578630164) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 8707628904894762926116) (lf 1409392645)) (node (lf 22542605918217) (lf 1116976278928293912) (lf 22542605918217) (lf 22542605918217)) (node (lf 96114251527134608856825886) (lf 113254932676660) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1089999768121016514) (lf 7231862342004387381256) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 42333143932939) (lf 3318163) (lf 7010609518202224869418) (lf 42333143932939)) (node (lf 103915460059277) (lf 1117002666804314140) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035209) (lf 116553870311488) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 1098966279404814348) (lf 7181262891) (lf 7181262891))) (node (node (lf 83572884127876) (lf 109964249595932) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439150206995) (lf 9150593953745941037086) (lf 32439150206995) (lf 32439150206995)) (node (lf 1843409) (lf 950363984375562252) (lf 1843409) (lf 1843409)) (node (lf 2023543) (lf 8560136005003482988558) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 1008922877850550356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 67624193450027) (lf 9150422824656682041388) (lf 67624193450027) (lf 67624193450027)) (node (lf 1007699) (lf 950362886877184042) (lf 1007699) (lf 1007699)) (node (lf 3350935) (lf 765702107344224292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3244349) (lf 7231970443788607258660) (lf 7231862348606289805445)) (node (lf 15637749925) (lf 92363272028188) (lf 15637749925) (lf 15637749925)) (node (lf 581699) (lf 123153758814260) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 8707628889501600137224) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 3260777) (lf 855781789896425520) (lf 10671480967)) (node (lf 61026184060971) (lf 8264898036627138740254) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710733) (lf 927851482857455688) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941739) (lf 6567806579146423091212) (lf 1941739) (lf 1941739))) (node (node (lf 12282175639) (lf 1008913530189774888) (lf 12282175639) (lf 12282175639)) (node (lf 33538661834789) (lf 1008898681950601256) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406036) (lf 122606285127700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130793) (lf 738671705970737172) (lf 16712130793) (lf 16712130793))) (node (node (lf 123705863954585) (lf 711652307498156056) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001528610987) (lf 1008900880974053420) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 122608700391472) (lf 1728667) (lf 1728667)) (node (lf 3293461) (lf 1071947981517602854) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 8707908128071660404772) (lf 40134926082057)) (node (lf 102816082649227) (lf 95661806960668) (lf 102816082649227) (lf 102816082649227)) (node (lf 954873085387358340) (lf 100064014467126) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 7231979435594699227144) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805682313) (lf 3252619) (lf 1044942872669356080) (lf 10805682313)) (node (lf 91276186993368266130636814) (lf 783713205037154334) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929432590) (lf 1117005965742243918) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960233) (lf 8707664920497642422284) (lf 16040960233) (lf 16040960233))) (node (node (lf 10268893321) (lf 123151745187875) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578662) (lf 954855485616947240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 104464342736958) (lf 1728663) (lf 1728663)) (node (lf 16846332093) (lf 6567806583544469602324) (lf 16846332093) (lf 16846332093))) (node (node (lf 95119098552453) (lf 837753097467363352) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738221977629) (lf 6863008546213539004462) (lf 35738221977629) (lf 35738221977629)) (node (lf 1040479) (lf 630578717843881992) (lf 1040479) (lf 1040479)) (node (lf 3473695) (lf 129753110380592) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 6936723459416915230756) (lf 1138823)) (node (lf 100616656707719) (lf 900803496814116888) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956063) (lf 9150593962542034059310) (lf 69823350956063) (lf 69823350956063)) (node (lf 876611) (lf 87970057420808) (lf 876611) (lf 876611))) (node (node (lf 2885804043) (lf 3490133) (lf 8707718977986822127654) (lf 2885804043)) (node (lf 59926672416805) (lf 1116994970222805020) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 8265096210403906191418) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 7674512144379207122956) (lf 15638241449) (lf 15638241449))) (node (node (lf 7748434236364146507923) (lf 107212584681496) (lf 8707800054874742849596) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1116979577060065310) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010252525640) (lf 950340894631034892) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 66528305913909) (lf 747685508603494414) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550627475) (lf 927851487487967304) (lf 12550627475) (lf 12550627475)) (node (lf 12215189656) (lf 783720901618548780) (lf 12215189656) (lf 12215189656)) (node (lf 14564368585) (lf 1062972118612672548) (lf 14564368585) (lf 14564368585)) (node (lf 211114689232960) (lf 8560136008302017871892) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 855774093315014692) (lf 4630683653)) (node (lf 57727112241161) (lf 86865713807388) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015642808479) (lf 8456241204) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047258181) (lf 9002749773083725561864) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017453136196747268) (lf 3473761) (lf 8707709972986590625834) (lf 81000834017453136196747268)) (node (lf 130304812884133) (lf 136347495530524) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262138234951729288) (lf 954876376337989696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 6567779557548658819084) (lf 15906726059) (lf 15906726059))) (node (node (lf 116558232961156) (lf 136352529055772) (lf 116558232961156) (lf 116558232961156)) (node (lf 92487031301390908245950482) (lf 8264916056523206393896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 1044951121422778380) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 747685509006147604) (lf 8523800631) (lf 8523800631))) (node (node (lf 86441664369572064459407374) (lf 116561319805012) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665754) (lf 927836086473326636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 950367284923760682) (lf 1007643) (lf 1007643)) (node (lf 3227913) (lf 855774099891798052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 8781496945983028166692) (lf 4764803079)) (node (lf 1400875) (lf 92367432777756) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 9150422830154240180278) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 936823494652854280) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892837519) (lf 3195245) (lf 882808885621522480) (lf 13892837519)) (node (lf 34637904994319) (lf 774706001621647390) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551661581) (lf 1008916276150272072) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941677) (lf 8560054939110678544396) (lf 1941677) (lf 1941677))) (node (node (lf 12282224791) (lf 94563100811308) (lf 12282224791) (lf 12282224791)) (node (lf 64324987412517) (lf 819747496258879528) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 116008409235476) (lf 729111) (lf 729111)) (node (lf 16712016089) (lf 7231862348601457147924) (lf 16712016089) (lf 16712016089))) (node (node (lf 303139) (lf 711652312464211992) (lf 303139) (lf 303139)) (node (lf 9224227824150620029082) (lf 9150512896649229615148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956932425629850) (lf 127558314950704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473689) (lf 846770199171924010) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 6936741474914936373286) (lf 79791760605869319544422404)) (node (lf 1053937981860438154) (lf 1008901980485435420) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1630279) (lf 954863185017077814) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015))) (node (node (lf 87970460827784) (lf 3449251) (lf 1071971067906097200) (lf 87970460827784)) (node (lf 105015105904807) (lf 1116979577059967006) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 1117015861346893920) (lf 131405666967751) (lf 131405666967751)) (node (lf 130857723298000) (lf 8560136003903971360780) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14563877013) (lf 107214598045750) (lf 14563877013) (lf 14563877013)) (node (lf 12819292339) (lf 7822320299542938452008) (lf 12819292339) (lf 12819292339)) (node (lf 2023623) (lf 116011631378500) (lf 2023623) (lf 2023623)) (node (lf 16443482301) (lf 8707628896098669903892) (lf 16443482301) (lf 16443482301))) (node (node (lf 94569275629700) (lf 83571339853848) (lf 94569275629700) (lf 94569275629700)) (node (lf 11658630518499585720364) (lf 837765192497971246) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1826975) (lf 8707493781512778776584) (lf 1826975) (lf 1826975)) (node (lf 3195173) (lf 855781796473192498) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 1044938478381236284) (lf 155653)) (node (lf 1368103) (lf 8264979098121896673304) (lf 1368103) (lf 1368103)) (node (lf 12685099180) (lf 95662612414510) (lf 12685099180) (lf 12685099180)) (node (lf 8302034753247350751392) (lf 7674485120582419595272) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10268778629) (lf 3457359) (lf 882796790993518630) (lf 10268778629)) (node (lf 33538393350187) (lf 109955995041820) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503794375) (lf 102259682181178) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 9003074032256896827400) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 114359947853960) (lf 3359103) (lf 9002866889763781591090) (lf 114359947853960)) (node (lf 131403384971407) (lf 9150404802561591132190) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 116009215262728) (lf 131405532684431) (lf 131405532684431)) (node (lf 15839592656) (lf 8560145011103226118156) (lf 15839592656) (lf 15839592656))) (node (node (lf 1269787) (lf 107214866989114) (lf 1269787) (lf 1269787)) (node (lf 12819292311) (lf 92367433072680) (lf 12819292311) (lf 12819292311)) (node (lf 6510288981) (lf 950352990869733412) (lf 6510288981) (lf 6510288981)) (node (lf 137454792966332) (lf 882786895388868628) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 1597587) (lf 3211569) (lf 765702099828031524) (lf 1597587)) (node (lf 819750800968704134) (lf 8265069170114444247064) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823216705583) (lf 100064014286900) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 1044923083607834632) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3490135) (lf 882798990016774186) (lf 10403045515)) (node (lf 59927477723173) (lf 116553870213148) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485861384) (lf 109956263641152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 765699906978791436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801155093) (lf 954870333587488792) (lf 8707746012778725933118) (lf 46732801155093)) (node (lf 1369121227842879528) (lf 1008893184392658974) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14027448521) (lf 1004393985764278284) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 7010501416418004992014) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478020865789331144716) (lf 113262784528460) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16644374680) (lf 1116987273641361452) (lf 16644374680) (lf 16644374680)) (node (lf 15101272217) (lf 1004406082137194534) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 8560145015501272629268) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 1098968476816900132) (lf 13221568645)) (node (lf 11342766245) (lf 1008893184392282140) (lf 11342766245) (lf 11342766245)) (node (lf 105015575691422) (lf 8456339508) (lf 105015575691422) (lf 105015575691422)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3195235) (lf 7674728333653995716650) (lf 1171471)) (node (lf 1062944631225090188) (lf 1117009263874179100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 1117009263874179136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 9002749775282748817420) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677910023) (lf 900827138461597726) (lf 1677910023) (lf 1677910023)) (node (lf 133602945163411) (lf 783718699239850024) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632900) (lf 950352989393338382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 855771900063236116) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014166282383) (lf 83567178907672) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399648939) (lf 900814488574951468) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056413) (lf 1071972721200316458) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 1098968479770247204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 8707718976887310499876) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 94563100622876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681079912863791333380) (lf 954863182198341686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 9002812823478508863496) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600842271574514024582) (lf 3211631) (lf 1098981670956531760) (lf 7600842271574514024582)) (node (lf 61026049810471) (lf 774706005782396958) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 1117015860944044108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538450182190) (lf 855760899175481356) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10330573011789929414664) (lf 95662008336430) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64324987297813) (lf 7379535391378320605224) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 116009618112550) (lf 1777875) (lf 1777875)) (node (lf 8255266875) (lf 747678905225494548) (lf 8255266875) (lf 8255266875))) (node (node (lf 29140078370853) (lf 7822194189957278826520) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026805) (lf 9150593961442522431532) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241820701) (lf 1044951124778221630) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 1098971778305130538) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 1071961175657136190) (lf 155659)) (node (lf 88858040197222780681601030) (lf 927825091357048856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 1116988373153087534) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 6567707497755597504520) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3244369) (lf 8560090982201348735014) (lf 13490135177)) (node (lf 24741897609229) (lf 8456142876) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777927) (lf 1116994970222854202) (lf 15503777927) (lf 15503777927)) (node (lf 13282196222757367775272) (lf 6124985642184786214924) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3422724115) (lf 3473791) (lf 8707718990081450033212) (lf 3422724115)) (node (lf 131404458745999) (lf 9150422816960100646942) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 116007603929096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 8560226075896518934540) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959660571) (lf 116561319460928) (lf 3959660571) (lf 3959660571)) (node (lf 105015642841255) (lf 1008898683964227624) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 950362886474530852) (lf 6510288969) (lf 6510288969)) (node (lf 8523800639) (lf 1098959680723877908) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 7231889378995314442276) (lf 1409359877)) (node (lf 1035927981531652230) (lf 954846692342661144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 69823216672799) (lf 102263037575220) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 6567779555349635563528) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3440987) (lf 1098971775351783466) (lf 13624500363)) (node (lf 103915460059301) (lf 927851479636181020) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906181) (lf 1117002666804314176) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 882793497290637324) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371656237060) (lf 107212987154460) (lf 9003056047545201262654) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 8265096195010743402526) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 122604942131212) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205973) (lf 855761998687109134) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663780156267462668) (lf 1008919579315667022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064487979) (lf 819749698637578284) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 116009885630506) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 8707800032884510294036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 8707664933691781955620) (lf 11074183301)) (node (lf 15637749927) (lf 92362466721820) (lf 15637749927) (lf 15637749927)) (node (lf 4362575921) (lf 1117009263874179124) (lf 4362575921) (lf 4362575921)) (node (lf 16443580645) (lf 7231889363602151653384) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 3178857) (lf 8707908131370195288106) (lf 10671480971)) (node (lf 26941189349415) (lf 136347898544156) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 136347898544192) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639370194860933164) (lf 7010510422517748121612) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10268893331) (lf 1116979577060089886) (lf 10268893331) (lf 10268893331)) (node (lf 133053122240658) (lf 92363272126504) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704470204565) (lf 87970863013908) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164312) (lf 1098966279941685268) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140627843072142) (lf 1116976278524887064) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001394393259) (lf 9150485875051465343020) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826971) (lf 116011227922480) (lf 1826971) (lf 1826971)) (node (lf 3293455) (lf 846768000148668454) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 8707745998485074772004) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 94566456066076) (lf 129204361732267) (lf 129204361732267)) (node (lf 117111478853765) (lf 8265042165009354391606) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 8560136001704948105224) (lf 6912794663) (lf 6912794663))) (node (node (lf 10805698697) (lf 3228021) (lf 1071961172301299760) (lf 10805698697)) (node (lf 61027123585063) (lf 7822203200455068467230) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465414) (lf 954876379156611150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 1062926485121531916) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261056275853246472) (lf 107214061682734) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1499191) (lf 900812289283194920) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 116010423418930) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 8707610881700160389140) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274378863047984037892) (lf 783709902341521432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504349) (lf 95661807009838) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810645) (lf 720652915320127496) (lf 1810645) (lf 1810645)) (node (lf 3359007) (lf 107762877497392) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 6272640672762163413028) (lf 1138821)) (node (lf 100617059377319) (lf 83571339952152) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956087) (lf 95665967956014) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 738678308946083848) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3391829) (lf 8707709970787567370278) (lf 1138699)) (node (lf 59926403964941) (lf 100064014286876) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 1008908577555447866) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 6936642381429482881036) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013707411) (lf 3277185) (lf 8707746011679214305340) (lf 12013707411)) (node (lf 1071961176664260750) (lf 927828389891932190) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 936823495659749384) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 9003074034455920082956) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 136352529055808) (lf 10671579283) (lf 10671579283)) (node (lf 16711606441) (lf 783720898263105580) (lf 16711606441) (lf 16711606441)) (node (lf 5973286937) (lf 1004417077119418404) (lf 5973286937) (lf 5973286937)) (node (lf 8523817025) (lf 7010609506107596963860) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 9002776810074652622884) (lf 2483134469)) (node (lf 57727112241189) (lf 756691601501437980) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309487) (lf 116553870213172) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3375457) (lf 7231970447087142141994) (lf 42334217805837)) (node (lf 130304812884139) (lf 109959619084316) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 123151745384512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 6125057699778824273932) (lf 16040960235) (lf 16040960235))) (node (node (lf 954846693886673028) (lf 13086851100) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 63225878454323) (lf 1008893186406088734) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728595) (lf 1004407179904008204) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 8707709957593427836942) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613777399830) (lf 1117009268907638868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 67623924949035) (lf 837764097147093036) (lf 67623924949035) (lf 67623924949035)) (node (lf 679963) (lf 1004406082405629994) (lf 679963) (lf 679963)) (node (lf 3547567) (lf 90170691289124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3162431) (lf 7674692301558441803812) (lf 1105927)) (node (lf 128104447385737) (lf 954855485616750620) (lf 128104447385737) (lf 128104447385737)) (node (lf 614467) (lf 136347898544180) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 846751500763267080) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222791) (lf 3309929) (lf 1062947375842476080) (lf 11745222791)) (node (lf 34637904994343) (lf 756691607272882206) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162629) (lf 8265096218100487585864) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726061) (lf 6936741460621285212172) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546515) (lf 107213659029544) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834773) (lf 92367432876072) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 950349691261059092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238745) (lf 6567779561946705330196) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15100813471) (lf 711652308303462424) (lf 15100813471) (lf 15100813471)) (node (lf 102816351084699) (lf 1116987273641558060) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 116012436029488) (lf 2056395) (lf 2056395)) (node (lf 3375385) (lf 1098969579281874982) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061028098481635332) (lf 3457353) (lf 9003056033251550101540) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 900815587817930780) (lf 129205167055019) (lf 129205167055019)) (node (lf 1026930679425286276) (lf 8265069186607118663734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 7674701293364533772296) (lf 15638257831) (lf 15638257831))) (node (node (lf 14026907785) (lf 3375481) (lf 1062957271447273520) (lf 14026907785)) (node (lf 91277957943850287122169894) (lf 819741997224329246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 9150593983432754987092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960209) (lf 7010609501709550452748) (lf 16040960209) (lf 16040960209))) (node (node (lf 88520954912905) (lf 123151745310772) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578646) (lf 1008898681950699560) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827015) (lf 116011228725310) (lf 1827015) (lf 1827015)) (node (lf 16846266557) (lf 6936741465019331723284) (lf 16846266557) (lf 16846266557))) (node (node (lf 125905692598437) (lf 83567179104280) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221912093) (lf 819750793988456494) (lf 35738221912093) (lf 35738221912093)) (node (lf 778271) (lf 6936606350433440595976) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 130852622024752) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 7010510435711887654948) (lf 1204359)) (node (lf 127005875314855) (lf 954846689524023320) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148527) (lf 1008901982499110958) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 801728703729385480) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3539285) (lf 9003056034351061729318) (lf 9597722763)) (node (lf 33538393350157) (lf 102263037575196) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874249) (lf 954865384040333370) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 8559955859918876213260) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 878301993096364056) (lf 8707908141265799938108) (lf 1220629)) (node (lf 35737416622121) (lf 86869874835486) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 1004384090159480844) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13724918087124272316500) (lf 87970460073998) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550627467) (lf 954873085252239432) (lf 12550627467) (lf 12550627467)) (node (lf 16644489384) (lf 837764092583641132) (lf 16644489384) (lf 16644489384)) (node (lf 16711885013) (lf 1071979317867429924) (lf 16711885013) (lf 16711885013)) (node (lf 1729451534196670528) (lf 8707709960891962720276) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 882795691481890852) (lf 4630814725)) (node (lf 26940786647049) (lf 900806791724777500) (lf 26940786647049) (lf 26940786647049)) (node (lf 860289795624386718) (lf 1008916274136809524) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7047258149) (lf 747672308155727880) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121271134789636) (lf 3490145) (lf 8781496949281563050026) (lf 9887797121271134789636)) (node (lf 130303739076749) (lf 8456339484) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 1008919572671742016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 6936714439023520940044) (lf 16846282987) (lf 16846282987))) (node (node (lf 116558434312324) (lf 13087260700) (lf 116558434312324) (lf 116558434312324)) (node (lf 92487031319405306755432466) (lf 9150359772062875484200) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 1044957718492545036) (lf 1990867) (lf 1990867)) (node (lf 16712130803) (lf 765699907515662356) (lf 16712130803) (lf 16712130803))) (node (node (lf 88521357615247) (lf 1117015865977405536) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 954857684640202796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 950373881993625642) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293449) (lf 882795697656070180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 9002857874867945439268) (lf 2617368583)) (node (lf 32438747504683) (lf 783720896249823260) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613893) (lf 837769594705231926) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1044909887320358920) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892968591) (lf 3244397) (lf 936852081955274800) (lf 13892968591)) (node (lf 61027123601455) (lf 7379472335485979164702) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947140) (lf 1117002667207360584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 8707628891700623392780) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159239) (lf 1008900880973791267) (lf 12282159239) (lf 12282159239)) (node (lf 64324987412501) (lf 7600878305864728363048) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 122605479002132) (lf 679959) (lf 679959)) (node (lf 1121531563521933528) (lf 8560027921910960783380) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 319523) (lf 756688304577249304) (lf 319523) (lf 319523)) (node (lf 9224227824150619963546) (lf 927836089694666796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321749) (lf 129756532932656) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 855777398426681386) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152083657170950) (lf 3457357) (lf 7010528451209908797478) (lf 9740205152083657170950)) (node (lf 1053944578930204810) (lf 1116988373152940060) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5302198343) (lf 9150593966940080570422) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 936836692953890952) (lf 3506553) (lf 1062977062656868400) (lf 936836692953890952)) (node (lf 96218744414351) (lf 86869874737182) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 116009886015530) (lf 114912858267791) (lf 114912858267791)) (node (lf 15973843176) (lf 8707709956493916209164) (lf 15973843176) (lf 15973843176))) (node (node (lf 10805780617) (lf 1008913531129298998) (lf 10805780617) (lf 10805780617)) (node (lf 12282388647) (lf 8265042157312772997160) (lf 12282388647) (lf 12282388647)) (node (lf 1630359) (lf 127557510103144) (lf 1630359) (lf 1630359)) (node (lf 15906611389) (lf 9002776801278559600660) (lf 15906611389) (lf 15906611389))) (node (node (lf 125355869667493) (lf 819738699360550936) (lf 125355869667493) (lf 125355869667493)) (node (lf 11658630518499585654812) (lf 8264979110216524578862) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1843297) (lf 6272532570977943535624) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1098976176351641650) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 1062952876890751036) (lf 90119)) (node (lf 30239724216359) (lf 837753102030815256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 927837185984954414) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 720657313366704136) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11342520453) (lf 3490127) (lf 1044926379994775590) (lf 11342520453)) (node (lf 26941055131661) (lf 5100699676) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 927843783054721082) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 6936615359831718608908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1204243) (lf 3383707) (lf 7231979464182001549372) (lf 1204243)) (node (lf 105015105872015) (lf 819742002056183838) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 1004392885984198664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 8707718963693170966540) (lf 1990771) (lf 1990771))) (node (node (lf 2080612379) (lf 109964249595968) (lf 2080612379) (lf 2080612379)) (node (lf 16577454263) (lf 8265096200508301541416) (lf 16577454263) (lf 16577454263)) (node (lf 5973385289) (lf 1004396186398179364) (lf 5973385289) (lf 5973385289)) (node (lf 1126034063100707004) (lf 936830091722620948) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 873778601320824964) (lf 3244337) (lf 6567806592340562624548) (lf 873778601320824964)) (node (lf 1035927981531660455) (lf 927825094578389016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 69823216705567) (lf 102258876825652) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3539287) (lf 936842186350526506) (lf 11476787339)) (node (lf 59926403915789) (lf 123151745286172) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 927851479636181056) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 87970325856268) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 29139004465157) (lf 1008913529116033048) (lf 8560226103384309628990) (lf 29139004465157)) (node (lf 1369129474381430828) (lf 1116979577060163614) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206735) (lf 950352989259120652) (lf 15101206735) (lf 15101206735)) (node (lf 16443662549) (lf 6936723447322287325198) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164980977407000588) (lf 123158389325900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1531963) (lf 94566456131628) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 950363986120392742) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 9002866873271107174420) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 6936777502612443775012) (lf 10000375941)) (node (lf 92919941079177) (lf 1116979577059786780) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356260913) (lf 1008919572671742004) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564517) (lf 765686706665242632) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863667727) (lf 3228003) (lf 8560172049193664806954) (lf 43433863667727)) (node (lf 1062952877763674252) (lf 116556688949276) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772278987) (lf 116556688949312) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 6272640659568023879692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691192343) (lf 954870333990141982) (lf 3691192343) (lf 3691192343)) (node (lf 133603213598867) (lf 8264925063722461151272) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 1004396184921784334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117028513516142774) (lf 882793497827508244) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8191075032088930599054) (lf 83567984214040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399648923) (lf 7600959372857044434988) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 1098994318964588586) (lf 1810587) (lf 1810587)) (node (lf 3293453) (lf 765703206855852070) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 9002866882067200196644) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 954857684640038940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 1008906378532094006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 7010609499510527197192) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722761) (lf 3285391) (lf 882809985133166640) (lf 9597722761)) (node (lf 34637770743823) (lf 6862972508620426952734) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523139599) (lf 123153758814284) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943823) (lf 882782497342357516) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261056275853262868) (lf 107214061174830) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11363464594523139899412) (lf 837761894768394280) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827033) (lf 116009886548010) (lf 1827033) (lf 1827033)) (node (lf 2056435) (lf 6567788569145960087572) (lf 2056435) (lf 2056435))) (node (node (lf 55528894308389) (lf 8264916047727113371672) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026797) (lf 1008900882987483180) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241755165) (lf 1044957721847988286) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 97867272699952) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 1098982773421408318) (lf 548875)) (node (lf 88859811120685952419553314) (lf 954846689523925016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956091) (lf 95665967857710) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 7674512142180183867400) (lf 876645) (lf 876645))) (node (node (lf 13490266249) (lf 3293521) (lf 9002812839971183280166) (lf 13490266249)) (node (lf 59926403964965) (lf 837769590141796380) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 102263037624378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 6272559594774731063308) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3422773267) (lf 3506559) (lf 8781505966376422457404) (lf 3422773267)) (node (lf 855780147877691534) (lf 837756400565698590) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 122604673695752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8707800028486463782924) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959676955) (lf 123151745286179) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841239) (lf 1116985075021316136) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 1004406082002976804) (lf 8120967257) (lf 8120967257)) (node (lf 8523735103) (lf 6936777493816350752788) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 7674611236765148987428) (lf 2483101701)) (node (lf 1384489) (lf 9150593950447406153752) (lf 1384489) (lf 1384489)) (node (lf 69823216607263) (lf 109955995140148) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 6936714436824497684488) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 6936777505910978658346) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 954873077803057180) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 109959619084352) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 1044923083876270092) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235091) (lf 13086654492) (lf 8707800059272789360708) (lf 117108257235091)) (node (lf 32439284441139) (lf 9150539910550412492830) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101206729) (lf 950362884863918092) (lf 15101206729) (lf 15101206729)) (node (lf 16443547861) (lf 7010609502809062080526) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020038557708) (lf 1117005970372755534) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 67624059232299) (lf 837764092986343468) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007709) (lf 122606955397162) (lf 1007709) (lf 1007709)) (node (lf 3318163) (lf 8707908119275567382548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 9002812838871671652388) (lf 13221666949)) (node (lf 128104447402121) (lf 819747494782369820) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441187619047702576) (lf 116556688949300) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 7674611221371986198536) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222795) (lf 3211625) (lf 9003074050948594499626) (lf 11745222795)) (node (lf 34637904994347) (lf 6862945487022662680606) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928551710789) (lf 1008916274136842312) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 8707610877302113878028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671562903) (lf 107212987940894) (lf 10671562903) (lf 10671562903)) (node (lf 133053390676114) (lf 92364077432872) (lf 133053390676114) (lf 133053390676114)) (node (lf 9003002018649834406084) (lf 116009215361044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554793) (lf 6125057704176870785044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140077751713934) (lf 83571339657240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911276715) (lf 900814491930394668) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 122608297689136) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 855775199403425830) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3342663) (lf 8560226089090658467876) (lf 1122313)) (node (lf 102815948431499) (lf 95661001654300) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377182341) (lf 900819989488533558) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 8707709954294892953608) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026924169) (lf 3277173) (lf 1098982770468175920) (lf 14026924169)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 9150593980134220103758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040714415) (lf 1098955282677366796) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893333) (lf 13086752820) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 92364077531176) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 122607493185586) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414891845003001860) (lf 8264925054926368129048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064438813) (lf 1008901980485484590) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 6051162634893771505672) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 114359947362352) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 747687701318516772) (lf 1204357)) (node (lf 96218610196615) (lf 8265042148516679974936) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356146207) (lf 8265096203806836424750) (lf 35738356146207) (lf 35738356146207)) (node (lf 942183) (lf 747685508200841224) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3424597) (lf 8781496947082539794470) (lf 1006739467)) (node (lf 33538393350181) (lf 102258876825628) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874309) (lf 102263037722682) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 7010429357724455305228) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013723795) (lf 107212584484888) (lf 8781532987974186729532) (lf 12013723795)) (node (lf 1071961176664227982) (lf 954849988058808350) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 1004417075240370184) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 6936642382528994508814) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 13087260736) (lf 10671579275) (lf 10671579275)) (node (lf 16711606425) (lf 8264925065921484406828) (lf 16711606425) (lf 16711606425)) (node (lf 8120901657) (lf 1044957720103157796) (lf 8120901657) (lf 8120901657)) (node (lf 8523620417) (lf 7231970434992514236436) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 801730896981262372) (lf 4630618117)) (node (lf 26940786663433) (lf 783713199668314140) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309471) (lf 123151745286196) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797112474035109892) (lf 3408225) (lf 7674692304856976687146) (lf 9887797112474035109892)) (node (lf 130303739125901) (lf 116553870311452) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 136347495530560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 6272631652368769122316) (lf 16846266603) (lf 16846266603))) (node (node (lf 116558434312338) (lf 116561319460892) (lf 116558434312338) (lf 116558434312338)) (node (lf 92484965266054652776169490) (lf 1116979577463177246) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 696403) (lf 950367282910494732) (lf 696403) (lf 696403)) (node (lf 8121147447) (lf 8781496933888400261134) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613777399822) (lf 116556688949283) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94902964506261946789871642) (lf 900814488306450476) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007691) (lf 950363986388828202) (lf 1007691) (lf 1007691)) (node (lf 3178761) (lf 801730904363253796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 8560136017098110894116) (lf 1006706695)) (node (lf 15637749897) (lf 1008898681950502940) (lf 15637749897) (lf 15637749897)) (node (lf 1614019) (lf 837769590544482358) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 855758700152225800) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706439) (lf 3342697) (lf 1098976173398310960) (lf 13892706439)) (node (lf 26941189316623) (lf 6420241643651337650206) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 954873080621727816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 7010528436916257636364) (lf 1941733) (lf 1941733))) (node (node (lf 12282159251) (lf 107213926957100) (lf 12282159251) (lf 12282159251)) (node (lf 64325524299827) (lf 819747495453573160) (lf 64325524299827) (lf 64325524299827)) (node (lf 729159) (lf 1004392886789505044) (lf 729159) (lf 729159)) (node (lf 16712114409) (lf 6936714443421567451156) (lf 16712114409) (lf 16712114409))) (node (node (lf 15100813465) (lf 8264852997332330070040) (lf 15100813465) (lf 15100813465)) (node (lf 7010609527555859234970) (lf 94566456328236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 122609505796144) (lf 1663131) (lf 1663131)) (node (lf 3408153) (lf 93469226172458) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 9003074047650059616292) (lf 9740205143286557491204)) (node (lf 837765199746654346) (lf 95662612267036) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8412670170696942895236) (lf 927841587252805686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 8560145008904202862600) (lf 16577847527) (lf 16577847527))) (node (node (lf 14027071629) (lf 3408249) (lf 1044949469739221040) (lf 14027071629)) (node (lf 91277957943850287122137102) (lf 86865713987614) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 1008922873220038740) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040927441) (lf 7231970430594467725324) (lf 16040927441) (lf 16040927441))) (node (node (lf 10805780629) (lf 123158389325876) (lf 10805780629) (lf 10805780629)) (node (lf 11437512780695877238806) (lf 1116985074618204200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023647) (lf 104464342835262) (lf 2023647) (lf 2023647)) (node (lf 16443613405) (lf 7010528441314304147476) (lf 16443613405) (lf 16443613405))) (node (node (lf 125905424130181) (lf 1008889885857579032) (lf 125905424130181) (lf 125905424130181)) (node (lf 33538661785629) (lf 8264961095818015064110) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843423) (lf 7010393326728413020168) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 134151156957232) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 8560036937906308562980) (lf 1597575)) (node (lf 100617059360903) (lf 1008889885857775640) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576148511) (lf 1116988373556199470) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 846764700003172360) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3359063) (lf 801734195516145706) (lf 10403029131)) (node (lf 59927477755949) (lf 109955995140124) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877828) (lf 9150593969139103825978) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016073) (lf 8707529812508821061644) (lf 16712016073) (lf 16712016073))) (node (node (lf 29139004465171) (lf 107212584779800) (lf 8781713131959281877052) (lf 29139004465171)) (node (lf 35737416605737) (lf 8265042151815214858270) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791060552) (lf 950349690724188172) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13724918087124272316468) (lf 846764700405825550) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 837756402512576650) (lf 1008916280780783688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16644489368) (lf 94562295382060) (lf 16644489368) (lf 16644489368)) (node (lf 14564368537) (lf 950352991003951142) (lf 14564368537) (lf 14564368537)) (node (lf 211114286383168) (lf 9002857866071852417044) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 936838887815643172) (lf 9463472261)) (node (lf 57727649128485) (lf 86866519113756) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015844192430) (lf 109959619084340) (lf 105015844192430) (lf 105015844192430)) (node (lf 7852630117) (lf 6936723444023752441864) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 3514795) (lf 9002857878166480322602) (lf 11610988683)) (node (lf 130304812884109) (lf 1117005965339246620) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443753096) (lf 1117005965339246656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 7010501415318493364236) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 107212987334686) (lf 1237015) (lf 1237015)) (node (lf 92487031319406406267060242) (lf 774711503340535848) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728659) (lf 1062965519932293132) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 87970862727188) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014166282395) (lf 123158389571680) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559987) (lf 1008900880973955116) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827037) (lf 1044951123436044330) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 936838893184614436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 7231979450987862016036) (lf 4765048839)) (node (lf 58827026571307) (lf 94561490010140) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734412161093) (lf 900819985864589366) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1062924286098276360) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3309933) (lf 1044938474622779440) (lf 96217938911371)) (node (lf 61026184060943) (lf 7822194193255813709854) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 1008922871206674508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 9002776796880513089548) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 1008900880973979692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 8264961092519480180776) (lf 33538661720085) (lf 33538661720085)) (node (lf 581655) (lf 1062972117538930708) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 8707601874500905631764) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 8264898033328603856920) (lf 352291) (lf 352291)) (node (lf 9224218816401005428890) (lf 8265096202707324796972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321741) (lf 129757338239024) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 882798996190953514) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205152083657170948) (lf 3359055) (lf 8707628905994274553894) (lf 9740205152083657170948)) (node (lf 1053944579064422538) (lf 95665967710236) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 4899528711) (lf 1008906380545622070) (lf 4899528711) (lf 4899528711)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959))) (node (node (lf 114358739894408) (lf 3187075) (lf 1099008059235991600) (lf 114358739894408)) (node (lf 131403384971431) (lf 6863008537417445982238) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967695) (lf 950336496316022792) (lf 131405666967695) (lf 131405666967695)) (node (lf 130857723298000) (lf 8781496932788888633356) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14563942553) (lf 107214598553654) (lf 14563942553) (lf 14563942553)) (node (lf 12282388631) (lf 900812292907139112) (lf 12282388631) (lf 12282388631)) (node (lf 2023575) (lf 129757338665068) (lf 2023575) (lf 2023575)) (node (lf 137455329968348) (lf 801722100888240148) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1026915284316102788) (lf 8264961083723387158552) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11658617006051033448476) (lf 9150422825756193669166) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510288977) (lf 639585917098639368) (lf 6510288977) (lf 6510288977)) (node (lf 3260709) (lf 855787294031331388) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p36342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0a8cfd19f09b648163bc8e7ea4071de48d3ce7b1bf239fc26d91a6a4030cfc1298e7d048a390c33391ff07fa39841178e5b0406188431a86570cba196c73f8e7b1d06114438583571cd6232c727895b014209f41e08e75064a0dbc8fac827041e47863d5880892b7256c07f48cba3ea1ab440b861d0f66232a19fce5b05020cfc8f08e4e867f0a041298e7d048a390c33391ff07fa39841178e5b24020cfc74092030406188431a86570cba196c13e8e7f1cf63a0c14f86ab08a21c2c735861d0782231473a87a706de201c107520387fa398472d8049009a37e470782a1053a0d7473f8e6b0d971de4741433fa4020a041228e4323fe0ff4730822f0d8209ec18283031c0a39d402e836f041a201440387a30f4e219446687a51062231419f820300520124028804d1bf239ec707809708a20434008433f84a639f41228e430cce0ff4730822f0c6a195c32e865b1cfe39ec74184510e161a2430e833f0e361b2c0028468a4030a0472d80150142080c6fc8657054239fa8ffc851048a460a8fec6cf23f7136c8fcd17b1cf521461658e5b048a094c72182d905ae3a0470286c1014e1c7613d82b10e09141622c80670a0a19e424743fd87fa383c02688510406188c38e9134a3ef0a2414f91a1a342393a38ec1150e3947d63568262a3e70dec73a485187fa383c11788511c9e091412991d31c86460c73e836d23a2199c89a880f0e221e8c74188cd0c721a243a48e2302ee0e7a35bc6b70d72176a8e8c28123a2396a8f8ce4f1cb6460c167838d1ce9474e7278281045e474c72d485187fa383c08a804d10a21c741a44851855a39ac1408115009a08bc72d83cf04de39d422388510c62009c02a824504a6390c73e82d50cce47be10891ed8646479640288ff1045214608a804d226a1c761c9813287fb08bc72d871d1c9e479414082ad055e39ac6fc81a306c63a0c1228e4323da0f3c73a82d5088e0c8c41287a710a20ff28f6c7111cd6396c1a5837b1cea111c54b51eb804209bc1a751e5a3ca1884311865b1d060d8c73583c5069e47a6010827ca3cb080c00a801723ca479e1a7862d04f9479610191e3009237e472d83cf078a39d473581a3088e29828f1c0491bf2005472d829d054239ac73f91d9878a46f238ece5b23b21c748f0c287051237e473f8049239f195c101471da39e0db48ec82531cfa096c1229183045e396c38e86571cfe1ab413191df901e47363d1882306491c768ee8e830c72396c1018017009201441a68df91cf61c1c8e68543101e1e8c475874b0e39477632d87110406005c1a651d984b608bc140824504a6460c73e91d91cfe1ab431b826323b7203c3d188d922a947661408e5b05760af47358df9239a475e40787a31046113419151d5889a0ff28e7c25b045e396c8e7828123a709141298e43230639f4333820f100e1e9c40891d1a39a098c6fc86ad057a39fa8e7c25b045e396c12282531c86460c73e8667041e201c3d38811239a37e402482030cae39fc356828904c5473604c828704c1472e40391c9920220428e3c013002a08a48e2c62704f5470e086833687f3068c04c829107f209848dd884ea383115c028865d08e946fe22b80510cba11da8dec6bb04f91f4e3d787d2a37723fc40751b9841e0ce48dbc807120220c28dac01b04f546ce8cb82668f8b1f148d8c8f310d146be388834ea35b014432e81fea35723748d4c8f30ff9469e5d083591c6a080c0fe8e5b04a609144ac8e7ca34b1b14056827ca347045438883c5069d46861e28e6aa33b196c388834f002e080a4adc0a70d06080c310865704f60c1437f4959a33a390c34182391742199c165895912b6005c014804900a201346fc80ff1cf6383c31d919f1c9e0c14381519f81321f043d18805101e083c130836d065e0e9c1a48e608f831f0443280bb025211a28cece43172a460c8cdc2d705b2381474080a723331b0413d51978d9e203c47f88d8a32b0d241a580170c46080a8c9c5e90b3218128c8c1df00ba0b8c108518f920e1fb28c6c7110e61380e71a8e6b06be383a6ffc0590cce08426fec0ad0bb50b9e1738dfd1c960b447014dfd85b60b3c6fe42e79cae37fc1738e46a317029c35d827ea31319ec35a86f0a30f157c0b4518591d221d28c1ce431cb60b347274e3b847208c471b4e13a306384c1ac8e3aa3070d741ad8e08895b17e48b244a7895a129c2c051818ede1db4319517fa2a6073c8bec197004d12fe2428487045912e625f8569097145ee22b854d0cb211e28bcc6bf0d7a176a8bbc8b70d1f240c44a468d8d1e18343465175832e02ba8b9c5e50a8e45c60d3916f912e23ec3f2516d8bc2069c300916b8fc6240c45b51698986137a8b3c76b04d2100c1ee5165890614328b1ce551c7e0b5473351618d8209fa8afc16b22bb1fb448387d4a2b71fd445f890ea2b306341f683baa2af1b142ed488b879602ac13e43d98932119428f88671202222a1ebc3d90bb20f5a8aac6ad0d99454e0aa8195039d4546185822ca29f453c54c83e714d1453e1f483f517611b762fa818722851b5636a86dd0c6545360cc81c8a29710248a4c32f06e9451e2bd856b012212ea8a2c32f07ca0da28a1c413227945060c1913f81160e7289ec14b036944ee04f80a30bb544e63109137809a080a174c1df05d20eac1315135822a0d32899c1db03d9) (ReplayFast.packedGroup 6 0x2ec00a805123c609f473d8e61074e1144322854303c21c2c086833d105e1e8c3e78865025602d4234410982120a040fe81091cb6195c73f82a1053e37e45438e6a821307dc73582671d061e2400b8029009237e40288e7b009a0424707410b91fe20ba084c5430c8a068c05d8e5b1a2a3444084840107fe111c1d38e7502161f4c0868e6106f60d22085c7070e1639841bd834c8213150c322845110a61eac3e8886911da04ac096846708d21c84084810b0b2a136426887090b7a22c40b587b58f6a1f7a3e9c72102561f4c47851db8cae08023c4c2010cae1e228d3c3091ce91e2613381f70f031e042e28788a33f115c23c519780d616025d0c8e711dd2d1636683230f5f214446d41f784ce3a0c05d89591cf619143d786571cfe2a1c6fc84db17420ab472781f706692a1e02482b903f50cd635681df0132136c19a47af84ce3a0c4ac8e7b0c8a11440fe8201055a0ae415d8029009a393c0fb8df91cfe383c0ef80990d5a136c2a1826508d2203c47f886484cf196c13387af1cd60ab40fe48c580ca08a2428c90110491f1e1658e5b05b20b5c7408e050f83029c8b047af84ce0cfc157865b056208046fc8e7f017601440268e7b1c1e136c0d18a86867f196c0fe42678cb607f432d8267067e0b1c0248200867f393c1338e7f0d5a07dc0ef82b912b237e473d809909b6190419ad19704c9099e727865b057639ac13383a7075a39848d78017040107de7278e5b23060b440fb80651c09099e15e8df9057639ac72781df0cb602ec72d82010026013470781f7089a0fe20fbce4f1cb60b2c8c182d3045219ec74040bb867e07dc1d383350f8e0a041338201002e1ebc74180bb235e0ac415d8e611c9e0eb473547af866a099c100804d1c1e01246fc8029002e1f1c14089591cf6114419f81f7074e19141ae83631cc239ac1a482ad057647c47278e7f0f5e026426d826523761f02133c7c705020cd419f81f70cae099c72788511bf20ae473583ad23f63982428c7c705020cd432b82671c9e39fc32d8e830f5e07e431a861f12b239ec228833f006e026426d86cf11b223743d187ab101e21a413284690596460c2a085430452383c00e813a8f8f0cd472d81fd03f6195c0248e7f168a1f1a19ac851045e0cfc0fb83a71cb609141298e431cfa199c19a865b0406005c014804900a201348d78df91cf6383c73084510c760d5473588c51c9e460c143919e918b0cfc0fb83a70cb6080c00b91af1cc2013470780491bf2014400a8e5b04fa1aec73f82a1234d0cd61298e7d10a20cfc0fb8e83066a39848ed8e6b23f60d8c72792031c1d0cd61298e7d0c720914721866710a208bc19f81f7066a0cbc1ae8e0f009a080c32b865d1cfe39ec22892031c9e460c356820f0c3a201c48088c4a40744e4026833f03ee0e9c13e91f58142256a8edc851067e07dc1d3840490a30cfc0fb828110a2393c8fa8e61048a094c8c18e7d23f639ac15c82bb1bf239fc04c86ad0c6e476c13251fb874e0eac73a837b06960d2438881151d060d8c70751f590a2393c140833f03ee0cbc1d68e6b05720aec6fc8e7f01321ab48e5ce4f045e09141298e43230639f4333820f23960992428c1f3050208bc19f81f705620ab41578e7f1cd637e48fa8e6106aa21441ab832f1c1e3a0c122825323f6390c73e8667041e18dc40686d10f671ecc47051f5867e07dc1f2822f074e396c90181151c1e0d8c7418711048a094c1a58e431cfa0db41bd91f4a4070cfc0fb83e5045e0e9c72d834906da0914129837b1c8639f48face750cce0b548fa8322a3ab23fc402433f83ba390c12281df1c9e0cfc13391b38cae0ac40fe433f83c239840ef8e4f0502478c0fd426781761f1c19f8e8283ef396c0fb8267050207f40fd8657009239fc5a2c2a11bf1099e0fb8e5b04ce195c0fe820105760af41588017009a39ac6fc8e4f1c1e0d8c1aa81a31d063984388834d23e2474440787a3109e4752133c1f712b239ec2288e7f01763a0c31f87af0f8e0cfc7278b45040200a4024804d1bf2383c04c84db0f8246ec1334b4583ee02ec74187c7067e393c3d78e7f0c7e256473d8623168a37e415c8e6b06ae0d8c7308e0f22aa44d446c91f10f46203c8e84b458132136c8d9495980a2197410047c781763a0c73f8e5b235a07f40fd8e7b0c3e19440098049009a39f46fc8e0f09b603fc1ae89590dfe39841be91508f5f02ec7418e7f0d521aac3568e811c9e0cfc0fd8015009209ec18280fe867f39fc72d82ad055e39ac6fc835706c63984707804d022a080431186510cba44d41a78e7d1cf60df41bd826909b6390c19f8e74817739fc72d865b03fa080400b801900520124028804d1bf239ec70784db01761aa435586ad1d02393c1568e6b06aa398438891af069a18cc1e7826906fa19bc73a8e431cfa0cfe11c82d5168902ee73f864109b6114432d86cf11ba237c3d587af10d21f1c2348541025202ec04c8e4f055a39ac1aa8e61231a1d5c38241f783ee0cfc900c2b107f947fe40287a311b21b321fec2530e090cfe0fb833f04a639f41228e430cce47fc1fe8e61045e393c8e991d1066220443d388070422002c9008e7f0c6e232a900c22f23fe07dc72791d1101e1e8c19f8e5b057639ac427882323aa0fcc19041f7867e0ff47309201009201440fb804d1c1e0d541ae8e6b2406)) (q (ReplayFast.packedGroup 6 0x1aa60ed828304c1100630786a9001238d408a8e0f0072008472d81db06961c44741836503de1ff447988530f8639fc3e8825916822d2c2008e4f0d623a041868e7508122d323e1c6a90d5a1f0c3efc27f1c9d1f460048e3506ca1aa43e8827f1c9e1ac43798e808fa3002471a803903b6183c0f787fd11e6214c35484011c9e1ac41418e8104c20c3473a8409084230ea200c30104fa0adc73a8281056a37e473581a3088e10023e1c6ad0d56393c1828e808f57002471a81db06da0df47218231041d1e9e00e83488c370dfc08b834c87f3153409d4109821239ea19bc06b045504ae33f85808213002471a835906b6383c74180bb809e45ea004c109048a0022007c265001e1872052c827001b23cc468400b833a066c01340099cb60424117812b066e393c721918304a639f43338009239a1e8a004c337230604ac05d8e5b00122e443d58e7508962e7a004c3371c9e1ac474086ad1cfe186c0068e430212094c73e86672306077c11782bb057a39ac6fc8099014a002473a830d1c0a01748c8880711da1e9c08381150f4a002a004c10903e6003472182531cfa199c00483372306393c0ef822f0176396c1d5844723a2474c1fc881106da383c3d38115226a201c318821100aa009a052ce6b066e460c05d8e5b089a2fb2006ce61021208bc19b9183001a1f44407400d9c8604241298e7d0cce0cdc8c18e4f025608bc05d80a5001a0e9c1d684051cd51eae19b8e4f0d5a1ac473f8e810cae1eaa006c1df04c6098430c8007001a08448db833c814b0cdc72781df23a202941d680991cd60ae46fc47ab84060c3402480fe8f47077c402880f0422001c132403392021f0a005c0110066383a004c7a3001239840058021002a0cdc8c18e431c9e077c084822f04a639f410186670c46083c1b6834c8f47002c04a8015066e460c72781df02561e8a004c00b012a005419b91831c9e077c09580090f47201c3d3881104ca1ab48e78e7e80130254465800b0fbe005419b91831c86393c0ef812b021208bc05d820f042246441b6836f0012381473a80df061a3a04358826510261eac4198441074e0cf438582030cb63a0a005ce43021220c419b9183012a002c73080a510261eac41988110f4e2394403880f0f46233441187df1c86393c0ef812b021208bc05d8e5b041e08448c8836d06de00247028e7501be094c1868e7d1d021ac4372832308820e9c19e86110f2a1a22052c3371c9e077c09591d104ca0eb43568e6b057639fa005c8cb109e39ac08481f50fbe02540118021002a0cdc8c18e431c9e077c095822f1a26345c476820f042246441b6800b1c0a0d241a680a9014a0e9c3b683dd0e0e1c442ed8261061a3a0c4098e810f561ac4463861d0c8a39ec2f6847891db0cdc72781df100e1e9c40888f09197390c4188108909f042404a8021066e460c72781df02560aec73f86ad04ca20443d38807109e0db48e5484f857639fc08483372306390c727812b045e0d241a683a70e0e1c44741863f1062077c108800b11951f7e04a8021066e460c7218e4f03be04ac08480bb0fbe25941298e7d0cce213c4768e6b057639fc356863704ca472c409836d0f560d3446387070c3923b642787df00420cdc8c18e4f03be23b4478d1d1074e0eac8f9834891db042419b9183025608bc8eb8e5a909f1f7c19b91831c9e02ec730884f1cd60eb45f5819d11b31dac1ef484f8212094c15d87049063199c1298e7c8fbf0cdc8c187de8f431e8400847df825602ec5c847c785fa019413d862704591c7616e8322866f04ac084822f1cb609141298e431cfa07743338337074e1f1c38e86c10fbe0ab4735883104fe0c0c1828e751c0a111c02e91ee90631f7c15780a701fd1f7e38e86c1066e0e9c08482531cfa09f400a91f48e3b04241298337074e1c7437f86570d76080c3e9c01504f91c7615887de866f04241298703066e398408482531cfa0914721866703ba04ac11780bb1cb61c74702805d05ae084440287a3109e1f4c1818e7510622e741e28e6b088e0fea3e9c7d310630abc07f471d8d82042412980a7060a1c723efc10904a61bfa3e9c12b0176396c8cd8b90866f04241228e43066e0dbc73a82530fa61f7c02480a10406188432b827b06061bfa3efcdf91cfa04ac05d895b173a01341e08e0f1cd6068c52f47d3a402042219bc7d30212094c73e82451c86199c0ee812b045e02ec19c91c3066e184430c870b1c1e0024741804d0426196c101880505620abc3d18e7f1bf223648fe47d3821208bc1228e4304a639f433388310f4e201c384882f0f462364466812b1cb61f4c16b82d91c0a3a0405386c104f60ac41578e7f1bf218dc34584910da2136c8e08e7a8fa70424117882f0fa31e8c411812b064a396a384c1dd0596083c108836f00ba39d41808e048257042411780bb1cb60a0409586210ca2195c32d8e7d1cfe3a0c1508289053e37e47278e6b014209ec13e82cb074e47dc1e08e611cea078438582451c86199c1b791b882570a0472d812b1cd60a74384412b850204ac014820282570a0472d812b1cfe0a8438447cf8d86176a3c4c8f311b904ae140812b0e1337e426cc04904050ffe3be87752275099e8f2832883ef15042a1919f1cf504b622886450a8611a2095c281226e383c36582811cb60a1c72786bb0406396c1438e4f0502) (q (ReplayFast.packedGroup 6 0x76c0018e4305f60c241838e5b1c9e3a0470282830f4e204c47987fd0211001e0078e61001238d40f4835b1d060d6470781db0f45000e165800f1cc2002471a81db03d6393c3848e7f0c861ab4147848706b20d6c7078e8308020cbc46388f310260994001800703da0f2410648c783b61ff440481ed00020832200c0091c6a0a3c32181db080223fc3fc87a383da00a401e91f88e131e8c3848e6a8f4707ac727800f1cc2002471a83530516121a384c00f1cc2002471a88c70e12121e0f58e4f001238d40f484870ff2381447f830d0f463a02463c1eb1c9e002471a886b8506396a384c35b0d9507ae0078e61001238d41818e5b1d0219ac384880511fe1fe40f58299052e0a6c6fc8e6b1cfe0f0442941eb801e39840048e350213076c0f4835b06a63a0c73587791cfe190c0f6803d021107a60048e3503b607a40f58029007a00e43238e7b1c1e45ec74148538d76028415b827c90a321443fd48318156176a3efc67b0d8246d411647a38d621e8a3e1ce811c0a1e9e35882eb01360992243c05d05c6076c3e182110c1a18540f584870f4d1f0e0ed8805100e23fc48087f9102207ac30787a781360b8c13247a385ca19ac3d147078bd2154a367c06b0451153630a86ce88d3114426d846887ff011c1ff80c28a9744ec0614487a3761fe223cc71106990fee459886a879347543fc43ab8f1e2de21d0c17707490d4608a8323808e04ca174c28108090986243802683ef11442a18466801f396c0048e35001e08c4721822f06fa08fc73e8675045601a4035801d1a26345c1a686230e2616043ad83a10b521a9a007ce5b001238d40ed81f706fa0c8c1d383ab05961534727828306a211e4174822b1cd609341fd83c91cfa09843188707068e1c44741854b0ff223fc40788c30d52003c04d8e81061638122a5c0091c6a076c6898d1703d607b41b28029007a00d470780271cf637e489d854b027509860048e3505060b2c0ed91350f4e383c7408039061607b470287f9013623fc407826088f3002471a86290cf619d47408e7d0c7a1e9a1a8c3a71a26345c009801d00d601a403284791c0a1c4c388858106a23a0a2a6ce5b03ee0c8c1d582cb001238d417d83c50fbe39d21d5c3a706fa002471a83ab08f20894116824d0cf639f4740863d0f4e393c1e283cf1cd639d414b82dd0a991e9e0048e3503b60a0c16986b104c6204c47987fd03da00e489a8e0e88f30df400e834c87f3026c35443ab874e0df46898d170c5218b41a387130e2208b47418013003601ac03480650b0238141a88e4f04f60f141e782811cd639d416d854c86a3002471a864703b60b44141809b04c2204c47987fd03d60d94707817b02650c8e0fb837d06460d4431487a704590d461be834a864707dc1be83510f4e0c8a1a8c1f706fa18a41a543239cb607dc1be8351001238d40ed8d170456093473e863d08f2393c141834b06921c1c3888119022e04547418e0f00720d940f487f90ff623fc480880f118620940078e8106120c2c73a81cf1c0a026c3548323081a102457a400f8d62198400742e9801238d4141837d07f21fe447f880f0756026c7029151060e3a0473a86b105d111e672d81f708f20df41a880091c6a0bfc17d8e750f861f7e73582970a991f0e1a5862d04fa0ad437f454d87f2111c3e1447986fa00841a443ab801238d414b81db04ca1aa435883ab234e3a021a8c2cb08f2006c010822d0c520d4223cc2cb08f208b400e806506a2381431682d10fbd11e616586270cf609fc74082d31c9d07de72d8e4303ee0b2c16b918305b20b547028e811cea029c36083cf04fd07de7218e5b001238d40ed8d131a2e07dc47f87f907f239ac23c83fb03da00a40008003007a00e401a8e7b1c1e37e422b8115026604ec0bd816f0a96153431187150e2644ec2c08027090e11d22a6c115001238d40ed9135069e0db41d383c5041a393c40391c904c10fee0048e350c8e0fec7414479801238d4140829905060a6c6fc8e4f1cfe02848ec43fb801238d4321920487f3002471a81db07c60a5c1fd8e8308f239fc32181eb03da380c014803d022a0fe473d44798e22186c0048e3503b6344c68b865308f207a40f68e030c9218f489a8e7b1cfa0e0422b804f0a9a129c23b44798ca6002471a8029007a00e473d8e0f08ae153423c43fb83b6191c1b081ea83ef390c72d83fb03ed1f4673f8e810f571aac36643fb901e20140048e3503b60db43d5837b041a183430a866b1cea0004003805d1d0238141fd81ed04ca1fec72789010d820c14053882504fe0f14735844706450fee0048e3505020a6414b82831bf239ac72780a1078a0c1413b41f79c86396c0048e3503ee0d241a687111d0620c40048e350c8e0e9c0ed84011c9e0f3c1e28e751cd6111c1b083fb03d51006407880504c6098430a8007042107de4078e5b002e045470784010fa20d2c31187070e223a0c0048e350072076c1b2864703de1ffc47388ef03ee1c82427c0091c6a0a04141827d1c9d1f460048e350fa220c614b828323411f461d380091c6a383c01c81db04c6393c1e783c51cea39ac701844703d21f0e3fd8901104a0c8a200c0091c6a04547078039101e20147218e5b03b6183c30a820f0422001c02e8e0508020e9c3548e4f079e0f1473a8e6b1c060a5c22381ef07f71ff4479885307f5) (ReplayFast.packedGroup 6 0x15fc2b686ed0c261e04379875ca42f1cec2158207241948562fd921383a20fe2443cb390ed6101c21b843917522e4c39d8207241a221c4f152118bf6071c7e4920f80ca0892906c1470b220de441f89070faa482e0b3890b82422e7a443cbb9167210dc5d484391726081c203814f033217ec0e881c7018a036c5dd85150dc61cec2f985b706e60de4196855f07be13cc12d888905f2208643188208b6f17cc4228843117e23ec443890b09e216dc3c85205a40a2f0c3cc8be6a40b1e5490252098dae18ca903c20706f112b629184ac903f0bdc48688e9103d48163c98bbea40745740da4b3b824606a259ccb3b167148064658166a3fb17ec0ad8199039d47ee0c683ed024206a28fcc7190f0147de0978026a3eb1c9c31951f38252179438d8618a3e3179409191ef82861b2a59fc5c50b8e0f6a59ec1290a9120162fd880496772cec59e8795167d478e34788f6a3b302140408026a3af063c8e9c37523a30eec8e6c8412397240c42451c38a6e117c2a251bb920e20fa8dcc5a50c0d227e483889f0ac546de1968374a36b167c2a951a78bee14b42d0860290c3218c43051a1921a22164748884a33717dc2f58d10a33315ec25d51938246059a243c5f7090d464639b9148a30714cc3045159865e45628bdc53d0bb5454689d80269d0714ac2864e818d2e18cc73fc6d30ed21dfa73ec65103f939ee2f685528e0f14e438347f790c61fda730c8fb1085390e0b38e359172383e47d87d89c0b1cfc701c73d0c652cee59c8b3f0f2e2cec68bc5eb1a2b17dc689c5a31a2314cc3014beb828e107c5ce484f909e1fb25cec5910bde063c46381b49697011c099802101852d0617590e295eb036c28449658a72154a4adc14b0f4523c605880fa91df14e42a748ed917e22f2472c1430b16059a471c115069123860c683e9035123460b388cd8352232e30787d68803061c0a184010369231e8ae816690e3050c3d1486b8bd61e0a42ac1230c3314dc30c484f920e22d2419c197019a071a365c58b0a6e1b2a417c8bd105322fc42f48138a6e162c0a1812502ce1f543eb890712061fb444a81b50b621522408c6bb04f5203e4838904901309d43194805886e056c8a647fd84420e423e8c69f0e051f0e2fb867c8f4b120c25e47a38bea10340c781b4894b12943cec8950e13240c43846e591f6225a367c90312111b2e2a481670d53225448187d68cff225448187ee8cfb168c24346198a92185e44b88fb0fca06a2309c7230e5218ca308c8bf0fe9183e48187e2890f17ac30344338fda241c42c4431830e1b74200c1a907ff1fb448387e087f3053c8a643ad8bee464a19cc5910c0107b601e81ec866f0284190c2ff2331098e03c880511fe1eda095c67f0cfa1602004c67f066d0016002838b000f160433f86ce800b089c1ce873f0255000e0078e61001238d40ed8e5b000e0014140828305360a6414b8e4f1cfe37e473580a103ce383c01c8359021a000c13181ef0ff223fc417833d0e161b2a131ce5b001238d4002829b1cfe0a5c73586470d95000e72d80091c6a001414d8e7f047e39f43798e5b001238d400282810506393c14c8df9063e003c73080a103ce383c1ac80031cea3a043c78c3a83cf011c0614109917e1f72002ce5b000639d422580071cb6000c73a82cb001e39840048e3503b6001470281091c860c2c17e8e811c9e1ac4131881112022094193410986de08c4190882711e6042446340059cb6000c73a82cb001e39840048e3503b60014721836f0462017419091e5041900160038e5b000639d4165800f1cc2002471a800506b2383c0f38823105223fc473880f10aa24541fc8e4f05fe3a043c7843108660db40d88e2302ee0e7c0ec87490bfa1e72002c0071cb6000c73a82cb001e39840048e35000a3a0417f8e4f01361aa44088901104a079a002c1db0f1e0c9c413882311e623fc3fe883311c60ce40f88005067a186430b86e48673183430786e483cf396c1658326800f000c73a800f1cc20ec4727800705fa079c07f4333864e209448088db0d9907ae3fd8901104a0c920f4c7fd11e6237436641e7800639d40078e610762393c1d38853000e0bfc3804007800639d40078e610762393c1d48e6b074e396c16580091c6a076c721836f0462079c70283051d0219ac107880511fe1fe40f48df910a639fc321829b000d07a60048e350462003c73081db053200d40f481ed06b6190c9028e8283cf396c0048e351c8608c40078e61000639d41b783a91cd60ec472783a70596076c062805d062e08343608805100e23fc48087f90f4a079c0f4833303d637e401a809703da184c00841eb81420acc13e41e7801238d414c884f014237e2084c6110c1a076c4048833041e079c19c4003801238d40018e4f10d60422001c003001238d417d8e5b0462390a084c003001238d40ed810911e6204c72d82311c860c2418387c28213042441987fd000608bc0048e3503b6396c118823f1c8639f418483071d0238143d3881710ae23843e8800f1cc2002471a81db1a26345c0f58e8306b61c2c0f88005007200d419e8e0f1bf20eb473582bf857e0ffa0f5c38303d504264198003045e003c73080091c6a076c30886470c7a079c7418e7d0212383c086833b06da07ae3ab839c8213002471a86471d06192405d8e7a8007003c73080091c6a)))) (q (q (ReplayFast.packedGroup 6 0x17d44f48be1024217942004875872e2eb233ec5f70cf91f76307885a8fb7154c2f585f7001e1dac59c8b3d0fb6344c5e047db93c6061c2cb922d0fae1f6c3ee890311d222fc3f1887511fa278c2cb90ed0bd6464c2cc8bbd178617940918dd507c606a28c9c9e30bee180c288852f0a522edc5dd8073094711f4251467d83ae19f28aec39717512cf62a985b38b4a17ac2fb92068aa7003c0c3876b246a16cc8ae8b3d13ce050c92687ed120e1f543f091930b06162c5ef85390e562f4c2f38552a49b061c2fa81b508362f9a8c9d19302ce2f7c08e924b8b3a20fa59ec00f0b66457459e8797249616444f5524b8f2e0fcc2f0818713d6050c09088d0a2bb003c2d9923522ba2e8c2d5923107e6492c1cb8baaa49710c4924c5e717a5491e38c872b17be18662f28618a2bb48d400785b3072e4572922c7190e562f8c913c1290c3145762d58b3d0bc20fcc3cb8bad086244f608e8129107e2f8a5c9c1290351221e91b8bc28bff1cac4438537177916ce5cf800f246a1dac59c8bc3177e17840c385f5036216cc2168ba9072e07644f181430b22048490587d50fae1f64483890311f61fb43f188b90366069c19c80c50162144408045b3977e061c2fa85b317520e5c4f181430b2206d48ae920a8b672efc0c385f5029644f43f689070faa16cc4f18591241516ce0c38bbf0bc217d489e87ed120e1f8439d814b0fe223ec4218e7b17261fd445f890f114622d42d585ff0bea2efc30085110b56490c36f86ef0f222eec2d985170ac62edc23d869f011a12f22ffc5e10b0a17fc5de92270a72154a921c5110e061a7c5dc8519176d48d69129234a4831fc473083788f5b004445987aca47f192c319523d8286059a8dac5390bda46d291dc08d0a62040a91cc0b101fd154e2f687830aa60f8c08e81a8a46f17d4216913ca46b2b745df522d8286482a56fc18302a60e7256ec81d17812b662fa8429227927462d4808d020a040c04e80c30096011c25b816d8afa060a007c00f0bee17ac689800f02da2b8c2f5922313a22b6459c489b917e226a56cc5970bd617dc8d3853315ba180c039859915be14dc2f2812302c61f5c48188950a921c6c56c52238bee1694903c1d70c0d05b60b691b98bee075433e487f920e21fa0b6c2f30749058e0b6855b02c543b62f58687234e2eda73dc42b240d375639a85eb0f061c648d3874d0d0e2eda179c5eb0bee074c8dc400f801e2b8456d879715c9003e179800f24592cf63cb8ba6801f003c0cc85fb07c62ce46ea89611cf6279c91a8be7073647f4402815b0e82488c06d80d301da2e5c5ec831d08321b8c72b8dcd21da01cc59e85a7179548d6203843708722f9c5d58b970e76051c909c207240a0de48dd88589cf717ec73d9212a46716ec2d781a8a4630474094883f17bd39ee6ea8b39001e06641f18407086e10e45f38bab172e0c74103920510b2241c40d814f0bf607440e380c501b60bdc3718bd89bab2ce400781990bf639ec21b91fd100a056c3a08397244603c406d80d301da1e5c4f5896317362f7418e92311baa396c0398bcf0b4e1a7c59e8702a46314545eb4e7b801e39ec1cd52199c1e217241fc539107d39ee2fd92130f2e066459c84391cf64862917c55b0ab20de2916c2f3001e48964ab90fba1f62f9290ec5370b1204a438d85e50a91481618e8411089d43ee3ca8be692af1e643cb8be8801f2efc2f08b9f03321dac59c8bc3240a10dc8fe880502b648b44f192230242036c06980f101da1e4c5e08741243a0f845c98bc317761b8c5cf8957033217ec1f19225001e48bc03990fb1baa2edc2d38b3ca45f0cb42f78339001e22dc11e8903106e0d9a916c793072e2f02902cbbf240a48541cd522b8bb639fc26552298e7e1a443ae52278bc217bc3958bbd0a6e161444391770c01434e877903b06b6434a908c6970dae1bf2906c5810eba1a7c247520596722ea45e1873b0332101c21c8b93040e481490689e2a40b48140e8814f16722ea45c982072421489628a8bb8a40b20745e085ab029e2ce45d48b93040e2f0c4ab85fb03a2071c06d80d3177608943718d651fa62cf439f87530de23f44310823f03fa3ec259ec5810cf21bc424791790d3e1dec3ae48878e321cac59e8bbc903b1e4c5e1454f88d6153a179c76b240a0bcc5f48ae50332221c21b881c910f221c1cd521f8e321cac5d38be302421b2a443c39716722f0c73d81990bf6221c90cc1d116722eb45cd8207029e484273dc5fb063a2e6c443c1d108720fe2179d205110e0bcc3cb8ae0907f1cac73d42f3907e0bcc3b58199103b487c1ee42f58d821aec38042f38ed6066441f83dd04b60f6c1968b390f2e2eac5f284150e7648544f3814706ea210c47d881d05e62e5c13a922302aa056406c896124310bce20a85fb063a081c17a82f30dbe1b8c0628bd9039e15f474152238332485e2fd80d9039d20fe59c8407086e10e43cb8bab172e1cec18e8207242e279c0a38379107e241c42c844f07e62e8a910c58b2325485e59c8b97063a06640a78b3917562e5c10381d12421221e9028adb17822efc0cc876b110e0f7490b921fa3fa201406c921d814e09ec36086bb01e21c0290bc76b03320f741ed8b39177e2ea490a89e3242e2e4c13a8b391752485c5c985fb01b2454c0e7815912ae486690c83170456486e314834ca433) (ReplayFast.packedGroup 6 0x23ec41c48a19206228243dc90310f520de481883690af241c4514847920e211a40dc9071035131642b84c48903215c24048ad90ae235a448c857112121b642b886c911f22cc44747cd91661f323dec8b30f7922ae47389148c3b23fc30e47a191fe1e823e5c8ff0f951876461861c9153232430e45bd916216f2453c8ad0b79229645785bc914722a42de48a1915616f22b1c8a70ac521de451856290df22942b147b19142158a262c87709891206437848080231ec400847a98f52004290fc667042707741095213829606d62fa81b4a4131644300c5ef0c01186e388861aa407053c0e451438bea450a2a7c5ed0a9d47f62d492428fb7148c3ed43f98bf60fe2096c03b02591e9e0ef87a6a31b196c8c6447188ae11c223bc45708ed1c5e29e8716823714fc08d46098bee1822303c5f70c0d18162fb86048c0717dc30145558a7215522a8c5390aa1132e22d84ca88e7115c239447588ae11d2284c5f90a11182e2fb860a891f1164247450b8bf2142a283c5f90a0d14362fc850c8a1f17e428741cd8bf607320e3c5fb038d45362fd914c839317ec0e441cb8bf6072a8f1c43723f9454e2fd9152a30705340c141cf8bf6073a434c86902cd45962428580a29f06cc2dc84eea27b120c29284bca1f7051c19cc5910bde05ac71a8338973b050c5ce4d118b4e1a7c3ae4bdd9066009a2a7c5390e5e153a5e1c1251a21258e6fa8ecb04763bea4abd1cb0fdd20ce2fd883290d3051c5d447898f1221a244ac89512061f5c0b1470988fa45a4250870910f5243e3ce849e920b478c3a648bd819a034c0134875919a058a439c1d3100920a62fa814303691fb62f2812311c11f8e3b487670c65003e59c800f0bfe1f8c4ab85ab0b3a169c2d187ed105121262d5839a908723ec43945478a6e048c470916f0a8d20a65e58bb117be49644f347ed97861e5c92d47e392ae17fc0078b390fc61a7c90387ed10522f9c4f38bb1229e06344218bab0e821d745d1872b24622f7c2c592469087103c90389610e76051c9098b970d3e14c438287030dae1b4c376883f8c66184c39e875c90531a7c2f08bc3031a0fa43cb89eb0b2220fc5d68409105120fe3a08bdd0eb920a64b1869f028e487c914875d0e661cf49098b9b0a62493c38286e92411207e36b924c8fdb1f8c90389570bfe003c59c83970fda21d45f3914f17462eac20792310e7648b41978849108e240c483885b108220d4227837304620d9a3f6c40517860fa42f083970f2e2e9c5d6913d081210c4572896303a2480c8b28ffe8fc7255c2ff800f16721fb440f88290bfe255c59c919b1796279c039925717be20fc08e81630fae240c3f1924911c120a62ff89570fda2ce4007881f23362ec240fcbc30bc21e5c5e789eb24b601cc41f811d24a91fb659c800f0bfe255c3f6881f23362f9a40fcb39001e17fc4ab87ed10ea0fa4207881f117a466c1f4818d072e210a3fac7f51052113a421cae1081e1d8c2f9844117561cec8a1814b0fde1fc43fa890311f622fc4248843121e0ef41bc879104b6081436f8310917b2ce41cb919b15c22e5c5d5873b0296484a40fc5ff1672003c4ab87ed10ea0bcc4b0920305e6103c3b181d123062f645f3814f16722e5c18e86e3072e2e5c5f385f30bf610fc5d581cd0e76081c062881f0f2121d633e8bb08fdb2f0c2f085ef117a1e5c5e78ae50b1a1fb428c8bd68fdb180445a89070fda1b7443a48bd920a22f25eed245174d24163cb8963240522f645e840f08162e6a45ec90507d217842f7858d0f2e2e6c18e844f10be22fc45e86010a2e460c5ee4bc38f2e2ed24abc5ff001e2ce44ab8bc2967b1f74227495792ae168491247eb90c61faa4abd25312ae2cf487d859924b61e544f48bcd24b22f8292dc9eb179e2f8c92cc07324af1794091925582c6232c47052538b4a4892928c5eb21d9493e29887030e021a64926c6d30c65490e0a781d1011a060a3edc6ef0fb5481e2f591a6a2bb144c5e94bc38bfe255c2ff919b21f52cf65d98795176924163cb8bce912f47ec09087d98fca383c0b145ff967a17fc68b8bbe8bff2ce40078b3d22ba2ebc5e189e3031a1d8c3ec8ba90bfe16742d38bbd176e225c28c8bb8912f048c29b85910bc217bc19c916d116a22dc4838903115222542de854709a22ee22ffc7410b2217845cf91fb02421f8c3f2890311f61f5c44b81630bfe01cc3ae869f176d1f663b189e30b2217842f784210e76051c90587d50fb2241c47d890511721e4419c86df24851b3e3678848a2bb2cf48ae867d177d457659e800f178617842d58baf031a2e7c1f6920703521f84483884722ba48b63b1842122b1481e08e8129107e2ef2901c1d1029e17ec06c81c7032a065c8ec818303ce03ea8c9c1d1029e17ec06c8103038e0204042819522f9460e0e8814f0bf6036c29581cd038e175c28586ef22cb0e5c21f4b3d9786003c5e08b3d103a2efc2f589e30b2e2ebc0c685f321da2b6c9168143084e480a876c5f703aa460a68ad1fb173d2cf65e0881d0b662efa57ac5fb0906149457a47db8bf6038c8b245538a6e151a007c5530bd6345459e800f0aa617ac47e85990fb62e9c4f58be917c637560a181210bca344638d86ca8fb7154c2f587db11fb17dc68847db8aa6166459e800f11fa1f6a689c1230d9523f647e8795174923f620d83f30f2a)) (q (ReplayFast.packedGroup 6 0x493427952958b86180a949c12502cd4a46050827aa51f46ec3ea528d88b6176a0d9c0c703654a2e38883daa5131774300528788be4442942c18f084606da941c6530e614a06329927f8d6a18ca92ac7c508c929860c7925493cb29844f2859117bd29862c5858513cd121e436880282bb057453085a5090e05740eb8a60a4fb2594477877f026249ca39bc7370e9948de0c39236a4f7061c0da5279891e1602487c545121e139293bd18f036d49d632c8470a4e71b5c23a52718906141a937c187035149b62618856a4d715ac2bf8182a4d3012c23952678096196423b48f988fa23e2070c0d7004d037e06f80e1004d49964278600977f0d0c38b4add88be44ba530ca61001e2b745df525d8cba467a56ed25d15b922ee44288baa4c349842a452638aa64986347925f916e180205dc69f097a12e42bd80bb1a2149761cc815ca4b7107c0c79212a4af183c0d344a588be178c2528552a4ab109c4144169828e05a2929c04b08e92ede2918bb68d4b49142a4421d843a1d14340469d8d4a1a7423a524f803a04ca926c8850fe51b2e09286caa30f1c644b248af915e233a5dec537097a12e423d845d0f621a3c2a24bb9804204ca3cec79d0a891e863d087f88a0745e428184ca976f120c2844bafa45217fe3f1878282d711f4277415d82d614442ff815d12152b6e04786a3020a040c25c804b13c70274061415d977217fc0b5851113c6075456d8a610286179c2f59207176e180c2ca8599177a048c5d7918682af05740ab4bbb8b46180a57ac5690c0517fe0b585110bfe2efc5dc85190a2a2edc5dd808f0d4644f425c859b15ea0414025919f0caa1c1257ac16b177e2ee428c8bb70a2217fc04786a3097214545dd81d915ea036c26480ff2493012c06151738286061c0d944eda34213b226ec45f0aa61374487c87d113120762f1890e82d72074299816a921f117c487855292031664243481d977e20744804bc182aa009a480cbbf12022f027dfc1c7033210fa741c1890f4102be05780269c47196423a468588be3ea20b5c16b0d0a242e2f586088d0b2efc342890b13c63a0c0b14685921645cc5e0816b0bfe08bc711825704a2023c8088fbf1fde2edc3428039246344cc428832aa417130c277490b82d62efc485920b15b601bc4f1859114c2221c45a88b910fe383c0b381050206157c05880c501b6230c5dd85b909dd482e4f185910286059c741ce0f11723a0a485c9e3121629828b9c901177d45b60aa811a9a2b19ec1164b9fa35244ca0b5c16b0a662e7a5d4c5e7024645ca434c7ad115105ae8b68a611a2a21a45e0923103aa2b6c4f181430b2e05ac3eb868f0bfe179409185531752023c5db845f177145b65df89e314c2221c45c8e0f1a2a242c0b14d1594c22e7c0ea8adb24622ebe4f1814300de179409192211753061c3ea87d7231e183c8b64b9f973e2ef42f6853913c629845df8887116e183c45a887f0bc20764905855f028e2ea49248d15175d49262fd81990ed6478c2ed80c501b613042778bbaa417278c5308bbf110e22e470788691782165c90552478c9e11d25cfc9e314c22efc44388b70d1e21a45e0921d173d49163548164a48703b404388d6a473085418b5231a2fe2ef2913c0a1018545fe2f485990c053a0e90485df177139ee02889158cba080a47cc4c309d9221e2f0920890d329844f188f91d0624045df81d50a5e2b6c5db8595030e17fc1ca886917521f548c788869203298474189e30bc2164490488b91c1e21a62ff89e3072a21a247cc9e312022efc2c888f89203240448a48f993c617fc73d88f89c87013c23a48f994c224544f188f92412390c741c90b13c523e62ce85e111f22efa48aca6113c62ef42c585e5024645fc48a8bb91d0618045df81d50a5e2b6c5db8143230f117c0b291858d52154a48ad17f14c2278c5de81230bca162c2ff8bb9122a023c5db845f0aa6226444e91850f6a461c250517f94c2278c5de81230bca162c0378bb9122a3a0c3008bbf03aa14bc56d8bb7028645ce22f8553113a1ed49104e8393c62ef42ff88b91c1e0e54741491594c2278c09185e50b1617fc48a855311262274347918f0fd622dc3008bbf03aa2b6c0c3814322db06cc0d3914f818a48e248ac45d08be24545db4e8397523a060a392209cf7051c1ca8ba89c77179490488b91bff383c91049158d4a12e2483c64f08e1240e24184b49203167447c45ff8bfe298247fc041008a154247dc483096d23e62f4860282af055c01348f389ba13b443f887891d31a4474048e78be2453a1ecc45107b1236e2f29226880317d420048558bca215246bc5fb22fd232629b9172918717bc8b648bf8e7639ea409c5f510250cd614a8334916717e474141ed8c9207b2234c64108d122c611b8e3a90c708ec6ff41b78bea06da106c1dd04190cee0f0833a867b078419e421183ba0842107c1dd041d09960ef826488cb1144232446788a2119a0f8c1db03e113be2f884ee8a9314dc2a445458a6e15120ddc5f5037506ce2fa81b2837317d40dc47918be61e4227ac5f109e913ce2f884f289db17c427644f18be213c20f7c1db03dd20f6431883c914b22fc452486f917e21ba3f4c8bf0fd11ea647987a88f7723cc3dd48679202219a3fdc9010ff522be48088da90fb23a443e481991d2206243bc8fb10ed228e47d88f89073) (q (ReplayFast.packedGroup 6 0x172c2df92f085db352c16e82ec9a97352c6e753b78b1a32a257fc41b082a103c57f53b594ae1e5c52d53b3884e2de29d8c40f15a94ea62168421161135262fd8bfb15d2109c607437380b24ea2178c41f191d0bb616582f105da35241b98da29a970b2c16f82d91a960dcc6d44db98cf608a26a3c5f90bf60b2c2218db9059e0b6c16a8d46a75b17ec20c841708162c3a6dcc2cb0bf217ec6dc82d1059a352c9d68da8a75f016410953a585fe4e926d0c6610d15351e6d08d47275b019404e80e4a757017417793a8841f47b410753a98cd608429d3c61516894e962fc86c10cf61bc29d1c5f90d8219bc37853a1830e17840d3539f916a4a262c29288a73b1e5c569539b96ea2dc428a8b6ea7331eec41353978d164e56456880ca72719ec46243738bf217ec053806501c90dc61b9856106e14e4605382fd04f502de01b84650f8a02da9c7c02f22654c4603580650a11472633091c88d63026435851c98c7a4c4401a91328d631ac41698325239209929c5c05d27154e36182827aa717199c8f2c2d7064a4794108454d8c1a15329c4c86d0f7d4e1e23e851709dd0e3e08b838f06994e162ce85ed0e5623ba9c1c6eb0912141a9c0c4af0c9e011423b47a18b0e1e829bfc52b0dfd213e2ab855f0c02213c0da537d8b3e02140988182a6f73b8c81c82a721c14de613c827f01420b229bbc0450c9e12bc23a5375855e4dce02480c2a6e325f449389391a2626ca973c5ed233d38f632a86590f01389e71e823f0472090c7134e3da5ce090411a8e3ca5cf4b9c715536fa08a0a8c777536da6da42e482b828321bd4db69b68285052e40c29b6d041051642a27e8c6c125213f067e090571df60a6486f4fc19f823bac14b8ec09f830a8c14e90409c4b38947e882331f814dae11a823920714da6011801901854d9e851903b051643629b2c65703fd49862c29260827b161409e536387da236a9adc71b26b54d863eb935f8c1e06929aed16b0355497e307925ea6b748740949359913a20f41b55077a06a41dc1449044a5cf08ec80b45b1831e4b9c20f85b0a6af051c97ac59125e94d56010813aa6a71c6c0948904a6a344ec99080c2a69f17840908874a69b4d3475d82831dc147ce2c491f2a69b0a341439036a04f3b4c84f8299204d4d2e38d8904a693195c0fe5347808e04ea2d8c84123960eda0d7c5e7016a06b20d2c1a50b6206ba9a2c5ed0dae1cbc3bf534382661542278c4f10b5a18029a0c72f0caa23ba99fc6a3227913fe38284ff0df94cf60268554a6770134028855086ef07740f08376a56b4ad445b5257a4ae1fba99cc59702cd4cd6477933512c94cde4b288ef022a4cd60278132a66717142e383dca66309a416153238a624c8a997c2190d01235e8a98159039e235c2eb848b0a1105662be81590a124cb62648026a6571434285857d2653175c0e753278ed6176a35cc6b909954c962cd84bca6471a8c25e42f585ea09ea7e9c2d71fa54c86023804b0aa113b6371847d098613b43c848bda60e22f298fd11d0936445298ec6ed062522f645e917ca63717b42a8517da60e07340e5815922f94c6606780d5004d4c5e0438083004d4afe02492bea62b39ec12c53138c460d2a988c68b115a200a987c19903954c362b6857d09754c2e24580d70a114c263168730a5bf023c96f5307832a05540e44487890e11928b6c531020943460ca916ca15f42bc14190d0a60b09a416353038b0a17843f7918f0c1e1a3c45a81a70aa6135c300530185b21e4297fc71b243a04a41f6832f11354bf614c82a71f154bee34592f980f24bde3de88d495b714c456d4b9f8656190c5cf8826a5eb04842f09201a40247ea979c4c309e14bc636d8784921f4b9c487925aa5071e0c9418784a5df1c541a64bc182b22f02485c5331215231e091858b030e231a959c5eb25654bb6421874b093d24162c489050a91344e2f281471a254bae0c38828a5d31b6c3c052e782964b9a94bc4cb0bb5243e30888448377031c94b81ba8f43178c22f890e80b7016c3d052e7883e4642463c14b118e484a972c5491137226c1b452e39dde0a3485652e1916a130c43f84f0a5bf1a8c29884b8a5bb1b6c16452d7a5ae4b7c96e90a105463b4296fc28305320a5c76a52dd85160a3477152d7a5ae40e475c829120494b5e96b8eb7053a40a296dc28305360a5c85d52d985160a3c87052d7850e0a1475e52d585060a6476f52d3809a4b4632d8202a59f0cbc7fd51ef8bba47ba5cec42717394b1e2c792c6a59b1b6c16152cb8286231c41452c981ba040a963c5890b2e28a2339c5e30a9112a625884a90b0119c633986710b014b162ee8548a58728ac2c88cf4a583196c39852b7a53a1f8a95ac87b09c54a76326929ca5634adc958835725694afe32b82bd04054af60a38166a56f402495b8ffca577117c2a952b9802a09ea95bc3531f894ad61b08fb6a5634ac47fc52b38a4e1822958c35b1f710ade15b8810a55f0de41778790a55b09c4319489b913620ea955c147239b0cbc210873b245a47341ba51c9a3922092954c12102cd4a9e36f86fca54b050c9528a609c0734449148e02827b213c9444137827a005c09b52a59bfe1fc2951c5a70d3e12d2950c8570fc113762c384dc8cff06d433f8548a53f029c01347c7814e1f1a94ec64b0f014a6e071850ea533149c3778702a52f) (ReplayFast.packedGroup 6 0x184013461d8c3a23aaa4ec5e7016a06aaa4dc625004d524622f949111f111b623688ff26424cec02948f98a2623e2a4ac6df292949de93b885889f713ec2c0549990720da2a4bc5310e09525697987eb1111524e2c4871b030e04a41f98618a417145490553d5885a4f52a48d4690b12178c2a2548f886a48e2048c091267d52363a2916488e31954238548b8906149445054898d0e32aaa43c52722fd521610a8258a9071bbc28554818d8a132a383c5990e0d098622c8260a8ff1bbc281547d8d9213821d6c529075951ee261879ca8f3106c2098c7ea8ef077402c8262a8eb2d1c18d8b38a8e7106c20b8c1ca8e31cbc4b2546f81f20962a36c48b00d951ae04784bca8d3221444c5467a8ce322c20d8ca0a8cf10342138ccaa8cb0124a2454638c5618c43a3943aa2db02348b6525d80a24972a30ce3d08e1517e0268200a8bb01348e7545b822a0d3aa2ccd8f227516b6112822700d204aa272c0ad04fd138627085ad09c9243e4878c7ea48f12ac92346598cb2012c8cf54578ace176aa2ac215061d514e32986550aa9514635d8278a89f1c64930544d8dbe0c5a070c0d101c1512e4ac84b8a893196c10054478a56142aa22c6ef01ba142aa21c0a7062d50a632e84d8a613148ca14524d89061322898c62126112bfe12e83bc926f104c2068c5c8b432bfc49b8b0e8a43168429087a4a25f49342774fada2623eb42a1912ea8830d3c1c84bc38bc62f0aa1fd04324de42aaa1ec27d0c42080aa1dc4590a761602a1cc0bf0182009a8c1c59f025e460a7d2d1031f4a0d7489653598aca15cc0c15077a0ee4d6414d8283219d4d6687f828f215919ce9ac8672a86f50dc1508287219150de87a8295214950d631086270d4d50ce0a6811aa863436c81e82a521e950be0a8806ca59314ac964542da69207f432d877ea8573a7c745829b1d214e2e886910709aa44220b6c56902d924de206938a914312f425b864f233d1e7629b85e3114101fe49b802680fb1e7424f400180fa000403f54298dde49c2a13c439261d509621c914ca847103c2048a94a79b056c21d81cc8c0b14a430285690ada14249d4c5d7038d4aee2f192baa71710242078b06a6eb035404180faa5b308e49c545b1865e16c2954c147255102a62e180a8894b161c252481d8b0e2072961c415275135269ba8d48a4c31774930526f85064b62262d2c7258512062f0926e88ab1154262445388a612029bac2cb279907b6050937483b7076c0f64469806e11a23efc2ff0fbd498e2c285dd24c50ee62cc83b8a65b17ac5dd454f8b36153a281c50d0a16122c99640a98152140a479c4c311e5506e0cc81c6a70f130c9c345e98b3217a447750878b0e164c4da501f8bb21e12722c531283522c671390871162407c11e8e4487a30f442ed54218fd606b2a0fc58711b550769bc82c28cff179433f49a5a1b63cc416890b49337144495189999332145428c899a9333269428b8998a56b177c28a84c3256a4a22a0dc45708b2506604685a9096d26564ca87990f2e27024cac9950f26265aa0bc513250d421e7138e5d208208cc84352a388ae1164951535d8bba4d7494448d187c62342a0ac18d10a9504e2d5853b08b21d040a98580a8230fb40c681a8a81f221c8b591faa81b04940908936827b04f40da467f8252061c33f540987e65022a05c4572709502609485e508613d067a0835b1e71501e4c4845f13194e364d589a308be26ea264c0d109921422481c5231205372e36f86830df90ee62f48550876f0ee42dd83b690ab162c42a46bd8cde1af43194db5814e1b049c64d8f9b96363c6da82971b0d363e1428d8e9b97372c6c5828b1b5d50164298314a80719ec38154018096378632a919e9baf364c6f082971b9d36566eb8d94a7ff1bb43748632a7b3265c4c9879313294f266638cc30f2633128f2cc8f19161e4c6464dab802600540724d97999a1b8c65f42b781420ada6c1c7170c65346636386329a13362c6ef828f1b5d218e02e91e483bb07744314d079a12360c6cb823b1a0d34266d58d09046a34626d5c233048236aa6f1d3c927b1375e6eb82971bc5363e1418d8ea7fb1e5c4d8536580924d929fdc0a104ed4fe65198797145d4fde3288d7f809207fa6b5cd631afe0a6c6b553f5a7ea34a41478d40a7eb0a341538dc2a7e734846c382951b354fc61c193ef8cea089a698d3ef1a5a34c414b8d20a7df4fbc6c5829d1b1d4fbe14c82a31b954fb63cb8a6ca7d71e5c5c553e98c9a1a9a9f3c08b03b14f963288255008607fa9e8c24f27a14f8e03c87bd10011ac614386b0a7c3136c5e253c9a792346411e8d96a79308fc9e453df8cf608aa9eecaa715521e4c55553db82ee0762111c62b0446009a9eccd8b1a1e09046ed53d78cea08aa178c2f116394f562138c56866b190419a53d38e16043419d53d18cea018c11553cf8d5a09929e6c5fb275a4f34217842516114f362fd8b1d0846323a9e5cc0b181e1e4c60653c98486341a9e1c67b044d4eb69d693c2a78f10bc6474da3a78a368c68782331b154f169e28231046e341a9e2cd09047a360a9e1c5fb2786300420d8ae6a78717ec206840f15e536966c78dcb046236929e0c06304514efe33a8228a77b4ef49df8d83047e36aa9dfc2390462365a9decd8b1bb608d46d153bb80ae01e29dcc79314ad456e8ad87909a97))))) (q (q (q (ReplayFast.packedGroup 6 0x21c6227843310e1560e09292ca8d7f1afc265542781b2509a6ffcdff0fc9560621286e30ec61e42abfc5a7097955f632d945eaa1718eca85539584224e543444e4fa18a126c727557b8db65562a7fc51925111c56a7f91350e2a176aabcd2d705820572abbc12300e622528d2d1a50d7620c413e55758826103462d55738a7a0d3a5f9c14f038d01de43687bf00ed02de24d80b6972f08ac0b9812a97232e447da4b95852a40925c8cfd7051a3a9a56bc3b105c20dbc5f94573829a15ca52ed17909f2132a4f0cb9714ba16cc4f04a5d972e29740ae890b03aa2b5c5ca957317212e562f38b94aae70fcc0909555173555c629b87ed0fd6158a937d57125b649bc8505571a07241641449028aadf162c0c38129259555b691b83ff172549c63739270a89714c434f944b116155ae040808d02e649e25c9c5e5172555a61f985e10861559e12693d6aacb05fc0b88580aac700bc9d783c9226500162d6838900095586020813a837711f40dd555f8bce47eaaaec1992ab94a3e45d8600a323464494792a8aabb10e48b341b98822113c21981b8aab70c3438155598ed6100c3c252018242480240ac7ad1029555e8c786dc8feb1fd490954d791fe388aa29c125112944060ad9216a09f0fa4a6b459ba8a615544b2859b24a5411e17e86751189346629d853d0b9e174468c4ff589aa12642324fd38b4a182a28dc4e90a353efe1ac835d1f8916fe2df85cb0efd35d66bc8d750b013e7e6798cc10f3233c27c9c009045601a42c04f2198aa30ec3cc8c5295b3061c56c4f1d895e51a278dcfbf08890bbe1778ff51fa63c82177cf1b05be0bbc7e44f1b9e3a0b6478d4f8f85624f927b1cfe904623f323e6cf630f9a3e3c1b083531f253d8e7b18f9f20ba0d748234f9f86aa0d8c8274f639eaa3d5c1ab8f629f1f1f347c7835b1f3d1f361b2835f06b244023d3c7a7007200f47cb47a79eae00ec829433b8e160cea065c09b0f4e032c3e68814aaab106c20041b9818e052c0dc54698c9e1a9a277d2bb28d213baa9dc0db0a5654eaaa9c6ef0e015546077954f832a071a44ac895257518162948604a25f031c20b81b7109e44ba0a8c15103a2034c0e35421a8422272aa6c34911c6045c0c1554b86aa435aaa4c113033d2ade2ee85df0bc22adaaa3c0a704fd497e2c785e124be1202a3ad475063a0c7c5cb53898c76126c000938908c955168ed82c703f5526ea4d8200aa87081c5a95541814e09daa9fc53f0a7204eaa9ec711069554ee0a78833038e040c0ca91d8a3eb17b49a291f50efd54e602b9537805601e2a9ac63b03ba11944338806aa670a0c7ed5501a43a04a444e87eb03494dee9bd9500a88709e4a21827caa631b0c13e552f81b2478aa96c20705ed54ae00d8228aa53010ca93c6510401549626d80970171548e02e82d704214deea91937b052e0a6477e537baa463bb4151937aaa470a94153829b1dc55406a9195011d720aa49bd5501853e5402a91d0431d860a7482c4fbd9f8a3ce42a18fbcaa4304ac93c551f886a0e7aa8ec73b06f1546e3618278aa334ffc37e551782421002982c403260954562f885df24d9544e08981328c0b036c30281d50b86171c28495118afa071aa87c64b0d4d46860dc81b70abe15842dc85bb09ea46843c8407b80f6049423351e7802e00541e282ad23cd5436015863709b6542e24d8464a8670ac48e75363831a4d8a643c6c504f524de09192ca902f048c200445588aa205a3f9c7f3084e103466047f3990e106c64c44f18fe613c4442855709e5168649b85a08c0b075430240a98bae02a2962c58525894eb60cd94328a8b16142a24bbf8e862efa95dc587257535269d68d4889cb1b14272520da4524832915d28d245549f62f6927c89db144c276415982aa056205dc5a701752ea62c58ba88d4b162c35247098a261c221ecc03107b15426209841b18f5541e1ed83df06021112a82c12524c1303e2d3869f0eba303c1cd5503858e476c160550185423af2a7fc53f0a7a0d3230ec61d0e3d53f63ae86a1073553e606394f8a1f701cc87d4dd19ba2176aa7dc6770e8d4936292924ca9eb1a64a7a54f9882e06e2a7bc56d072153d63498632a51b14ec94654f38c4a18c439854f18a7a1cc2a19c341286515162ee8544a9df088418b54ed90ce233aa75c5f9270645ee319918122f513c63f9918f110a22d427854e981ee1c12a73c4891165539609291eea9c7120ca5454e182862f0aa6fd31901f5454610f942e8ae715cc0a89150a9bb12242c041af87c6100c0d7815ca9b710a40c39212a9b3100c0ae54d787de05723fec4350ff953560918548a9a7048c61a54d187ee0572a67c3ef29395336268879ca99725942aa859b238153265ba879316f1531e18c815ca98b013409d54c388be269aa60d43901f552fe246806ca97b0a9c7f948138e36204aa5dc5690a11243e650890f18a5388e2a88e2312c952e602681faa96f052c20981b888db16a4098846c926f106c49b54b5830e048496554b38e4e2efa1b9c23706e552c6a2a83a4a95f2a340928ac6a95b38f48cf54ab87ea5272a54c0dd0dde22ca920c31500ca08aa8c1d183004d2b660a5842915b2081c920546b919648f2607c57b0ad61a8ca3544238846303aa53c42f1805529629884bc8927124c44f54a38d76222aa50c5191951255e4ab83bca93f) (ReplayFast.packedGroup 6 0x4d2419f8780908317949a54817902e016c0ae800f0f2a29b241bd277089d205e02d800f14d5204e2f08896832708f47dd405b80b6064c1ca815d1026205c3ca925115c9205e9288ae29027064c1ca839300b617ac4098be913d62e9c47e859917c63754536481382ba1e5420d8ba513d205748cd8a6b17c20fcc235c5e5102d064e02d85b3073e345c02d41918e76052c20983e50ec605a619791d682133a0446587ec80b705744099225072a0e648ae805b0f2e16445d38bad246a2f2a02dc15d244a4574117895f12ba2f9c5d58ba31c0617cc39d8415028e11ac4b08bb107ca452c1978763108221148e98837021216d40c88193228a0d9c0b4886f0c8e00bc02d938e92c3057423586a122ba2eac0a384150e762e8c701876b12c22b840cc8a6907e64aa4ad887d50fae2e6c8dd880f0c1e485c1ba92330ada15fc19687910eba0f6c36f89e58ef21bf24b0d2cb030e29a2409d5bb13ca204c2d9839e902756ec0ae89e512c20e4c5e6879513d6466c5f18ba70b2e101c38d881315ca10dc5da936314d92f365d289e923362f840928be90bd6481c5e68bdb17aa18225edc15d080e29ac1f985e52a2e07545714bd58a4e2f6c5ea95c18dc65662addc15d13ca4892417c44f105e4a22ad7cb930fc2183c8dd884710b60dc41db82cd089d27961cc839512c20b2c4f2915d2b5e1f0a8aec15d13ce1e5c4f549e582ba0e641ca89610596101c4f2915d0f2e11148dc8bab1c0611ac53495b18e76051c1f992a926031f543eb8e0f2376203c307885d2a3a48cc980844ea2bb0e541cc8d1722b956be0ea8444a5eb04940908a66a2bb27945d68be7246a16445e5d2bd0fae383c34788b917962f5c53688870a2214646078bce97971c6439592c517c52f165e2851722b92f165e5851517892ece71a92bc9733177c30049e5974e05743cb8d17174525865cc8d17173205741cc839517362ecc5f38b99072a0e640ae8b9b17662eac4f38ba308d6380c97a446b93ce16544f28bcb270a17b4395846b1cfe258297ac73b028e059c3ea918f2376452c5d8843915c248dc5344e03823a04949258bde92c3279c4b085830b2a27945e5872b1c052ece0ae8797175a27ac0a38ba717662b9421c8bb525ea29b291ac11d024a492c5f14bb3975a057453681212ad12e6e4f0879717352e665d989e117321e640ae4bb3976648d2ac1c5110e012ece0ae85eb2b5e1e549038bcd2b622b8c9118ba52a3e27a45d985952b06466c5f055b188760bcc1cf55af880e16cc1cf843b174e2fa44f58ae51026466c5f1542980ae126c03c92f70d193fb61df834a9fc314243784fdf8f2e27ea7ecc04b0a9537b6327925283ef37b40fb8295051257041408fb51fda50a47534ded83ee0a5414495c1050237b47da8ea72b9a3fc203bc0570062190424c80771fe937b67ec81f7052a0a24ae082811fbe126c7da8fe1150e07ec0218deca7a7167c4774fdf9fb207dc14a82892b823f7c7da8a871d4d3a9611d8ea4a5f30e0c9e14fdf83ee57047ef803105123ed47f0c2511c353f7e0fb82892b823f7c3338fe09fbf07dc14495c11fbe3f867da82451f913f7e117864103ee0a541448fdf1c361a2c467886708ca135475380f51fdd3f7e02c92f90c821a2a7ecc1f705120a4c7f44ea58cce126c3208b4fa72e0772233c28103f507de0fb8fdb053e3f5a0fbd5d31fbe1904ae395c11f661b2414095bb08ce09441298e192b623f84ae495af03ee572a233cfe50c8212440fd8a8703fa004c00b804d00863a9430f86230ca23cf470c84db1fc200ec43291d5021657447f28b4f04763f1c115836d06fa4f4c7ec41f7919e3cf40248466807700ec0fb55d3ab823ecc48ac05105022452233c86708cd57461ae8fd9069a0db41be8fc72b9f0164333823b0425571eae08fb30d920a04ad895af009207ec14095c11f661b24ad895af00924b447f2863f2b8e3864ae891370ca219747f08fdf2b9e119e018849b08ce150409d802103cd5746ae08fb32b8e386479e95c923823f7aae4c2812b823ecc36495b12b5e01249688fe50c7e5724ae7c3fb11aa572aae6c65109b1572e117824504a63f1c7f0866709361a2aae4c02d050257047d986c92b6256bc02492d11fca18fc0fb849b04a63f82ae3d5c11f66571612895c38502010c0fd55c185360a3c7eb55bf868a18caadec76b0efd56ee140865b09b256e6ad895aeab6f15ec3ae4a1d89b6150c50e55b5ab6a3a941418ea2ab6b0a641438fb2ab6753b434655b1ab620a8414a8fd6ab633f8c1438ff2ab5f3a9c75882891d4956b655e95ad16521e646738c452926338c8cdc599233556b6928879919cd56ae0ea8804a43348642274aff87ce2bfaac1c40d031e560a9f5d3eb171d5666acc92baa67b014499e55a981b24f32463c413118d569e2f28123081a0fa420055a597821602917c88111061a3c730922f0a91568e3cb879518a156863c98c3889df130c277559f87ea0c6c227559d8246154aacdc5ed24961cac9c2877f009e49caaccc89310fe23e2acbc143175153562f294d48fb304843ec81a4834f179409181a6a54317cc2f28537031a1fb43b192a0ab2b17b42ed5593a31e49eaac8c14f03a2506a7e9c1d71fa5563e21781b6ab1b0c742275551829e0744419955123b1562e2e08580ab1317ac3015587967a06aaac2c2a11cdd)) (q (ReplayFast.packedGroup 6 0x4d40ae9369024602d43c78e968b6b17f422b938528d6261c47c887f11490ce619c89a1129d0ce64c5807f0d0a51ac4cc88bb0be225c419c88e7130e26244cb897b08fa16340a5842d0e762e6445a918f113e16d490948e78d0a51ac4cc87971356268c4bf85df0b1a180445a918f0dba24f219cd46b205e16440a1895106721e5c4d589a3173211f445a918f10fe53e4473896d018a523a19cc1430f2e26ac4d189550bbe0ce24a8c1430b22261c4c4899708fa177c5cc84f1116a259c8c7887f11ce0314a478951067301cc19c502fa05e0e5c48f502f8f2e0e5c495497192e2260245dc8bb123726ac3cb8988917751ac4cc898b08ae4e1436f946b117640bc43f88b517324a242c6891aa05f1b7ca3588f90f2e268a45dc987131a23e445d9288923b163447c887f123926d61f181a493531e5c4c044f1818e1b8c21784f1234126863cb894292e31e5c4c2493b818e563a494c12112f11a164b885b30d0921ce43994628d0b262c34289708367050c0c381b28d0b24ec4d486850a2624a2342d19b0a661a14494d20713411a164948457003200944da813502461a1259dc5e1167524961148390924342dc8538297205d01fe03f8921124a1e543cc9207137d01fe03f8971240e2482932c457003200942f693429363530c4d9494583a256a2490c92500fe26c44908945210f24ec5f9c7951279267606c8bf2928b14cc7e9917f210e49944a2899d0f2a24aa4cec795133a26ea932c9ab0f2a26a24cec5e7126525162f39087125226d4499c45f0a8d24864d88925126614cc7e9917f12422674ad39251128929962cf931a936301fc4b88925135b1e644cdc795137d25c64ca89bc924b01fc492891f0b664f62492c07f124a49449ec492580fe250c9ec853322fe24c44c692a5132d248e22b917f280e3c2248dd46b133904f6a35898680ff04f468b807f08ae264c48f8931133651ac9c2891b130d247645a8b9892372634091940724c52466989903b20560a1c75f4167a4ca49ea09ecd17131601fc0b3899308ae4e144c68537126206344528989027a5452452c9930a2e4e7c4c641d38bb21dfa0b3ce45130d04f63b1899680ff115c03f81d302ce063c09e88a5123224749c289b1124a04fc48d87a307ca1fbc3078b93122d246633e813c914b262c03f81d302ce04f433e818f0be2115c9c289251256496c3b187ef28f6248a09ec1d302ce04f403f898b124e22944df93fd0ec6130c0c785f10f3a1fbc8a1839712f9229609e89a683a704f403f898b1232074c4df87630bf6504c4be85f1127206344d384c30bce25dc916884d239a15744524919a372249a0e9c1d30f85059e09e807f129219f448c413d82ce04f43cb894e827b25c4206818f0f2e266ca1d813d02960e5c4bf497180fe1e5c49541678bf601fc3cb943b127a24ac4cd9413251225fc45a88b70812211c3078a7912f101fea9491b90bf601fc09f855b028e24bc0b3897d284a26b42d389b3133e1794a61854682cf54a48dc892f0f2e50ec3f6860f116e266c944407f82ce01fc0b3952923724ff42c885e12402502c4b8492f92721e5c49e41678b161504a9491b914ca24e44cd92891172383c0b3940d125d54a6a9495b12876569c49e4b998a2a2e62ad8c94f2a531e5ca908d171291548668b879712722ec49fe546b8a624a8aa1dc457270a26ea9fec457270a26ca03fc45700320094011801f270a01fa946c4570032009409983b8919b061c466923c93631d04a3549af8ed64a324d6c59d0e8250ea4c5c98b135e4ff44d649af9316345c4d787951361542e2cf8550a51b17ec0cc928ca8d717dc2d1943aa8a70954a94543d830e4c0c91b54258e8217ec0ad943aa81f022408253ed8d56190c36691ab271d4c4e9898299051a428a989cee505063b5a97ac6bb2721407e2e3901ea48b1dac92252ed983a102c65052b78bc2503a940d2b70f0949dea3581a4a48b2cfc3c252358bda39fc47784570c6548962f688eea3f318e424d803aa3af0ab41e2943ca3a70944a244a7987da4564094923294ef161c92292ba94eb29d453b845f14f127aea0589eaa3a31b6c8fc51978d421bf28afc6db00b527ae2ce89eaa2bb4c4c10051579c5e08dc80d514b8d421c128a4c90d110a23e230ed4d52b3a191430e4e03a4ba09625f0c14722912f6e0a781d128492f560a781c9038e036421f4bcd87924e3a5e5c123257510ae39d842b09d92ed6092923c9763106c49b4bafa6764b425d2d1972a4101f62c3845f0a2611f403e43ff830e12041ff81b491371c6c44d46cf8e761d8c91686cf0f212e6e8ab83e095cb1c4489a4ae18e0a4a043814ad985a61e42404c809062929a68dd914a913748741f681291135299e976888294cb37fc3f64a638062542a4e1d0811e560b8c850470988be1c2244ac07328a5205e027847280b7016c0078a69102e19f4570881714d2168c02d8b39265a298c4e18073112a4e14395924b0736013c3a092470eb922565328a6715b22252570d20714d124de0c3858b126d29a602d800f15c229a2571d15f14c12b8602d815d001e4fb256cd2f514bd29b62d3869f227929ae009801b018527ae9c2872b0bda38f45d749e9a3a20dc2308c61124b52586113920f044a18ac009917c92bf1cec56c495da45a06341f6884d0fd22e4a44bc6290d4d21be0948840908b) (q (ReplayFast.packedGroup 6 0xd41408cfd0a6a13d46df849d028a1a343cc832a89eb19bc9068d0b060e36f4017823d214e20041fd803503c614e42b785651b820b147fa8dbb0c9e012c4508476860f342c18386631b7e1bdc68583070cc636fc27a8dc4860f342c017823d214e20043de803503c64eec6a28877058a199437a830690ef21dc68543079b7e342c1838dc490ef08f401790a710021ef49dd80eb1a891c76333868a8ccb00d414081e31a4e0b1437a91c91b89198e01a81e31f3e25041624307805e08f485387fb104a1fe48ea803505020dcc38e8d9f1b6e0c1c5f944f5805e08f485387fb104a1fe48ea803505020dcc6cf824d0cea0c9416582df118a35121b9c2d906e5051611e802f0c7a12749dd868b0d1a147403c80010a3e198433286630b2e130c0a28877110613d24a0c5390922126c4a050a7806a0a0489986470c7a371c0f78dbe9f3f14e48f34ba18a7214fcab0494188e236ea3ffcf9f19d2145467d443d8936429a0f7c53d0a7219343ab8730806b36b421e80351b8e1de44a08dc0806b36b402d82990536349c6e08035045e08fc118823d1b7e367c685867527a24f048d0920d07060c5201ac1ef00691c862a18d5883df0d948e98d58806b00d4323843d03de1ffc5d08539280236ec29e91d31ab2150c3908c350e1636c47d4844b1b6d10f66d9829700b50846a918211087a3512906c53d0a76192c93f40358a7200f401a8dbb2802349a8f3c491093649a46dd51d7858a016a8e9c0472a7d470e0798d66887b0714165843c826b04d46b351a1807e14ec29f809d293d04d629c853f02ea04d28bec56528ad146e26a851aa2cf0a1477e515ba2b6459c76882931dc5459e15482952141456e77690ab0522438275bceb705320a8414390329d6f3adc76182831db93ade144829b1d6d366614c82a11b312e468e0957d11dd25564aa8cb892db161c8e1496b8b86141a4aad5ad19d119ae3359562911b076c4aa911487a71d0422243d187a60f4228dcff5093246c4446851a92d356d45c8496792ce25b44b5879712d125ae4b580250a4e4cb24b5c96d12d61e544b340cb85d6032a853c0312a69422e0189388890f00f424347d3855a1f4a03ec5e300f91b3e21086cea05f162cace4ff58c823fd24a9c28912a53fb68f391d69f570c2497c4fa986f63fb2643c58b29a9303e26392708077191401d4bf3849a4fc24d1c76d134502a62e780a8977f010c8e942b5856a528a15ec2bd26c902b60569480976702b464349bb85fa231431393909363009490649af8a62303a4d6c597259526ae2cf927c89bb178c26e49a98b2248f24d3c08f2645268e3a194b28ffb1d143fe49a18bd64bc24cfc41b27a9266e0be825882cf17840b34999829e4df445e498b82960ffa4c2c9fb02462a324c1c76d177d25fe9bd878892fb3dc41468e908f130b2402d471d88961c72324c63b09b611a43c486d0890f192424381da92f3012ca00932524e525c6185939292ab190c899495385a2026c9e74951878e04648d7494785360a8475149418536016a49fcf531d163d7c150805a8047005401180a722f91f4e0fe81fb0c421f4a491c643271d1f0618287c092371e5c63d48bb8af655fa439d30706923fea2dac0c7082e06da012c02512810bbe74a8e91052e3a2a012c025127e262c903833900b64da429989311312261c05a85131245009617780250b6a2fcc2f592070a66488c8bf87952b5a268c4959597137516d64d682ee80ff14c4353402580fe00944c0807f004a0bbc3ca8984804b246c43985b5124e22ec1778749003218c40128625127224a44d981350246264c4a3843712ee1cc438d8fa708963e324a3c92913664dc438d89768b6b16d445d4873917617ec1778749029e24fc4a085a510e5250648d82ef1336264a49fc07f130a0bbc3ca8980925b04cc2aa49298bda26ba48dc2ef0e92265245dc2ef117625243cc8942917701fc4a082ef0e92115c48588bb29e60ee40bb928c917722ec0c2892d0ed617ac22b85e90f06251c1f191f3127d239eaac805a917717dc22d853b0bd64c9a342c187036d0bbe1778d170d09229602d83398bd655ea177c2ef067226fa3e1c42d0e76456c91b433985de264c177833912921a1449c88a50f8625f2452c2ef0672252434283972a42249a3e1d3fd281225da317c1f71fe516d62f589ae86730bbc34283392372264a19cc685114a1f0c452898b00fe1a1417783390b6a18bc315801f13062014a13897d12d21bc411686e3127222ec493839912a60c74103908a914b1a1417785b503aa07444938939114a25f445dc14727fa2ea4a35899e914b0754177893903a2249c03f898313161a1419c8457003218bc012862b284a54bc2ce85a712ee04cc4b486f1133e048437189b11f5516d62da81d5134d16d63e189a686730bbc34291b9137d0bbe342898b08ae006431780250c560ce42fd891b0bbe14542da88a528d6268c2c688e70de20bbc402942523c6504c2ce8979026603c4495938d281a3ea2177c5df0a2a51ac4d1858d11ce18ac00f897f045a0bbc0e88601125622ec49e42ef8bbe1454a3589a30b1a239c4b68601116a21fc9c380c505dd239e5ed952f125625fc49e9209117724a45d948a580fe26122dac07f13521a1419c891b13161e5c2da87970332115c00c80250dc6259c5ed8439123e24c49c29167131a) (ReplayFast.packedGroup 6 0x1a443094db3850e3d4212ec25d084a3dda4abc18f12ae496a6d8c7230e521a84a8c4dad8cb613626cfc45f0a32498a6c2c34b069218b48f44d67851e3e2a6accf7b1ee20a6c7a84d458242165c93b4d2789861372685cf0705363afa67ec8832a264a5a620c26900b530ae0a1859102cd30461eb92ef07b92fde2d4913c97bb3adc82190ab051a3bb2582cb0507e60f9454d4b0595160fa46154279aaea2c142048b0c833b09ec5d98279033a176a5e4d13b03cd1c1e2f694708bd317a4721870697730fcc0948b93174345bc95d44658c8200dc2324aeb9742106420d8aea9743304420b8b2297030164333823b25f518f631e824122652dee6528ccf0f2e33425a8c7230e2d297e0159476949b04a49814a1d98162bbc5f78c1717ee502453d49f183ee3ac47f1828d1f851d563aa958a93d30a2416891df12a5131626292c70b0a162c51749d3a66a04da4d6c7e10ab6564a4a0c9d324b627c246fc013249d231609492e4883b107410389e891430e5c610488f825204845074883802a2ee243bc15117b921b62ce87870e5a1d72426c1770f99202eaa295789003145c87d47c9824a2a923e2d3410dfa1e1e327864d11dd0aee20f82bb22b1017602e866705ae4e52390d1d903051c760f2825d20510ea61d483908ccb19e42474663809a549a308c121135914ee16092d700b511de161926f00b5111e9bd805a87f74aa42ac8be0875309143e6434f908e216215dc61110990ab672a823b21bd08d629f957284230b7c19241e98d5607a2101c53d0a761aec91f41f185fe4f020a2c239017104e6156805a826b02c48eb40458a7215bc2b28de108e2011425e412d8cf60c241164039838a076201ac0351b0a04b4a2980351b0a04b40218dad0a7a14e429f8dbf028a36ec01c8d27177e371c5d082511ab2476c2a18dc109b62e04620823906ba367c6d8837d069900e601a8d85025a00e41288a86825b00e46d680351b0a14e4685812d02c207c46df8139048604d415d8d271b82080c92e8dba8407136c84541f1806a361401c8d0b1b5a14e432881ef04a614d46e38a871cfa2564a2f80131a4e0aec6dd8d591b82136c2a18b81188208dc1ae8d9f1b620df4ab3412d806a361401c853903e219440f782530a6a371c5438e7d12b2517c0148d2705020aec6dd8d591b82136c2a18a1d025a310443681210f9202f20f8c0351b0a00e46858dad1b7e090c09a8d2702720a0415d8dc10c6e05146dd849b2a1a136c1fd88df11aa153434541399b7e04d401a8d850072342c2b785651cf636ec25d849b03e21de4a2e8dc7027235620f8cdbb1a4e36b46e082a127c104e668580351b0a39ec6dd849b1b5a090c29c854323f22dec5e48865048a47546548d9f0636077209acdad1a16090c01a8d850072012415c8f9f150e474c10192d11cf609146ac86351b8e36ec6cf91f90cce02bea76868a807314fc29e85d10ba600e405783de807336cc6d6853d0a7e0d3c6d880391b6e111c1d481350422342c01a8d85009214d46df82351f3e320a09ac53f006a361429c94c51a4e36cc29e853f069e36c401c8db7075235640d18355150100e629e853f069e36c46d98dad006a361401c836d0272349c14e83831b3e04d4021804d1a16356411b81a306aa297c0f98a4c826b349c01a8d852a8a14d41288dbf1a1600ac09a41398422342c01a8d85257e3704024836d1b5a14d41c18dbf1b3e090c31b8f9f00b2199c9cb921e807314f429f834f1b6236cc01a8d850a7207c4693804908ee0d541ab80391ab204e46e3447783e2349c10880351b0a01246d98dad0a6a113423b453584a6549a23bcd0b006a36146df8f9f185e08d629c856f0aca497425d4211806a361495f80351b0a17442e08bbf0f0d07c601a8d85016207c4685804304a255120f8c0b10a7a14fc1a78db11b6600d46c281f11b3e08441228235009a540ca5c4235806a36141228dad1b660a740588d590346297c52695030486004c9eb8dbe842300d46c28245007107c60158db30a7a14fc1a78db1006a361429c81f106aa0d5c01c8d591b8e013409cc13907324b020f8cdad046e00d46c2853903e249746df86671b5a08dc02c8dbb093601e43db8d6723aa08420f8c0351b0a14e4328814504a607bca2f8dbb16a21c846e34145806a361429c925c826b36b411b8059006a361429c921f10161ef403c8491093646fc6dd40af869a0dec1ee4039806a36141aa83571ab255f46e34035806a04d46ac40359ace051401c8dc7006a078c07980ae8173199ca9140af85821de41624039828a00e40768d66807701146f04039806a0a0401c80b91b7e18f41b281f110020fec0a280af1b7600ec24b8dbd01f2359a057c145006a174c2e7853b0a7e011411a8d9f00c650e40574235817236fc3338235028a011440188ad0ff2475401a81e30a7236b4a918d450a6a11dc24884f48a6b19548d082c489eb18f411a871c826b051402081348173051427a8539270236ec6b381e3006a05145d08d591a4e00f414080f901da36f416282c11a8a135c3bc80971b8e02e43e2812c89eb470c0a2430781ea0b120a2cdad1a1600bc01a8281047a429c3fc88030ff647544568825060e36f40a28dc506e60c946cf82cb05ba36dc5f98dbf0c7a12746d041459a160c1c6de802f047a429c3fd8825100622b4400888f0f7a)))) (q (q (ReplayFast.packedGroup 6 0x210455b83f10636270a8edc6db0185360e29580db24ee0a4c0ac88d701fa4c5c07f8d83073e1a8412c870301b64ff4377822d1fbf1b6c5354fab9fbe27da6c1c1590c0a0e5479048d7a57e4c5c07f415981fa05641cd4175826605d402380fe82b303f414980db27fa49dc29583a50e820564995850b0e060dec2ea84c71b05056624580fd259a0a4c06d91e327fa49dc29586050dde1b9c379916111ae476c9ec8fab058203cc8f4815914d6009a8f4c2c1074a1d040ad80db27fa49dc02391e90ad21d648b587cd0bae0dec0e742c1a5ae0b0459c53d99f564f628edd3e123b53eae45880f30a75235e1148fab0026235a9fec6eb29cd4f869a4804302b1360e32587571b0547a61d286130eb90a4e966848b27c24ff429587012816036c29580ff281a1bbc37391e90526016aa06c0492a4d502e0799407a8a625fa9fed3e104ae036c29580ff27c21a6c93b93fd0492056426c53fd8a56554c06d852b01fe122c9fe829385020a4c5d98fd10a154ff69f0869b01b649dc34a87e30a5603fc245805b28724c2c2e18784a7e32a0c4fa8c31186e30bc61a93eb8246367a8f4c0db24ee14ac164941d01e6478c8f48158911f534c4fa47c9911e1f244e253e18a561c12966c0db0a564f84966539f8c261e02966c52b01b649dc9cf40fd8916036c0e8814f2b224ea40e381cd0a56175c8b580fd26161bbc8b08f1b0726526c08092cd018503f6042937d01fa4d1c0b6448b81b649dc295848b273e4f86081803f0201345693b93170205122e06d852b091634549eac4390dde4caa0acc0db01fe0304a1c815928d947a69e1800911653456245840303a2036c93b91e901e629ac01380490a56100c53580db23c64f541cf86a104b2345438153d581b6478c1cd51e98916036c8f181d124ee14ac07f93170735122e06d92770a56101436d848b11ae4cac06086ef22c203fc02182c48917101436d80db0a56070c9ea848b057247a407f49ed98162fec4f68a731806301428c92b689171bbc21f9161080a1b6c93b82c501e650e4245838300d92f0e9b793ea956f2adc3cc8797183d2ade60e8795183521068f293e1156e332c6618aa714221cd40918840956f2adc3c98955198e2f0c50a53e195524d8c6624f219e42568cad08c36a7b32d545a6879716a54f5636d93cf8a561c029d4c0db0a56142c45985d72a214e7e06d802702b24ea49855397a72e1e4c65b8cad272a33129cbccaf198e32e49cac5190f412ddea648b76a6df1e643ca8b8ca1cb37849a350bfa4fa08c411990ae9e03171c1ef4ec59d8a42fc14b82991e0142fe9b790e49d8b4174822829d1d893f969b890e5050642fa7e2cfe51f8a0a0c7fb53519ea60d8c82253258b3e05e4a6b52db8a724d42490c921264a0a2c96d5325a64a41529c9c70d0e8d4e46149934da59a016a86bc1812ad541361b290d69b673a2c6d98f529d773aec81b82a12099225e311889697872f0c09285611209409e9a69026a71b1b5c9c28e05009e344493953899e2a0d74779538780924e0e8e792d10f0102e616b80b8a70303dc7dc40b984ce02e297dc0590cce4bea857ce550516391a31cc6390e960172814d02927020d6485750299e4640e41689028a7033e041418f74a6e30a2c14b835f1ee14da685e82df1e514d960189428a4ef116c93b5355a1523bac14890dea687436c773829121494d060528328a6630a1c14e90b8a64f498c188532592420a1481f52dba16e0a0c86e526f9f723f6c1418fe8a087116422d8507004940ce02d8293a4de4b6c1498285053e40ca149d0430526409296dd26f25b60a94a1f515ba2b6016a977c45908b6009429592eea64702844299313aa621e1297cc6290d221cc2978c6ed0d261c0a758c0a11d614bbe25a850697d72fac54e4aaf8ad256da25acdb50dde2ecc284403b807612d2542caaf2a0a2a12963c5e312d94a36931916096d3165ca5a4b67a8a2546c3c24b6596d22dac5b3891d16c92f66380866f0e092f462f687670e4e1e0a5e3cbc517b22f4428c8bc6a4ff405480b8285203549f693e907b0506420293ec297051641e293bc45922d60092938c9cf29c22b1a934c3f719f2338c51680b51a89498e377802527fd493e36d9330a47f061c0a18dff034d48f62f8947aa42714640b3520d8d2a1f8a8f4c0f928a61c128f3c0ff0f821c028b3c5d527061f8a8add15b23ce47a41439166a3d3479c85d829d1db9479e14f82a105123b528d0d2bf2342473a6f0c0211bc1371e6e38f52a3bf0b5c83d51c9a15a04da8e1c5392b291d0e3a191c3004d0d161a28390a3870d1438b51bf8c521d14a2051a1808603ea899c7790eea44ca8b5c52b0a11452605a8c9493a314c44e851338e2e207a87dd1490f2142b63f191f4a14f0074009813aa11704a42f29421243940d6341886e9f87167c4774eb1807e030a4a3d035128e3f0c14c8eb0a06b3ed4a5e8ea69d6f036ca234b959d6e2e5213bc2772a823f8e05581c691df17b473d88ee8aab17b42aa4f9f825204845164edfa15a3b7c15090ce9eef3ddc14382951f153dde74882891d3d23be5d788ee97bb109c2354b9597ba3ddc1538b949eef3ae41478ed09d7f3b1414390349bc3005c0614dc79ab20a247af4dc58ce21a9a6e0d49d22d62e62685cd0b1dc936fe00a93549b7b02840f3417582ea36ee02081329b6f) (q (ReplayFast.packedGroup 6 0x1d443ac8757038607148a58f171f02525c29582d7174a3da202fc92b0f2e150449581370246066402f8741086e478c402910101e2036c07680e9004a2b840e094d3021e02d40c441c19d22112c74b418993c22f1c20c8fa2821f304c20c94d31f060c6c5e9405f9256017c1f983f512ea25cc611810f174655745f7405f8b16048c0e080111846017c38c8c870ce622740f187eb034a02c405a8bab08064b7202fc58b024617949748bab016a06943f28e0f0dca058c2a992bb00de1174636869f0b4e466468840118b16048c2f985e50a6e344c0a38e810e7610545d486a90faa1f5c3da856308a2191423191bb101e183c1ba951d06ee06a4919870b00be19b40c581890f22004443486e108a507062a081370246310c63881471d021cec20a820b0faa1f5c60991bb101e183ca4084392a3a48cc7a282050f220704a26492b930a2f3c518892b144e1d048f1880501e203b45708a231b3e286a513c58513f60fcc4c28541026e17945118d9f143626bc38c926125ca1454196935f144d2f3e4c28541026e0664a648c770e8210dc8f188052202036c06680ed01d203c40128ae117ae367c5e74ae18d3e169c68884bd0e061c8c33c8ae0979f334c28a94d31d3602d45e74bd78ed63054a698bd705ea0c6c1f08f831ee20df4a2b4c7798ee0f8c1f983f5184a2e9c8e88d1298ef53242c589850a8204dc2f294d51b3e38ec6128c6f135e1c64a8292e50a2a0cb463b935fa1a2493407e4e3b828e3a043548e3b0fae135c9af54d598e6532468981471d021c6471d8e0f0a222174a6a8c15290215b42bf94fca9ab1044acf94d317ad53264c28541026e0664a6491e3100a440460e80e901e2339ca698be7016a0c6c74854d38db6100c38294cf8eae1e02a64c98518fe344c74087190fae1a3c67392bb135e336a5fec419081e2ff2a62cbe7063e2e32980c0db2b21082e1f9812308321cec74081472601043e20c873b1d02344c0a381090faa1f5c70786a92376203c34786452a3a0dd4105810ea98719b408754bd882a113aa59cc73177231baa51c3f307ea2e8aa3dc3e907e630b23b0c761146124de06c81c7106606548ec8183268e51ea472c93708922392a4fc9fb14462ee450d48e5830e17940d487e51c1e23928bacc53166a502463f48a7961e1b7462e4761966a569c65046af81f645d404393171782553a19ec49b14bd043e385858b0be6179429b861d0e3e1d84475879102161abc19e810f114d26160948984a20310ec880549b994228c466d92591719232e0c3858b07e6232a30bc61725752ea60a38ba8a903066421c9216a833120ca0c52e988064ba2292c52519c951de1979476a8f7053c0e88833038e06548ec80faa8ef06341f995aea25f1a8ca4b4525a576154c2928cd891f7130c28a912e8a4b11742d4808d0a4a23ea62dc515105d2ffe18d8be4903b11f4289881c97f32fe462d841117fd51c650c8bb91441232e5da88cb172524ce5908933164d51b6578840b161951ae34792baa433104490c545785c23d92a14c8b717314de645882c08d53179491086a9205d2fe6205840917f140267a190010a8640225a0cf2b168242827f1d1610f823f8a93cc2c3281a0b1a0a6c01d029a49e2934c2c328ca0b1a701cb9523ad12fe25f8e029bff27dc5028a17143e06345dc4b5d96162b4c92c8b1e96b702d4ac34b5996ba2d6448e8b5a99f30c7c22749ad830e26b2626d37908ed26b65c989ad11b52cf61b882cd076d29a62e981c6906b0cbc8a292e5106a156c2ac8a689663550c6114b2f87d20fcc61449f387d20fcc4f94a61967a2e4a515c143030e048c2f28dff0351244659e94108fef1b6434d87048c231fdca2394570c2228ac5978cf9083617ac47e8583296a3132308c7f72852511ca2b87f712222cc43088c9d0672016c9348c4e8c232cc40c3840d0c22313a488c7950fef33145079447198e1cd4a2b8b170fee322419c815d186a0fdc6a280b507151fde58b876314c2109c3f787f70c1e24443c886df07164cac02d86db0a661c02a2bd251288f4f24a22879511ae33daa22ccf528831e5c67c406d81a601b23eec7dd034950fe1fa805aa8531e54516491b923631e2a12c1d5284d5086ad58b2d2a5e305aa05c52b28894f8624286f0a7b32f6437846998db21a6438253a9816a016a995c18d299d4b369558c4a95ff1b7c3e1434f869e2bfa8f4d30701be0732814c01504fd2d9e5b38fda9b07211c8ac491b92363192671c797158d33860e8880499bf1e5c5984cb3986a2fde3cb8c4e8a1f143c01248d797ee1e5c46b4bf7998a1e4c6634b919196120246bccc70f3233e23a3d14b07350e2e6598ce30e8e0e2c659484183a24ea23a3c79719bd140e34f808d17ed122e263850a87170e2c68b8ce0875310ccacf438b8f2a338a149c0ad07a109765d2812b0e8d05d61e683cb015a176a0acd33b17225124a6540fd8a56036c93b848b01fa4b3414986c902b205d446b8d83262e03fc28186ef0de60adc36d80db24ee4c5c12c852b01fe02c49fe860514d6009c116804b02b6478c1ca838306fa0e2c96f83a90e322b8402d8bd104ba2adc1f8902884bb4e5c3e489ed23ca0974665450381b614ac07f93fd24ee1814995850b1166140c2e185d5098e15a4060804b0aa21e0c38c86130e06016c34184c5073e09348f1843b10a6) (ReplayFast.packedGroup 6 0x151604685312afd134639d83f3025217942a488db112616ec40792a70f21114e1cc939c82cf081418841638022017c1cb867d02ce16848ba816308a6134434f85850b560234298957f097215ec22e875d0e324d8c2a28c252aae224a268c58509a2309461f8c450296484a268c187281252ca0b1c16322e9114e62e94091859059e1cb81670cfa45d20b3c399072e16140b1845307e60fd46128ba70826052c36d92e902ce1d5c288870488a7061c2c285e508a604a4a048b9311b62d843f287e70c1e1c643728819116e4ba42a9860118e62eb426a84d703ca0c7c1554453830e30945aa84130dba1fbc8c7860f10b206ac9028cf901622fc45d383778db64c120b1cafd0252253c5948d9f16461a7c046853111762b82087c73f0e7a1b52008c05f0022043c0b18d1709a2106c4f087410f2e27cc68b89f7135a1c64481416380be0044087858b1762345c2298741072a1e5c5858af916ba4d8c38c8d10821f043c503818d07d2345c2b18760821f345c0b1810e8023017c68b81d906ee00442688187083618641ca87970a8204dc4fb812907e62e4c7a28f430c1e10d4201885b28ea113a30ccd1713c110ce36e843319f1134668b89e68023017c1bb8bb10246017c1bb8d1703b215040088395026e1e5c5698af907e63d0c201800f03ca3ce49a48e7b150e3d247a38e8909b62c92008c05f06ee345c3cb8b0300222c921bbcd1706ee276c51881870b0a231c500874113f60fcc2688618918f50244fd437793be47c446387190e820e54688837693bf048c68b81d90a8227bc3a08395026e2bf456a83f31e86100c00781e51e720cfc68889de93df345c59a8123160e2bf41f98e3b1651114e3cb845293cf1e5c4eb49e18f2e27dca0489fe86ef232c1bb8c44918f232c4638c2491cb048c47249df93b62b5459495771645261620c841b15dd0bce20a841b1605017e179805e92231f843af8d828cdb498c22d929b00490bce179814f0b5617ec0e88399072e19b421f9203039a171c2e985d91256003c1fa89748cdb053c0e888330b5617ec06c9277038e48ec2e385d30bb2065407e8375080a407c3c186d7237a1c8c3a88ba50ab3498c18942f385e61562277c47d0a2613ba179d30117b60e646709591018a48540cc8151029e074441982f30b5617ec4b98797001e0fd4203854128ea113c42c881b1222311c5f786e316620bda2acc5590cda51ec4bac14f0b5617ec0e88399072e10fc90181cd260e171c2e985d9241e0d2441e892b8db624ac3bf483d880a2d9c7ff8fcd15ae3fe2336c55903320bcc0a785ab0bf607441cc8ce1242a56449808151044a25cc00783f5107a19b24b9c6db2af64ba42e0892b8ea21d5ca4b89278b02141437e483d880e20cc0cc85fb0a82003c41e8911825224441e08811108a3d0c7dc900721ca0a9c7554911804a244436986d71c0a249c1df8779245244ca493c8d91ae23d0c57289b0922307dc7a481e7297227c241ecb55188a312418f8c5a8cdb2e3463f8c1d18a6081c90281291f9a3cec42d8403078252e43078be71f8e3ec414681a48ab32f6ca3d814f03a20e6441980d924ee071c2e385d906ea1014007942d203e3fa47dc91bd2a650dd636d877f0e521c8c3ab951880031a3497b800080bf46e402f4011821200441f98374899f2e840d24377987e55dc5aa43758be6162c29b8d13028e3a0439d84150d521f543eb8e0f113e114432291bb101e1a3ca8e837729860dd202fc05f0cda1e5c33684cf107a244438c89f70252150409b8a05081e1d8c1f4818d0bca37fc46d94110d3e0e542ac87e113be203c33987910db64a9a488c741120734446ff483d899e19b441e8a0490d315b42bf875c907b27fc4ae89f68f6b0c74370c3e9122119b62678a07146206341f485638b0a13442b187410c333444a4f4563831a26bca4f44d18e32261430c44cf899e1e5c267816389a251ec2c581230a8204dc3368719190e215444e868f031a1ed445b8c970ac62e6434f85a71932058c037913c8cdb1d042c581230bca0e546888563031a1fb42a3866d0c1e367c45b8c3f16fe18049a784d709aa19cc36d87811d3e3e2c15c823d1ebd19ce202800f108a07947ab466d970a49646684563992e367c64944d18b161794a3d84d1031a04242a3885518e6117c38c89af18dd13460918c5d1c76325a267c123021e114c59784cf0e32321c42a889d030a0634430883d0f6a44046148bfd06d6058c227823d0ce5133e2298541026e158c36d87410b16048c2f28d11072a19b437092a10a8e133c26684d108ba3d247d680f71d3d1b86648957716d5158e597874102461794202805b0ac61f943728c870e3234443c086d7072a07f43368f57257630f40f28b7c8ce70e545b5466d992a333c92c8b828ac723848a481a488a72cbc2c585e508a6308c6388c59031a4a842a38bb9098611746368c7508c71a7c2d3890288a704240088c94821f32840c683e90212215463f87190e8234441ca949a80bf24ac02f879703321504493813713ee04a41f9810f0e8210dc8f18805220227bc07880db01da10647c18fa3144a2b847ca831b08062f12087ca1f13fe10544fb83f30252150409b810f13ce02d40d287e50c1e1b9442d92bb19f2567c50b89df13de169ca40857d134d043e2fd955d0db655ec20192e913de17047ca8f430736))) (q (ReplayFast.packedGroup 6 0x3c4a6993a903810fee3eb8e0f0c1e22e40d28887016a1444a698be2877750ec2fd8cf719ce492c2f3811d07b232841f488e10fc2183c8dd885b0776053c1cc81d118a604bc1cb8b8d106626648ec8c7f11c6101c197844f06e208dc70e43bb99ce179c925811d11c21f9470787e123764e14027872b0bda167429c8a3118a64cd41dd811118fe1d043ae886d094e11d21ecd24b0e5617b429c85fb03321dac3bf86b727190eee20483fa8677142401243398d221c0a084c76924961cac2ce8539266a04443f18e050ce21d7202fc76b2b35004621f88bc801f00442d980110bd6003c19d91a700be276450c81870211042e2f2861682130eec510405f802217ac8d3800f0676042c25f86190bfa17942a081230b162394590853300be15242218b0d02120fa42a38bb908c204dc43a83d91f45017e19d800f11ca048c0088339287e017c02d44bf8676003c59b88e514650eee5dc89f886774944008410b802216cc08583f3001e00440a084c50b6a15ec19d81290a9217945c987e10fca463c37288e5036a156c90385531432117c510433b898a00440a0800f0bca276458692070b1624ca085c4c500220504084800f097d04262da800f129a252c4ec8b0d0212042a0a0c53301b243b40ea85c70c1615b40e3410ba542103c3b1818d07d21fb43f08847077a1acc42a83bb0e161f94372880f0bca162c2a386450be61c7c30e88eb0e72042c3c8833b0cd20504ab845b5801e328c51995a7166d131600885b300220ce402d9207098a0fcc094800f284a017c0c388e528e1017e590805f164d131600885b30022003ca128afb097f23944fc420b84160e72229c0252631082e04589a725be1a8c25f41638be249b2008c0110f2e00442f9800f04162c142f2853718a2327c094818d0ec6103c0b18b3311c21f848c78847101e215c0db927b077a13042b0879109d60bac6778ab7261233945dc8cd882c7003c105801118a2327c29b85f3031a1d8c2f2812911c21f8442b89bd02c6306c26281d12a76114a262c20b001e327c008840f0ec606345828c510252179447087e1108e0ef44078541098a28bc900856115b21b820b1c20b001e327c008840f0ec606345828c510252179447087e1108e0ef412d895d18fa03644a2843b29610046007820b0bca33ec62a8ca30b0a04a447087e50c1e1b9445b85530c0211742888011166e232c51989550ffe367ca0c8cdc8023003c1058ca318aa004460f8cfb081651dc640815b0bca04a4470860f116e16143008b0502c628cc0e888330ffe036c292d54f01f9058e20585850bca04a447087e50dca154c22e860f116e18040c6800f269e1b8424c831d19ba4b7c5c74011801e33ec1058ca30bca315409488e10c1e22dc2c28601031a270458280111466058c0848c808417082c3cb8525041616143b0800f18aa2cdc09483f3030e105c24088db0c1e1c6442d92e92b3e2fa2292c00f0f86082c3cb800f0a4a16d46708c808b6b1494980800f18aa082c09485b517d24ba43ff944e8b6b003c105876108220c6c3ff882e8a4b003c62a81290a8228cc09b85251902201421b91e301e2036c07481c10b6a100c3ff8f988b6b003c5f480b519d11496007820b18aa04a471d8ce884171d8400785e518a233ec09483f30832082c599818711962e4c51787e10fca463c37285b524f633bc2ad85248417003c6288cfb0ec210641f981290a82082c21b8ce10fb922ee0d2860f10b6567a3eec1371f2a100c5ff8f828417003c6288cfb0ec204a463e820b145e1f7402d86db19ca4c04677839d0dc644bcacc8cd88fbb003c3b08cfb18a2082c517873b08320fcc18d959f14c221642dd880f0f221b8c9808cee8ec3003c3b087c387e63c823b0c7c30f2e1f0c00785e518a2306c09487611666061c465841b08622e4c51789ad18fa183c38c885b25d22f9467c839317151f0e00785e519f6315460f858502520fcc3b08b3709021f9430786e5116e154c30089550ffe117ca718cdc8ec306645ed800f0cfb44041cf46198832106c578457b881e106c5864549830e0634586448b830e26f434285b5018a33bc29593fd0c661b9c245445399de130c67241638a22440406c85d729061ffa048c5a9012100460e8919301b21444aa888f126b9003e008867d001d017e05a84ce801f058c008805f08a61e5c007841b030e1504597854928122e4c3f08397231e211c407844118b249ec34287630ac203141de879104b60bac36f8315143915260078541072e30a43b18b2f0836110461186dd02961f0c4ab87f1231e1b7c12d8e6110b20e645a992052a3a059c50e445382c6017c0088797001e106c0c3845302520fcca0489ad17261c643f0860f072e4ba48c7885b175631c493d80b51772156c4648c6d08ba1a7c688914719f22d7a229c39712ee003c20d81870bca308c39d86dd02961fbc3f8918f0c1e1a3c730885908a60f8c1fa8ba318861b6c97487190e521c8c4b68c3d0d3e546422291b72489114e61185e50a8206ac058839916a633e445f8ba306ee2872007c397001e1e5c57c8b0b12ba2c0a007c397001e114a268c69f1a2215ec2a2400f8f2e2be44a482f3160604a41f985630e321d443ab800f0b0e2c7c046853115c1003e1f98129045e179426885490db62274007886119f1158e11792e9001e2c9467c80b50fb9) (q (ReplayFast.packedGroup 6 0x16d605984190ec6063409083f30dc2238418e87e11716211c407912f077a336416985950f221584900434f831a0d3cacf457b8166143c55b8f2102420fcc00786110bda55ec02d80b319f610641fd8ce48a1f02cc67d89bd1e42003c3088563193e4aac63e91010bb2065c21d80d900fe143c1d2407fa68a17b436d877f0e4e4ffca8c870124720c5c33a807e8ac7066433e4547831a16442f0932b1b82183c67988b70fb6482428c8cdc8a1f10ec06c923928aa1ba413e44338c4a18c433644318806016a1ecc45908b6143a1d6c40d28d90bde0a781d122810bce395924b0bda39fc3b5938d0efd02ce68b80b284cb1f8c4d041c1a3022e6c319411f88261fd2084c1d7075902ce08480b30b3a17b4395924b270a39fc9148457009e047c3a08397097e344493991c8823f047c2f081c105e61e5c132924b023a309421883e313d50bce0e0811f0bc24e1422b924b023a167439592290bda39fc0ec933713d64e341f191f5239212043b5865d0fc211042d0918f0f2e09a42008941114d070608f81c1024e09969c2872b0732256422b859d245217b473f924b271a05dc8fa85bf0baa17643b587150882168413441c1823e4e1422b859d0e5648a42f68e7f2496076499b938d23ea47243b5865d0882168413481278f2e2bf208fd24b270a1cac08f839912b2049ca3c81c104ca1104471817704d3403c7dd835b1ff50996395876b09a226aa0e0d24b023a308c4f583e30862179c6214127823e1cac1cc924b023a16745818af915a62cd41f982f302ee05e42b1954d08824b3c585411fa70a115c2ce872b245217b473f924b03b2047c99b9479271a0e6c8fa91c90ebe1dac32e8441201e3eec7fd835b0382314c57f8c22823f4e1422b859d0e5648a42f68e7f24962c0c4eb938d23ea2be459a876b25562c2a059c00f021202cc1cb8127023e2fdc3cb83f3145a3e7c104cb911351049e66f811f8166312c5968cf708360bdc1f98546816709a43cb826907b2337c65983f32a12061c1c585e118f626e44db86dd2ad21fbc3f8918f023e049c30791cb1cc221641cc94ab03562e2402d80b10166481436d8c19260a327419782bb076e0dc43b28265041220521ecc5e119be54243cb8cb307b228b2134cc4b165a31e41f984130dba463c42c8cf70322326c2bd8399170e10cc9028bdf143a1b6c974840304d249a22bdcb2d189628a42a3d5170a8b179c1c5443387ea2cb463c8b87082610ca264cfe71fee0d6c7da44c5804a14ac82144bf8b3a1cb434b875c894f498c40440098012512a251c59d0eb905ae289816a88c31a7c2a24439a3b2537a1ecc3f32a2d0eee17f86f0857f211c91640df81be10fa0e0d38508ae492c39585ed0775037e097813101bd062633c8580821346e40e0800f031204243cb83d924964e1402784570e5617b41ba85390bf610e40a7839903a204bc4ac8833072e0d2461192b123b2009c0a880d30bb203ec15f877e88730f64925938508ae1cac2f6859d0a7217ec99a89ff003a04443a08d11136221b4acd852b22cd0f663cb924b06ea0db4471872b0bda167429c85fb165e0f640a7839903a2107421f85ad107a07340e485d9125510760e880d9133a48ec2ec89aa87b30db49c2845724961cac2f68a0513ee1b3c36f839b077739fc350938d0df90dd649483d88213003c0e081610312167429c85fb0bda1cac925938524ca4cd408883750e8221b43ae8109094e566a1bac16124961cac2ce85ed266a04449c2804f2a2649941cd8e7f0d4248a44d7938d23821bf4382852b0de2036490b830928de071a0d8c4c901f906260d8891b03121e5c17bc397145106263cb81890362246c64d840f1896048417b8c170716179c370831d072a2e1a17bcc4b0242058409b8c9b07d226cc88083950b8e17645c383750ce506c63cb81b1082a06244d98a2919360e640e8818d07d21d8c5c38c4b22b21b3c8e6832f1096472c36f855b083a210c730885b1082305c1b8844f19d603648c98239046e48ec28884a319a906c63cb8189259a326a0c4c2f703121e5c63c8ce11451062621c879702c204dc17b838b036226cc63c8c4b28421d04a978805086e478c090841901b603c407683fb29a62b840c442f788720eec3cb8415033228a41cc81d1260256444ce8b8719d6031460b9205063a081c371885910360bda1ddc3bb08730fcc3cb8c4a8777058409b841506da0e2c3cb8c4b02420eec60b83fb17be100ca6992e90db63d0c29880f724ea1d5c7ce8e951f2e19247cd43fb816a22ea1ddc12102c2509c21c955d29023e5402d856d0afe0e6c05a86a11d2e1d743bc94e8838346e42fd800f28760eec0e085390bda1cac9259385009e0f641fd81d1072e004406c899d0bb226ac3c1877f011a0afc07d43fba4964e14027872b0bda167429c813302220fec3a0875d10da129c72143fba4964e14027811d0e5616742f0839b0d3a1d7439f873d07f63eac5038a01135e238420489112b350fee23083fb18ba309463992b7135e146463744619c1e22e44438511103e452a1fdc59125790706a1d838b038232741f483fb145a16ac0a781d1126e25d21fdcc4f256e204c28c851500de335c5368cec838306640e0839903a20e5c5ed81511712089463d8c19063a081c7e441c1945a1644627813707e63e7c1fd92bd18f6201421b91e301d2) (ReplayFast.packedGroup 6 0x78c96e46b7801e0fcca8040e38a56038a359c71b118919ce00787950576003c3cc8a308577003c3ca919b01660aec2f592230c2219cc47289fa8a8b17942a242bb857649443398afc8d3b1fdc02d4673a33602cc33984a10b661842339c2bb0b6619cc007919b0166184438d858926c649445874673801e466c059861107e6540400795ad0cdb02d4452466991461d32324c32f10e506e618d81b88c7b037407f46258db614e4393872f2a324c9c338826d21591876059839e8c3307444cc43a98b9e0ea2219c4332325185e30f92f881c7038c9ea451b8062146a219c459086516d60e8899c8af70acc6de4573805e18f2232c4db08c9157639e8b508aaf1794817452380623fd2250d493001d127e02592468917148c60740a98b9202a222ec799001d02ce3a480b287f700ac1314169883e05a21dbc5790ae50ea62e18a5c870f2ff497642eba4c653bc25342bb8f2a003a13bc293062d064624783810b01004609793ac801f0044059800f0bd6064491186108323466c008c0110321059e0988153087605dc8f4401184ee0fec15d814f03a24df4419859f0166059c1d482eb05ee04bc07e802500210aee1d480b3057602cc1d48b050a92059c1758bf91e422adc3cb8c81166e450c19787f50fde1fc48e58e6116790bae059800f288202cc1d482bb07f6167c17581d10726059c05989951e422adc3cb899908162e3c1bd8387023a0eb6868841085d70ea405982bb0166059c1d483ad07f62c142a4859f0bc20bac3cb8c1f18aa27042da8cf3057e04740d483ff0c1e156c45b8601070e2e3c045933f19ba14644aa43878bc21ed215fc5390b3e054c2f8852b0bf217b44b2870707261c9c40f86330dce303c6e286fa82cf17841fd80b302ce09dc15f894507d20634175840d0f2e27041c3811d026204bc0d483ff2632183c2ad88b70c021444a3f87fe870f27044aa85ed0b3e15444b2870708ba1c9c9ff8393171e0e1c66e85310e024bc440f43878b1a1464300884f117223044218861093e1284121844e85d702cc3cb8b36857f02cc1d482bb8f2e328a0b3c3a907f602cc13b859f0bda2c1415f82790f2e0bac1c3844113823154640832f057655a436e875f023a1fbc3f8934512ca472c7308727076e0dc49ff825b02cd0e1e3cb80b3057e2cda175c3a90166328a15fc0b3075209dc1fd8b050b3e17840e8899d05ee061408e81a90fca20e43cb8f21083a328c6408719228909de059800f288106461d483fb0166003c67a8c9f031a0fa415f8c1b0816064413b8b3319f60bac42c83932b1a2e2a175c7630816463c423880f0f464a141de856105d61e4213bc153193e306c2cf8539137a17ec0e8899926fa0e4c4198c5117160e0c1c385810bda09dc36d848b23fa388a245c5ed0b3e04bc0bc802704c2054424681590bb247d4a1a88b084ef101402d88ef04ee1c720c8c3a90166327c63e848b03222cca245c3fb001e02cc67a89bd0752074421f8998857f0ea40598c9f07d206340078cf507f60afc59985f5091633ec3b18ce50bce155c3f087eb231e158c3d18cef0aba502c26085bc8aaf02cc1fd800f19ea33942f383a9193e4cac4708be5023a155a2b1d18f02c615743d145578db626f42f681530b3e14e4383855112ca1c9c9ff95190e024ddc298839323822e2c6e286a70a1f19d46d1448b81660ea464f83fb001e33d41f482bf166631f40c8cc51032233ea15fc18d0b3e26f40a789452326074406c899d18fa14c4aa88ce526fa171c67d8e2301f6179c08e80b1035a314415f87e08753143c05985ed2af6016c79083f30af6155c55b831b075217843cb8b37030e105c5ad8ce88753143c05985630bda55ec02d8557156e1dac9a289a30af62ccca3983a90915155e28780b30ac617b4abd805b0ed64d144d18f2107e615ec1fd81530b3e14e421a86170f2e265459b818719d252ac3f0887f0aae33cc06e85f1094d155e6e085570b1a482c66e80c50a624bc425346178a1e02cc2b185ed2af6016c3b5934513463c841f9857b166633ec931818708363394a5587e10c1e463c42d868519f20314a478b8a8be317e43a294dc8b6b307c47d8ce88af70fec6708562858b4c8499d82c48ac715ec28780b30ac617b43cb957b18fa2ccc5f281870dba1fbc30794ab19c9158e1fd850f0b3e02cc2b1457b87f6143c059857b166e32040c386dd0fde17b4abd860f00b652ac674457b8b3e158e2fd814f0332074441982f728c605449be91f682d7130c0b5450f801e02cca224411829e0744419872087f702cc9fc84110f2e10441fd80b318a22ccc1f981210be25552208c3fb016633ec59b8c5507e6048410443fb81664fe400780b30c223c841f981210a1e17843cb899507f6328c95b88e10a22183c42d8411156e102c227959f063a2fa45c786db225e1fdc5ec870119ba1f8c8fa85170dce33ca208cf2119464adc28893571902265488085d908221b6c5ec87010a8f1ba48fa44119946016c2a38ce887f702cc28787971e4204841f9800f0c2217b42fd853903321dacabd85db00b6158c55b8bb3001e02cc30885390bda10441fd8ce888231dac0cc85fb080e10441ee8c81100a478c06680db01e203a491587790e0a2e5412983a48ac702cc2b1450f81663c842878ab70af6327c0598cfb08321d8c1a78be50db616d42f8c5e719c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x495405e40b78c6e136c05b46258caa494a30ecb11294e32ba2d7c58b1769023e04792df0d464c522c9ccb51986117c6554563a8f2332c2168c668a8f151ca118a9d082a2a3a2a3ca971556108454844a18942102c20c8a9c894329c42078a7e88bb1b0caa34439a816037437788b30b8615a447e43c3957a117c55a43778d761394418827e869f13943e7434185423cfa187ce891d5a150c75942bf9b8e35641418d6683ef07dc7a442bb85323ee2135c59f1cf62ebc9e9425d9986540466441bf9d860d6c77941b59862117c617413fa49630d2066c26b062a4f7c18740b38216282a03fce0f2551003e03f943f036a02cc06682bb001e1e5403f805b1e42351405a95ac819b117403f805b001e1e5406681bf036a058415d80b31e422cd44df813f080a32840c6837723e631fc308843b02b644045e882eb203e207c11091be827f06d409082bb001e520409f93390fae183c0d280b519cd033615d800f0f2a3074066807f00b60c6c0078795036a0aec0598f21070e328409086e10b5e0972066c00f0f2a0aec60e807f00b60c6c3b5800f0f2a06fc0da859702c20aec0598f21166a04842fd8199057e31fc21b91e3100a036c06680f101d20bd41ee83e1065a1acc30885390bda48ac3bc8b950e0a094ca1642bfa4324af212ec40b069d06fe03f82bb294501fe22e81bf00fe0aec0078795057e09742068b34837f117415d807f037e097600781b50b2e0aec05987951e4252d459a41bfa8e6261459a407f88ba0aec12e81b502c206fc88085d9030a10ec140800f01660f0c3ca8f21137e47cc06c807f0c2106fe22e80b3057606d40b0825d06821b6c0ad800f165e1e547908ca1137e06348f986110bda06fc1d2912f0a8e336c7f1843901b606d415d8593001d10e60ad88330db6071c2eb8195203e1abc98b8d15057250e437b821b843609620dfc1b502c202cc15d825d06822cbc790800f0f2a32840c691f30c2217b429c89bf0db617ec0df83a5225e151c66d86df087206f407880db22f24f6221cc25d0576056c8a981cf032e03f467884390fc221fc2b14439836a0aec21c41bf857606d40b080b304ba0d045978f21001e1e54650818d23e618442f68539137e2adc1c386db0bf607140df84a1089e0c749b7912f19b6151c8bc861d0b27164c440860f2abe56b230ec6db0a564ff43fb916723e9164e36f8cf10ac723e46734547836a003c2cb86fd0d061a5434d95ad0fc6179c3bf91fb24021c643f285610cd1128642d860f057606d46508c53087347ec2f38ce68683100c3b584370332478c40283db07ba0d0c1a091eb05ee03a406992dd004e07cc1d24409a78203fa1f9c23f1f710dde20481b5028e003c2cb919085d705540ca9216857f02cc15d800f0f321e540da816119420ddcabd955d016217b459a923f0c2109760da81610c3906d622e81b4843f101c34241b5801e1e540da83f30576314a0dac25d0ce610e41c982bb171a0afc15d84a1057626fc0da94c50db6087c2a7853125e21c043f18546843f0aec2f681b5298a1b6caac8ca1001e26fc05986252b5a179c2cf8b8d030e054c0ac932505d60474097813102ee06a498c80fb25921f84a1c8cf10ac6087c8a8848d0ebe3894a1a91f485d71b6c2f685390e0e25942a887272a3251a46e28221278906d600782bb137e56b42f385ed036a02342a7853108da164c20394671346004498c82ea8b27061c41b914f2b0d06d600782bb137e1894ad685e718a617b42cf8b8d19b605642c981b5080e519c3b589a3002255ec9a2805b05d6079405a931926423ae20dac187001e113c42c885b10ba463c30788a3036a06a42b0811d230e1d32312c5ed0b3e14e45c689bf0d061a1c66d808d0a9e14c42369497097a080497887030db615d471387e312e2152c07f42bf857626fc0c38c1d28e60c7441b844f018e216c678860f057e128667b84a118a50afe00780b3057e04740d485e72b5915668fb8e2283eb07d402d425d801e0aec12e843918fe1b743f7860f030e243c8ba8cf70bda55ecad6949d00b510e615d825d1669107604694a487d355ec02d425d801e1e5412e43c3857618bc59742f7804a036c93b425d88ba19cc1e1825d05020aec4df81d1029e20cc2da819523b2003c4a28c7f0bb2174c2e38bdb194217ec0598c5325fe33dc1ce859f07ea0bdc5e4937484bb11741e186730c92016c12e82bb0db632840c683e9137e10ec0a785fb001e02cc62991f319ee059c2cf85ed0e0e25942a887270c4a5464931821504421c0425586a684bb02cc15d86db18fe32844df814f0bf6003c62992ff19ee14e42cf81d1106616d406c937d083a0bdca9d8195203e48ec21c872f0e4e15ec12e85588c93557402d462f85760fccaae8ba2878711741e143f5a6fa460a1e1c6490ce60aec1e1838719423074007959f10b6183c99595ac8787066415d8c1d06360fd40a785fb03a24c0490a88331ad23fa41e083c30c5e1de43be922a8d6f47f409782608c93117433986b70c911ace2f2800f0b121aca35bcce1057630746508387031a0fa415d814f001e314c8f98cf70b3e17b40e8839326de56b418e85e70dc204748fe94d70305192633986b7057631fc0e882bb0c911beea488a6711f1192621f8ca1070e192462946b785762f9c00782bb2af6100c2f68cf718a60fcc35b935b0162) (ReplayFast.packedGroup 6 0xb7e5e18b76848f3bfc76582e51da90256112822700364712000c09500ba0b7c00080950bd61e143b390e10dee4a7435e90dd08ae1abc49a409590e60b7c04a86ed0dde1ba4012939e812f07647f4409590e6000487082df10da1e0404a90df0e0a1c54123845d28ca51244ac87691dc6010c86d80971e55091e16f800110e621b438a90e1012a437c31b87810e561ca43a4822f048e3b8c16388a70cbe0e64344912f119e497443390db0f8611a426d83c30f2e2ae2123c22f0c6e20dc26c90a10502455446e800d0d1a1a24248866724ce420486d82470936395238ac09521be1e043958477114e19ec840936b0e29025633786a1114e025205bd3651ca9025e72a8097016d1fb61198e548f6751943c04715a1c211dc4bf90391fa21964321828121b6076c40187b3115a1b4436684d50c2a437437b90df0d16126c38a476992e203bc840823b1ca9000600087ed00bb14cc38240018fda1e0416f870510e61d24394872b0e46498c0008095292e14ac45d946107760174a3294490086117418e8739102a1da4550445da76a294a02ec7ed0e0a14ac16f897f10360174a7480eb109d02564578780800308bc3c088730e520b7c39192630e561d243f687050e3222ec897852b28c200041dd8399117a20dc3e1831b012a03bc07c8842812b1fb438282df10e61e0443687290e46498c45d852b0e321d24395822f225e518400083bb117a1b047028399106e1f0c18d805b03e6352c22588a70cf2407c1ca875908ba17042e285810c3620f407d884103b22f040e1809522c6443488580b71de920f63e080a7107a541a22ec7490f0a55ec22e843f10823cbc8b1936522151f0e09b8aa115061f243e148bd92fe201e07a82588003144416380f501d61aac40389a5093600045428ab0917729ec53f879714e522cea24902924d11fb63f6929d0f020b7c93187670e461e142f58873a7ba21cc3cc8797159921ce56488618f2a2b2a3f6c2df0cde1bdc3f68861265a21cc337940d2a4e0b1c00c88a690e70b7c23b88a710db24bc4984861a53a19bc353920710c221cc18e93dc90c329f4539879914f51fb6436825305be19bc36086f1225e1a8437b901f12fe21847e88ded0ed62684aac93dd0b8617b422587ed26164e2c1e788b301d249dc8b594390afa046c0bb81369167401c80084d5200522be23b92691089229e360939e90e729649dc8a5a90db094c23b486188ee1b04626485b80360054049485189362a7a096c12d04b120c607587049037206c118823920ad206e80d823f212519ce55b93ca80bb016c23b881b10620eec6da863b0cd20174339484f8502210e8028fcd25b23c7a420d1131e624b6484847f38fe62c5241ec5fb2b4920de1578fd08cef19dc3784831a0a60a6c88a481b8792415a40acefb04723b2a404c8091e520b34793480985a2477a403ce0105a239223ffc66f0ca21a9a3fcc7c10d8213947f046738ce63c8a3fbd01b1e46415c31c905c87771b0433d83ba8feb22bc34447f18f1e43623f6cabb0fbb1e6455c47db932a26fc4c98795137905a60a5816885bf0b7c37e47cf9dfe0b6476547ab977e1e0216fc2df0e0214c48e087ab299e0b7c32886a70c521e043d7d57d0f5d1f0e7ce8e9509b63e5a3dacaa1153e2a8c03e8aa489574974255917e8f5f4b0453283a48f57094c16f47a39bea1da673784db1cd10b1e163915a8ecb56146fa4761a8921e0239cc243046e424a396c5690eb91c7e1b982d923d90b4e9b482d305a23cda355d0b9223a27a479946498e3a25fa16fc2df12fe146e7f480f70e010b7e38f82de87930a6c88e42df85be192423b83c90e421c2c11e822f050226ec791905912fe02847dc80f720aa146c924905285bf25fc35582de8dc303cc7dc46ab81ea1c0216fc3c905be416c11e8e7085bf0b7c3804333866638bc1219056866708fc11e8e6c85bf1cb41e4872112fe11dc37e849f0e7241648298f230d56190416f86e120a2112c199473992fe0f2411e80f71c3d1cb61e48721045e11dc82386fc8e43455c11e82311c7d1c7e38080f512fd1c760798fe88e2b03d472a43c98e020f244bf80f701ea387a385ce2f053639ba370c2fb17e518be24d862e87931bf44bf83c90e011b0e88d9059005e01e424884991bda4452357c4d521b5084624f82110d85192688f829b20b50f2632483c90d861aba36ed1812a611b0e359805b05364e021e4c49f0502084481c90e3005e22343fc91d5275603ac795421185020f2407582111e6e416c16b8325005e2144446421186e6201c8ea87fb1046248c1088f228793447c82c8373005e0f2444646698cd2406a324d3810c921abc02d829b0d6703dc80346af81ee3fa2339cf2b05363cd2334d08105364252324c2810ce603ac32490812036425484b8f271246214410846498502127c23b864905960bec334903920b2414c82d90510d5619042258b448cd30b2c017888d0ff6209419290e127da438a324c6492072416c79182df14951926140802f17e61acc31a938f0cd2200c3fd87b3104a192435746b38cea14c4a6786a68d5f43843d590e28ce70a04126901b212a4fb484b46699e6e4fb479a46498422443c2259230849f51443b5819c815f02bc53141f18cde093c0f8454d85ae218c19287af0a9918be018863b27764bdc6d0448789aa121a05ec03709ae)) (q (ReplayFast.packedGroup 6 0x99c76547158db61c2e02489e28dc3000436d805b0cae0af40ff82df00861b0c7718ecb046e37d2368c28721011b0e43986ab801e02d441b4523801e21ca0f8c1f10a76148c334c6a1100e1c0a16cd07b05b242f22ffccab0a2632f22a6c6db24de016a291c53b00021b6c02d84870a3703a4937449f8002189440f8bd110e6003c41b8cab197a505c661448790120c4c33944778e5a1a02234c6810c25119636d8000858303cc109cf631f7107c610981f10582000436d805b0d5e20240758703124210f616f83210d3e2dd45b7851916d907c600082490df2192c1208da504261b4c36d81f100b6202496b803f208619cc34f869105a638142e085c30a1629ac86b809285cb420485082e521c5084e000831304260b0406e80eb0db6016c4908333a7360c86007845c85a71a446db85fe8493206c840936b21bd09063f687212101084e000831303e31b6c02d92d701ce1fb485f901a80fb184c2ff407585a62d02035c5cb0f09007e19990391caa090486f400d92e201d407f400180d6007c382800d000214ac1dd824508ed01ae0068001003e1c140358075058d01ae00f8705001a000403580758a560eea035c47700921d8423b4069a1b6126c86f401f801a093400086f7001a25c400f82c703e203fa00fc0010dee003433d821305fe0eec9df9311003e170c9404001801a1bf43808001058e25fc124904707b214c403a800d12fe092433a86510d4e0b1c21e88448003003437e824d0dfa4a743808531098a003433a86a700024efc9f7806b00d229ac3a087811a961d549404001801a1bf4000800f0e024a7433a85310d4e01f419081ed01ee03d423295a9072e025c7dc823d1c3d1196190800d0dfa1c0494e86750a621a9c26293d714d610f6136939e8657109466543218dfa084e006847704925032108c67b2a560c820f4d44900a21eba03ad3bf0026549a01bc7590f0100362328037001a09444bf400d806e003407a8704801b00dc01f800d212a4204000800f08ca08bc12a869b0d46406c3348643246211d401e9090806f003484a90810002003c232822f1c7e00dc12c909300ea3b2c150832b104e46c4a869091225e470203ac465006e09640069095210208bc38281ed20f627a40758f26806f003471f8001001e119411782530da100ce0948f5680571634909400d8002119411781e9058e25fc897802b0e921a848a586fd2382094400788c1093e00cc0788db505020cac413800d23621eec01b884f263e01d488986670c6e1a2203ad50d200900de7368e690cce18ec344402b83d225fc232825108ca44bc0f4897f03c60b1c000800f045e084438286fd0a561b048e088c1093e00cc6da830505020cac41391e123621eec01b8059005601d40b0839f06da084c32f86f0806f003c73787a31cd211a465b935b186100ce24f800f087a21041958037104e20943dd8033090e213c24d911d2a4a3cca243c4871cd910f63b282a1016a447479a911505ae10f224fcefb1dfa37d445f8ef684cf1f3c1338df506e63bfa108c1e908ca094c4bf41e98002003c232822f225e146c14081e9055e4704108870501d603d440488c10d56127c243d2d91c0108460f4825308c907a6232870b0a360a04232912f0002003c1178ded03d2039c07582110656209c8d491b10f76121c02c86c312464154291905283d3146c232912f1bda11dc06080bf05020004007822f24ee07a404580f501e61c04360871d0656209c8d48695045e1c548fa81370f4e22347dc41e9a25e37b4000800f045e07a437b82110656209c8d487bb090e016436189231e46415482984d50a99121e4368e2e8423438481c8e5521ba436c24c848683d31c0437082111cde07a471746e1a0721b8472a451ba70e119428d870b917a1c1228dc47725de028423286950d363784457931700b608bc38582110a3522be05086dd0d823f4413e863306061e0480f928a893f22bc35541e98c861bdc24f8e711cd207a40ed470b8e163952453c49b2b66298a436c1db1cd1202640489c280fb1a7c341807c8f57010ca244465914e21b423288c50f55231e0788fda918b1b7c00087810e561c140078b4d16e6525c295812916da2dbcacc8b709183438472a90df21b622fe31b849b00624bea457d1ed03b9229e43686fc8da3420484a86690da2406a03ec52b16da2dbc5b887810e561c6403e8b7290db533c3d5c46505bd08464bf82110e011b86870864321c61c0407580c31e560a045e693aa8da300bc5cf464981e6401a156c2ad047208dc736446588ca1924368870501f23f32368c64908ca514c4bf901b01e63d8a324c465210238fc3908739299e1e0400087b31d964254007944900a21b44848446588ca1eac232864904621b844bf46498f561922232c7ed10da229c11c82371cda1e04a2480490eca1192453c00121c21e04007944900a2012486d8ee30da3136c41b44658ca237d4737878112b239a43d186410da223748d8846508d212442a086170d4d21b64368239046e533c736486d9caa08eca6790de8fdb1c843f69038909f0164a9b484383fa07ec31092b8907b1f244fa4837997232d43c98cb68f4b169cabf87a527c12056605800f14f51f0e4c1839a8ed31da43e140af8cce126c05748038ed2444c3e1c49d1cd11da624b84991cd91c5694e920c8d5f2d0c5a48797168d) (q (ReplayFast.packedGroup 6 0xe4125805b048a09347e0825d045a000403486c2845b3a1c6fa862f1dfd01a6122805b04ba34c438a92d7049a3f04125822f0e9227ac1cc839507a2235446988ad0f7a22ac416822d093e3b8c7958e5500d254e224fc00f08960c6c23482fb14e911a68878f2f0c5e399a116c79b045a0b2c17d83290fe2438a116c6bb04f6084c00d802111061ddc9f8822d24361f3212ec25d1ded116e2ff85190a2a329a199c523066507c682981f121b50cce2c98333087b32bc3c98cac87a318ec34686890936198473843898072000437a824b01fe040c1e884650cf63784535822d07060e4c1c481d9039e462404f80fc87a3000437a8039049603fc12286f30cf61ad493b82150dde0bfc18480b100021b2436b86db103e016c5e889212802200c96f8b7b1bc20f44439849f001e235c95a8ca687a31f8c03e855d26660d221a3c1d924dd0cf61228038860b195c0218304867703a42a643058db607fa16cc39903b10b4e08093e701fd0ac6664800f1591045e08b8348855b158c58c40cfa23239ac24d9110810f184c6884085850e3be201cc0010db6021c00080851b6a0ac404280cf00021bd435a86f305a61e9402d80871b6a0ab495f89eb05b2005c026810526920e641ca81d9007206f46088305001e128445d831b21b10c169f8848713da3e047b482cd1ee90b4e0008085019e016c0438db5055a19cc38586c31dc63b2c1668ed4855b1bcc15686f50d6a14ec9b6892104b20b7c3d286250ed22db45bf879716f9033e00086db010a021c1828001019e0ac6169865705610b4e073853a819f016c04286ef004a1bb40438305061a000435a82d30cae498c06787e300fa15749999195072a07f2067c00100b60b4c04286f3055a021c18682cb0dea033c1608e7b26e60cec19e844b06521b0c4138ecb1df637d48f081dc867b1c84771433ba2123bd426b910686670b0422f88d70b250b4e0428087060a146c29d42b180861b42043c0870002021437a82d9257e092602180fe810f000404286f50172021a123c59d0e4a1d72101c1552a9d07c614190b48173116422d833a810f000436d805b0dae0214379824704b2092437a86b5010e0ac415b827b1a621c547e0801504261ddc9738ec504061b0c0f88e051a221c8486e90db092e2dea043c0010db61b5c04286f3048e096435a86ef0dda0b4c05692630fc6021c1ca855d1b0a09cc1a39316810f14f436b87e30db6016c12c8249010e020c7588d311f820ccc3bb86c301710cce8d2800b22f50b4e04280010de6091c12c800105631b6c02d853b049f03cc9374247810a000437982490db6091c15886ef004a093a158c05b04920adc69887151f82084c22e8777001e3b145b780b50405093e00086d70d6a0b7c70286f50de60c0c37786ed0c2601f43ae85c70ada16ac22e921703b2003c9cd9002848f000404286f304921b6c02d86f51242202435786ef0665084e35d824e83e30a643fb40b984063b12042c085000207c435d80b90cae0ac438184c50a624704109822f067a0b6495f8e05002a010c1cc8247102246f4165948103b20b4a19ec00103e2021405c821304a200040f880850172084c11781ed0e39084e158865700b60af40ff8043055a084c22e42d39d56387c8028fcd067a4002160c83712aa1e543cb8ce484cf005c1a4425da1b60a6482942039dc63b2c31c8e868173021400081f10d761b5c36d805b0e060924101825901720e541cc86691a621c54262852b0106021c07c80ef1c0a02b4123825d0ed6002ca0d85db012e1ddc3fb82991d550976a21827d10661102123c56d0afa11a43ae40b9810a080c381800104b2092436d805b01ea03bc7e088730d86003c7718ecb01723a1a101c08504921c0c00086db00b607c416f89eb0a5614c4101845d001e15141098b6f16ea2db45b98b7100de02d42c687088427003c1338b6e84071aec36b84c51c0a1c0c2958853056e03ac3b58317079e157440f86810ad215bc2ba875d0eee0a4a042c1f1000202147c781ed236608bc350871c83870f4418b40858582091c0f8825d0002369435d864b0df2410c70286910c66080c35082d30db6184c3f1855d0b863ac43ad81c3010a05f486b843d0201070e00086db1b4a1aec10980ed03b2142c3e1944304fa070c00d89b08583091c12b82c08e5b1b6c91342c180021b6c02d824705be0b043618ee31d9608c475e44ad895a4ff435347159b1a372414c8d2e890f1f249f8443d81ba03841a3918a848f091c120825d8d3e000437c86a113d60c845b7843d08e22dcc9438b6c848f000437c824105be1a54351871d000207c43ed881f17a211c436d86c90162214c15b824704ba03a406e8873001e121c24f900911ad121e05880010fb6207c5e886c90e324e5c24f425d9e42040c18b951f079e213438c8873001e4e5c12e42e5aa02330a123cbd121c907c600081f1048e010c16cc6db27050ab615684872101091e00081f105b21c5495f86db0e06016c172873907321cb412388bb001e3014133c0b504cd1ce600086e103e11cb618980d901e2025c46382871d551c8686d84d721b91c5616c800103e21a84370c6db26911b4612881fe890f0ab439c8e3e85cb0ab44b186d120f50b660f88001090e1b8411787150e3a09540778702848f0b94123828705b11c7636d805b10e61b0c00782679dc6) (ReplayFast.packedGroup 6 0x10f4926869901fa4724adf90d0897f17f428a82c0810f17f42be8741010e12fc39286db0a4a1332392c00f02ba101437dc3f70001133600784cd1912129c95b44cd8242003c37d81210bc2003c2668d9f190a06348fd92b707da1f943728557093221d2266c5370bc217f42f7800f19062dec0c6876323f64adc3f087e510ae1b942668556810f1d042be800f027e12fc61a808718661c7c688871924c21c8628a8c308e3f003c2fe93f0810f003c4b787410bfa036c9fe808727e112fe4f584bf0809021e24580868afb003c4fa891f0e161d041c480b323c6201417980f101da283c3578a0b1b3e2822059c00f0bfa27d43858389140606341f68001080a1b6c2928a09097e02cc50744bf8db614949259385097e390a292c69f292d06c629585250afa05540d8452581b620cc292413f801e0474091813e8e3b31ac3c98c688e17284c3c98a148e130c64a9646fb9972367c65746e1a7864fbc37e44658a261192317c2370e3d0f4628983d08943003c25045c9848618ba255c4ab238110762d4841c875317241d4446f8e5e11ba108c2ff0421091e39e82468da305044d0455d8ece1572365d53f19f91abe9518ae08d4b0f9441a40838106490a132c14104c9053629f814c8d131dbc5cd41af801e06ba335c3f119f118c631887428cd349f493f46618806493a31cc23b14bd17fe96a8ebe8bc708cc33545a1a5ae46f49bd4587884a0c122b9c5850b222722237c46f0aa912566608793197d059629b81230aae227c24a81648ac724e400789928a9b319c0078a928a3729240078b1c881f030428d42fb85420bea125c40f0495146e298940e89d32c640078a44899f20cc17b91d8898b16149db44ad883e255a253d4a10715127e03786a4890f061c59d4469881a21c2232c45f0b0e11f437d43d188be178c1e841419a2e0502204c90708e21c121ecc899113a21f43f584df0b7206b21c6c11d249652ba1c4c11d24961f221a3c595071105061c68347001e0f8c2f58141233633120a0c00f234e32b49118a13196e048c00783d90c0a050465f80392b310f66085818716350e362f5834724460e348cd8610871b17ac911834707c60e342f591a72446003c1f1925107b20fcc08584cf030e063405a94d916110fce2a0800f024620f21ecc00f141209746ea8c2e871b003c505925114562c4a1a3c34707190f4623e88f2871b2aec54585eb244627348d38ab30b2a4944523919b158a0e262f1812508be46145da4347a4a217ac911919b068e1e544aa8a8d24e229221a3caa115062a9451d94e113890cf60c78a968677051c36543338c222b1205bc5a1016d0c163b183bc85f70a9c81d40cd819a009a178cb17001e290a12ecb11001e28f2127c1871611092e213842515d108b67df8ffd06ca3eda10ccddd1b3234fa0f8cad127662d8a05bc0b705e231aa05bc99f016d033e501842713a902de9618b00812f048c9b09220812b003c20d84151471024e1c2839e80fb106c51b40758c222a92034cdef1bf60a3c6f840399b2e303200fc49d27c615ca000c03900d2007c0008065277e25c403a80eb0e05000601c801f00d2000403e82bd05fa0cea03ec01f00720bf403480010dc214ea03ac0010072007c03486db13764d2429d4069803e0cf4000803900d20cec29d40698db64bd2019c803019d007e000806901260af403e8033056e01d404a870301ea007c3574095806601a401c93bf0036004c00091db012500ce03e800100d2024c15e809500661c0c07a801f05bd00ce04a80010c9601a403e84ad0df200e433a927701260af416f86db103e016c5e88f2103ca40e482d8f2320aa0c7c274887321ca00cc65d409580fa00040348093057a00e404a87030a6203d4312801f0db627ac02d845d07a2003c88b81f116f21e3c17d9106812b01f493b800100d2024c01c864b0cea1b6c3698613103e1f8c702871714d64f5c4c1838d280901f60008069012600e433d807d1fbe08a203ec07d00720bfc00086f300d2024c15e86db00b6025416f407d80720c2417f80010de619ec35a927700d2024c15e86d70db620fc03e805b0ada16ac2e381cf068d0256127801e81270864000803900d2025c18287030a62119402d80b70a7634c404a91c728a220445d992730ed6006c055825d23860f4400f8093072e0cca05bd3490001025e232838900b60b2c034803907b214ec7e082fb045a0e2402d8fc11a621c5429d82190e0614c4034803900021d244f5847104ba02dc07c83d1012e0e5c125409790b646f498783f3012d0f4622e800f16de2db422f8b72816f007c05b846907a2112c9a043d9800211940349348871308641ec80690072000433a864b0df203fc08093e527a205f429d837d0d7618cc3f1855d074908b616f86c304590c1633a86f90811092e03185ab172d08b6771823f1d7908660348039000219ec37a80ff27820bfc182853a80d30e2401c824d0e0614c400080690c4a03dc23292770dae08b415b885304320bec253942717a2092c19990008497000415b803904321b5c17d8853094e2f44050862500b6092c126822f0732079c04b8f432002401424f8486845b00e41c4824d0e0601a407b846500b6091493740b7816e3caa034c46500b60e2401c824d0e0614c4122927700024b5c034865508ea11c400a8bd11022086440f4069845e)))) (q (q (ReplayFast.packedGroup 6 0x46bc05985770bf6110c4924229826246d43bc85ed072611bc925846d0d4e1c9c00c86330bee167c99d932111fe004c20284ed0452341c16f44ed8b9a172c21a827507c213b41be8d071671131e2f6859f0aa2115c8da87790e0e10d44d1876b02a606442eb83cb078e1ff431986e90d8d06462f6846d002a004c2cf855108ae1c1c4d1876b02a614e48e184cb0c66070426381908997189c2f884ca89db4fd49f944cd94e62aac2178a3a879f0f3c21e434186823a22253c291214511f67538eab052e3a8a23dc31920764094170901688a74cf4496442b93962b2c55881430b2a01cc571441d8a322af20ddc51309da1b8c2b081ba881f51ac3f741a78d1e183c0d394cd0aad0fd60c3925725d50dc606e8452869f17442e586710fc50d362cf8959267651249e9427f8bca4874094917084cf0d3c13f42619166507209fc5a7027d001e6e78dcd000d082e133915c82d31d8c39d8168832b1cd43a6415d9472081c51b40df8c460d32069c2a121b9017e02f800080ff53fc8bb92c680bf0fdc02d403982ba017c01c80d300fe003c06f8261004a05420aec03901a601fc0078261001e01fc01c805f01be33342c78cc71876125490e871b2b223384449868f018a31ac43f88f70e6e1a0c65c920b02d611ec20e8cae80bf00e4069807f02ba017c0cc9385249624a4027812f074d057603f803901a6003c06f8261198e564461d812902ba02ec657415d818a33042778cb881bf00e4069805f801e323a01cc0d300fe003c3c9803902ba01b49258131270a017c93980de82bb32344ca8150807301fc06985fd02ba00e42d4819519c22f6c105419580fe00e405dc08d017647f201cc5fd00fe034c0ae8793001e0dc40ca843d17b64c0401c83cf923a12521b8c00f0f26065465b42f98252367a0cac00f00fe034c2fe815d260200941e7811d242a101cac880c517b60e5c1cc8199098a205c0ca838b18ca32ec65484a718122dcc215816b0e761b8c2db82070b76220444483710c1e208419681af05f2096c46c419580fe48542038399072e2f6cac8920f018a4c042d5814f0bf61784007819507ea103c37186992b32145c23e8b6f09e6081c444922f10421c643848433a5d2016a207cca719622dc422f820712e6531c84243f5980e300c2778c04832b318c62f8bf52b8231820aec00f130247942d581d1072e127c61381950e4a104409d840f02b902ee29880ba879f16ac0a781d10732564490a83ad0822060c1df83cf002e039c40543a7829e074443b41518332053c0e8883319c2054489f83f484c34c0464740d38bfa01fc21983a704c21b6c06f8f2107da00044ca85ed0b3e14e40c6814f0bf6178400781d1106601b40d8937d087a125499282c11c460fd408e80d302a203ec2eb85d901620acc0d687e110fe23e436f86fd0d8e19c48fa40df8bda053c925872b270a0e5c3bf84570bb205dc90180df038d10ce2fe82610db6063403f85e1001e10cc79088d707da04a40e881b10582125428a84bf087a45b4298923b01621c040629495035912feacc8dcb103910ce2fe82610db614942fe8261074e01fc0aec5ab0db6053c2fd81d103620e5c012849f02ba171c2e985d9032a05e43bf93470eae1d4449380fa84c30e9c202904f000101b68fe812f011a14c4722814f03a24df42cf88330c3210cc35b806d134e0e0c0d2415d83a20574208406d804e0984036449f83a22f52249d2bf0f6506962fd920f14d216b20aec14f0bf6065486881c70696036c3148713029904fe39f9164816709b416240878dd61b9c9cf407f8bfa003c04380b30b2204fc090807f09261c7495487d70c1e127c2f6957b02ba0fdc35581a4893f17842c892a91c1e22e490487d70c1e051c09085fd001e184468986a905821c6426b92e929a20692249c087016604fc03f85910bc2003c1ba849f2552383c45c9209092626341c584a7173226bc25f8cba892717842c892a91c1e22e490487d70c1e1f540a3807f024217f42f7800f0a6e344c354871925d226bc0ae83f7034a02d465c8b7b0e76124a24fc087016604fc03f83750242003c4bd8c6518c2367c62f89af0e32498428a84bf18c501fe2fe800f0e4a01fc38e935723c901fe03f85110db61d1a03fc591001e221c95b807e827f02cc2c880870bc217f42f7800f1e4225bc61d8c21027e051c39d84cd184e0bcc24f44cd801e308439d8147027e16442f0818d099a23444f544cd801e30840a3813f0b2217842fe85ef093f30d49f885310d3e26bc2d38719093e2ef2059c087001e27d448f870b071202cc1798a0f1416367c50489af0e32498428a8a0d097f036c9fe848b0c2502ce00789f50e160e2404389fd142a17f45018725016648b436786db0ad61cfc39e884b0dbe149437e8a0b0dca4844504874f246a4aec507407f917201fc62b40878bfa003c0ad857d0b22021ca4091e3086e201417b80c501e2036c07684bf0242133424a82c11732145445a88b910fe383c90592f30abe4ce401c44cd8b22003c3a082f30d5e04dc26686990a2e11f44438f871f4622d443f84f302d60b7460246998bfa32bc5bd8c030dc62e6422d92e0899b329c65d8d9f196112fe04385fd23c6201407880ed05ee3c843a082f30d5e1c7a043c57d0bfa003c0438f2123ca265439292b70db614443808bd9097e125437382c10a32) (ReplayFast.packedGroup 6 0x1eee14092d28f670a0456d47af85022d2a3d3c2810f8d1e96140913683cf0a040f347a385021f7a19bc281066d1e6e14091ac8edf0a048ce4769850247722ffc5ff00b51b66140913883e707cc02d42b98572016a157c2af00b50ace159805a8bd30a04445426d84da016a138c27100b507f614081fc83ff0a040ff40c38502030a13ec28104f909ee140827a89e71b6402d41f983f2016a05fc0bf00b50306060805a84df09bc02d444f82821cac9c28e3d0bd10bee1f8844e8517342c17d84f2806b00d4145828505063632145cdc9051636223b2c2d51d491d8654c832f15251d5614f8f108e9b1d3414e82851be11d3e8de93128e9b37cc1488e4689df446c82a829b21b912361ac84ef054e123223ac6f7020506fe23a81be8e8f3d647aa836f1e9d0d3e36085f0804b00941a74743804a4ab21d6c02507590e9e01283a682a300940a84087804a021a066c02501991ce6012883e8dbb009436e42f3804a0bca132c02504c9070601281c0882300942084737804a53020b3c02502cd043e012810e8e4b00949cf471f804a36da389c02523911c2601291668107009404146e3804a44ca36dc0251b611b560128e048c33009430c46bd804a207a070c02501c11ade01295508d5f00945e043b7804a0eda355c0252a311aa601291f48d3300948bd468d804a53aa33dc0252871055e01281568c73009435e400b804a002a319c0250fc518ae01288e88c3b00948ec4613804a184a2ffc0250da917c60128632804f009401343c98be2415c1e490de8be317c414b82a521f917c6839829f2081172e1428e288b6f43f486f82a91dd516669a89038826704cc09b804f24491656589800f147d108e1258423163915f669082871b15158e575861c8abf4c1c1df90d08ab334a46c382991b5d155e7a882871d15154614482951be514b624d8638814b0ca4052868c8a2f435477982872161143e7bb8f7a89e74194685829921d513be75d90d505323bca276c29b1abd132e97e942a898f361c6cd82891b1512be6c48d991a3d11d614c82a721fe0d6c86a41bf88ea06fc1ad848d85363b8223acf1505363bba237c14110d511b683c82a11d8d11a6a1b8ed8827f009409f861288b317fc971904488af1d0421f433b8bba0cea226c23b1c51111e296847487cb0f9423443b187623eca207c37b21a11016012929e877329bc0078bec83f74d240fd8049058d0bde3b5951a827b30dc0078a88804b111c22b80250b3224041dc817724c902e628c8adc8057052c0154025888e009429392072b12169409e82f7004a149c05c80c5080a24c44c4898d130e250c8b98123081d04f609e800f210d111e3ed813d804a14ac9968459004a52a44b382f7088e04f4236846f1326250c498842f02861132237c447132d11b62238997088e264c223891f027a111c22c80252952259c17b85f92826250c498897b085e052c226c02b131104f609e8447888e1e5c2b14447801e24f2202c91f001e245a201c4971ced0fae226800087b7110405b8268869b40dc822835d1ea50b8e851908305c63cb2164c2c915ce300420d8bfa85930b2420b93c685932c3c20c8b08858b051c9494229996a003c55c4221991a003c54d41919e4221cc29183ed23c904ae1fb83eb07e22a5a00ccad1001e28d2003c59f0a72054c2f6800702820e5c1c9834d003219c40958191236a05e445882de8323054c29c859f0e8a00642c086790ce2279400340198bda0e4c1a68397000e050431586290c4e00642cf81910ef2088411482df1b4653d40bc8e22845305049de82de844319ec33a86fc832317b41c9834d072e001c0a091b502f208a2035c2b3252100465a1800f1495001e0358fc30e8a054c2cf85390726004409582210cea0e0c1be85cb0b9a0f6c6a48d93000e375c6f3823f167100461c9839700d63f0c2cf85ed002206441628da3277a05e42578550858b0e5c1c980110bee0b7a0c8c5f71f860b7c2f693251b4500460358fc30322111c0c8806b1f8617b4008876b264640ca008c191003201ac29c859f02a61d142c0848d1f8618ac31385ed2276009c008827d2065064600c85390b3e054ca4687450b021234162862b0bda1dc40c88625227647dc2a84191803201ac1c985390b3e054ca468671058a1dc47e185ed03224c949bc42c58c3e17b4161d1b51c864f4a035c6db0bda01ac00c85390b3e054ca4687450b02123436d862b0bda0b1416482c301421562162c5ed07260d320c8c59f0a72054c2f880ad0e8a18aca4685810bb6388c24680ab23ed00662cf85ed26424cec16292dd003102ce11f8e3080330b140598131236a1c9c2f681530b3e4cec9908019002a016c0c885a10bda1dac3c28539103e1b4c3fe819d0a75064616280b30bda04c48da859f26764c8400b837b235e06441ea92d6858b04c4237924b0bda11b429c81530b3e0e4c0598dc526764c8447f8141058a016c20284c7000a21cc1608f2105be02d40f28def1d8208ec75a42c5802e04c48da8403235e1de43b980b30e4e17b40a9846f003200542cf8539075a067c8e184cb0c661b1416240b3826217b41c9924b0b3e4cec47f85f7016608a616f850f1bc5017e439805f1e4102ce2e58131236a1c9c2f6846f003218cc05986d30f0902ce09891b50ef211bc39380190c6617b40a98393002e004c2cf82290806)) (q (ReplayFast.packedGroup 6 0x217442c8da71b52160242ecde51bce160242cc23b0472395a424d15f0dc2457c355482f872e110405b817d02f20b643d583972a7a02e47fd8fbb06b23d12414c00f01720f8c9b1824f11b51d8607991d685b30e548af814107320b6405c86db08621c8c395824b08860d2c09b8f451ff60e2400780090ec21e763cb851a85b3050416c478d9a9235e2335c8490eb9108e1cd86a1073d102e1ce839f02f20962164c22f116205e41cd40bd892e18ec05e424b8592108c125840b00122bca1a6c34d0bdf17bc7bf835b1f1917be1ac904c883b10ac20e45df88460b221f2c61b0e2225447d481c8802300441f285af001e2b445ab8b6f16da10a4015422d845a3d047a645bb94e6002451b45af946a002452944fba41238d416243c78bf213ea08cc3c702320d222a0c14127b5140e1df844089a702dc22091291f460d9483043158ace15e40c141b983720c52230d10306b644b2215c42b20ce0d74824442b86ca0d64882441d9f223d641ad8fa6882752141d2440d95460024520440980122a9a1f2c14115a600245ba438d82822cac0048cbc863b0504592800919690c6e11a8d611a9e0d646b642fb9ac6354c1ac8d6e80ef3c9482f80771c610b868118f4f06ba4062147c2e11d49063e7098e2c828705040ec411f823e40c41538eda823f0a3c14a8ec08013050c004811f031e103400781410f2e148c1cb89cf0b220e34965400985f600240a0854d072e102408f831b028200242a682fb001e02e44e583e5063a104a204c1410012153417d800f0812104e1ca8a568813050417d80090a9a0e5c007811f024e10aa17dc2fb001e0504430431b8282205217dc00f02822b220dcc3830625047e200811f072e050e00481410a9a003c3cb8a94823f050408f88bd023e003c3cb8a9c823f047c0a082f30a45047e0dc811f0286106c00780b9028210c44e58ac30a4616bc707885d072a19ac52b41b98012003c3cb8a95001e1e5c56385dd0b0a02e44e794e50b5e049438c87d70d1e154c00781410a460f0c3a08d10823f00240a0854c8013003c0dc87970802002452d811f0732273a08fc1b908021e5c08f800f08620e345f5400986da08bc1cd81b908021e5c1b6800f05f62ad4046800885f706e417d85df11190026117800908c10bee0dc8797023e003c2c6841d0c0222d4218918f12b62a720dcc11f0172003c0a083e3159605a42188a98823f134c1f180b9023e1e5c17484010826003c17984090a8229fc18d81b905f62b0442f88ed157a53fc2818ab48a83003c1f1812707322ad452d841d063e20ba269c0b9023e1e5c200836d001e15042c884d30bba16bc09294e50fae1c643478553135e0f0a2a0c11f0f2e003c4e744d388121004243c2f305d1102608f800f0e9d10060a0852282cb36446c985ad2039047e08f8143801e0504565413d88be417a08fc73b0296104c0a0811f05d2148c40a813d231e46ec4079143296e0de42dd80c5040a1e4436f831307820c5a09ec00f02820ba41798ac3017221643ea866b0b5e295c1cc89ca824f169c34f85310a4a4bc436b86d30e71047e39d814b08260f8c18d94bd023e21642dd918f2376203c95794b68173050409e80b911960bcc46380b9086230ec46e8039024e061c1f18143184248dc3f7860f293a30c20a1c8c71876237461a85850072049c0c385ef07c61d041cb89f50286121c23588550fc21f943c687191c1e1b940b288d2835700e454140b9918e02e461c8793187502e646380b9186a23844688c3b084e0f8c54185e124960474200898b114102e647088d1118e30ec213876315060ba48af85dd0a82063c46385ef07c630c426e88291866183c3ce852b0a4a06ac2048c2f09a602e2414c18f0fde20a492d88a1914227d226ec585247a50a225fc4c309ba1b2425f48e1824e00e446ec8c71505234e6888c2e91a3231c61348cb82823c82463c00f0f2e2a32093c14115f2049c57b48c59502003c61348c18c6e199c11d868a84fb1b0413e48bf991622f60078a98917743ac84482e1215522e6344819c91671b0413d461d84061872208c5ab082122be76f90ff052a3bba28bd09f0a2e0a5477048ab8d5e071a124c04904911a0634085f0913f436477a82872165224e31d849b17010bd6aa982f4911b003c3cb8abc8e9f338c55245a1872e238a140c2810e9d0bde14082f683f70a040fd42618502168202dc26100b51d0e3a1805a80bf0a0402f40cd819a016a108c2810421210e140884291170a0475842138502084a444c2811afd023e140808e84d70a04135488185023f0a36ec2810db921fe14092da84cb099402d47378e6e016a087c10f00b52046140881090ef49e402d4875a4d2016a2a5c2810a9521c614089e290db0a049c1486b85024392426c28114d5211614095cc8cc3198402d48418502468225ac281096920fe14089d0907b0a045e44837850236b20cec281033920d614088ee905b0a046f0482585024692410c28127f50c1e183805a903f0a048de481d850224fa40dc2812971205e1408e7c90170a0497a480985022112403c2811fb10cfe140833e89b30a0426c4803850254c23fbc28117651fc614092d08da31b4402d47ed8502473a3f1c28128b919ee33d805a8fbf0a049f247db85024fda3e7cd4b00b51f361408fd08f8f0a046da47c385024d2217ac28105e9) (q (ReplayFast.packedGroup 6 0x118e14e82851dad008e8a680230d5d0fce2f5917d2b1107f61428eea81bf119c0fe801701bd0ee614b902a8673204400a943283f707ec29d42358a4e56220dac2350b0106ae0d5850f0d221bb4236847683571c8c394850d24c60ce207ec0fd036a2bdc92881ab186d06d607e8a83017206d407e8c370c8230ec1f98c2f024e0ee40448c330e4213c2044c69f0b4e27ac89e8463011252b21f9c0fd0c8202e40da8c3713d630d461d8c311b3e53fc1f988b5072e463c91b8c208c833c840dac0fd0a6616cc8bf8c31150627d461a818707e6162c61d92a5118a229490380b5036a2322314c0a71021143e3c1850f0f0118468af9196899b14c43e84197886a515207ec00f151a1e5c1a38a8881b7036c0e79153032e03f223bc73f08ed01f603e84cc8b4700c4449456b8a26349a162c58b0589124e54384928aa31c442f844cf829e133a1a3cd1706670ccc00792510f2a291a199c795001e0ccc9038ab28667003c2d989cd0a6645fc1998abb068e2a2a10ec6eb043914b62d1814108de1e04914850f8ece1af2286c6bd0c661e12285c5c51e011406653800f155913de8578e2a86630cc472c447d995a003c559446d8cea500a234c5c329751016005868c80fb003c202807d14fd106629381e0882f07cc3c44405882e106428d43fb8ff212d445242a5854a43e21b9c3fb080a0dcc715440585360a7c71743fb9cbe38e414b8e6e854b0a9481f4373854a39521a2c29720d50cc614b8e3285a70a5c83442bb85a611f414e82ba85a711f47f482a31f6909f6053840502ae0d1210ec4890d2a0872135ce171c3608c470a4263a13641941198e7884bf3c3c14f8ee883c3143428585692529077601c8a52833b01641318372821b3de41438e98815f31ac0048b0681332aa401c8cc880f7422429690fc80530cfc129824505a61de4135822f0fe2010c0148015106e1eec3b9877b04fa067403d908901323fb41e090d521d60dbc45e40998ef2196c3dd88370fe200540148043067e08bc13582d3048a094c3b9877b04fa067403d814101321c443b48fa9072a22ec993867280f7077441b87790f761fc400a802900860cfc117826b05a6091412987730ef609f40ce807b122a0a5405790a920f2224c85240af83ba1eec41b87f1002a00a4021833f045e09ac3bc82d3048a094c3b9877b04fa067448a8fed078204340578331017104366ad8d5d1f0a3d947c486891d4a0b2c13d40af8f7620dc3f880150052010c19f822f04d61de4169824504a61dcc3bd827d033a04340f080ae821b003c0ee88370ef21eec3f880150052010c19f822f04d60b4c12282530ee61dec13e819d00f624540a081e1021a136c3ee88a683c31de419f81410fee1b6c29141dd8f7620dc3f880150052010c19f822f04d61de4169824504a61dcc3bd827d033a02e40a08e5f0aa2382c0f08e470d8a1fdc36d86fd0dda21cc35481290c21067648a80b908d23fb41e0819d03ba0a8412f8deb1bee112c36285010fed077673c83fb1c21067648a8469078202e40ce866f08da0b5427b81dd23aa208c225832889ef02e41fd8fae88db02e47b683fb88960cc63e48389106a0ea41cf419d85420cc41fd8689033a0b2c2368f051d9a3a94781446d8542143c27b846d1d31143e2368e9c8a031f2437e86ed0d5113de16582a11d4a3a34236c6fd0dda112c35487c887f70a8469d8d371a461d946994331854234d46928d390eca34f213ec33f04a61de43f880150ede026413e86fc84bf33fc68085da83c3343c68685da821b374c6e840af9bb2376c2ed4099867e094c1228779045e1fc40218029122a20dc234807b0a2e50dc04c829508da190426d90a9015e391a04cc779122a20dc03d943708a2078419f8253048a08bc3f88043005202e43dd850f2156397c84490fd021a026424d80590cce18ec45e87ad07f60cc40ee825f115111a623482a1118111a62348edd1bf63c2c7678f11059a12ee24d863b0cce2d3a234c28908da11a476d88931be10ea62b594f685a70cfc32d8399110253c41d4817f067e094c1cc826b0fe2010c00a8013122a20dc05c81410f76196c3b9877b110244c439886290e1a12ec169848f2aca148c43982c1279202d40948d1c85a707442fc95650bb6140427b82d2897712ec2418575252d0ea619f82530ef209ac3f880430f764d6418a87730ef6176c00a870507521bf2135c77904d5219e144846d08d23b5c76d87651be109ae41b826b1142050417481d9079656e22f4c129279109ae43385c704d60cfc41b91310bd2094c37e87f10cb61cc438685cd0ba6004c122808f0e0a14ac33295652b7123061439437219a41fc4498e52917b0cfc11787f10086245441b807b1cbe43d484490fd00b2487c24d83fa90cf1fc400b8013067e1d5c1228399072a1d443ac88a10dfa219c38248a183320ba2433c5cd0ba6057c2c083c7011e1992337ce79224a44ac449909a869f19bc1a7407b922a3b9c77686410fe2010c6f987bb1d2200a419f822f0172094c1228eeb1d92126c02c88c1119e235443387bd00f5212609588c507de0f9c541483d909220f2430cc6700722a4227cc4f90d7d217e3e3810090bb1dfc424c5ed10d520be1cb82d922be1c8c39487570ea2110441788490d5602dc2d5915f0dfa1c14292852b002222c415c8201002636ac33280fb02e2) (ReplayFast.packedGroup 6 0x3d141b2900e8617050420484e8847f0d3411f82e1047216d211fc5ef047e08c43fe427984f20c2a167c29905063a3a14acaed001230220dac1b5072101a60f28068851f0134701423b8ade14f43404167829e03640e888330c3a03ea098c039154901ee48a82e9059e059c1df88af2b8a0c8c03d81311da23bac7738ee51be60a3c76441318c7e0a54a1b90792152391c11d813080f73bb487a8e5f117601ea175c14103b20bac1c3948086bb3b84777835d1d21145e7788e9d06ba3c4a1c3c56d02650cae1c38c0b0656322a167c0b902ce22bc28b835d059d1ff67b5908d06ba42723fcc25d00122a7a3cccd6f1aa60d746c0471d86ca0d6c7b9470b9b020d6c6b746bf910622046df46a5816a04a41c546999d0a38441ae8e6283e307c400493b1159d16d683a8f5d06ba412a212c141007222fc2da80b90282191401c80990b2e1dcc3bc871919961d8c39a819510de23d403a880f0e4e4d143558673084a56043c88cbd0dbe4dfa2dac141007222fc0c680b90c8a048404c859705d21dcc3bc83e30e320e9466586950e6a065443788f511ee01d4423860f0d5226d40588e0304b616d2322c9c5007228422f1c7010a5605d219ec53929e1093e19e818d049d0cf619e8a3a82031c043e0810089bb0504439818d0a4633346648b1b0ec6109c98184a909ba06dc24a80c5176d16d62c3826d0ce513f69e484a9817204a41f191f3021611f2247c70b1421019e03384a909fa123a2c7d03d20da0a2481642c3a36a0b0c0bb883e8aaf402c7e78fbb201a388431f85e2897702e4125844304d1063e0c78e131cca0d9470640aba27602ac8eb415582aa053c4e944758252330a21dc141001e0024523879909d1107e562800f1989081e548820714e50576007800902b9105e06084168667003c18f833314b50c4e65b800f15750b3e7bb8f7082cf245401480b902ce0c4c7bb828927123c2c1df8f07059e57146fd83231d9e08dc25d8f11065f094c40b432386fa091406f43138052059c48a80b91dba3b7c747835d1da60efcae28313102e037c1be88668627094c122886682cf02e414382a102cd0c2e1b2897c84f30a6414183651d1d085e22c834d204e0d6c1ae855682cf433c10b8f7b122a4324322881b122a4324ae281671ca5085e48a90c90c8a0d7485895c51ca6059c40b80df219a0db41be91f920fe2194333823b23aa4eba0b3c22f04a60914866907f0263126c333841f0d1502ae0558dfc825f1cbc39380070be10446097800f0222009c3bc81410e32047417491e503720704664821709d210ec0ad81310726085409b82eb237e1cbc393871304da4c9a098c11d004e044409781c102820ba400791e50e3206e4664821709d2332c39a83a52afa0e8416f817902ce04c49e68cc305fa17947138904842f003c0a08ccb0ec606343bc877301720f8ca338b6914220e4cabe813104b609b41de884b0dca487466180070d5104c63bc81308383050400791e50ef20f8c01c85e103821e4c3b18b1b084e12041ff87e10c1e156c2b0880f116e1e4430086df2b05070601c800f0ef20f8c38c851b199a497c2c788290a22235c380872f0e4e498a0dcc141001e47941f181c100721c740dc80b70f26262c28d41c1801e02e40a083e318ce332c916832f2932212a0dcc039001e2c6c6348279131504be088812e826306e48eb412f828221ca088c7790221045605c81410fba293c5298a5114aa177435241118e461ca43ab86aa804f009c088817708621eec4358779128e10c2013c11102ee10c43dd8779128e1cac08a839d0e5e0444098812f0e4e05bc18581b9014209d401385f1042e0354a5f41158e5e1c9c08884310f761de400385f104ea06e4701411188621eec3bc877b026e14e4395872f0e4e0e7c1d2951f042a044419181151142440208ac541128d04460898111022a0e443fe857703810c2e3b981791b7604dc08881150e561cbc393830b073e09d43fe85f08617044c097951f07c106e63bc830b0dfa1c043ab80eb03720c4c126839c86171dec3bc877323a6050437686ef0dd2184c35481371b7e429c9a3817902de05ec0bb811310d610c415c85b50d7e176c16f8da31bc60c2c23a45b58dda0e4c9c986ef0b6a44bc05b84410cca35d215ac3c50d760ad43be86e30aee1a623eecb75001e295a17bc82105ee1f461e083c5079622e20c4c6c10e861b540c447ad830e55b23cac00f0712223a3c4d0c11c96126c86144ef9b9a001484142a589de0a9414f829720e11b16402839e894f129c362476f8ed6200a224c44900011da61f880fc8ecb16ac40d95c303051d6e21e8caa8e7f003c1a38a5a8e2b0f1417441dd83ba2dd2226d3c926b621ca08fc6d5072e19aa034c71500d2047c14a844d20291c568109073047638e2034cec11d6a08ec034441f893623543de884e84f31c5413c8b1b083e31a238ac279191915f62be8715053a0a8c6c4406180c2009a398c6c10df917462e885c10f091c86507800f139119060288d051af609141298d650b4635f22bec6410e2915662ac857d051a0a0c69644a7a6860a1c14e90b488c7118c25346c5a6860a1476c41fd9db607f477d466f913e118c77246419a560a5c68f45cb9d663a8c1ad8ea88a1b1d2c7594085a16e021486e447789ee0a5c2e58e2a88cf3d4c1428f50822f1d6c2c0837f022d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc08b40b7816e11047a24067834a1a84033848722be1a8437e87050b3a0e5400880f901e244bc925872b270a04cc46f91c1025a454a033c5fb090e457c2ce801106ea492c39585ed02661d749148155260e080c0338456834b0504243801103b20b642ce9229072a1a8412380b924960bcc91a9135016e11040fa8268831f1f440fb4169809a14d200fc02f003d059605080c282af1cc4163411991be220c318839e822b08841f783e7155101f618d80b8809f1d0400880b9026e220c29c859d270a1cac2f6804f0eba4cdc1c3877f0f0e055c338863280230e5c03e8011073254f423c83c5002e51243bc8431105a380a04ac8311c0501f60088757072e1c641cc85ab0e561de439487230d5601f40b88095023a55f40bb816912c20b2408a40958b56063c03ec0110ef21c8c39487570d561cac1cb8719073216ac218833f03a60eb40d280b903ca025403e800f0252331c58b829512be319203ec44500fa04640b24095888a02e40a083e31aaa355c1b58f59000a20ec04a8069055a1d1c3f484811601074e008839908620cfc3bc87230e521d5c355872b072e429c11282c9034b00443958397073202e40a083e30fba1174007803916f22dcc5ab87ad15a1063e1d6816882e310fc2208111075904560a087dd007204520b4c01105d220ba0aec2e102ba0d941ac908e82bb3dbc1ad8f66817702cc05b40958012025428d406995562a442168a3a802300441cb848700d202ec01584d1022f003c05c83e304ba32a462f87ad195d02ee1cc800f028202ec0ee40df828208a401c81168177003c17484870b5648a41cb81410176045c01584d104ba32a46558585017204a405a81e5001e0f8c0c393a11192370446187e50fce144426a883910320aac1b38319065a157435e85250e02300c37785008057045c2a282e90056037a08bc00f01720f8c1c5859518c21eb465c402b801e02d428c811705e23194663842d0055045e05c83e30252117c1ec92ba81bf003c05c81411632330c18e818702522e840d740bb801e02e40a08039260202ec6618cbd196a116c6558129097d01a6008839905d21dac2d59229072e02e40a0845d022e19ac2bf873d0d7a01dc06f87050dfa074441994272b2203ac35b8765034a22cc03440df8282117418580df0dfa1b7c377840d023e149448e87f882b300243ce411f911a2a8206fc0b903ca0ba411383d300fa046480e80df10860f8208cc15d040d045e05c801102820e642d5845d03ca121c9148397065e1d4c34f8907022e0c2c3a781191f7a05f4174811f0de61b8c1e283bf02b249049f741598172079423d83110b75047e05c81e50ed616fc3bf85c11f26046c1e29077057e150c2c7411b831e0b8411b834c82330e643a9832f090e0ba48538dbf10d608ac08d85030231046e34b82e90236047c70183c504ea15742f8411f8de61b8c2b78310823701f448c88110515045e17484870ea60cbc2d592291142045c0bb886b24060efc08cc3c10dc6380a08bc14f05d207440c1855f099d019e180830d0dfa484438087531a32019c2c040b38a8e003c01c88611996108445f40778b8e074a008d15f0b7e10c42d5922907320e5c05c85250166188c29e862d0aba1cf43b38f93023e046410585a10692045c3bf849f002e05342e192e7016e1104a05852b0022134c380850500ee40ec87783651f0501de0b080b900ee05f4072c3231f7501de1318077019b08f41188e408167457c29284310b560e641cb80b9069605c438286fd0a561b7c066808101ca047485389ab0bda05642ec849f016e110408d90d30166118483140b3848602ca072c0cd0102004c8af81710dfa1b7c382852b07320e5c33585710afe2abc218834b0a4a16fc2d580b902820f8c92583ad030611cc05b844129d203c47d2841d285e1f4c2d682cb01ca07e412187dd0b5e00645b28b59001e05a45bc41f9a1d63b9487383352145039634c8df71c960cd473940cda2be05c437e86df0e0a14ac2188397069614942d59229073202e411580e50efe39fc2ec86f1093e0b2c05b844103f2033420e41f9823a05e408d82c90fa62a1c4ac81f90cdd03961cc83970b5648a4115915f02e21bf436f87050a5610c41a585250172171c24f80b708820394215841d0592046a072c4310b560e641cb85c7093e110405b85ed245208ac8af81710dfa1b7c382852b0a4a1f4c5438959019a04740bb81791b7e03ec07282cb0cde046c0fcc8591cee08dc874411b82820f8c3ee85af0032262c5ac40cd886216ac1cc8397093e110405b92290456457c0b887050a5619ac2bf86fd069614942df80b902363e94277811f0de207e41b880cc89df188437482010022010c42c84ef048639020b8c431072e0d2c8af85250b7e16ac914839901721d4c31586970b82170c2e285c70bda17c424f80b708821a040a690d70e1626c433d817102de041420e86f70fa61b1a385c0b90026429ca93841c8d031b9c9e7466fa0fa426484d83351d99138e32686388807100c73a91210936449a201c4031ce6127489144038932100a270c4e109c6130c65d845f194d18fe393872f0be1187614e8dfa8ba70a7c1548df283fb07f4998935488c7227c231866e87ab17642e685d30b8e0f5441245ef86ca3e022dac85f0dfd15be1e2881e88133ec47e5835b1fa90e1e3858d628647) (ReplayFast.packedGroup 6 0x1a94439402b879a008c9a2877b0e4e00ac3e840cf85d201ac011802901221c540678eb90ef23a2c68f80b902820f041e583cd0516112c3bd87d10d12013c439812902424f24247872f0e4e18fc09786ab0d2a0e72067c715004600a403580b9019e037e24684ca819f1de40114091804600a403580911a4234b414d87791a8102460118091054e0a643bc8dde8123008c0148d8b05421de46cd406b80d6008e01182e880d702440678137002244c4088806a819f1de40148141009e033c32686fd0e0a0cdc07a88b104b20b7a067c02901221de4174804f01be1dec050833d019e0bd40ba40df817205042918873279204a46ae84ed1aad033e17480f70a5635ac0ba40918a721de439787270ef60ba40b293210ace0bdc015d2630bc5008e0278091005604e41e683cb078a008c3f187c30fda0ce43be80150086190419780cf062a49ac0b685db02ea1b8c99784f90969033e1e2802b0122008c09c87e30fda1f0c02186410efa195c35d80b9073e260c2f88799043a05d2011c0cf005604e41e6877f0bda07b40488915078a02e419780230a2e1434187841e804700ac09c81ed065e0f343bf85ed01220f0408e881b009a04dc1c980231d5e0504286841f058221cc2918ccd199231a4a1e8b1a812300ac09c83c101221b6435f827b02ee0baa048c091019f00ac09c809782821b0a048c02b0272025c048839e812f00ac09c81ed122a15540a08873078a00ac0f183c10282003c04b839d048a4f2400780b907c604a49ad8e931d2e3a341b78c68812f003c1e280b9005604e419785172b8a05041c993c905be04a46f5824306b900ae1e283c1017205041f1802b086221cc29180cf07260b7c0f2809702ee05f48da841d279204a49ad8ccd0f1e046c1088f60812f05042188873058202d41e280970171033e015814110e610c416080b5078a02e404880978b9615ec1164091879605040ec867d23c61f1c07886290e01023e38287010d3a0d3a015c04f012e10c41ce839f0056102c0bb81790f4e15ec07d402b87960f141e080b9028246d420e834d089621cc9e48129019e19cc071802b022e037c048808f07761c0a071c14f2406073c17e899a81bf14c408b40cf85b60b5416e815d0f461e9c78c409788620f341e2804f073a0e7c04b82750d0602e40a086950d461a6c43985230be226ac9e487170e6621bc04c802b08f9025e21887f7078a0f0405c8141073a093443986730d2a1a6c15a82c1016a025c2bd841d069a0b540ae4097851606fc75a82d51d71019e0be839e809f01c402782e922be1cac2f6877f0ece019c3a0862b0945019e008807100ce0e6a027c04f06ea01c60a08011009e033c32280e300720f8c05c80710f92330c085811f10c2051c04b8431016a037a08fc14103ba02e400887c9026e2014a978c0b08620c64092410b807205041f182e91916457c0c68525196a042c6554071809e038c01c80cf028200440388155195501c60a08011009e033c32280e30072330c2c58537199617cc05c8991131e1f243a4879f196a244c1ca92bb10c2227434781470e764aac3f587b114ee22fc0d7847f00e2062c74140e38172004406787c9028202dc55380e3023e04cc0088155872a14943bc89ae81c702e40a08011009e033c0ee80b7154e17743e4815902aa050455380110c8a0ba418c8a732a5e038c0938a911546200454f41598022050405c804f019e077409b87c907362a9c05b8f3f024a05568af8525023e04ce6cf8a9e824b02e417481e502b1033e0a08011026e013c05c800f016e04cc09280cf08ba05543cb81a5031e457c292811f1b3e2ad20d2c011019e0e6a0aac011073602e4092800f02aa063e17481e5063e20140acd1e31ea603c43e1832f0e09055605c814122be149455c88951561033e0a08011019e04ce00789cb0f2e273a067c141001e02dc2c580b9024a0e54350800f019e17743cb8a9506760b1427d87190fae144434785530e0a1c0c35a86d70daa34441e140cf817204941ca800f02822b2c5498415028e0b1439d87d50fae46ec3478be106f222fc1028431011e2ac495d8ab8816f1d3c561404f8266050402780b7002204dc0ec80b9019e10c40f28155061605643e48f3912b22a1c3e18f471d123d2426d811e82ab004409b87951e722a1c3e183411e9104ce02780b7002205041f187dd003216bc0ac8b7314562772067c04f016e004405c814107c6033c3ee80190b5e07c42f081592a2e2772067c04f002205041f18133001e1e5406788bf1406082458440cf8022013c099800f02820f8c0678ccb142213a45ee8cc2819f004402781370282076479f82e922be3d246a88d4d0266003c12783e30bc206a43f087e50c1e463c42386e5116e05543908a1513aa033c2c2855325121d8c342830509aa215c04d86ad12a6139c22a41558bc2003c8af80b907c6164440988cd00e61494588413381720c2c0ac87c9138a2aac51d8b9d152d013e033924b028200440ec848722be4e141cd8959009d02de099830b002204dc0a081d901720e540ac8389016e10c4174839500220c2c2b981370282076405c874f02b21a842ee89c514762a4403491ef09f63d1438c85110a060f04222955b045a21040fb4133828200440ec8067026e1e541ca8d4f1aa602dc3b5812d08621de43bd86db031d04b605b84330056)) (q (ReplayFast.packedGroup 6 0x340a893c8804b00940bc804f007e00940bc800722be01843d7855880c3013c36986d70efa1dd43bc802502f20e941cf804102321b2c10e85f0804b001c012804f0ef2380c01f80f50e0a022c0468bd927d100fe0a088730a46001c70180b100de02e41f187d9091d0096027802522be001c1838061028210c43828bd90a4621cc07282571e3a033a012c04f00ea03d40a0803f004a001c05c82e90a4621cc3b580c30146027c04182bf0efe04a42f693c88107050416080b101721b243be86d70da6166c34693c90e36332495a8cbe80eb001c4b48061800e02e40798e0322be085c027817d02820e7c1d2837b06fe020c0ec4025800e0094079845922be1d82012c00701be039422c88a105d220142af802500c2095c03a40e5a2be001c70180e5004a095c03b80f100eb072c0e3886900e903c6003915f01ce380a072c15b00ee038c0e4840f00c1038e03b81c681bf001c7e2915f000e0504183804f0a4621cc382937704ae10c4067c555074a093c9e48161011a02ce011800881030dec2814009887602e40048081083e32dc17c847c815f0f8c0048081197e107c65b851526b902ae00380b906b20a9c7bd409d800e02e47a8871d1ef9024e403950a8123050466587350172167c2d48cab27921a1c437408fa3564552040c14119920044508407d82fe1d641d24075829e024a036c0b90282003c01c847480d7238c8af839f02f6127c03b811302e218640039347051e04ea004ca4700122aa2030c03f013a0182012c39b00220e72011d15f000e02e41f1935b2116078c09a400d8282026443980b907c65402003c0b902820f8c011843100d60044439852323ca0634006814f00720264665800700ea1b7c360808f0d9e15348f993c9025e05dc8da4007828201ac0088523001a0264439803919961cd401280b90d0621bc1ce93c90bda167c003878700da1a9a006c14100d60044011852310e6457c05c800d00de05e40c0807d0d060204380851109660b0404893c9025212943ad40918bda535a040c07d001a01ac0be80230862457c15986f7020101f6006806b02e60604012801100460e7404884310272457c03a87050d820234040852b0cca0eec9de807d088619dc0da407d804a0244011813900ea05048af87050a560eec9de806b002210c400682c1015a020404686650d8205cc0c08179073a148c8f2887301720c0c0da8733070208fc09793c9025213740e0948910dd00360128091004604e4159807d00ea0034458407d804601ac15980ab22da01ac0088023027202bc0bd8431056602ac07d87c100fa00941ce815306da1a0c0a088730a4647940c6915f01720f8c44b943528b6551c180811107221ccc3a29469244a4f244378ccd163611f42138557283d02be0a0802322be10c415980ab01f61f04380807d004a01ac0088139073a148c8f2887301720f8c56f85830b3e12c49e494350bca04a4aa3830107520cb444d92e5199a2c6c38c842701c902ae012806b0022008c1ce814110e6148c21891e5031a457c159817723ce14c4a1a82c109524f2409791b480fb01ac0088023028221cc291843123ca063401282b3208e19d407d817f02ee03fc29886a705821c1c27e402580d600440a0852301560504011806b002202640a7843122be096c05c83e310e6479401c818d199601f40598861060a473497f86cf1096156c9e486df114617b42cf80750f8a0094341877f0e320652055c06b0022008c218825b017205041f180ab23ca02bc2748cc90b620e4c2a640af828202ac011843100d600448f2825b01720f8c06787930a3616c41c980ae819f05040558023086201ac00891e504b60f8c6668b1b0ec612b41c98c68815701ac008843a81230504035801105bd023e3e081cd06063f8a03ec39300d701ac01184310272457c05c8141009e01f44398523007219148f28ccb255615348808077084a1a0c03a87050f824f3407c841280fb008c21884e5009e01ac12d814107c621cc2918673007202648f2832b199606343b187350b0e472c48495810f2232f436f8eb680eb008c8af86fc80d7008c218813922be02e40a081d900d6220c09b95490a7217b4027843b074a0e7c117836d00ea0b2c1368111042a1dfc3b3945b08121324107865f0c1a18543338713168a1a6c809407588861e34133406b809e01ac03e8711004610c403a837b08760e940a081d922be02e4439848f23ca023c09085111e8a4adca3384e880fb008c218806b00ea0dec21d83a5045e0df41b6814103b204e48af80b901ca21cc125848f059604847a68f3b1e7e3d2479c8647274e083a03ac04f073d01ae011915f02820764218813900fa02e417d822d0ef61dcc055871907c601ac3609161009e10ec439848f23ca1bb4a0a86a900e901ae011915f0282076405c804f08760e94439848f0dfa048412b824d1e76381c79f862f1e9500ae2fd8442804f21cc29185e880470ba4011802900d61de40138219095e0a9c14d8d2a804f008c3bc83c10ef60f340158091004e013c011802900d600ac0a081110ce60bb46ce8d43054e37a2048c0910046013c1e0802b234600a40678579274a04441c893a30815033e011877b079a009c015409180461dec1e6802b0aee009e01387d08057008c3bc80cf01221c54011802900d602e40a080df095e2074174802b00e2) (q (ReplayFast.packedGroup 6 0x20f2013c7770ee2011c3dd86530dea1be4013800703ce0284a2c4027800e189c2b8853f006a08ec0508223056d00960039367050a0ee2011c007006d00461a1839e801b001c00040098f02001e027800d0012457c48a87e3005215543e181410582511c200801125be10f422f8027000d00462008141001a00248af89150fc600a42aa9447257e02e4664871b004e025c7504007801a457c48a87e3257e001c0868f848013013c0118705002214ac0128009028210c429186fd0dbe1c1429882c10056332465f891d08f900ae0a0852323ca0f3c0a084e9071a332ca338cab0ec61cd487d4025828200242f685230862479443986fd0dbe1c1400682b9013200e466585310a561d8c39a82c1238232ac65e88f9110a2434ac08791102a101c37686e902ce03648a9863f08a50046004801080470024011801180220092011c023001a094c39381e90019008e004802b0046009621d814107c621cc01393c9004a10c429b85e5163608846668cc90a9217d42408763084e0ffc3f085610292463c423880f10ae06dc1de879109d6032a015c0110047003432885ed29961dfc331801d8d2a18ca008c1410a46009404c40098012003419786fd0e0a00a400382e90b7e1dac3bf85c10bda01ec02687a5103604dc09d861f0c4600441c9816f02f605dca7d83c7107e0532004c00d065e00a448a8049105a01dc00e94970aaa008c0b08011074e10ec0048025801a078c05c814107c61132011c00d122a00a400e8555065e1c14295804910e20ba426c86210c3e2a1c37e800700e21bc40cb839e803b003401482e90ed62172006c01d0056009405c814107c6013c4398523001a00fc0b0802305be2b7c2cf85a9279201848af81e526b60022030c141009e148c01f802b003a00940118adf0b3e4f2401385a902c200344398007057e10c412780b28047001c117806122be380c011803f009e00740158025004e01ac2f6859f0ee601bc0c14061807e00740158025000e0ba43b5806100da009c2f6859f0306380c037c59f26420eda036c061003a00ac00381f680c300fc1c9800d0282013c439801d00561de403591b5025900fe0a0804f0a4621cc00e802b000e02e41d2848f045e048479c8f3d00460a0c79f4023805600740038f3d1e720094703915f1e92248c321808e801b0504027852310e600740038039013200341d2839f02b6201417488bf22be06347018023279217b401f80e30efe03ac3b387050e021a7431c403f8282013c00683a5003a0e7c40282e922be148c439802b004a001c1f2842521a21a0c10d80950e6d003602781410a4602644398039003a00ac01280b907c6053c0c185830b3e024403693c905be179438d935b07264b940dc832d08620034146809d0ef202aa00ec01d03a20504027852307c6018405c8873003a0264a8093c9007e10c48af802b000e0e948978e0329d21a0c6f684250aa9018601f800722be02c4701403f809e001c01f80611c061de4035c02b017205044398523004e04848da848e80c300742fd802b0172050402788730a460ba401381210ed614e42f68093091d00fe00e802b000e02e40a083e3057e00fc058804f10e6148c3bc803901321df42cd82e4807f36cc167897c803b00740158007017200fc701915f0ef2116413c8db3004f02e40a0804f004d00fe0a0802b003a001c7018779236a076200ec02b004a001c0a08143002205fc07480f7007e2f64a74870100d6012c32792e70c661dfc0f786590d521ba40308673013e01bc218819f0496110c711801d05ce44bc6dc82df05c608dc066901c80df00445ec86330efe1c040f786a900c2173443f40618282001c37491790ce601842188d490886351c6e7406b828605fc015931b007e05040a180110a4621cc0bf8161016200ac012800701720f8c9e4950102522c6c15f8187018202bca458008807f050407b81430022148c439817f02c202c401280b907c61b248af86d70ef21df416182c128024f24a808cc900124ad425b8483092900ae01f854100561df43bc915f000e1b5c4b487af058621aa01fc5fb0056457c01f806b02ee013c17488a1026e220c1cf876b0ef21df429c815b01b648aa035c03f0056457c02782e907f21b1201fc02b22be050402782e90a4610dc04b803f073d00ae015804f028221cc291806f086247940c6811d000e0f8c70180b10582179c0d687e1101e01d404c806b0072008c66593c90e6a17b404081b12b5232f4ac086728103474c0238177074253a407b95130d2a1a6c38091790e2501d608e83e3000e05040378e030162013c4398523086247940c682c10bce06b43f288390fd602fc8e9802b01721504aa480750e3204443b9877b06d2110c12585db1aee35cc7ee84c1076a16f203ac541023a0f8c003814100de380c058804f10e6148c21891e5031a0b042f381ad0fca20e43f0802500ea04dc1d2839f06a217b425d8e7f290a1a5434d871280eb15040a091e5023a009405c817b00ea0e4c16f808b010602041c184c904d608dc204408b804a001c05c83e304964b243f9808b011a0ec41b3408d846608f47e4837d0991022e6818e190766058a041cfeb0326388203ac025017255341ed402b80de10c42fd85bf0a820444015878c80df0ba43b580071c06011c8e9885d0ef6152c030cd09098e0a6c1418dc2807f) (ReplayFast.packedGroup 6 0x40205cc13f017204060b786fc817304fc05c86a10d2204040b8c26d01bd05be37686e901bd05b607881010eb904fe8af80b981fa345cae2891501721f0c95f86570fc61a8406486d307321b54081800d016e0fc455087c9027e0a740938f891c1621447c2413f9a363a6468e845f153e3444986813e8173002436d80b88217036c1b0836302160a74745415d87e20032087c10f029a1b520adca4f001e2d5a01fcaa1007208a201bc03f006e00020acd15f0101055e8748e570936439a0aac4d70346154a0a9d47d001105460078ab0806701fc1b18d9e800f001c019414d800e055a0a4c007082d051e00385d0828b001c2244143800e07f20a0c00709ed04ee00384768273001c2be4085800e021209ac007094d022600380888267001c1b9412f800e142a096c00703f50496003850e823f001c436411d800e0a0208dc00708c5046600382a480bf001c02f4117800e4d32089c00707d5044600383c8821b001c2db410b800e1662083c00704c1016e003805a8207001c37d4087800e021a080c00710ed03c6003887481df001c17740e5800e2362071c00717a1037e003872481b7001c76240d9800e19a2069c007217d033e00382c6819b001c49040cb800e407a064c00713d502f600392448173001c40440b3800e25fa057c007250502ae00394608147001ca18409f800e34c204ec0070f9d026e0038fc0812f001c9b64095800e14ea049c007167d02460038efa811f001c3c1408d800e3bda045c0072169020e00390da8103001c3c2407b800e39c203cc00720a501de0038e2e80eb001c9c84071800e0f72037c007223101ae00390de80cb001c86e4063800e37d2030c0071ca9016600383de80af001c1eb4055800e42da026c0071c91011e14e82a1000101062e98e5e807f001c01f80d31df100fe154825e806f43e414e8f0e806b32ac01c8a9e8063001c2cc8fe526e217ba017c4a10bbd00b658483ed147500ae0038240803f001ca6740198c9a1542000c00721c2001c0168e6f005e4454027800100621144015801f00323cd407f8057006a4efc165870106120bfc88690bb2722112c0ef809b0fb60c9c33d8827020e1ea201ac0071cde015c88a911b093200c488e84b90dfe090c6dc93bb05960c2417f87b7221a42ec5bf87cb013600dc20d80c88033001c027802d0056007c4b886ff006a0102000c007007e001c01580651e6a01540168e6f005e4454018801f2236126487080ff0206000402e85fd03aa213400c823d281a416200cc07900321efc3de8891105614740638324805f011c38280070d6600ba023c04f005e012c3278046805f001c016802b003e013c01780412239011e01e919e8083001c163904701fd00be00386830056007c0178f3512e21bfa017c02d018a03fa016c007005a03e4803402d800e00b437f8047280d00b6003802b00c6007c6dc82ff0c920b1a015c007212a00ac7378649000e42540158e6f005a44549bb911d21c208e4333801f12fe1e6c431804c805b001c84a802d000e44740158e6f003e438411c802f1e6a039c07680ef1dfa0b1c2da911b017a135c0078b6e805f001c11c863b0cce051440688ad0d16125c035402d800e42540158e6f005a4164870939112fe08c40738f3511160b5c0f581da805b001c84a802b28a639ba015c007005608dc870402b800e007c016802b092200bc88a8041223a12740354041809e00f4483402f800e1264035402d800e00c4017802d222a41647ce865d28bd00ae0038059003e01e43df88ad005644742d184f5222a256482c402b800e016403c87bd10561efc448801f009e446c00085fd0a3e00ac2558651222a135c77e888903da438485d82cd064900f600380408057001c027803d005601068bf8000807b001c00f869f00021cfc5b6402b800e416402c80790f721fec015803d0c6a4e3a01ec00720b2016403c87b90ff625fc01580c103b6467c88a402b800e016403c87bd1056007c870939112fe067488f87cd00020b2c1998328803f001c11790e1008241644bf801f223a1a6c351804f24a6446c88a803d005639bc24c806101d23cd402b93bb0f6e4754126909505ae08341b684230b660002030c007200d00ae00380410055007e003804112fe1924003868300c23cd4020897f272202848708e6f04b2007c19b911f0b924454036c04b0185007e00380611e6a015c0209059045e007c035c03f223501860038041006a25fa027c007007d013679a80ed200d011e00386488083001c1fe803f8a66000201bc2d106524e649dd403581d2401a015c64912fd00a630180f70c0d009e01385331fa645fc09b4027800e00a402087bb004e14ec69887770afa084c3b8882504e600ac35c85db03324f6c15d402b8a5618f2014c0070f76009c29d86bb0ca615f46988777042600a40158489295100ae00387bb004e14ec35d86531a621ddc2be82130ee2209401486ed04e61ae414985db0226002c11180d5062d00a600385f10c2618fc386805f027604dc90384390b4a0532013c02b0da6001c32980270be21c3c3dd8d8f005220f2015c0470e5900a6003853d006a1aec2f84027800e1eec3298777004e00a401a833d03560ada014c007004e03f43b887bb00521c0c34986910c2e45fc01585f91b2a0b0400083f108b500ae3b8883c8053001c37682b71b1e)))) (q (q (ReplayFast.packedGroup 6 0x13200dc52700221bcc00d81e1004207148bf84431a2e457c3b585eb2b1218a42b485070bae016405740218bd6149c30185692952004437985270c0615a428385d70baa159401f802100e100fe00886f30a4e180c2b485070baa159400d81e10bee0ddc30280e9005e046c8af401b8c1618242b4896a802317ac00d92990022101c29387030a4200d48bf8471000e182430185650ad2160c2d2803f00ae00843028443088a1db44c18059030a175c0cd807d01fa142407081f307e21f241fb89c5259628ea02bc527003614848bf84710e06180c2b4915f096a025a01fc6eb0d6a00fa008c5270e061bac35a801b0a4245fc23880110bd6180c2b4803f8bfe17c425a8657012d00462f585270e06182430185690ada004401f93290a1100fe29e86230dd617dc05481bd0c66176a008c5270c0616945dd801b0a4245fc238803508064a64017803f0022015a02cc05900e20d0c222404391620964044401b8036149c02186570ca613cc38180950136036c25a874b155e0262021c05b0086047c8af405b88724acc076841927fa025435a85f1007f14f4010c5f722be17ac109401b8a4e039c079860b08d2182200bc74d00c6018402686b100f5004e8af800901662efc8af80cf01660294004872b0156004c09b872900d203f404e80170d4218440f9810f00ba053406f867900460e540a385810c36006c473826f01261abc222401b819e00d48b080bb087e006c010815702be044c3e4803f1f41005e8af80cf00260024394872300d20274011801f0736051c0a686fd00b6239c0c4837f070a024a009c39922be00243948069013a029404380b32afa08043d58013002e10446d580fb0012051c3a8801f2aca199437e403b8a621a7c2d380c90a4a1b4c36b8739090a00ec25e40a5a2be149201fc03f014a00d2047c5ed0e56023a077c52310e6045c8f283ed01f9025e04b84b90069031e2e185d5010102660778115018e2c6c2998098818f04240908103181a031c08a8511155214cc29882b1006a0c4c2f0858d251e05aa08ac1090242040c6068ccd022a0ac404c8b1b09e214541894115822a494458d41158bd6040c0848ccd02423034554818712761fbc3478fd322fe469c509841f006a2f2c1894109822a14a40848aa9024e2c6c0c385f51fa6284c18981230fde1a3c0d38c870ebe1c6423741239552040c60692eb085e333208ac1090246049c58d8aa9056200342958115006a0c4c03fd289116e21ec6cf807f08be068c38c81528213107c0958a1302122aa461c8131022e0882098c3ed001904ae09181271636040c6068aa9199a10bc61594870561048e0958511024e2c6c0818c0d15523f4c8bf8a13083e048c2c585e5199a10bc975846b07ea0c4c3f7868f02a904ae095803505621464189412b8a22049c08a8b1a824f181404c4115822a481c15841158bfa040c6068aa9199a00341898115083e049c3b5812b025f017c8af412b8bfa061c04085c3176e03147908a4d2b1d049e55481270441045600685ed022e153c08a870902b1048655f800f197d040e081800d024208842918873024f0fb461c41218206045c0908c41086619841f4918d025d048602f810381de2aa465b85330b6645fc5098439198a32fc09180b90205045e2f6805f07d1040e903803482031dac04040ef801e2b341a385228173144c25f40a58b26117c0984035814a02e401a40a5806a0d1c0778035814a28242d98034814b00d4052919b1951029654f803502021dac2378719014a47c412e410199062a7c0c68035185e0fb40808ca910aa47cc38c852d1959040654f8121006a113c4808ca508fa07542f38597119a0972052d251006b029421e8a9f0202317c01a825d00d2300c05294db0fde472c30784290296032465484c5185e29e4081867f19061c64219410180d22a7c01a825d0ac603246548397141255bc61740878a56457c043870081df02943cb80b9801e2ad2052c1511955022605c8321017202244ee81dd15a2294c3ee8b7905be03245a68b7302522dbca1e839702b5022605c82df0172294c3ee80a516de03240448b7327d62db2052c0b9273602e43ee81dd15a2294c5b88c2b014a2db45b783ab1239029605c81dd15a2294c3ee8887116a463c0d9816103b212443a485310d3e40440528fee817302e400785eb01de488c4ee40ef8172003c5b785eb01de49445688187240e14cc47e8b6d22fe160c5b9812308be4a94464866d16c503be05c800f16f102e639f8a5280cb019403084990105025e0668097093a04ec003406980d21a4405c80fd0202345c00683f701dd040608080690d2202e407780fd1a2e0572080c0690d3e03f45508a9f1a2e2a9c00680c900662a92077d15f02e2045a034c0ef017203f409f8d17001a040c09583f108ba0bcc0f28069071204dc2338f5d1ea60a741218e8b11163822034c13f01fa345c05c800d0256040c1f881010d920bcc55286d30dae16ac39c86ed0daa1d7438c87030a22049c04a8139013e1ddc1cb80ef08ba07945508167099a14ac0558069153e0a4c09e4127954202c43d084cd153d03be0778d17001903be35080b901fa04040b7812b07e20fdc179839507320e2409b80ef052e0a742338f5d1d16222ca0081271c1221447ad40ef9ea60d4c1b082a31efe3e34077882d08f105be350813fa2be) (q (ReplayFast.packedGroup 6 0x149432c80fd000a00d400d883707ee00f405b845f1541006e03480090e46032c3b5801b01e201c407286a122960e541c794e901d63c6a00dc08700121c8c394827103da1d0c38f8bd90dfa03d41dd8042802f004c00c801700121ca43918069005e02fc00d928d003e1bf200dc019002e004c0048069005e006c05f80c1010e1cac2929267006a001407e8719019602c400680f10d42452c1ca94e901ea03ac05d843f11561e24127802d00662a8454b8a7315462aac1d781ba805f208441b8074802f005c8af4013803200bc0098009019e02cc034833f023e1a8400a814d04f500be00c80c90026008c00686d30dae1b54017875d0d420cbc09680fd00d220446df810a805f00640648013001a1ddc07e8069000a0fdc02b803b154a2a8492e8339006a117c09a4025805e110c01240238046457c00c85a7006a16ac2ce800d01fa00141fb87c9154e2a946cf8aa08047008c00c403387da04a445f92c522de4e8200dc0190192001407e800d016e0fb464440198132148c00c8ccb0e6a0034077944710e6151400d851100be457c38280fd0d064d4a00dc523001a03bc00c80330b2602ac01a8ccb288e21cc2a280990582006c05a8039009a32f429590f1052e0a1483481ed2189013629b846522d212fc3c588790342058a01cc0b5006a17cc29b800d1e123b9c295829f197a13841e8856b098621e43c581a110ad006e291800d01de006401980350132332c39a944710e61514160915f0072068c05c8cbd0a5603f400d8704807300cc01a800d01de511c02682c108661c64963889910fa148c00c8593013221cc2a284df0b7209fc07e40338132148c00c8ccb0e6a0034077944710e603f402f915f0a6240d4382401b8d064d2a00cc00d01de511c291809910e6013416087930072146c02780350036144428a84950916120c01986eb025e061c00480c70e0a00648b580fd017a0314526821e8037003443980ef288e02642c4854500361802027c51900fd00ce019804f006900ce00680ef288e0b0401980fc809f14c40978700809b0644006403f88da4c7201ec0a3053e028c14b906c802f2124006400ba1e2126c87b40078c66152a000c00b0002001ca00803d0016000400380930c49001e005800d0a66001c422800b001a14cc00080071fa600fc01a80172b12013c996804c809f1a5433a807a809b192c35d885301420adca8786dd08de0e7c2a88215086a0ea200bc0650042033400b8499050601e2015c76f0101000602787010016013403a8001066e00ac02892df01110146050806c809b0004027800b009a44bc3cd404d800e4b7c3ed4001809e0004005803500a201248e080650512059400b804c80a300d400581330232014424e8ded022101460998001012e019200bc08b09320152005c00d0a6600fc01a80170016000403e803700ca1264150808c802f002c05980510cba005c223800c802f005c00580b30f3603fc3518058802f002c8e080b28017002c04a80172382005c01a800b010a050c03080a50936018a00bc017012714bc00640858df2005e049800b012a195c04e8017010a18cc3498034810b021403280a50932018e03182870099005e04986f30016021404e803f006a019404f822f002e1264052c08d050e022a04fc03f0126002c04a800d265a11bc44b81e8813b024c005809504a61e6a049c00b012a2454003400b8016013c035c0ff0f8e1c0a005c00b006a00fe903800c8017002c37c80fe8017002c0068491233602aa005c6f9020a18a406e80d50602029c40f880b015a1dbc006846f07e64cb40eb9589004e0f5400583a9007e014a030c061012601aa03ec0610542018a002c52300fa003407e83f1013a00148af801e800b0014034800d01fa0fc48af80130dc2124c021409d813a003407e83f10d42457ca74801280fb001404e800d01fa0fc403380f300250016291809d001a03f40a2811300d20e5c1ca8089013e03cc002807d019204da03ec07d21de3e341bd954a80fb0d5c1b18f8306f63dfa002c39500fa1d5ca3288b11bc60e0c6e68004813f003407e83f10025027600680fd07e20514089809d0a46004c1b68feb06f60e0c7f38fc906aa0d4c1ab8f3f1f6a3fdc0b482af257e2efc7f88fd71fe6386c356863723fe573a04ec5230226003407e83f1013e02741228fc903e614d47f88667045e1d2400982af257e3f5c7f986ad0c6e1fd4366409f813a003407e83f1028a044c7f5839b073a16ac0348445087e053ca0d801300920abca0682010c420af4034816d0dfa13fc33b409d801a03f40898fb506c20d7c1a98ff71e7e2b947f3409782320a6c24c80788127126c041407b8056022203bd3950069001e25c80070069016e24d803480af025404f8139042500fe1d1825104a6001a00dc8b70d1e487407e400f938e003c505401180361bac00884390a4e08d42b483fa802300fc0088074807f17ac01f80110a4e0024368865b0e1100fe02b80d1007e0124061403f80ae00fc008852700b31bfc3e380ce80af149c00886030ad2031c284403f807e015c2ea85cf234e19442938bbb0bee4ff43538255049203fc2a5826480af149c57a8508807f469c32885271776004400d86e70ffe02a430480d701d2033c3e387c10292101200dc5270e02004629380110de6078406e801a8043050409d80770506) (ReplayFast.packedGroup 4 0x2e25c80350032006c0058e5a8037125c24e8e58803312e400c8034800712e401a8001000600b400d84991cba0a5c71b401b868a43ca001c4b9006a0004001801b093a0b4c005401b86620002001c4970936000a006c0050026003404a86bb0136005c02b802b0a664cb430180990ad21d2ca5486d70e0601ac06d83bb06061bb42a883a900cd00360029207006a0014ae280010a6601ac8e08143001a125c09a4019a1ee397424c90f2802b005c00c4013802e006401180b30012196c067802b002e00d48e080130036007c017801d03fe005408e402f802e040200ec017010202cc32d801c8037125c24d803701f2006c0004023802e008c01580f3000201d4024884900ea005c3f895bc805b41bc14b90f68057242c0024023814200aa006c001004600341488e4e804701bc7868291219500668d380048027004c00c80470105007e08680470eaa024200dc0410ba6187200cc013008e0aa487a40178bd60012009cee71e160a7c046400d9e1237e478684b900b5001600680190046004c00b876b011e006c8af86d30dae007c914882d0e724d1c07e8069000a4afc35083f7056e00c4044831914e5007e006801b22be006407e83f7000a1c6436480170ed6023c00980b100762a9c05b80771541006e00c80170ed6023c009800d0012))) (q (ReplayFast.packedGroup 3 0x29c3b780ae8003000409a874d00e61c8422f800e800f004c95f80070026000c01580f701d2003437980150c4a00d40798001002e002c33a8695000a02240ea80290aca00643b5913b0d72006c0e182b68037033401080d901a6126411b903c8033214c01f80248017002c006c0110009002e00a802b01e6000400980030d06005c09286bd01c61c643b480fd07ee1ed2003c5f70009000e009802b001a03dc07980030c4a012c32a8979008a15d42428017000d000e015800d01e6000407b8013097200d400582850032000c7278497093a393200cc00100160a1425c80350006432c86384991ca1000e15b92bf0005) (q (ReplayFast.packedGroup 2 0x192c2f8802704ae03fc35180e324ea1c34015809500ae00140298301101603540eb827d0845000600180130de61be4003802b002e00142fb81d7240e23f45dd80112a1e159433a800101da1f7c42d809500ae09dc083400180260014903802b03ae000c8cd84710df2005c5dd8897006a022400380ff0002) (ReplayFast.packedGroup 1 0x285330002457c368805d00121c043b384e28003000c00082530006004c37c80070002005c34a81250da6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36342 : (runProg 6 (evenMask 217) (s36342,get4 s36342 0) p36342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h72 h78 h81 h88 h90 h92 h96 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7363 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z933 u81 81) u90 90),(R Z5001 u127 127),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1545 u62 62),(R Z5541 u127 127),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R Z2457 u16 16),Z6739,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u72 Z172 72),Z3682,(R Z7503 u88 88),(R u72 Z172 72)⟩,⟨Z1095,(R (R Z5116 u78 78) u90 90),Z1095,Z1095⟩,⟨Z1807,(R Z5706 u127 127),Z1807,Z1807⟩,⟨Z2626,Z6871,Z2626,Z2626⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3868,Z7703,(R (R u72 Z403 72) u88 88)⟩,⟨Z1188,(R Z5248 u96 96),Z1188,Z1188⟩,⟨Z2035,Z5956,Z2035,Z2035⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7007,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4516 u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1390 92),(R Z5391 u102 102),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2241 107),(R Z6288 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7229 u88 88),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7407,(R u65 Z28 65)⟩,⟨Z980,(R Z5033 u102 102),Z980,Z980⟩,⟨Z1585,(R (R Z5588 u90 90) u96 96),Z1585,Z1585⟩,⟨(R u113 Z2507 113),(R Z6771 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R Z7569 u88 88),(R u65 Z226 65)⟩,⟨Z1111,(R (R (R Z5149 u78 78) u96 96) u102 102),Z1111,Z1111⟩,⟨Z1859,(R Z5746 u127 127),Z1859,Z1859⟩,⟨(R u120 Z2672 120),Z6915,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z471,Z4088,Z7797,Z471⟩,⟨(R Z1222 u8 8),Z5282,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2080,Z6044,Z2080,Z2080⟩,⟨(R Z2971 u62 62),(R Z7065 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z677,Z4612,Z677,Z677⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (R Z5435 u90 90) u102 102),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u107 Z2273 107),Z6352,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3317,Z7265,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R Z7429 u88 88),(R u65 Z63 65)⟩,⟨Z1005,(R Z5066 u78 78),Z1005,Z1005⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R Z5626 u90 90) u102 102),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u49 Z2528 49),Z6798,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3764,Z7605,(R u72 Z285 72)⟩,⟨(R Z1142 u88 88),(R (R Z5177 u78 78) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1890,(R (R Z5773 u96 96) u127 127),Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z6941,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4212,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1292,(R Z5327 u90 90),Z1292,Z1292⟩,⟨Z2155,Z6088,Z2155,Z2155⟩,⟨(R u107 Z3035 107),(R Z7177 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z755,(R Z4728 u127 127),Z755,Z755⟩,⟨Z1494,(R Z5470 u96 96),Z1494,Z1494⟩,⟨(R u109 Z2314 109),Z6434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,(R Z7302 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z7462,(R u65 Z115 65)⟩,⟨Z1063,(R (R Z5092 u78 78) u96 96),Z1063,Z1063⟩,⟨Z1745,(R (R Z5664 u96 96) u102 102),Z1745,Z1745⟩,⟨(R u49 Z2576 49),Z6833,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3817,(R Z7656 u88 88),Z343⟩,⟨Z1159,Z5217,Z1159,Z1159⟩,⟨Z1966,(R Z5825 u102 102),Z1966,Z1966⟩,⟨Z2801,(R Z6971 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z565,Z4352,Z565,Z565⟩,⟨Z1325,(R Z5362 u127 127),Z1325,Z1325⟩,⟨(R u43 Z2224 43),(R Z6234 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3119 45),Z7199,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4952,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1518,Z5496,Z1518,Z1518⟩,⟨(R u45 Z2333 45),Z6572,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R Z7327 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R Z7368 u16 16),(R u1 Z9 1)⟩,⟨Z944,(R Z5012 u96 96),Z944,Z944⟩,⟨Z1573,(R Z5545 u96 96),Z1573,Z1573⟩,⟨(R Z2485 u128 128),Z6749,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u72 Z180 72),Z3688,(R Z7508 u88 88),(R u72 Z180 72)⟩,⟨Z1099,(R (R Z5122 u78 78) u90 90),Z1099,Z1099⟩,⟨(R u107 Z1827 107),(R Z5711 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u56 56),(R Z6901 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,Z7770,(R u1 Z408 1)⟩,⟨Z1192,(R Z5258 u96 96),Z1192,Z1192⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R u49 Z2898 49),Z7016,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4560 u96 96) u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1394 92),(R Z5407 u127 127),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2245 43),(R Z6302 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7233 u88 88),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3548,Z7414,Z35⟩,⟨(R Z985 u81 81),Z5042,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1589,(R Z5603 u90 90),Z1589,Z1589⟩,⟨(R u113 Z2512 113),Z6780,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7573 u88 88),(R u65 Z233 65)⟩,⟨Z1115,(R (R Z5154 u78 78) u96 96),Z1115,Z1115⟩,⟨Z1869,(R Z5755 u96 96),Z1869,Z1869⟩,⟨Z2681,(R Z6921 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z478,Z4112,Z7806,Z478⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5291 u102 102) u127 127),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u72 Z2084 72),Z6052,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u126 Z2983 126),Z7098,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4640 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1467,(R Z5444 u96 96),Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z6372,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3321,Z7272,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7436,(R u65 Z67 65)⟩,⟨Z1019,(R (R Z5072 u78 78) u127 127),Z1019,Z1019⟩,⟨(R u64 Z1629 64),(R (R Z5637 u90 90) u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2532 49),Z6809,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3773,Z7614,(R Z321 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5184 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1931 109),(R Z5780 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R Z6947 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z530 43),Z4236,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5339 u127 127),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2178,(R Z6124 u88 88),Z2178,Z2178⟩,⟨Z3052,(R Z7184 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z773,(R Z4915 u78 78),Z773,Z773⟩,⟨Z1499,Z5475,Z1499,Z1499⟩,⟨(R u109 Z2319 109),(R Z6458 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3380,(R (R Z7308 u16 16) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z7468,(R u65 Z128 65)⟩,⟨Z1070,(R Z5097 u78 78),Z1070,Z1070⟩,⟨Z1756,(R Z5669 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6849,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z381 72),Z3830,(R Z7662 u88 88),(R u72 Z381 72)⟩,⟨Z1163,(R Z5225 u96 96),Z1163,Z1163⟩,⟨Z2006,(R (R Z5836 u102 102) u127 127),Z2006,Z2006⟩,⟨(R u120 Z2817 120),(R Z6976 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z589 u28 28),Z4404,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1330 u28 28),Z5366,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2228 107),(R (R Z6246 u16 16) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7206,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z904,Z4963,Z904,Z904⟩,⟨Z1522,(R Z5507 u127 127),Z1522,Z1522⟩,⟨(R u109 Z2356 109),Z6692,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R Z7334 u16 16) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z7383 u16 16),(R u1 Z18 1)⟩,⟨Z959,(R Z5016 u96 96),Z959,Z959⟩,⟨Z1577,(R Z5558 u127 127),Z1577,Z1577⟩,⟨(R u49 Z2492 49),Z6760,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z187,Z3696,Z7532,Z187⟩,⟨Z1103,(R (R Z5128 u78 78) u96 96),Z1103,Z1103⟩,⟨Z1837,Z5720,Z1837,Z1837⟩,⟨(R u120 Z2659 120),(R Z6905 u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,Z7776,(R u65 Z434 65)⟩,⟨(R Z1196 u88 88),(R Z5268 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2049,Z6005,Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z7027,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4571 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1412,(R Z5418 u90 90),Z1412,Z1412⟩,⟨(R u43 Z2249 43),Z6318,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3237,Z7240,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,Z7418,(R u1 Z39 1)⟩,⟨Z990,(R Z5050 u127 127),Z990,Z990⟩,⟨Z1594,(R (R (R Z5609 u90 90) u96 96) u102 102),Z1594,Z1594⟩,⟨(R u113 Z2518 113),Z6785,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3741,Z7584,Z247⟩,⟨Z1128,(R Z5160 u78 78),Z1128,Z1128⟩,⟨Z1880,(R (R Z5761 u96 96) u102 102),Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R Z6928 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z500,(R (R Z4152 u78 78) u96 96),Z7838,Z500⟩,⟨Z1258,(R Z5302 u127 127),Z1258,Z1258⟩,⟨(R u120 (R u72 Z2094 72) 120),Z6068,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R Z2996 u90 90),Z7138,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z724,(R Z4672 u127 127),Z724,Z724⟩,⟨Z1477,Z5459,Z1477,Z1477⟩,⟨(R u45 Z2301 45),Z6406,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3327,(R Z7293 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3599,Z7453,(R u65 Z71 65)⟩,⟨(R u92 Z1029 92),(R Z5077 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5644 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z6813,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3795,(R Z7634 u88 88),(R u72 Z330 72)⟩,⟨Z1151,(R Z5198 u96 96),Z1151,Z1151⟩,⟨Z1950,(R (R Z5795 u102 102) u127 127),Z1950,Z1950⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6959 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4276 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1306 u81 81),(R Z5346 u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2203,(R Z6171 u16 16),Z2203,Z2203⟩,⟨(R u92 Z3082 92),Z7189,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u72 Z808 72),Z4922,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1506,(R Z5481 u102 102),Z1506,Z1506⟩,⟨(R u109 Z2323 109),(R Z6466 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3415,(R Z7315 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z156,Z3653,Z7475,Z156⟩,⟨Z1077,(R Z5104 u78 78),Z1077,Z1077⟩,⟨(R Z1778 u102 102),(R Z5682 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2603 113),Z6853,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z388 72),Z3848,(R Z7667 u88 88),(R u72 Z388 72)⟩,⟨Z1168,Z5232,Z1168,Z1168⟩,⟨Z2020,(R Z5846 u127 127),Z2020,Z2020⟩,⟨(R Z2839 u127 127),Z6987,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4448 u90 90),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1381 u28 28),(R Z5375 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6258 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3189 126),(R Z7215 u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z908,(R Z4979 u90 90),Z908,Z908⟩,⟨Z1530,(R (R Z5520 u90 90) u127 127),Z1530,Z1530⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6718,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3463,(R (R Z7338 u16 16) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7400,(R u65 Z23 65)⟩,⟨Z969,Z5026,Z969,Z969⟩,⟨Z1581,(R Z5576 u127 127),Z1581,Z1581⟩,⟨(R u49 Z2499 49),(R Z6766 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3712,Z7539,(R u1 Z200 1)⟩,⟨Z1107,(R Z5143 u78 78),Z1107,Z1107⟩,⟨Z1850,(R Z5737 u127 127),Z1850,Z1850⟩,⟨(R u120 Z2666 120),Z6910,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4056,Z7782,(R u65 Z449 65)⟩,⟨Z1202,(R Z5272 u96 96),Z1202,Z1202⟩,⟨Z2060,Z6012,Z2060,Z2060⟩,⟨Z2946,Z7050,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),(R Z4592 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1459 92),Z5428,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2269 107),Z6334,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3283 64),Z7259,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R Z7425 u88 88),(R u1 Z43 1)⟩,⟨Z996,(R Z5061 u78 78),Z996,Z996⟩,⟨Z1612,(R (R Z5614 u90 90) u96 96),Z1612,Z1612⟩,⟨(R u49 Z2524 49),Z6789,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3760,Z7600,(R Z270 u8 8)⟩,⟨Z1138,(R (R Z5167 u78 78) u102 102),Z1138,Z1138⟩,⟨Z1886,(R (R (R Z5767 u96 96) u102 102) u127 127),Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z6934 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4172 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1276,(R Z5317 u96 96),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6076,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3016 43),(R Z7173 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4691 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1488,(R (R Z5465 u96 96) u102 102),Z1488,Z1488⟩,⟨(R u45 Z2310 45),Z6420,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3352,(R Z7298 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7457,(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),(R Z5085 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5658,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6822 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3810,(R Z7652 u88 88),(R u72 Z334 72)⟩,⟨Z1155,(R Z5209 u90 90),Z1155,Z1155⟩,⟨Z1961,Z5808,Z1961,Z1961⟩,⟨(R u120 Z2773 120),Z6964,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4337 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1315,Z5354,Z1315,Z1315⟩,⟨(R u43 Z2213 43),Z6182,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u92 Z3094 92),Z7194,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4934,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1514,Z5489,Z1514,Z1514⟩,⟨(R u109 Z2327 109),(R Z6474 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3434,(R Z7321 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3671,(R Z7489 u88 88),(R Z164 u8 8)⟩,⟨(R Z1090 u81 81),(R Z5109 u78 78),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1782 u102 102),Z5693,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2613 113),Z6859,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z397 72),Z3860,(R Z7674 u88 88),(R u72 Z397 72)⟩,⟨Z1174,(R Z5242 u90 90),Z1174,Z1174⟩,⟨Z2025,(R Z5861 u127 127),Z2025,Z2025⟩,⟨(R u120 Z2878 120),Z7003,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4468 u90 90) u127 127),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1385 u28 28),(R (R Z5381 u96 96) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2237 107),(R Z6264 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3202 126),Z7220,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z928,(R Z4988 u90 90),Z928,Z928⟩,⟨Z1540,Z5529,Z1540,Z1540⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6725,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3488,(R Z7344 u16 16),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z7364 u16 16),(R u1 Z4 1)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z5002 u96 96),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u126 Z1554 126),(R Z5542 u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R Z2482 u128 128),Z6740,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u72 Z173 72),Z3683,(R Z7504 u88 88),(R u72 Z173 72)⟩,⟨Z1096,(R (R (R Z5117 u78 78) u90 90) u96 96),Z1096,Z1096⟩,⟨(R u107 Z1815 107),(R Z5708 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z6872,Z2628,Z2628⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3875,Z7707,(R (R u72 Z404 72) u88 88)⟩,⟨Z1189,Z5253,Z1189,Z1189⟩,⟨Z2038,(R Z5965 u16 16),Z2038,Z2038⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7009,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z613,Z4536,Z613,Z613⟩,⟨(R u92 Z1391 92),(R Z5392 u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2242,Z6296,Z2242,Z2242⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7230 u88 88),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7409,(R u65 Z30 65)⟩,⟨Z981,(R (R Z5035 u102 102) u127 127),Z981,Z981⟩,⟨Z1586,(R Z5593 u90 90),Z1586,Z1586⟩,⟨(R u113 Z2508 113),(R Z6773 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7570 u88 88),(R u65 Z227 65)⟩,⟨Z1112,(R (R Z5150 u78 78) u96 96),Z1112,Z1112⟩,⟨Z1862,(R Z5751 u127 127),Z1862,Z1862⟩,⟨(R u120 Z2673 120),(R Z6917 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z472,(R Z4092 u102 102),Z7798,Z472⟩,⟨(R Z1223 u56 56),(R Z5284 u127 127),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u120 Z2081 120),Z6046,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u126 Z2973 126),Z7073,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z688,(R Z4620 u127 127),Z688,Z688⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5438 u90 90),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u107 Z2274 107),(R Z6356 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3318,Z7266,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R Z7430 u88 88),(R u65 Z64 65)⟩,⟨Z1008,(R Z5067 u78 78),Z1008,Z1008⟩,⟨(R (R Z1622 u96 96) u127 127),(R (R Z5627 u90 90) u102 102),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u49 Z2529 49),Z6800,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3765,Z7607,(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1143 u88 88),(R Z5178 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1892 45),(R Z5774 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z6942,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4216 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1293,(R Z5330 u96 96),Z1293,Z1293⟩,⟨Z2175,Z6092,Z2175,Z2175⟩,⟨(R u107 Z3041 107),(R Z7179 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z756,(R Z4906 u78 78),Z756,Z756⟩,⟨Z1496,(R (R Z5472 u96 96) u127 127),Z1496,Z1496⟩,⟨(R u109 Z2315 109),Z6436,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,(R Z7303 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7463,(R u65 Z117 65)⟩,⟨Z1064,(R Z5093 u78 78),Z1064,Z1064⟩,⟨Z1749,(R Z5665 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z6835,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z346,Z3818,(R Z7657 u88 88),Z346⟩,⟨Z1160,Z5219,Z1160,Z1160⟩,⟨Z1967,(R (R Z5827 u102 102) u127 127),Z1967,Z1967⟩,⟨Z2807,(R Z6973 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4368 u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1326,(R Z5363 u96 96),Z1326,Z1326⟩,⟨(R u43 Z2225 43),(R Z6236 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3121 45),Z7200,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z883,(R Z4956 u96 96),Z883,Z883⟩,⟨Z1519,(R Z5498 u127 127),Z1519,Z1519⟩,⟨(R u45 Z2334 45),Z6580,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z7328 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R Z7373 u16 16),(R u1 Z11 1)⟩,⟨Z954,(R (R Z5013 u96 96) u102 102),Z954,Z954⟩,⟨Z1574,(R Z5546 u96 96),Z1574,Z1574⟩,⟨(R Z2486 u128 128),(R Z6752 u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u72 Z184 72),Z3690,(R Z7509 u88 88),(R u72 Z184 72)⟩,⟨Z1100,(R (R Z5124 u78 78) u90 90),Z1100,Z1100⟩,⟨(R u107 Z1828 107),(R Z5712 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2651 u56 56),Z6902,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,Z7771,(R u1 Z411 1)⟩,⟨Z1193,Z5263,Z1193,Z1193⟩,⟨Z2046,Z5978,Z2046,Z2046⟩,⟨(R u49 Z2902 49),Z7018,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4564 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1395 92),Z5409,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2246 43),(R Z6304 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3213 64),(R Z7234 u88 88),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7415,(R u1 Z36 1)⟩,⟨(R Z986 u81 81),Z5044,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1590,(R Z5605 u90 90),Z1590,Z1590⟩,⟨(R u113 Z2513 113),(R Z6781 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R Z7574 u88 88),(R u65 Z237 65)⟩,⟨Z1121,(R (R (R Z5156 u78 78) u96 96) u127 127),Z1121,Z1121⟩,⟨Z1875,(R Z5756 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R Z6923 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z484,(R Z4120 u127 127),Z7808,Z484⟩,⟨(R (R Z1227 u8 8) u56 56),Z5293,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u120 (R u72 Z2085 72) 120),(R Z6054 u88 88),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u126 Z2984 126),(R Z7109 u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4648 u102 102) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1468,Z5449,Z1468,Z1468⟩,⟨(R u107 Z2278 107),Z6384,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3322,Z7275,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z7439,(R u65 Z68 65)⟩,⟨(R u92 Z1023 92),(R Z5074 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u64 Z1634 64),(R Z5638 u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2549 113),Z6810,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3774,Z7618,(R Z323 u8 8)⟩,⟨Z1148,(R (R Z5186 u78 78) u127 127),Z1148,Z1148⟩,⟨(R Z1939 u102 102),(R (R Z5782 u96 96) u127 127),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2744,Z6950,Z2744,Z2744⟩⟩,⟨⟨(R u43 Z531 43),Z4241,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5341 u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2199,Z6140,Z2199,Z2199⟩,⟨(R u64 Z3063 64),(R Z7185 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z774,(R Z4916 u78 78),Z774,Z774⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z6460 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,(R Z7309 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7469,(R u65 Z130 65)⟩,⟨Z1071,(R Z5099 u78 78),Z1071,Z1071⟩,⟨Z1771,(R (R Z5671 u96 96) u127 127),Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z6850,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3842,(R Z7663 u88 88),(R u72 Z383 72)⟩,⟨Z1164,Z5226,Z1164,Z1164⟩,⟨Z2012,Z5838,Z2012,Z2012⟩,⟨(R u120 Z2819 120),(R Z6977 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4412,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1333 u28 28),Z5368,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2229 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7210,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z905,(R Z4965 u127 127),Z905,Z905⟩,⟨Z1524,(R Z5510 u90 90),Z1524,Z1524⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6714,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3458,(R (R Z7335 u16 16) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z7388 u16 16),(R u65 Z19 65)⟩,⟨Z960,(R Z5018 u96 96),Z960,Z960⟩,⟨Z1578,(R Z5561 u102 102),Z1578,Z1578⟩,⟨(R u49 Z2493 49),Z6762,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z191,Z3707,Z7534,Z191⟩,⟨Z1104,(R Z5133 u78 78),Z1104,Z1104⟩,⟨Z1838,(R Z5724 u127 127),Z1838,Z1838⟩,⟨(R u120 Z2660 120),Z6906,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3887,Z7777,(R u65 Z437 65)⟩,⟨(R Z1197 u88 88),(R (R Z5269 u96 96) u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,Z6006,Z2050,Z2050⟩,⟨(R u113 Z2934 113),Z7029,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4572 u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u92 Z1447 92),(R Z5421 u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2250 43),Z6320,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3270 64),Z7246,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,Z7419,(R u1 Z40 1)⟩,⟨Z992,(R Z5055 u127 127),Z992,Z992⟩,⟨Z1596,(R (R Z5610 u90 90) u96 96),Z1596,Z1596⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6786,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z256,Z3756,Z7597,Z256⟩,⟨Z1129,(R Z5162 u78 78),Z1129,Z1129⟩,⟨Z1882,(R (R Z5762 u96 96) u102 102),Z1882,Z1882⟩,⟨(R u49 Z2700 49),(R Z6930 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4156 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1260,Z5304,Z1260,Z1260⟩,⟨(R u120 (R u72 Z2095 72) 120),Z6070,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨Z2999,Z7140,Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4676,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1481,Z5461,Z1481,Z1481⟩,⟨(R u45 Z2307 45),Z6414,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3328,(R Z7294 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3601,Z7454,Z87⟩,⟨(R u92 Z1030 92),(R (R Z5078 u78 78) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5646 u90 90) u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),Z6814,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3797,(R Z7635 u88 88),(R u72 Z331 72)⟩,⟨Z1152,Z5203,Z1152,Z1152⟩,⟨Z1953,(R Z5801 u127 127),Z1953,Z1953⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6960,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4296,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1312,(R Z5347 u90 90),Z1312,Z1312⟩,⟨Z2204,(R Z6172 u16 16),Z2204,Z2204⟩,⟨(R u92 Z3087 92),(R Z7190 u88 88),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z810,(R Z4924 u90 90),Z810,Z810⟩,⟨Z1507,(R Z5483 u102 102),Z1507,Z1507⟩,⟨(R u109 Z2324 109),(R Z6468 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3418,(R Z7317 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3654,Z7479,Z161⟩,⟨Z1082,(R (R Z5105 u78 78) u96 96),Z1082,Z1082⟩,⟨(R Z1779 u102 102),(R (R Z5686 u102 102) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2604 113),Z6856,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z390 72),Z3854,(R Z7668 u88 88),(R u72 Z390 72)⟩,⟨Z1169,(R Z5234 u127 127),Z1169,Z1169⟩,⟨Z2021,(R Z5851 u127 127),Z2021,Z2021⟩,⟨(R u120 Z2867 120),Z6988,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4449 u90 90),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1382 u28 28),(R Z5376 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6261 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3191 126),Z7216,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z921,(R Z4980 u90 90),Z921,Z921⟩,⟨Z1531,Z5521,Z1531,Z1531⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3464,(R (R Z7339 u16 16) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7402,(R u65 Z24 65)⟩,⟨Z970,(R Z5028 u127 127),Z970,Z970⟩,⟨Z1582,Z5578,Z1582,Z1582⟩,⟨(R u49 Z2500 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3713,Z7542,(R u1 Z206 1)⟩,⟨Z1108,(R Z5145 u78 78),Z1108,Z1108⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨(R u120 Z2667 120),Z6911,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z455,(R Z4072 u90 90),Z7783,Z455⟩,⟨Z1203,(R Z5274 u96 96),Z1203,Z1203⟩,⟨(R (R Z2072 u8 8) u56 56),Z6034,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2962,(R Z7054 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u109 Z663 109),Z4596,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R Z5430 u127 127),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R u107 Z2270 107),Z6336,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7260,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R Z7426 u88 88),(R u1 Z44 1)⟩,⟨Z999,(R (R Z5063 u78 78) u96 96),Z999,Z999⟩,⟨Z1615,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1615,Z1615⟩,⟨(R u49 Z2525 49),Z6791,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z272,Z3761,Z7601,Z272⟩,⟨Z1139,(R (R Z5169 u78 78) u102 102),Z1139,Z1139⟩,⟨Z1887,(R Z5768 u96 96),Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z6935,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4180 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1278,Z5322,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6082,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7174 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z750,(R Z4692 u127 127),Z750,Z750⟩,⟨Z1489,(R Z5466 u96 96),Z1489,Z1489⟩,⟨(R u45 Z2311 45),Z6422,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3353,(R Z7299 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7458,(R u1 Z92 1)⟩,⟨Z1042,(R (R Z5087 u78 78) u127 127),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5660,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6823 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z335 72),Z3811,(R Z7653 u88 88),(R u72 Z335 72)⟩,⟨Z1156,(R Z5212 u96 96),Z1156,Z1156⟩,⟨Z1962,(R Z5810 u127 127),Z1962,Z1962⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6966,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4339 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1316,(R Z5355 u102 102),Z1316,Z1316⟩,⟨(R u43 Z2214 43),(R Z6186 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u92 Z3098 92),Z7195,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4936 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1515,Z5491,Z1515,Z1515⟩,⟨(R u109 Z2328 109),(R Z6476 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3436,(R Z7323 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z165,Z3672,Z7492,Z165⟩,⟨(R Z1091 u81 81),(R Z5110 u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1784,(R Z5697 u127 127),Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z6863,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3861,(R Z7675 u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1185,(R Z5244 u90 90),Z1185,Z1185⟩,⟨Z2028,(R Z5867 u127 127),Z2028,Z2028⟩,⟨(R (R u120 Z2887 120) u128 128),Z7004,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4476 u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1387 92),Z5384,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2238 107),(R Z6266 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3203 126),Z7223,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4990 u90 90) u127 127),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1541 u62 62),(R Z5532 u96 96),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6727,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3489,(R Z7345 u16 16),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z7365 u16 16),(R u1 Z5 1)⟩,⟨Z936,Z5007,Z936,Z936⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R Z5543 u96 96) u102 102),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨Z2483,Z6742,Z2483,Z2483⟩⟩,⟨⟨(R u72 Z178 72),Z3684,(R Z7505 u88 88),(R u72 Z178 72)⟩,⟨Z1097,(R (R Z5118 u78 78) u90 90),Z1097,Z1097⟩,⟨(R u107 Z1818 107),(R (R Z5709 u96 96) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2642,Z6879,Z2642,Z2642⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3880,Z7710,(R (R u72 Z405 72) u88 88)⟩,⟨Z1190,Z5255,Z1190,Z1190⟩,⟨Z2041,(R Z5966 u16 16),Z2041,Z2041⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7011,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z618,(R Z4552 u127 127),Z618,Z618⟩,⟨(R u92 Z1392 92),(R (R Z5396 u102 102) u127 127),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2243 43),Z6298,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7231 u88 88),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7411 u88 88),(R u65 Z32 65)⟩,⟨(R Z983 u81 81),Z5037,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1587,(R (R Z5597 u90 90) u127 127),Z1587,Z1587⟩,⟨(R u113 Z2509 113),(R Z6774 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3722,(R Z7571 u88 88),(R u65 Z231 65)⟩,⟨Z1113,(R (R Z5151 u78 78) u96 96),Z1113,Z1113⟩,⟨Z1863,(R (R Z5753 u96 96) u102 102),Z1863,Z1863⟩,⟨Z2674,(R Z6919 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z475,Z4100,Z7799,Z475⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5287 u102 102),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u72 Z2082 72),Z6048,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2975,Z7074,Z2975,Z2975⟩⟩,⟨⟨(R Z692 u16 16),(R Z4624 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R Z5440 u90 90),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨(R u107 Z2275 107),Z6368,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3319,Z7267,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R Z7432 u88 88),(R u65 Z65 65)⟩,⟨(R u92 Z1017 92),(R Z5068 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R Z1623 u96 96) u127 127),(R (R (R Z5631 u90 90) u102 102) u127 127),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3767,Z7612,Z300⟩,⟨(R Z1144 u88 88),(R Z5180 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1913,(R Z5776 u96 96),Z1913,Z1913⟩,⟨(R u113 Z2726 113),Z6944,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4220,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1296,(R Z5332 u102 102),Z1296,Z1296⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨(R u107 Z3045 107),(R Z7180 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z758,(R (R Z4911 u78 78) u96 96),Z758,Z758⟩,⟨Z1497,(R Z5473 u102 102),Z1497,Z1497⟩,⟨(R u109 Z2316 109),Z6438,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,(R Z7305 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7464,(R u65 Z126 65)⟩,⟨Z1065,(R (R Z5094 u78 78) u102 102),Z1065,Z1065⟩,⟨Z1754,(R Z5666 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z6837,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z352,Z3820,(R Z7658 u88 88),Z352⟩,⟨Z1161,(R Z5221 u127 127),Z1161,Z1161⟩,⟨Z1969,(R Z5829 u102 102),Z1969,Z1969⟩,⟨(R Z2809 u56 56),(R Z6974 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4371 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1327,Z5364,Z1327,Z1327⟩,⟨(R u107 Z2226 107),(R Z6238 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3125 45),(R Z7203 u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z894,Z4960,Z894,Z894⟩,⟨Z1520,Z5500,Z1520,Z1520⟩,⟨(R u45 Z2336 45),Z6610,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R Z7330 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z7374 u16 16),(R u1 Z12 1)⟩,⟨Z957,(R Z5014 u96 96),Z957,Z957⟩,⟨Z1575,(R Z5548 u96 96),Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z6753,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3691,Z7517,(R u72 Z185 72)⟩,⟨Z1101,(R (R (R Z5126 u78 78) u90 90) u127 127),Z1101,Z1101⟩,⟨(R u107 Z1830 107),(R Z5714 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2653 u56 56),Z6903,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,Z7772,(R u1 Z414 1)⟩,⟨Z1194,Z5265,Z1194,Z1194⟩,⟨Z2047,(R Z5982 u88 88),Z2047,Z2047⟩,⟨(R u113 Z2921 113),Z7022,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4568 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1397,(R Z5411 u127 127),Z1397,Z1397⟩,⟨(R u43 Z2247 43),Z6314,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3218 64),(R Z7236 u88 88),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,Z7416,(R u1 Z37 1)⟩,⟨(R Z988 u81 81),(R Z5046 u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1591,(R (R Z5607 u90 90) u127 127),Z1591,Z1591⟩,⟨(R u113 Z2515 113),Z6782,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R Z7576 u88 88),(R u65 Z239 65)⟩,⟨Z1126,(R Z5158 u78 78),Z1126,Z1126⟩,⟨Z1877,(R Z5758 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R Z6925 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z485,(R Z4124 u78 78),Z7810,Z485⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨(R u120 Z2092 120),(R Z6056 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2986,(R Z7110 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z696,Z4656,Z696,Z696⟩,⟨Z1471,(R Z5453 u127 127),Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R Z6402 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,Z7279,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7440,(R u65 Z69 65)⟩,⟨(R u92 Z1024 92),(R (R Z5075 u78 78) u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u64 Z1640 64),(R Z5640 u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3793,Z7623,(R u72 Z328 72)⟩,⟨Z1149,(R (R Z5191 u78 78) u127 127),Z1149,Z1149⟩,⟨Z1944,(R (R Z5787 u96 96) u127 127),Z1944,Z1944⟩,⟨(R (R Z2756 u56 56) u62 62),Z6951,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z542 107),Z4243,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5342 u90 90) u96 96),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2201,(R Z6169 u16 16),Z2201,Z2201⟩,⟨(R Z3076 u28 28),(R Z7186 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z775,(R Z4918 u78 78),Z775,Z775⟩,⟨Z1501,Z5478,Z1501,Z1501⟩,⟨(R u109 Z2321 109),(R Z6462 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3388,(R Z7311 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z7470,Z139⟩,⟨Z1072,(R (R Z5101 u78 78) u127 127),Z1072,Z1072⟩,⟨Z1772,Z5675,Z1772,Z1772⟩,⟨(R u49 Z2591 49),Z6851,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z384 72),Z3845,(R Z7664 u88 88),(R u72 Z384 72)⟩,⟨Z1166,Z5229,Z1166,Z1166⟩,⟨Z2017,(R Z5842 u127 127),Z2017,Z2017⟩,⟨(R u120 Z2820 120),(R Z6978 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4420 u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1360,(R Z5373 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2230 107),(R Z6250 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),Z7211,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z906,(R Z4969 u96 96),Z906,Z906⟩,⟨Z1525,(R (R Z5511 u90 90) u96 96),Z1525,Z1525⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6715 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3460,(R (R Z7336 u16 16) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7398,(R u65 Z20 65)⟩,⟨Z967,(R (R Z5020 u96 96) u127 127),Z967,Z967⟩,⟨Z1579,(R (R Z5565 u102 102) u127 127),Z1579,Z1579⟩,⟨(R u49 Z2495 49),(R Z6764 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3708,Z7535,Z194⟩,⟨Z1105,(R (R Z5137 u78 78) u127 127),Z1105,Z1105⟩,⟨Z1841,(R Z5727 u102 102),Z1841,Z1841⟩,⟨(R u120 Z2661 120),Z6908,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3890,Z7778,(R u65 Z440 65)⟩,⟨(R Z1198 u88 88),(R Z5270 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2051,Z6007,Z2051,Z2051⟩,⟨(R u113 Z2937 113),Z7032,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4580 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1448 92),(R Z5423 u102 102),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2251 43),Z6328,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3271 64),Z7257,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z7421,(R u1 Z41 1)⟩,⟨Z993,(R Z5057 u78 78),Z993,Z993⟩,⟨Z1609,(R (R Z5611 u90 90) u96 96),Z1609,Z1609⟩,⟨Z2522,Z6787,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3758,Z7598,Z267⟩,⟨Z1130,(R (R Z5164 u78 78) u127 127),Z1130,Z1130⟩,⟨Z1884,(R (R Z5763 u96 96) u102 102),Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z6932,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4160 u78 78) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1261,(R Z5306 u127 127),Z1261,Z1261⟩,⟨Z2102,Z6072,Z2102,Z2102⟩,⟨(R u43 Z3005 43),Z7141,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4684,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1484,(R Z5463 u127 127),Z1484,Z1484⟩,⟨(R u45 Z2308 45),Z6416,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3339,(R (R Z7295 u16 16) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3606,Z7455,Z88⟩,⟨Z1031,(R Z5082 u78 78),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5651 u90 90) u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6820 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3799,(R Z7639 u88 88),(R u72 Z332 72)⟩,⟨Z1153,(R Z5207 u127 127),Z1153,Z1153⟩,⟨Z1955,Z5802,Z1955,Z1955⟩,⟨(R u126 Z2769 126),Z6962,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4312 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1313,(R (R Z5351 u90 90) u127 127),Z1313,Z1313⟩,⟨Z2206,Z6174,Z2206,Z2206⟩,⟨Z3092,Z7191,Z3092,Z3092⟩⟩,⟨⟨(R u72 Z812 72),(R Z4927 u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1509,(R Z5485 u102 102),Z1509,Z1509⟩,⟨(R u109 Z2325 109),(R Z6470 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3432,(R Z7318 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3656,Z7481,(R Z162 u8 8)⟩,⟨Z1083,(R Z5106 u78 78),Z1083,Z1083⟩,⟨(R Z1780 u102 102),Z5688,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2605 113),Z6857,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3858,(R Z7669 u88 88),(R u72 Z392 72)⟩,⟨Z1170,(R Z5235 u90 90),Z1170,Z1170⟩,⟨Z2022,Z5854,Z2022,Z2022⟩,⟨(R u120 Z2869 120),Z7001,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z602,(R Z4451 u90 90),Z602,Z602⟩,⟨(R Z1383 u28 28),(R Z5377 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2235 107),(R Z6262 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3193 126),Z7218,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z922,(R (R Z4981 u90 90) u96 96),Z922,Z922⟩,⟨Z1533,(R Z5522 u96 96),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6722,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3465,(R (R Z7340 u16 16) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z7403,(R u65 Z25 65)⟩,⟨Z971,(R Z5030 u102 102),Z971,Z971⟩,⟨Z1583,(R Z5580 u127 127),Z1583,Z1583⟩,⟨(R u49 Z2505 49),(R Z6768 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,Z7559,(R u65 Z221 65)⟩,⟨Z1109,(R (R Z5147 u78 78) u127 127),Z1109,Z1109⟩,⟨Z1856,(R Z5742 u127 127),Z1856,Z1856⟩,⟨Z2669,Z6912,Z2669,Z2669⟩⟩,⟨⟨Z459,Z4076,Z7787,Z459⟩,⟨Z1206,(R (R Z5276 u96 96) u127 127),Z1206,Z1206⟩,⟨(R (R Z2074 u8 8) u56 56),Z6036,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R Z2967 u62 62),(R (R Z7056 u16 16) u88 88),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u109 Z664 109),Z4600,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R Z5432 u90 90),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u107 Z2271 107),Z6340,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z7261,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R Z7427 u88 88),(R u1 Z45 1)⟩,⟨Z1001,(R Z5064 u78 78),Z1001,Z1001⟩,⟨(R Z1619 u96 96),(R Z5620 u90 90),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2526 49),(R Z6794 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3762,Z7602,(R Z273 u8 8)⟩,⟨Z1140,(R (R (R Z5171 u78 78) u102 102) u127 127),Z1140,Z1140⟩,⟨Z1888,(R Z5769 u96 96),Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z6937,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4188 u78 78) u127 127),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1279,Z5324,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6084,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7175 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z752,Z4700,Z752,Z752⟩,⟨Z1490,(R Z5467 u96 96),Z1490,Z1490⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3357,(R Z7300 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,Z7459,(R u1 Z100 1)⟩,⟨Z1044,(R Z5088 u78 78),Z1044,Z1044⟩,⟨Z1731,(R Z5662 u127 127),Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z6824 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z336 72),Z3813,(R Z7654 u88 88),(R u72 Z336 72)⟩,⟨Z1157,Z5213,Z1157,Z1157⟩,⟨Z1964,(R Z5815 u127 127),Z1964,Z1964⟩,⟨(R u126 Z2778 126),Z6967,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4349,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1317,Z5356,Z1317,Z1317⟩,⟨(R u43 Z2218 43),(R Z6188 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3099 u128 128),Z7197,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4942 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1516,(R Z5493 u127 127),Z1516,Z1516⟩,⟨(R u45 Z2330 45),(R Z6478 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3437,(R Z7324 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3675,Z7493,(R Z166 u8 8)⟩,⟨(R Z1093 u81 81),(R Z5112 u78 78),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u43 Z1789 43),Z5699,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z6869,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z401 72),Z3863,(R Z7678 u88 88),(R u72 Z401 72)⟩,⟨Z1186,(R (R Z5246 u90 90) u127 127),Z1186,Z1186⟩,⟨Z2029,Z5903,Z2029,Z2029⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7005,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u92 Z608 92),Z4496,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1388 92),Z5385,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2239 107),(R Z6274 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3204 126),Z7225,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z4992 u96 96),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1543 u62 62),Z5537,(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨Z2435,Z6735,Z2435,Z2435⟩,⟨Z3491,(R Z7351 u16 16),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z7366 u16 16),(R u1 Z8 1)⟩,⟨Z941,(R Z5011 u127 127),Z941,Z941⟩,⟨Z1572,(R Z5544 u96 96),Z1572,Z1572⟩,⟨(R Z2484 u128 128),(R Z6748 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u72 Z179 72),Z3686,(R Z7507 u88 88),(R u72 Z179 72)⟩,⟨Z1098,(R (R (R Z5119 u78 78) u90 90) u102 102),Z1098,Z1098⟩,⟨(R u107 Z1819 107),(R Z5710 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z6892,Z2648,Z2648⟩⟩,⟨⟨Z406,Z3881,Z7769,Z406⟩,⟨Z1191,(R Z5257 u127 127),Z1191,Z1191⟩,⟨Z2043,Z5972,Z2043,Z2043⟩,⟨Z2893,Z7012,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z622 45),(R Z4556 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1393 92),Z5403,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2244 43),Z6300,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3209 126),(R Z7232 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3547,Z7412,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z984 u81 81),(R Z5041 u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1588,(R (R Z5598 u90 90) u96 96),Z1588,Z1588⟩,⟨(R u113 Z2511 113),Z6779,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R Z7572 u88 88),(R u65 Z232 65)⟩,⟨Z1114,(R (R Z5152 u78 78) u96 96),Z1114,Z1114⟩,⟨Z1866,(R Z5754 u96 96),Z1866,Z1866⟩,⟨Z2678,(R (R Z6920 u16 16) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z476,Z4104,Z7803,Z476⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5289 u102 102),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u120 Z2083 120),Z6050,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 Z2978 126),Z7086,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4632 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1466,(R (R Z5442 u90 90) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2276 107),Z6370,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3320,Z7270,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7435,(R u65 Z66 65)⟩,⟨Z1018,(R Z5070 u78 78),Z1018,Z1018⟩,⟨Z1627,(R Z5633 u90 90),Z1627,Z1627⟩,⟨(R u49 Z2531 49),(R Z6806 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z320,Z3769,Z7613,Z320⟩,⟨(R Z1145 u88 88),(R (R Z5182 u78 78) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1930 109),(R (R Z5778 u96 96) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z6946,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z522 43),Z4232,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1299,Z5335,Z1299,Z1299⟩,⟨Z2177,Z6120,Z2177,Z2177⟩,⟨(R Z3047 u127 127),(R Z7181 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z772,(R (R Z4913 u78 78) u102 102),Z772,Z772⟩,⟨Z1498,Z5474,Z1498,Z1498⟩,⟨(R u109 Z2317 109),Z6442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3378,(R Z7307 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z7466,(R u65 Z127 65)⟩,⟨Z1067,(R Z5096 u78 78),Z1067,Z1067⟩,⟨Z1755,(R Z5667 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3823,(R Z7660 u88 88),(R u72 Z380 72)⟩,⟨Z1162,Z5224,Z1162,Z1162⟩,⟨Z2000,(R (R Z5831 u102 102) u127 127),Z2000,Z2000⟩,⟨(R u120 Z2816 120),(R Z6975 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4384 u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1328 u28 28),(R Z5365 u102 102),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2227 107),(R Z6242 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7204,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z898,Z4961,Z898,Z898⟩,⟨Z1521,(R Z5502 u127 127),Z1521,Z1521⟩,⟨(R u45 Z2338 45),Z6612,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,(R (R Z7332 u16 16) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R Z7375 u16 16),(R u1 Z14 1)⟩,⟨Z958,(R Z5015 u96 96),Z958,Z958⟩,⟨Z1576,(R (R Z5550 u96 96) u127 127),Z1576,Z1576⟩,⟨(R u49 Z2491 49),Z6758,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3694,Z7520,(R u72 Z186 72)⟩,⟨Z1102,(R Z5127 u78 78),Z1102,Z1102⟩,⟨Z1833,(R (R Z5716 u96 96) u127 127),Z1833,Z1833⟩,⟨(R Z2654 u56 56),Z6904,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u1 Z423 1),Z3885,Z7773,(R u1 Z423 1)⟩,⟨(R Z1195 u88 88),(R Z5267 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,(R Z5984 u88 88),Z2048,Z2048⟩,⟨(R u113 Z2924 113),Z7023,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4569 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1398,(R Z5416 u127 127),Z1398,Z1398⟩,⟨(R u43 Z2248 43),Z6316,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3220 64),Z7239,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7417,(R u1 Z38 1)⟩,⟨Z989,Z5048,Z989,Z989⟩,⟨Z1592,(R (R Z5608 u90 90) u96 96),Z1592,Z1592⟩,⟨(R u113 Z2516 113),Z6784,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z3739,Z7579,Z244⟩,⟨Z1127,(R Z5159 u78 78),Z1127,Z1127⟩,⟨Z1879,(R (R Z5760 u96 96) u127 127),Z1879,Z1879⟩,⟨(R u49 Z2693 49),(R Z6927 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z489,(R (R Z4140 u78 78) u90 90),Z7819,Z489⟩,⟨Z1255,Z5300,Z1255,Z1255⟩,⟨(R u72 Z2093 72),Z6066,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u126 Z2989 126),Z7137,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z697 u16 16),Z4664,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1475,(R Z5454 u96 96),Z1475,Z1475⟩,⟨(R u45 Z2300 45),(R Z6404 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3326,Z7283,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,Z7442,(R u65 Z70 65)⟩,⟨Z1025,(R Z5076 u78 78),Z1025,Z1025⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5642 u90 90) u127 127),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3794,Z7628,(R u72 Z329 72)⟩,⟨Z1150,Z5197,Z1150,Z1150⟩,⟨Z1949,(R Z5791 u102 102),Z1949,Z1949⟩,⟨(R Z2757 u56 56),Z6955,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4252 u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5344 u90 90) u102 102),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2202,(R Z6170 u16 16),Z2202,Z2202⟩,⟨Z3080,Z7188,Z3080,Z3080⟩⟩,⟨⟨Z776,(R (R Z4920 u78 78) u127 127),Z776,Z776⟩,⟨Z1503,(R Z5480 u127 127),Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z6464 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,(R Z7312 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z7474,Z141⟩,⟨Z1076,(R (R Z5102 u78 78) u90 90),Z1076,Z1076⟩,⟨Z1777,(R Z5679 u127 127),Z1777,Z1777⟩,⟨(R u113 Z2602 113),Z6852,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3847,(R Z7665 u88 88),(R u72 Z386 72)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨Z2018,Z5844,Z2018,Z2018⟩,⟨(R u120 Z2823 120),(R Z6980 u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4432 u90 90) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1371,(R (R Z5374 u96 96) u102 102),Z1371,Z1371⟩,⟨(R u107 Z2232 107),(R Z6252 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),Z7213,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z907,Z4974,Z907,Z907⟩,⟨Z1527,(R Z5516 u90 90),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6716,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3462,(R (R Z7337 u16 16) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7399 u88 88),(R u65 Z21 65)⟩,⟨Z968,Z5024,Z968,Z968⟩,⟨Z1580,Z5572,Z1580,Z1580⟩,⟨(R u49 Z2496 49),(R Z6765 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,Z7536,(R u1 Z195 1)⟩,⟨Z1106,(R (R Z5138 u78 78) u96 96),Z1106,Z1106⟩,⟨Z1849,(R (R Z5731 u102 102) u127 127),Z1849,Z1849⟩,⟨(R u120 Z2665 120),Z6909,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4052 u78 78),Z7779,(R u65 Z446 65)⟩,⟨(R Z1199 u88 88),(R Z5271 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2054,Z6008,Z2054,Z2054⟩,⟨Z2942,Z7044,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4588 u96 96) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1449 92),Z5426,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2252 43),Z6332,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3274 64),Z7258,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R Z7423 u88 88),(R u1 Z42 1)⟩,⟨Z995,(R Z5059 u78 78),Z995,Z995⟩,⟨Z1610,(R (R Z5612 u90 90) u96 96),Z1610,Z1610⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3759,Z7599,(R Z269 u8 8)⟩,⟨Z1131,(R (R Z5166 u78 78) u102 102),Z1131,Z1131⟩,⟨Z1885,(R (R Z5765 u96 96) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z6933,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4168 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1275,(R Z5311 u127 127),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6074,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3009 43),Z7142,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4689 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1487,(R Z5464 u96 96),Z1487,Z1487⟩,⟨(R u45 Z2309 45),Z6418,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3351,(R Z7296 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z7456,(R u1 Z89 1)⟩,⟨(R u92 Z1035 92),(R Z5083 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5653 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6821 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3800,(R Z7641 u88 88),(R u72 Z333 72)⟩,⟨Z1154,Z5208,Z1154,Z1154⟩,⟨Z1956,(R Z5806 u127 127),Z1956,Z1956⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6963,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4332 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1314,(R Z5353 u96 96),Z1314,Z1314⟩,⟨(R u43 Z2212 43),Z6176,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u92 Z3093 92),Z7193,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u72 Z821 72),Z4932,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1513,(R (R Z5487 u102 102) u127 127),Z1513,Z1513⟩,⟨(R u109 Z2326 109),(R Z6472 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3433,(R (R Z7320 u16 16) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3670,Z7484,(R Z163 u8 8)⟩,⟨(R Z1089 u81 81),(R (R Z5107 u78 78) u102 102),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1781,(R Z5692 u127 127),Z1781,Z1781⟩,⟨(R u113 Z2612 113),Z6858,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z394 72),Z3859,(R Z7673 u88 88),(R u72 Z394 72)⟩,⟨Z1173,(R (R Z5237 u90 90) u96 96),Z1173,Z1173⟩,⟨Z2023,(R Z5856 u127 127),Z2023,Z2023⟩,⟨(R u120 Z2872 120),Z7002,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4452 u90 90),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1384 u28 28),(R Z5379 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2236 107),(R Z6263 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3201 126),Z7219,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z925,(R Z4986 u90 90),Z925,Z925⟩,⟨Z1536,Z5527,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6723,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3467,(R (R Z7341 u16 16) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7406,(R u65 Z27 65)⟩,⟨Z979,(R Z5031 u102 102),Z979,Z979⟩,⟨Z1584,(R Z5585 u127 127),Z1584,Z1584⟩,⟨(R u113 Z2506 113),(R Z6770 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R Z7567 u88 88),(R u65 Z225 65)⟩,⟨Z1110,(R (R Z5148 u78 78) u96 96),Z1110,Z1110⟩,⟨Z1858,Z5744,Z1858,Z1858⟩,⟨(R u120 Z2671 120),Z6913,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z465,(R Z4084 u96 96),Z7791,Z465⟩,⟨Z1212,Z5280,Z1212,Z1212⟩,⟨(R (R Z2075 u8 8) u56 56),Z6042,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R Z2968 u62 62),(R Z7059 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z665 u78 78),Z4604,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R Z5433 u90 90) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R u107 Z2272 107),Z6350,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7263,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R Z7428 u88 88),(R u65 Z62 65)⟩,⟨Z1002,(R (R Z5065 u78 78) u102 102),Z1002,Z1002⟩,⟨(R (R Z1620 u96 96) u127 127),(R (R Z5624 u90 90) u127 127),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u49 Z2527 49),Z6797,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3763,Z7603,(R u72 Z276 72)⟩,⟨Z1141,(R Z5175 u78 78),Z1141,Z1141⟩,⟨Z1889,(R Z5771 u96 96),Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z6938,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,(R Z4204 u90 90),Z512,Z512⟩,⟨Z1280,(R Z5326 u127 127),Z1280,Z1280⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6086,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3033 107),(R (R Z7176 u16 16) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z753,(R Z4708 u127 127),Z753,Z753⟩,⟨Z1493,(R Z5468 u96 96),Z1493,Z1493⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R Z7301 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7461,(R u1 Z104 1)⟩,⟨Z1046,(R (R Z5089 u78 78) u90 90),Z1046,Z1046⟩,⟨Z1742,(R Z5663 u96 96),Z1742,Z1742⟩,⟨Z2575,(R Z6825 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z340,Z3816,(R Z7655 u88 88),Z340⟩,⟨Z1158,Z5216,Z1158,Z1158⟩,⟨Z1965,(R Z5823 u102 102),Z1965,Z1965⟩,⟨Z2787,Z6969,Z2787,Z2787⟩⟩,⟨⟨Z559,Z4351,Z559,Z559⟩,⟨Z1324,Z5358,Z1324,Z1324⟩,⟨(R u43 Z2223 43),Z6220,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,Z7198,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4947,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1517,Z5494,Z1517,Z1517⟩,⟨(R u45 Z2331 45),(R Z6480 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3439,(R Z7325 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3680,Z7497,(R Z167 u8 8)⟩,⟨(R Z1094 u81 81),(R (R Z5114 u78 78) u127 127),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u43 Z1793 43),(R Z5701 u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2617 113),Z6870,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3866,(R Z7683 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1187,Z5247,Z1187,Z1187⟩,⟨Z2032,Z5954,Z2032,Z2032⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7006,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4512 u127 127),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1389 92),(R Z5389 u127 127),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2240 107),(R Z6280 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7227 u88 88),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z932 u81 81),Z4997,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1544 u62 62),Z5539,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u64 Z2452 64),(R Z6736 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3493,(R Z7362 u16 16),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36342 ok36342)
