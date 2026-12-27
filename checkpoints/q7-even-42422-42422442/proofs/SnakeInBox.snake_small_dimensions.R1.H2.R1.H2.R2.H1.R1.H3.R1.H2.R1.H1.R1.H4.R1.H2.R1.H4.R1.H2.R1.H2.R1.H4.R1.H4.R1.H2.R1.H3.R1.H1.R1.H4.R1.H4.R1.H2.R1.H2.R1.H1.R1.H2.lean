import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 15637880969) (lf 954876383585796174) (lf 15637880969) (lf 15637880969)) (node (lf 8707854109071898132620) (lf 7010528436916257636364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943787)) (node (node (lf 900803497552822404) (lf 1008918479804039244) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443138197) (lf 139654620758136) (lf 16443138197) (lf 16443138197)) (node (lf 9003002018649834406084) (lf 8707908119275567382548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641205973)) (node (node (lf 14295408773) (lf 9371900836136794882072) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078618) (lf 1062965521542905892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827019) (lf 140748494700580) (lf 1827019) (lf 1827019)) (lf 141304358969585)) (node (node (lf 120957017735308) (lf 1080977172481032246) (lf 120957017735308) (lf 120957017735308)) (node (lf 5302198343) (lf 7674485120582419595272) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1071984262045827132) (lf 1876069) (lf 1876069)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 131954482855966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093992997) (lf 1966272) (lf 4093992997) (lf 4093992997)) (node (lf 131405532684431) (lf 1062926485121630220) (lf 131405532684431) (lf 131405532684431)) (lf 1648386740300103758)) (node (node (lf 13758472331) (lf 17046986878) (lf 13758472331) (lf 13758472331)) (node (lf 93696104703966975552176150) (lf 116007872462860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 882798996190953514) (lf 2023641) (lf 2023641)) (lf 16577880247)) (node (node (lf 10671546503) (lf 900825489194156062) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372703) (lf 1004417077522071594) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 140748628918310) (lf 1843421) (lf 1843421)) (lf 3162371)) (node (node (lf 8191210140627843072142) (lf 139650191573046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 747672308961034248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443547845) (lf 3457357))) (node (node (node (lf 11074183301) (lf 105565598990371) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973654683660) (lf 139651399532616) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 114912858317001) (lf 87970460172302) (lf 114912858317001) (lf 114912858317001)) (lf 9372026984762366017742)) (node (node (lf 122893) (lf 9150404799263056248856) (lf 122893) (lf 122893)) (node (lf 1515703) (lf 140752454795278) (lf 1515703) (lf 1515703)) (node (lf 5973385241) (lf 104464342564924) (lf 5973385241) (lf 5973385241)) (lf 141303956283577)) (node (node (lf 119307817394325) (lf 9371954882630858309662) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115691389089) (lf 116011630624828) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348688) (lf 8707746001783609655338) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293461)) (node (node (lf 417827) (lf 8265060181606887161914) (lf 417827) (lf 417827)) (node (lf 7181279307) (lf 140746615652360) (lf 7181279307) (lf 7181279307)) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 116561118781524) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357227327522) (lf 136353267253326) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 942163) (lf 1044913185855340558) (lf 942163) (lf 942163)) (lf 7852679219)) (node (node (lf 46730922074131) (lf 1116998270905679896) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184537) (lf 122608701145156) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711884953) (lf 140753058922600) (lf 16711884953) (lf 16711884953)) (lf 14093884496544902529118)) (node (node (lf 1532059) (lf 927847088569040950) (lf 1532059) (lf 1532059)) (node (lf 55531042086981) (lf 17180647484) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 882809985133166652) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 1892519) (lf 136351925076026) (lf 1892519) (lf 1892519)) (node (lf 130305886871749) (lf 738678309214519308) (lf 130305886871749) (lf 130305886871749)) (lf 16712016101) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 127555698213000) (lf 13825998926) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028331806735) (lf 8707628891700623392780) (lf 61028331806735) (lf 61028331806735)) (lf 1639370194860933196)) (node (node (lf 10403029131) (lf 1117005968225271886) (lf 10403029131) (lf 10403029131)) (node (lf 16443023509) (lf 950373879711924232) (lf 16443023509) (lf 16443023509)) (node (lf 9003002017000365523092) (lf 936838893184614436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1117027414004498644)) (node (node (lf 2080579607) (lf 16107372568) (lf 2080579607) (lf 2080579607)) (node (lf 21206900794) (lf 950352991003951142) (lf 21206900794) (lf 21206900794)) (node (lf 2056403) (lf 8707745998485074772004) (lf 2056403) (lf 2056403)) (lf 141304358904001)) (node (node (lf 10551960965571011592206) (lf 8265096208204882935862) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 87970057519112) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 140753326932028) (lf 7047258149) (lf 7047258149)) (lf 3195197))) (node (node (node (lf 2483134469) (lf 837769590745808950) (lf 2483134469) (lf 2483134469)) (node (lf 7315365931) (lf 17047224446) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092566125265038) (lf 8707718963693170966540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194347)) (node (node (lf 2080497675) (lf 864778000074522648) (lf 2080497675) (lf 2080497675)) (node (lf 105015642841255) (lf 1044951121422778380) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 140748898172970) (lf 1728663) (lf 1728663)) (lf 9372063017957968363702)) (node (node (lf 1253401) (lf 1008911880251244574) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 1071979318270083114) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 828755793951522858) (lf 794719) (lf 794719)) (lf 3252619)) (node (node (lf 15100813471) (lf 954868686601748538) (lf 15100813471) (lf 15100813471)) (node (lf 114912455614601) (lf 8707628889501600137224) (lf 114912455614601) (lf 114912455614601)) (lf 1892455) (lf 3457359))) (node (node (node (lf 1006706695) (lf 927843783054671907) (lf 1006706695) (lf 1006706695)) (node (lf 12819193999) (lf 9371954907919625748556) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595529) (lf 1098966279539032078) (lf 132505178595529) (lf 132505178595529)) (lf 141303419363561)) (node (node (lf 106505) (lf 7379535382582227583000) (lf 106505) (lf 106505)) (node (lf 106115288719513) (lf 116008409333780) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901705) (lf 129753110380604) (lf 8120901705) (lf 8120901705)) (lf 9187586568371679461560)) (node (node (lf 6789122479188201341064) (lf 139648580960286) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115624272032) (lf 127557509644348) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709622460577) (lf 9003074050948594499626) (lf 123709622460577) (lf 123709622460577)) (lf 3424537)) (node (node (lf 1466531) (lf 1080977172749467706) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 8707800026287440527368) (lf 13758980235) (lf 13758980235)) (lf 1621353597059760200) (lf 3473761))) (node (node (node (lf 1677795333) (lf 16107700387) (lf 1677795333) (lf 1677795333)) (node (lf 12282388627) (lf 1117024663211278420) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 87970862825492) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 1243039678052057092) (lf 8265042148516679974936) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399019) (lf 129753110380627) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 747687702123823140) (lf 680011) (lf 680011)) (lf 141304358985975)) (node (node (lf 12550627475) (lf 1116998272918945846) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 1062977069569114216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 140750239547452) (lf 1876131) (lf 1876131)) (lf 3260711)) (node (node (lf 12282290311) (lf 927851487286640712) (lf 12282290311) (lf 12282290311)) (node (lf 130306155323589) (lf 1062937482385784844) (lf 130306155323589) (lf 130306155323589)) (lf 16175145161) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 107215269855256) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 1117009268706312276) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929432590) (lf 801717703512834060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 131957302051044)) (node (node (lf 11476787339) (lf 14228414548) (lf 11476787339) (lf 11476787339)) (node (lf 134152365310100) (lf 950337596096102412) (lf 134152365310100) (lf 134152365310100)) (node (lf 729111) (lf 765703206855852070) (lf 729111) (lf 729111)) (lf 8523800679)) (node (node (lf 3691241495) (lf 6863008537417445982238) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705567) (lf 950360687853895722) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 8707908128071660404772) (lf 2056347) (lf 2056347)) (lf 141303956119745)) (node (node (lf 86441664369572064459407374) (lf 9371900852629469298742) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486430125394151096454) (lf 140748226887688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1153051262549065832) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 900827140072210486) (lf 4630814725) (lf 4630814725)) (node (lf 892965) (lf 116561655005256) (lf 892965) (lf 892965)) (node (lf 53331750412365) (lf 8560226075896518934540) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735759)) (node (node (lf 10671480971) (lf 86871619387416) (lf 10671480971) (lf 10671480971)) (node (lf 9076626847213796245654) (lf 140752454778892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 1062947379332612146) (lf 2023623) (lf 2023623)) (lf 66527500640313)) (node (node (lf 10330573011789929414664) (lf 1144019869072605214) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325087) (lf 140752455024682) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 936842186350624810) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 12953329817) (lf 1144019870951653434) (lf 12953329817) (lf 12953329817)) (node (lf 8560262142083443769540) (lf 828737102253850632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449927751) (lf 3473749))) (node (node (node (lf 4764852231) (lf 131953878917178) (lf 4764852231) (lf 4764852231)) (node (lf 16040583311) (lf 139651667968076) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353741) (lf 1153011674090078222) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856721)) (node (node (lf 1204243) (lf 1080966175351324696) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 122606687879206) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368585) (lf 882809991307231294) (lf 14564368585) (lf 14564368585)) (lf 8523833403)) (node (node (lf 7969822190145161576584) (lf 7822257256844736544822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140750441873568) (lf 129749620613180) (lf 140750441873568) (lf 140750441873568)) (node (lf 8302034753247350751392) (lf 1062947375842558002) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408159)) (node (node (lf 1876133) (lf 1080980471284400186) (lf 1876133) (lf 1876133)) (node (lf 1679437) (lf 1153051256106614792) (lf 1679437) (lf 1679437)) (lf 16175145191) (lf 3195235))) (node (node (node (lf 9740205143286557491204) (lf 1572899) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308920467) (lf 9372062998708729348180) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 8707628896098669903892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 1220755) (lf 1080976070956122136) (lf 1220755) (lf 1220755)) (node (lf 105015911276715) (lf 130856850292846) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 8707628904894762926116) (lf 614427) (lf 614427)) (lf 141304358953151)) (node (node (lf 10403094669) (lf 8265042165009354391606) (lf 10403094669) (lf 10403094669)) (node (lf 117111478853765) (lf 6272523563778688778248) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1071964470836232252) (lf 1892515) (lf 1892515)) (lf 3375405)) (node (node (lf 11208532105) (lf 1117002671636545608) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323533) (lf 7674584201973245181964) (lf 130306155323533) (lf 130306155323533)) (lf 7449976939) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 13087473688) (lf 1204363) (lf 1204363)) (node (lf 352293) (lf 1117015865776078944) (lf 352293) (lf 352293)) (node (lf 114912858267791) (lf 855760899175579660) (lf 114912858267791) (lf 114912858267791)) (lf 131957302001868)) (node (node (lf 1155085) (lf 1966275) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 950352989259120652) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 801734202898137130) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114800375)) (node (node (lf 10268893319) (lf 864793393640194078) (lf 10268893319) (lf 10268893319)) (node (lf 12953575611) (lf 1004407181917274154) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 882796790993616934) (lf 6510321741) (lf 6510321741)) (lf 1157564758855778496)) (node (node (lf 105014032031887) (lf 16107618358) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874309) (lf 7674584199774221926408) (lf 57729796874309) (lf 57729796874309)) (lf 15638241445) (lf 3293511))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (node (lf 4093943821) (lf 16107765832) (lf 4093943821) (lf 4093943821)) (node (lf 53331750395977) (lf 1153049057351761932) (lf 53331750395977) (lf 53331750395977)) (lf 16040943823)) (node (node (lf 113810124955783) (lf 7600878297068635340824) (lf 113810124955783) (lf 113810124955783)) (node (lf 171527639580696) (lf 116008006680590) (lf 171527639580696) (lf 171527639580696)) (node (lf 1777753) (lf 882806692772347960) (lf 1777753) (lf 1777753)) (lf 141303956300021)) (node (node (lf 88520954929301) (lf 9150539910550412492830) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325175) (lf 1062965522885083192) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1098971775351881770) (lf 1843297) (lf 1843297)) (lf 3522833)) (node (node (lf 1008911880453079192) (lf 1080973874214535226) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262142083443769480) (lf 936823494652952584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638257863) (lf 3424599))) (node (node (node (lf 13355786375) (lf 109964049014856) (lf 13355786375) (lf 13355786375)) (node (lf 130854635782286) (lf 123159127523406) (lf 130854635782286) (lf 130854635782286)) (node (lf 1080987069898670284) (lf 1153019370671587342) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1085498367919587536)) (node (node (lf 12013707411) (lf 918839887301017624) (lf 12013707411) (lf 12013707411)) (node (lf 1515673) (lf 122607895838776) (lf 1515673) (lf 1515673)) (node (lf 16711950553) (lf 140750643003460) (lf 16711950553) (lf 16711950553)) (lf 16846315707)) (node (node (lf 3959676955) (lf 102266795671606) (lf 3959676955) (lf 3959676955)) (node (lf 1630403) (lf 134154579509308) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 855785088431390776) (lf 942181) (lf 942181)) (lf 3522847)) (node (node (lf 1324114368157466630) (lf 9150593969139103825978) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100344827939109294114897932) (lf 1152999579327774732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136905372803301) (lf 3260777))) (node (node (node (lf 10268778629) (lf 139651064529022) (lf 10268778629) (lf 10268778629)) (node (lf 12416606357) (lf 9372063005305799114848) (lf 12416606357) (lf 12416606357)) (node (lf 119311307415701) (lf 1044916484390223892) (lf 119311307415701) (lf 119311307415701)) (lf 1675405039932047444)) (node (node (lf 14295441557) (lf 8265096191712208519192) (lf 14295441557) (lf 14295441557)) (node (lf 102816351084699) (lf 116009483075620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810643) (lf 936838887815741476) (lf 1810643) (lf 1810643)) (lf 9445881521099733975230)) (node (node (lf 14832279693) (lf 9371846809433940754486) (lf 14832279693) (lf 14832279693)) (node (lf 8412634141899923931268) (lf 1152998479547695112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1071971067906097212) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 15637733513) (lf 131955087114316) (lf 15637733513) (lf 15637733513)) (node (lf 130306960629901) (lf 747674507984289804) (lf 130306960629901) (lf 130306960629901)) (lf 15906726091) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 101166211170440) (lf 1008919579114340430) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854107422429315212) (lf 7231889365801174908940) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846250155)) (node (node (lf 1138699) (lf 13691805772) (lf 1138699) (lf 1138699)) (node (lf 12416491669) (lf 950352988990685192) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 765702107344224292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712114405)) (node (node (lf 1745045) (lf 9150593950447406153752) (lf 1745045) (lf 1745045)) (node (lf 1126004372998013082) (lf 1062972118612672548) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056415) (lf 8707718976887310499876) (lf 2056415) (lf 2056415)) (lf 141304358969569)) (node (node (lf 120956615032972) (lf 9150512902146787754038) (lf 120956615032972) (lf 120956615032972)) (node (lf 98531217785703672605851654) (lf 1152999579059339272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 140753058463804) (lf 7315726437) (lf 7315726437)) (lf 3277113))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 2885984269) (lf 139654084427902) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125297862) (lf 1071933684510588940) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1648386740300070990)) (node (node (lf 13758472325) (lf 17046683715) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407757334) (lf 122604942229516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 936842191719497770) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 12282224791) (lf 918839887703670814) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117047) (lf 1044951123436044330) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832804045) (lf 801734196187250730) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 900825491073204282) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877768) (lf 7674593206973476683784) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547813) (lf 3359055))) (node (node (node (lf 13221666949) (lf 105565599064122) (lf 13221666949) (lf 13221666949)) (node (lf 12819194023) (lf 1080977173957427276) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573325) (lf 882793497424855054) (lf 123709085573325) (lf 123709085573325)) (lf 132507192107241)) (node (node (lf 122889) (lf 100065759117336) (lf 122889) (lf 122889)) (node (lf 12416639129) (lf 122606285127700) (lf 12416639129) (lf 12416639129)) (node (lf 6510288969) (lf 107762877497404) (lf 6510288969) (lf 6510288969)) (lf 9445854497302812360920)) (node (node (lf 101715631349897) (lf 16107421726) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197744825) (lf 122608700391484) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457315920) (lf 1153029268155433002) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277079)) (node (node (lf 1351843) (lf 1080976073237823546) (lf 1351843) (lf 1351843)) (node (lf 5302214667) (lf 7674701293364533772296) (lf 5302214667) (lf 5302214667)) (lf 1908841) (lf 3375457))) (node (node (node (lf 1122313) (lf 116561320345684) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 139651802185806) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745107) (lf 1062927584633257998) (lf 1745107) (lf 1745107)) (lf 7986896947)) (node (node (lf 46730922074117) (lf 12886147096) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622809) (lf 116012436684880) (lf 16711622809) (lf 16711622809)) (node (lf 761931) (lf 1071986464424575084) (lf 761931) (lf 761931)) (lf 14093884496544902398014)) (node (node (lf 10671579283) (lf 954868686333313078) (lf 10671579283) (lf 10671579283)) (node (lf 46734412128261) (lf 17181696060) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 936853181466918972) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 12282290311) (lf 9372062984415078187066) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 765699906978791436) (lf 112713566560397) (lf 112713566560397)) (lf 15638241481) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 127555698196616) (lf 1144027567935701070) (lf 127555698196616) (lf 127555698196616)) (node (lf 61028197556239) (lf 8781415867995595816972) (lf 61028197556239) (lf 61028197556239)) (lf 132507057873101)) (node (node (lf 11476770955) (lf 1117005970372755534) (lf 11476770955) (lf 11476770955)) (node (lf 101167016476820) (lf 1004417075240370184) (lf 101167016476820) (lf 101167016476820)) (node (lf 729171) (lf 1044925284241702948) (lf 729171) (lf 729171)) (lf 2023543)) (node (node (lf 3691192343) (lf 136349643374616) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 116009617293350) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 8560226089090658467876) (lf 1728667) (lf 1728667)) (lf 141304358772929)) (node (node (lf 10551960982613777399830) (lf 1080980471015964726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 936836692550746120) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 140753461166140) (lf 7315693637) (lf 7315693637)) (lf 3162431))) (node (node (node (lf 4630618117) (lf 878304194132918326) (lf 4630618117) (lf 4630618117)) (node (lf 7315218445) (lf 1080976074177347656) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 1153025967607234572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735783)) (node (node (lf 5301723147) (lf 7822131139562495524888) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 1062965519932293132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827015) (lf 97867272781874) (lf 1827015) (lf 1827015)) (lf 2039929)) (node (node (lf 13745439023113) (lf 131954281529374) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 1098994318964588586) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 8707691958588081111082) (lf 778319) (lf 778319)) (lf 3260675)) (node (node (lf 106113677910169) (lf 131954281758778) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 1153014972222357512) (lf 128107132035269) (lf 128107132035269)) (lf 7449944167) (lf 3539279))) (node (node (node (lf 2617319431) (lf 927843783054745658) (lf 2617319431) (lf 2617319431)) (node (lf 16040583339) (lf 1117024662674407500) (lf 16040583339) (lf 16040583339)) (node (lf 132506252353743) (lf 140748226936846) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074449)) (node (node (lf 663565) (lf 7600896311467144855576) (lf 663565) (lf 663565)) (node (lf 136902151184567) (lf 122605479100436) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973286937) (lf 130852622024764) (lf 5973286937) (lf 5973286937)) (lf 9445854497302006923448)) (node (node (lf 7969714099905612644488) (lf 864793395250806838) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140750441922744) (lf 127558314950716) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345441441) (lf 1153051258388316202) (lf 141302345441441) (lf 141302345441441)) (lf 3490073)) (node (node (lf 1351717) (lf 113262180548666) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 8781587002582412951560) (lf 15772278987) (lf 15772278987)) (lf 1621361843598311496) (lf 3490145))) (node (node (node (lf 4899020805) (lf 16107700291) (lf 4899020805) (lf 4899020805)) (node (lf 16308953267) (lf 16107864148) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1062937482922655764) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 1243039678253408260) (lf 9150485864056349065240) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 33539064487979) (lf 129756533358700) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007699) (lf 765702100633337892) (lf 1007699) (lf 1007699)) (lf 141304358985967)) (node (node (lf 12550627467) (lf 12886392886) (lf 12550627467) (lf 12550627467)) (node (lf 117111747322053) (lf 140753327775852) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 936856480001851452) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 15503515783) (lf 954873085050912840) (lf 15503515783) (lf 15503515783)) (node (lf 114912724033677) (lf 6272631652368769122316) (lf 114912724033677) (lf 114912724033677)) (lf 16712016073) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 918841536568459288) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 14228652116) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967755) (lf 1153019370537369612) (lf 131405666967755) (lf 131405666967755)) (lf 1080994218402152652)) (node (node (lf 11476885643) (lf 14228676692) (lf 11476885643) (lf 11476885643)) (node (lf 134152767963284) (lf 950349690724188172) (lf 134152767963284) (lf 134152767963284)) (node (lf 974919) (lf 91270203015206) (lf 974919) (lf 974919)) (lf 8523800631)) (node (node (lf 84022336846697872777953286) (lf 864791194616905758) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672799) (lf 116009885728810) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 8781713118765142343716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303419248833)) (node (node (lf 88521357615247) (lf 9150593966940080570422) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 6272631650169745866760) (lf 1646665) (lf 1646665)) (lf 15906709733) (lf 3195205))) (node (node (node (lf 9463472261) (lf 954870335600754742) (lf 9463472261) (lf 9463472261)) (node (lf 499725) (lf 1080987069293789256) (lf 499725) (lf 499725)) (node (lf 5436465229) (lf 8707800028486463782924) (lf 5436465229) (lf 5436465229)) (lf 17114734831)) (node (node (lf 113810124955787) (lf 9371657641756916432920) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651826838) (lf 122606285078542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 1071954578587369522) (lf 1630359) (lf 1630359)) (lf 13872496543863466164312)) (node (node (lf 10330573028832560988180) (lf 109961766567966) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325179) (lf 116010422599730) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 1044928579018129450) (lf 1827023) (lf 1827023)) (lf 3547567)) (node (node (lf 15100813465) (lf 7600959380553625829434) (lf 15100813465) (lf 15100813465)) (node (lf 7969930299079227113608) (lf 7674674271766769500168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449927719) (lf 3539285))) (node (node (node (lf 9597689991) (lf 131954483085370) (lf 9597689991) (lf 9597689991)) (node (lf 104465014505614) (lf 116562057658446) (lf 104465014505614) (lf 104465014505614)) (node (lf 132506252353737) (lf 7674593210272011567118) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347153)) (node (node (lf 3422724115) (lf 9150422813661565763608) (lf 3422724115) (lf 3422724115)) (node (lf 1581241) (lf 116009886548010) (lf 1581241) (lf 1581241)) (node (lf 16711885013) (lf 140750240350270) (lf 16711885013) (lf 16711885013)) (lf 17114816755)) (node (node (lf 7969822190145161560200) (lf 8264979114614571089974) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 565315) (lf 129757338239036) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 140749434224690) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440927)) (node (node (lf 1368103) (lf 9150539925943575281722) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 720654015100207116) (lf 44535388872717) (lf 44535388872717)) (lf 136904835915977) (lf 3309923))) (node (node (node (lf 10268778631) (lf 1573027) (lf 10268778631) (lf 10268778631)) (node (lf 102816619585683) (lf 139652204838996) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 855765297222090772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306159701)) (node (node (lf 14295408787) (lf 112160387203096) (lf 14295408787) (lf 14295408787)) (node (lf 138001528610995) (lf 134155385176180) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007643) (lf 1153014974101405732) (lf 1007643) (lf 1007643)) (lf 140204578889919)) (node (node (lf 10805747853) (lf 1080973873946099766) (lf 10805747853) (lf 10805747853)) (node (lf 125908377247941) (lf 630578718649188360) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 140750642249788) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 15637733541) (lf 13423345736) (lf 15637733541) (lf 15637733541)) (node (lf 130306960629957) (lf 8707601870102859120652) (lf 130306960629957) (lf 130306960629957)) (lf 7449960491) (lf 3408249)))) (node (node (node (node (lf 1335435) (lf 819744752982736926) (lf 1335435) (lf 1335435)) (node (lf 499755) (lf 15033958496) (lf 499755) (lf 499755)) (node (lf 131405666967695) (lf 882782497342455820) (lf 131405666967695) (lf 131405666967695)) (lf 1957999)) (node (node (lf 5167489035) (lf 16644333688) (lf 5167489035) (lf 5167489035)) (node (lf 34638441930791) (lf 1004396184787566604) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 828755800662409258) (lf 1777875) (lf 1777875)) (lf 16712130791)) (node (node (lf 12282175639) (lf 8264979101420431556638) (lf 12282175639) (lf 12282175639)) (node (lf 106115691405471) (lf 950367284923760682) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 936839987327369254) (lf 6241820749) (lf 6241820749)) (lf 1157564758318907584)) (node (node (lf 8191075032088930599054) (lf 1144046258962284598) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 8560027915313891016712) (lf 44535120437257) (lf 44535120437257)) (lf 16443613413) (lf 3408201))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (node (lf 7315365925) (lf 1144046260170244168) (lf 7315365925) (lf 7315365925)) (node (lf 5436448841) (lf 9003074034455920082956) (lf 5436448841) (lf 5436448841)) (lf 17114718439)) (node (node (lf 13892706439) (lf 7822239225953552613400) (lf 13892706439) (lf 13892706439)) (node (lf 171531867463734) (lf 122605076447246) (lf 171531867463734) (lf 171531867463734)) (node (lf 6510288981) (lf 1044936279357980728) (lf 6510288981) (lf 6510288981)) (lf 136905775554793)) (node (node (lf 101715631349911) (lf 116558836432926) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551833759) (lf 1062972119954849848) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 140748897353770) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178773)) (node (node (lf 303139) (lf 9150485882748046737466) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 1044909887320457224) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638257831) (lf 3490135))) (node (node (node (lf 10134610055) (lf 109964250579016) (lf 10134610055) (lf 10134610055)) (node (lf 130854635749518) (lf 1117024662808625230) (lf 130854635749518) (lf 130854635749518)) (node (lf 1080987069898670280) (lf 7674674275065304383502) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1153054011731837136)) (node (node (lf 12013756563) (lf 927847086555775000) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 14161281084) (lf 2039993) (lf 2039993)) (node (lf 15101272217) (lf 1062963872007028816) (lf 15101272217) (lf 15101272217)) (lf 16846250171)) (node (node (lf 1302683) (lf 9371783759039157452854) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 134155384815676) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 936849882932019256) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 10847144912192639614982) (lf 123157785346106) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 6272559594774731063308) (lf 114912724082885) (lf 114912724082885)) (lf 132506789388489) (lf 3342697))) (node (node (node (lf 110511187370117) (lf 918844288233209928) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443187379) (lf 139653010145376) (lf 16443187379) (lf 16443187379)) (node (lf 134705007206597) (lf 1062930883168141332) (lf 134705007206597) (lf 134705007206597)) (lf 136905641320661)) (node (node (lf 10268876933) (lf 1080980469002698776) (lf 10268876933) (lf 10268876933)) (node (lf 138001260109995) (lf 122606552842276) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 1044925280483246116) (lf 1810635) (lf 1810635)) (lf 9445881521099197104318)) (node (node (lf 87971266199692) (lf 8265060179407863906358) (lf 87971266199692) (lf 87971266199692)) (node (lf 8412670170696942895236) (lf 720654014831771656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1098992666072973372) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 12416491657) (lf 1117004870659801164) (lf 12416491657) (lf 12416491657)) (node (lf 8707854109071898132676) (lf 6567806579146423091212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726059) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 127555698213028) (lf 131955221332046) (lf 127555698213028) (lf 127555698213028)) (node (lf 8707854109071898083468) (lf 7674611223571009454092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15772246187)) (node (node (lf 2885804043) (lf 131955221094478) (lf 2885804043) (lf 2885804043)) (node (lf 16443187365) (lf 116007604027400) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 90170691387428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712114389)) (node (node (lf 14295408773) (lf 123155503644696) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 140751649669156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826971) (lf 7674728330355460833316) (lf 1826971) (lf 1826971)) (lf 141304358969537)) (node (node (lf 120957017686156) (lf 113261912113206) (lf 120957017686156) (lf 120957017686156)) (node (lf 13893181639) (lf 7674512142180183867400) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 1071986461069115452) (lf 7852597349) (lf 7852597349)) (lf 3326265))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 7315218469) (lf 16644571256) (lf 7315218469) (lf 7315218469)) (node (lf 8191291231262545068174) (lf 1098955282677465100) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735787)) (node (node (lf 112159649513604) (lf 17047249022) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730988573316399126) (lf 1004407179904008204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728711) (lf 1044928582776586282) (lf 1728711) (lf 1728711)) (lf 17114783927)) (node (node (lf 12282159239) (lf 927847086958428190) (lf 12282159239) (lf 12282159239)) (node (lf 12953575583) (lf 1062965521945559082) (lf 12953575583) (lf 12953575583)) (node (lf 1810645) (lf 8707664936990316838954) (lf 1810645) (lf 1810645)) (lf 3195139)) (node (node (lf 10805829785) (lf 918839889582719034) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527527676485861384) (lf 765686707470549000) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15369543845) (lf 3408207))) (node (node (node (lf 13221798021) (lf 107215270133818) (lf 13221798021) (lf 13221798021)) (node (lf 11476983951) (lf 116561923440716) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595533) (lf 936836692953399310) (lf 132505178595533) (lf 132505178595533)) (lf 141303419363565)) (node (node (lf 5435940873) (lf 9371765728147973521432) (lf 5435940873) (lf 5435940873)) (node (lf 16711622839) (lf 950352989795991572) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 114359947362364) (lf 8120967257) (lf 8120967257)) (lf 9445854497302812360888)) (node (node (lf 119307817394313) (lf 1144046257351671838) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197744801) (lf 116012436029500) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345474209) (lf 1153035865225297962) (lf 141302345474209) (lf 141302345474209)) (lf 3375385)) (node (node (lf 1368227) (lf 112162668904506) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 7674728314962298044424) (lf 13893214411) (lf 13893214411)) (lf 13282196222757368004680) (lf 3408225))) (node (node (node (lf 1677795335) (lf 123158390112352) (lf 1677795335) (lf 1677795335)) (node (lf 11289920815357025861650) (lf 9150593983432754987092) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 140747018305550) (lf 1728707) (lf 1728707)) (lf 111830139851395719213236274)) (node (node (lf 1243006692703223812) (lf 1144019868669952024) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 122609506451536) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 140753327358060) (lf 1007709) (lf 1007709)) (lf 14093884496544365527102)) (node (node (lf 10671579275) (lf 1008911881861857334) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 1062972120357503038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1062953972912341052) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 15503646887) (lf 139650460008506) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 87970325954572) (lf 130305886871693) (lf 130305886871693)) (lf 136905372803273) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1008922877649223764) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9002776796880513089548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057823949)) (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (node (lf 134152768077988) (lf 1062965519663857672) (lf 134152768077988) (lf 134152768077988)) (node (lf 729159) (lf 1062939682751217700) (lf 729159) (lf 729159)) (lf 8523817079)) (node (node (lf 2080563219) (lf 9372062965723380514840) (lf 2080563219) (lf 2080563219)) (node (lf 34638576148511) (lf 1062965521677123622) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 8707800041680603316260) (lf 2056395) (lf 2056395)) (lf 141303956250849)) (node (node (lf 10551960982613777399822) (lf 9150539923744552026166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 1044923083607834632) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 140753863868476) (lf 7852564549) (lf 7852564549)) (lf 3211583))) (node (node (node (lf 2483200005) (lf 105565331415094) (lf 2483200005) (lf 2483200005)) (node (lf 499749) (lf 1080977173688991816) (lf 499749) (lf 499749)) (node (lf 1712209) (lf 8707745985290935238668) (lf 1712209) (lf 1712209)) (lf 132507192058063)) (node (node (lf 2080497671) (lf 8264852997332330070040) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925158) (lf 1098994316951322636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 855781796473192498) (lf 2023647) (lf 2023647)) (lf 66528440295481)) (node (node (lf 31337759301653) (lf 1116998271308333086) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911309471) (lf 1099000916034355242) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040479) (lf 855777391849996330) (lf 1040479) (lf 1040479)) (lf 3285391)) (node (node (lf 123705863954585) (lf 1116998273187381306) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 801715504489578504) (lf 114912455598217) (lf 114912455598217)) (lf 7047274567) (lf 3375445))) (node (node (node (lf 4764803079) (lf 954865386523361338) (lf 4764803079) (lf 4764803079)) (node (lf 16040419471) (lf 16107798604) (lf 16040419471) (lf 16040419471)) (node (lf 123709085556937) (lf 738668408241160206) (lf 123709085556937) (lf 123709085556937)) (lf 141303419363537)) (node (node (lf 663561) (lf 7822257240352062128152) (lf 663561) (lf 663561)) (node (lf 12416639129) (lf 116009483894820) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 134151156957244) (lf 8120901657) (lf 8120901657)) (lf 9445854496202495295672)) (node (node (lf 7969822190145161576596) (lf 7379535399074901999670) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140750441922720) (lf 129749620514876) (lf 140750441922720) (lf 140750441922720)) (node (lf 141302345375905) (lf 855781789896507442) (lf 141302345375905) (lf 141302345375905)) (lf 3522841)) (node (node (lf 1315106069256880132) (lf 9371873833230728282170) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 9002947931467330224136) (lf 13893197963) (lf 13893197963)) (lf 1621361843598295112) (lf 3514795))) (node (node (node (lf 40133852209157) (lf 16107724992) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550824083) (lf 1144046260975550548) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 747678906030800916) (lf 51132995510293) (lf 51132995510293)) (lf 16846315699)) (node (node (lf 10268876947) (lf 109961363914776) (lf 10268876947) (lf 10268876947)) (node (lf 34638576115755) (lf 129753110380639) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 7674611236765148987428) (lf 679963) (lf 679963)) (lf 141304358985919)) (node (node (lf 10805797013) (lf 1144019870683217974) (lf 10805797013) (lf 10805797013)) (node (lf 125907840344261) (lf 140753327874156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1044942872669356092) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 127005875298439) (lf 1008916280579457096) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306960662733) (lf 738667308729532428) (lf 130306960662733) (lf 130306960662733)) (lf 9150666052579048063176) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 131954482806808) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 1144030866470584404) (lf 15771984011) (lf 15771984011)) (node (lf 114912858300559) (lf 828739301277106188) (lf 114912858300559) (lf 114912858300559)) (lf 131957302051020)) (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1004392886252634124) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 1044926383753330726) (lf 581655) (lf 581655)) (lf 7986798647)) (node (node (lf 10268893331) (lf 8264961087021922041886) (lf 10268893331) (lf 10268893331)) (node (lf 1432179320012849182) (lf 122606955495466) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1810525) (lf 1153051257985663012) (lf 1810525) (lf 1810525)) (lf 1157564758855909600)) (node (node (lf 88521357582479) (lf 123157516910646) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259987013) (lf 738665109706276872) (lf 57729259987013) (lf 57729259987013)) (lf 16443580645) (lf 3260741))) (node (node (node (lf 10000343173) (lf 1008913531129298998) (lf 10000343173) (lf 10000343173)) (node (lf 892989) (lf 123158724870216) (lf 892989) (lf 892989)) (node (lf 5436465225) (lf 1153035863212032012) (lf 5436465225) (lf 5436465225)) (lf 16175194319)) (node (node (lf 13892706443) (lf 6863008534118911098904) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1004392886386851854) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 140749435043890) (lf 2023575) (lf 2023575)) (lf 13872496543863466033208)) (node (node (lf 84628054252196339615170568) (lf 9371846796239801221150) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140200551866527) (lf 1062965522482430002) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 1062942977796046890) (lf 2089183) (lf 2089183)) (lf 3293449)) (node (node (lf 15101075617) (lf 7822320309438543102010) (lf 15101075617) (lf 15101075617)) (node (lf 8560226109437932765320) (lf 855758700152324104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040927463) (lf 3359063))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (node (lf 130854635782310) (lf 9371900865823608832078) (lf 130854635782310) (lf 130854635782310)) (node (lf 1008921229322191048) (lf 765690006005432334) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419314385)) (node (node (lf 10134659219) (lf 102264782405656) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 122606956314666) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 936856485370658884) (lf 14564368537) (lf 14564368537)) (lf 17114816747)) (node (node (lf 1269787) (lf 1080966177364590646) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 130856044576828) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 8707718984583891894322) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473695)) (node (node (lf 1324087979878400006) (lf 116560715481146) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344237589254090412032012) (lf 639588116927201292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16712016103) (lf 3178857))) (node (node (node (lf 110511187370119) (lf 1572931) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929061901273685835922) (lf 16107962464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 882786895388966932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528306045013)) (node (node (lf 10268876933) (lf 1080977170467766296) (lf 10268876933) (lf 10268876933)) (node (lf 105015911211163) (lf 950352990869733412) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 855774093315112996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204578824383)) (node (node (lf 14832378005) (lf 9150485880549023481910) (lf 14832378005) (lf 14832378005)) (node (lf 8412670172896167502018) (lf 7674476113383164837896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1044949469739221052) (lf 1925315) (lf 1925315)) (lf 3195187)) (node (node (lf 12416508041) (lf 927853686309896268) (lf 12416508041) (lf 12416508041)) (node (lf 121509793800333) (lf 1153011673955860492) (lf 121509793800333) (lf 121509793800333)) (lf 16040960235) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 878301993499017246) (lf 1597579) (lf 1597579)) (node (lf 352269) (lf 1144037463540351072) (lf 352269) (lf 352269)) (node (lf 113813078204559) (lf 936825693676208140) (lf 113813078204559) (lf 113813078204559)) (lf 1648386740300103782)) (node (node (lf 5167489029) (lf 16644595832) (lf 5167489029) (lf 5167489029)) (node (lf 34638307680295) (lf 950357387305697292) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 93469226270762) (lf 1827033) (lf 1827033)) (lf 16712130743)) (node (node (lf 10671546515) (lf 1080966175753977886) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117051) (lf 1004410480452206634) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 1044926379994873894) (lf 15101305045) (lf 15101305045)) (lf 9482770504547611443392)) (node (node (lf 8191210140627843104918) (lf 136351656640566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 8707601867903835865096) (lf 57729259970569) (lf 57729259970569)) (lf 15906676933) (lf 3424585))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (node (lf 7315169293) (lf 136352864600136) (lf 7315169293) (lf 7315169293)) (node (lf 6510223437) (lf 1153051256375050252) (lf 6510223437) (lf 6510223437)) (lf 16040911055)) (node (node (lf 13892837519) (lf 8264961083723387158552) (lf 13892837519) (lf 13892837519)) (node (lf 171531867463704) (lf 936826793389326350) (lf 171531867463704) (lf 171531867463704)) (node (lf 5973385289) (lf 1062950677867495480) (lf 5973385289) (lf 5973385289)) (lf 141303956283625)) (node (node (lf 88520954912905) (lf 9150593953745941037086) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 116011227922492) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 8707718980185845383210) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195157)) (node (node (lf 319523) (lf 109963645616186) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1062924286098374664) (lf 1663051) (lf 1663051)) (lf 16577781927) (lf 3391835))) (node (node (node (lf 11208351879) (lf 112163273834572) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 16107814990) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653896) (lf 882783596854083598) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1153054011731804368)) (node (node (lf 7748434236364146507923) (lf 954868684320047128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 14966587452) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 140751448309840) (lf 16711885001) (lf 16711885001)) (lf 1144052310303654074)) (node (node (lf 1269907) (lf 900825490804768822) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 17180549180) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1062950674377441336) (lf 942187) (lf 942187)) (lf 3195173)) (node (node (lf 1499303) (lf 9371954898024021098554) (lf 1499303) (lf 1499303)) (node (lf 130306155323595) (lf 666609714691473420) (lf 130306155323595) (lf 130306155323595)) (lf 16175145189) (lf 3195245))) (node (node (node (lf 13490004101) (lf 13423108168) (lf 13490004101) (lf 13490004101)) (node (lf 12013838485) (lf 16644964472) (lf 12013838485) (lf 12013838485)) (node (lf 134705007206549) (lf 140747420958740) (lf 134705007206549) (lf 134705007206549)) (lf 16712114419)) (node (node (lf 14295441557) (lf 9150539907251877609496) (lf 14295441557) (lf 14295441557)) (node (lf 855786745484361882) (lf 1004407181514620964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056413) (lf 1062939679261163556) (lf 2056413) (lf 2056413)) (lf 9445881518900173848766)) (node (node (lf 990879889287708812) (lf 1080976072969388086) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8412670172895966150788) (lf 6051171642093026263048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 140751447654460) (lf 1597603) (lf 1597603)) (lf 3506487)) (node (node (lf 15637880997) (lf 13691781196) (lf 15637880997) (lf 15637880997)) (node (lf 8117504253868195217548) (lf 6789167508031340363788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846282987) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554490237064) (lf 1117005970171428942) (lf 127554490237064) (lf 127554490237064)) (node (lf 1695823) (lf 8560054939110678544396) (lf 1695823) (lf 1695823)) (lf 9224444023324234301610)) (node (node (lf 9597722763) (lf 131955221356622) (lf 9597722763) (lf 9597722763)) (node (lf 16443187349) (lf 122604673794056) (lf 16443187349) (lf 16443187349)) (node (lf 9002984002601856041108) (lf 882795697656070180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443547861)) (node (node (lf 1237015) (lf 1117024659184746520) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 140752454975524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 8560172045895129923620) (lf 1728715) (lf 1728715)) (lf 141304358904033)) (node (node (lf 1302559) (lf 9371873831031705026614) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 765699906710355976) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1099008059235991612) (lf 7047258181) (lf 7047258181)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 837769590141796387) (lf 4630585349) (lf 4630585349)) (node (lf 4093992973) (lf 1144050657679884408) (lf 4093992973) (lf 4093992973)) (node (lf 8781650092566125297806) (lf 140746884087820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192090831)) (node (node (lf 1171471) (lf 6862900447727854010392) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 950367282910494732) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023635) (lf 1062942981286101034) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 954868684722700318) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114341567) (lf 1062972119015325738) (lf 17114341567) (lf 17114341567)) (node (lf 1810637) (lf 1153019372550635562) (lf 1810637) (lf 1810637)) (lf 3219847)) (node (node (lf 12953329823) (lf 927847088837476410) (lf 12953329823) (lf 12953329823)) (node (lf 110514274869385) (lf 7674611221371986198536) (lf 110514274869385) (lf 110514274869385)) (lf 9003074085041038983332) (lf 3440975))) (node (node (node (lf 1105927) (lf 900827140340645946) (lf 1105927) (lf 1105927)) (node (lf 16040419495) (lf 1080987069562224716) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573321) (lf 1062937482520002574) (lf 123709085573321) (lf 123709085573321)) (lf 132507192107217)) (node (node (lf 663567) (lf 864793393237540888) (lf 663567) (lf 663567)) (node (lf 12953526455) (lf 1004396185324437524) (lf 12953526455) (lf 12953526455)) (node (lf 6510288921) (lf 127554087092284) (lf 6510288921) (lf 6510288921)) (lf 9445854497302812229816)) (node (node (lf 119309428072601) (lf 136350046027806) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197695649) (lf 122609505796156) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345441489) (lf 8707908131370195288106) (lf 141302345441489) (lf 141302345441489)) (lf 3408153)) (node (node (lf 1400995) (lf 7822347331036307374138) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 8560226073697495678984) (lf 15772262603) (lf 15772262603)) (lf 1621361843598311524) (lf 3440993))) (node (node (node (lf 4899020807) (lf 16107700259) (lf 4899020807) (lf 4899020807)) (node (lf 12550856883) (lf 123159530176596) (lf 12550856883) (lf 12550856883)) (node (lf 1990867) (lf 1153025967741452302) (lf 1990867) (lf 1990867)) (lf 16577896691)) (node (node (lf 10182981044251920580612) (lf 7600959361861928157208) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399027) (lf 127557510103144) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 140753864228980) (lf 761883) (lf 761883)) (lf 14093884494345342271550)) (node (node (lf 12550660251) (lf 131954281726006) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115941660810297348) (lf 1062965523690389572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1098982770468175932) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 15503515783) (lf 918844288031883336) (lf 15503515783) (lf 15503515783)) (node (lf 121510062301381) (lf 936836692819181580) (lf 121510062301381) (lf 121510062301381)) (lf 16712081641) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 878304192119652376) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 131955623985236) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 1153014972490792972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1080994218402152652)) (node (node (lf 10403045515) (lf 13826023502) (lf 10403045515) (lf 10403045515)) (node (lf 134152768077972) (lf 140752454746120) (lf 134152768077972) (lf 134152768077972)) (node (lf 974937) (lf 140748495519780) (lf 974937) (lf 974937)) (lf 8121147447)) (node (node (lf 2080563207) (lf 139648178307096) (lf 2080563207) (lf 2080563207)) (node (lf 69823216705591) (lf 950357389318963242) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 1153035864822644772) (lf 1663131) (lf 1663131)) (lf 141303956250817)) (node (node (lf 10551960982613777367054) (lf 116560447045686) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503777927) (lf 1062937482117349384) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1153051260133146692) (lf 7852564517) (lf 7852564517)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 107215270101046) (lf 4630683653) (lf 4630683653)) (node (lf 303117) (lf 113263120072776) (lf 303117) (lf 303117)) (node (lf 44535523156041) (lf 1153029266142167052) (lf 44535523156041) (lf 44535523156041)) (lf 16175194343)) (node (node (lf 5301854223) (lf 9150296712871999160344) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925142) (lf 140751649472524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 1044932980823097394) (lf 1826967) (lf 1826967)) (lf 66528306077753)) (node (node (lf 31337759285257) (lf 12886196254) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551866551) (lf 140751649718314) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 882798990016872490) (lf 778271) (lf 778271)) (lf 3293443)) (node (node (lf 123708011454623) (lf 12886425658) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595131529) (lf 7674647250169005228040) (lf 128106595131529) (lf 128106595131529)) (lf 7047274535) (lf 3391829))) (node (node (node (lf 2617368583) (lf 954870335869190202) (lf 2617368583) (lf 2617368583)) (node (lf 16040386703) (lf 1144046260438679628) (lf 16040386703) (lf 16040386703)) (node (lf 132505178579145) (lf 7674584203072756809742) (lf 132505178579145) (lf 132505178579145)) (lf 141303419347177)) (node (node (lf 1225023080049508360) (lf 8264979098121896673304) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16711622839) (lf 122606553661476) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 17181179964) (lf 15101272277) (lf 15101272277)) (lf 8523833459)) (node (node (lf 7969822186296669536392) (lf 7600896327959819272246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231119008) (lf 129756532932668) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005191888) (lf 1044932977064640562) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359007)) (node (node (lf 1351813) (lf 8265096210403906191418) (lf 1351813) (lf 1351813)) (node (lf 8634004080183119200394) (lf 1153035862943596552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905372803303) (lf 3539297))) (node (node (node (lf 4899151881) (lf 136352529645688) (lf 4899151881) (lf 4899151881)) (node (lf 16308986035) (lf 136353669906516) (lf 16308986035) (lf 16308986035)) (node (lf 64327135043605) (lf 765693304540315668) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 10268876947) (lf 8265060162915189489688) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 129757338665068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 8560054952304818077732) (lf 1007691) (lf 1007691)) (lf 141304358953199)) (node (node (lf 10805797005) (lf 7822320307239519846454) (lf 10805797005) (lf 10805797005)) (node (lf 112713432342661) (lf 5239505895649074839560) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1062957271447273532) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 12416508069) (lf 131954818678856) (lf 12416508069) (lf 12416508069)) (node (lf 121510062301325) (lf 7010501415318493364236) (lf 121510062301325) (lf 121510062301325)) (lf 1925227) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 131956429291616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967751) (lf 8707691942095406694412) (lf 131405666967751) (lf 131405666967751)) (lf 130307833233612)) (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930803) (lf 950350790235832332) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 1062940782262845478) (lf 974871) (lf 974871)) (lf 16712130803)) (node (node (lf 10671562903) (lf 100066161770526) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405495) (lf 950363986388828202) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 765703200144965670) (lf 6510321749) (lf 6510321749)) (lf 1157564758855909568)) (node (node (lf 105014166282383) (lf 9371954895824997842998) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259986953) (lf 7231862342004387381256) (lf 57729259986953) (lf 57729259986953)) (lf 15638241477) (lf 3162439))) (node (node (node (lf 11074084997) (lf 12214255651) (lf 11074084997) (lf 11074084997)) (node (lf 892941) (lf 1117024662405972040) (lf 892941) (lf 892941)) (node (lf 6510223439) (lf 8707908114877520871436) (lf 6510223439) (lf 6510223439)) (lf 17114718443)) (node (node (lf 10671480967) (lf 864791194214252568) (lf 10671480967) (lf 10671480967)) (node (lf 66524279136281) (lf 950352989393338382) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 101165807665208) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543862660726840)) (node (node (lf 10330573028832560988168) (lf 1080977170870419486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292319) (lf 116010825252920) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1071950177185005610) (lf 1826975) (lf 1826975)) (lf 3457297)) (node (node (lf 123708011454617) (lf 8265042167208377647162) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262138234951729288) (lf 882780298319200264) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577798375) (lf 3408215))) (node (node (node (lf 11208302727) (lf 13087752250) (lf 11208302727) (lf 11208302727)) (node (lf 130853293572238) (lf 1080987069696442446) (lf 130853293572238) (lf 130853293572238)) (node (lf 1080978823360118984) (lf 7674647253467540111374) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1153054011731837160)) (node (node (lf 10403094675) (lf 9371783742546483036184) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 122607493185586) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 1062957274937262148) (lf 15101272265) (lf 15101272265)) (lf 17114816699)) (node (node (lf 2080595979) (lf 9150422830154240180278) (lf 2080595979) (lf 2080595979)) (node (lf 1614019) (lf 130856849883196) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1153025970157371442) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 1324114369164140578) (lf 9371900854828492554298) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 100344827939109294114947084) (lf 7674485122781442850828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638257865) (lf 3211625))) (node (node (node (lf 13490004103) (lf 1597632) (lf 13490004103) (lf 13490004103)) (node (lf 12416606373) (lf 136354475212896) (lf 12416606373) (lf 12416606373)) (node (lf 134704738771141) (lf 936830091722719252) (lf 134704738771141) (lf 134704738771141)) (lf 1675403390463279188)) (node (node (lf 1253525) (lf 113259898847256) (lf 1253525) (lf 1253525)) (node (lf 138001528610987) (lf 1004396186398179364) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827037) (lf 882795691481989156) (lf 1827037) (lf 1827037)) (lf 9445881521099734106334)) (node (node (lf 14832377997) (lf 109963377180726) (lf 14832377997) (lf 14832377997)) (node (lf 7822338331541218279556) (lf 8707493781512778776584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1062963868517138492) (lf 1925283) (lf 1925283)) (lf 3277107)) (node (node (lf 15637880999) (lf 1008918479602712652) (lf 15637880999) (lf 15637880999)) (node (lf 130305886822541) (lf 6272640659568023879692) (lf 130305886822541) (lf 130305886822541)) (lf 16846266603) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 107215269904414) (lf 1597587) (lf 1597587)) (node (lf 892971) (lf 136355549544568) (lf 892971) (lf 892971)) (node (lf 131405532717199) (lf 1044912086343712780) (lf 131405532717199) (lf 131405532717199)) (lf 1648378493627318350)) (node (node (lf 630797) (lf 17046683683) (lf 630797) (lf 630797)) (node (lf 93696104730989123407855638) (lf 950360685840629772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 855777398426681386) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 12282159251) (lf 102265185058846) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 950373881993625642) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1062940778772791334) (lf 15101305037) (lf 15101305037)) (lf 1157561459784024256)) (node (node (lf 8191210140627843104910) (lf 9372062982216054931510) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 1153011673687425032) (lf 57729796874249) (lf 57729796874249)) (lf 15906676901) (lf 3391821))) (node (node (node (lf 13221601413) (lf 1144021519950659638) (lf 13221601413) (lf 13221601413)) (node (lf 7315365901) (lf 9372062992111659581512) (lf 7315365901) (lf 7315365901)) (node (lf 6510223433) (lf 765699907113009166) (lf 6510223433) (lf 6510223433)) (lf 17114718415)) (node (node (lf 927828394254614662) (lf 1080963976328036376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953526455) (lf 1062972117136277518) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 140749837697080) (lf 8120901717) (lf 8120901717)) (lf 141303956283609)) (node (node (lf 101715631349909) (lf 123155906297886) (lf 101715631349909) (lf 101715631349909)) (node (lf 9371810785588751548574) (lf 122608297689148) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348696) (lf 1153025969620500522) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277077)) (node (node (lf 352291) (lf 9371846811632964010042) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 1071931485487333384) (lf 5302231115) (lf 5302231115)) (lf 15503777959) (lf 3440987))) (node (node (node (lf 13355835527) (lf 113262785462350) (lf 13355835527) (lf 13355835527)) (node (lf 11289668611578869858322) (lf 1144046260572897358) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 696403) (lf 936826793187835918) (lf 696403) (lf 696403)) (lf 1153054011597586640)) (node (node (lf 1220629) (lf 1008911879848591384) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 116011631378500) (lf 16711688377) (lf 16711688377)) (node (lf 14564270233) (lf 1062977066146562152) (lf 14564270233) (lf 14564270233)) (lf 2089087)) (node (node (lf 1269899) (lf 918839889314283574) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 17181597756) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 140749836877880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 1368199) (lf 16107651130) (lf 1368199) (lf 1368199)) (node (lf 114912724082829) (lf 8707529812508821061644) (lf 114912724082829) (lf 114912724082829)) (lf 136904835899593) (lf 3244399))) (node (node (node (lf 13490135177) (lf 13423370312) (lf 13490135177) (lf 13490135177)) (node (lf 16443138213) (lf 17047617662) (lf 16443138213) (lf 16443138213)) (node (lf 134704470204565) (lf 8560226080294565445652) (lf 134704470204565) (lf 134704470204565)) (lf 16443662549)) (node (node (lf 1220741) (lf 116558433779736) (lf 1220741) (lf 1220741)) (node (lf 1126004372998078634) (lf 1004417077119418404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810587) (lf 1071946878650122276) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 120957017735316) (lf 112162400469046) (lf 120957017735316) (lf 120957017735316)) (node (lf 1630279) (lf 639585917903945736) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1062977062656868412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178809)) (node (node (lf 15637717129) (lf 1144026468424073292) (lf 15637717129) (lf 15637717129)) (node (lf 8707800064226900869260) (lf 765688906493804556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943819) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p27072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1e40087869d17117c1af84709d1300cc0524779900a1de2713c5251c4d3a1e1938cd29d0b0e043dac8050f6a1262741c69f0d4615fa6fbc4631bed3a062798e229cff118c07c84d5090939f6298845309ae153a3d4c7e70f5139ee03781369cf30b540a44da98a6e0cd46d44e718a6206a47384e77862e0d2271cc15b1c712ebe1958bae9ceb119c2894e739b260082738c123066e366a737c0f7029939b628f84510a9d39ae24a81309cd301bc0984e039c0604243e7818b0eb31e443ac4e6784ce1a7419582ae8ef71fdc3bd4e658266398e3e387498fee1d22730c69b0d2e15fa72fc5211c9d397607980209cb714dc1988da89cb314d4194819d0a221be271dc5350652366a3a7ce3b0e9d395e36a86d30afd395623386d30cdd394e29a86d7066a1bfa728c4630a461212727c463090912061b584809c9b164c3084e4b88c612023e5c7cd0f9536c66d88132978714d419e86330df917662ec8bc29c93170c15a86ca9c8f18dc31d857e9c8b19f4341857e9c8718cc37b4e4184ce0c0271fc6250c5615fa71ec4e102992f262968bc89c7720143e14e398a6e0c84091819c979314fc3e188050e9e200c5e44e3789c22eca71ac1b30a4205fa719c4dd0bca1b2a5e7c53109b22f3a718c7c31c5f20144014e2d8f863672715c0f702fd38a61a686c10691389e07c817e9c4714b434983130dc5381e109857e979f06d45e74e03898e14fa6f9c0f501da00826edc5310a42154a6e8c38507712f3e29087110aa51e6e400879a979b117c25d8475179717346ce47af8f5e20043a34bc98316125c3714bc786661be25e2c6d70d3214d4382831d0df12f0e34c85350b9e15fc36a86250ded2ece08d814c975f099c1574ba788c61a046e7857e8eaf1f343ab46198a6218625d1c4d10a4a120a2dfc52306d6120a2dec5bf0b7a12da5c2c6d70d4a1be2392c0030e4a2e625c0c7f90e971f343a54b758b26184a0e6c1c716e906ee0dd81cc96eb022c10b41d7853616cc0eb4a8b8126144a544c5f70ee51fbe24f84a11bb51e3639f87e10ebd1dde26e85eb0d91075e0dd81d68eeb1d9c3ad477387ca0fe42894763870e0ee239dc3e30a251cb60458e028e4f0e24010436786a611bc1b34725845a2ee2366c0431ba11b1636284a10d991c8e2fa861082d705ac0b480208e431c84003426582d20c02130c1bd05320982074c725000d00162cf861080071cec0e18bb90466086c11a8b75174e2f2404585fb042e0b947128bc500060d4c0028bcd05120a1413f8b8517662ebc0e080d301d22e8c121824517862e0414b825f0eea1ddc393872d0f1a1cac18a80a9015a001a074c1c10532097c3ba87270eca2f1c0eb8bc30b661fba002cbb9046a2f2410d8ba70bf6070c1198b750116085c1728e25178a000c0028bb303de07f413b828317460ed45d78b85037a381c07440059512022c2fd81c3042e0b9401e8a8b000a1c8c3b1877304ca2ebc17d82f904da0bc45e18bc71746077c010835b0a260fe430b4bc7837a0a6c0eb81d50b66013c5e5824d170109960e086611c460982002c5fb1c4a2f142c68bc68007000c002802f170a0a2413e8283179a2ebc5d9858d0cc209943b98723178f1f543088bcf0c8a193c5e58bc70d5e37ca712c3f70c2d388e14b82991786090c5d14e218c06144a70fc6a70c2d38762fb861686fb0d5c1fb837c9c370d4c2c6846f06d138661f983e10a2503a633080d301d11cee2cf8bc9046a2ee2074c0e904ca1cec3a6c7fd0ee51cce399874c8fdf092c5e547318a1a100233bc67701d21cc43f74e1780be12da70ac35706f91fb63ca87e10fd91d9e3fe87628e531ca43b346a78bee17e428941ed8afe00840f6857f00421a9c709c12505651dbe3ff876e9c23034c12f4e0f8e5a1dda706c1610601382e1ab80450b4a0de2704c5730c21381e235846f178a38161ab80450b4a0dea701c5fb042d1d060de81d68e631cc43a04e018bf618426ffc7651bfb1ffc3ba440589460aca1ffc40509f60ffa6fdcdcb030537e62688df78a4a12126fac605012a085a6f9c5ab0b8d186628e84cf0aa1185630a85630c3137c60df804f03b137be402874e9bdb165c2f64deb89321d4c3fb87b89bd337a45158433145937a621d84351485379e02585af03b137960af8de3812a144a6f0c66b0b2a1a226efc1b51bbb0b4c1a84ddb8a62152c2a486f70a1a108a6ecc53109b21c342a94dd78a62110c1e284249bab056c0cd4dbf8a6636fa6e9c6db0db215fa1ddcdad034605960b28020876b0eec24f83b49ba30d5c23f85a106f9373e2ff85fd0a25373626f814e9b9705740af80208b9b1f142e5c8010f5d155e2e685570b9537260b280969b8f0efc1ea4dc5879a10aa6e1c535096e1ba428940fd85b203f40a74dc18a660e141e28441084936fe1c284289b7b0e142988447084936ee36b86fa9b7314c4226851f0a9d36de1e283fa9b6b09341814db3826e36c63a788050e890bfe29781590da206340a9c6e30eae1f34406414982a6128c0a442fd85fe144417e4daf8b5617cc30f4dad823a058c0d14dab8b2a17b26d4c1670339369e25884a11b4b01fc1db4da3899a0adc35a4da1896a128403f80f71b3f0b640a74d9d8a5212ec28b853e9b37056c0ce4d998222062a6cbc519087a0f526cac5190a5210f429dc4c70a75364e044808d0a25) (q (ReplayFast.packedGroup 6 0x1ea43e44f5d892a10327adc30d02b23b2a7acc411081e12547abc4f103113d561c284589ea717d43094f5180ae08127a7c4b108553d362318513090605f401f83e31e393d2e732853c9e93186c3704f47862220127a2c03f06f13d0e1e2863508453d0629281030582393c241868706f2382c79fc7e104153cf608480af02623cee3a48f109e73021c0524e6b8a4206020cec4b503391ebe229852109ae15421d1c381015e0e8c78844758f5e11d21d1c79d07450e961d283a308de39aa3fac0a9015a1fd2143c28702fd3cde09186a506760aba79ac03901013ba604d87208f0b3ba43c24ee182b23b82799c05301013cc60848f2f815e1f32796c7a90ea93cae26881030b7d3ca605380ce9e4f12c43654f2585823b02791c3371d811a86350826b0cdd3c8627786e09d770d7475d4f1f84220c0a78ecd9301493a066f78e2f170b3a045c247d3899e1f4a78dc3cb0c4e108a78cc08b05f91d0e22f83b9076a0dfc1ae87430b9611c278bc16703453c5601a80809e2700cc1fe4eeb8ada1a2208fc11f1dd53c160508f049e231d4c3d387cc9dfb0c4c77e8e229e1f00cc052801301013c363688f0b8d1a1b8a755c2b71d553c261c284249e0f02840104f0587920ff2781c10b056e04da780c38108193bfe2cd86108fa304943e84efd901a1d5c0c74efb89b21c342a74ef98c6a109a2e6c5cd08e13bde23985cb0f8a14f277ac1030d113a3e2908e8e9de704740104ef1898e150a777c4a31ba93bb603181309dd709a406e4ee98f72171a773c5a106f13b961e284229dc714842a84ee18da20c340a94edf89e2103276ec53d0b9a11d276dc11d01b93b662448e0b05253b5e397855e872f1adc1cb87b49dab165c1bc4ed38bd20ed23d7c7af02613b460ee825a9d8307741594e1383c6384a756c1dd041138463008216979b04dc3a487c70a852e9e0c48def10031f0c2a147ff84fa07cc15847fd83ba1fde13382aa8feb1c843bf47e983ba0aaa3f3c1d1039e38523f2c38507611f8601a803909051f7602c84b68fb70dcc72547d38a3a153a3e8c11f004119ee33d8ba68f9b14ac76043bb8a6e0eea3e0c1591d59176638085d88f7f145c5e642ff86220bfa0e0c1c11c2103f626a80fc831b14bc0c641d5837a07522a1c5290a85098e0e0826284bf070412f41d9837a0762107c1bf041d0d961a9836486d30d4c1b4440d8a56103223ac45f08e911c622f84708a8314a42a046e38a5a1b8a0c8c52f032106262978188831f14bc0c746e58a5a1b92370c52d0dc110462958410881f14ac20747978f9a1e5a3dbc7ff0f6d03a63ff80e88f271ffc3c947898ffe1e2239ec7ff0e791d763ff875c8f7b1ffc3ee47a18fce1e8239bc7e70e6d19963fb866489331fdc24c47bb8fee1fd23ccc8010f311e7e400879e8f1f1e3c3f247b98f1e1f6a395c7c10e551cd63e0873482271f8408947838fc21e0a39fc7e10e7d0e0e3fe83828e431ff4390478b8ffa1e2a332c7e90cc9157e3e9855e8f6f1f442af44f58f7e13d23ccc7bd09e912663dc84988f2f1eec24c47438f6e12621c1c79707051cae3cc838282271d0c08940078e56001a767c68d1cbb1b440ac8e5c9d9b16bc0edc1bd03b53b2e088818b8a5e062a764c4c70a7b14a429e448189a2148c2404eb982b6069408b819c8dcf14b43734da38d1e368a749c1b31d2538ee0d38e3a9c6f0b4471b4ba388c62e8a70dc02f1c35375629b8dd49b7714d46dd4dc58a6637121bac35706e90dee1ab837a8cdf119c33740dd88d203722aac5310aa9154e29885528aa314c42a8454f8a62153a244c4630911120e2318482890f118c24343cf86b60f3a1bbc35706ed0de61ab8378884b14cc212439186b20e4210bc1c7042d109e2998426884714cc21144298a6610a2215c53308551bfe29a86fe8def14d437b46fb8a6a1bea5ccc003173109d60e48274834314dc0d04d9b8a6e366a0cdc5370335067629b819c833f14dc0cf46f98a6a1be237ec5350df93a8626b8eb8865b0cb47504e39834e38e272ac69f1ca91cb60e3872c9beb071c6fa4db989ae36e26d6c5371b593b1e1b783fc9d8b048c19b81a38a6e068a242c4d30a4a118c08184849d870d7c1d04ec1831213c420644858d0a121229dc4c70a5204dc731853a9d7f0f142004ebd80c60d741d94ebb8b860ec275cc5310a3e11342a84e6d8a6239b23cdc3811b8e0e843cd879e9d6f1a643808bc69ccf0b7408d8e66978f14d436b8bc68a7f14a429f4eb5878a147c22183fa9d670b0c74b48058a5e04240c5479d8fee1e72401c8050a5a200c3714e438a6a390a758c6d10a5a0c3c34986e297932f24247c491091e054a757c2dd0d893ab626286d106222f22755c68f0d6d11ce22f84729d53070c1464ea78d321b1a397c0070f821cba701c52f1c0536660848132970b14bc1898d988f2314d45c247398f221ce23d1c8050f45120623184808b7f118c2df4ea580c60ee2751c4491b7d3a6e36b8e9a9cbb0c440a9c52d02a50ab626682ac820b041472e4ea18a6e048c0b381a29d3f0f142894e9d8a1e100a74dc1611c813a66319871e9703028c0c142ad82662e0435a42ab855612d4156415382a6062a74bc0f9023613540a64e9589fa13fc1804b85865e2e12749c4db1cdd3a460b0817e9cdf046c1618e6e9d1f372c0be4df988c637e2746c3270691) (ReplayFast.packedGroup 6 0x436e299853107e2115286cc5ab0b91435e178833ea1ab013c86650d38862200a868c04f03b1433e2da85330a6a17d43218640a19b16cc0ec50cb810e02fa7e5c2c11f95432602785af03b1431e15f82b2a18b0a0c0c150c38a0a13dc0c150c1810e42ca85fc7c31fbd42f6282850321793f7e25d8fdea17b099c18250bb886e150a85cc1d9216f172485ac7b90ed942ce02980be8efb136c2a942a582220c4c3be82a4a163138436550af851a11fc14550ad8b3e185a855c3ad1c1542a60d8817a9b9302f4196462d8c5a0e2c21143738a460f14222860d06e60fea059c0b31b91429e1d7859700720dea7d6c4331f5942962c9859b0d85035e06b808f0041428e26185428e9f123424a853d0e9e062a850c66104c1427e2fd859f0c25427607c8482a137426c680822f184d426e116823317e933be6778d33043233ea677c21b045a33ba848c2930457036413a4223844608ac5ff822517d908ae11590908447308467e82231a69426684c8227047233c284ccc0904422fca681d0991a0608d467a5099845a08c46b24d3f85d634fa76ec4bb1db9425e169834aa02b12ec80a50958886153a849ccf9045e3072848c23d19d5423e1768ca8a11b01cc010508b887a23c2710c1a71c414226262853ea10f103c842c4e30a79420e1928d9aa103146429e507f817202cc010507d80c6412a83dc245040d41e6263843f00de150c7318f02a0ef07140e18206a0eb010424450738082011424150718a4a392a811c1110d1e131418990232003400429f45bf82c2060a156c4d1090216fc33880df05590f5e1eb87c4a0df1494748506d8ba218bc32e506b8eaa1ea43a9852f015e0e0424c84e9081941a62668132a0cf05840c042ad8d1e0ab2832c4fd09fe0c0a831c5e9077141860f085c0a0bf116c82e84589b5b36b482f81a30776143c1c68424a0bf12cc0908425079a008282ec4d10b7d416e2fc83cea0b313441dc50578e120ca41a64e3b807600fc2414e2182b606020d0c593040d061610b8df51c41059682281a1033e04840b2417b82f613fc0c2455fa09638ea026c4e9077e0f043da855f009a1caa82ac4c70a7d414e0ad852702fd41462f4865ca09f14341fd504d82ce067a825c4a309660eda824c74f1d913d2e28b84bb1e95411e0e982a29db7058c76d5045823a366a821c15b02fd410620d84589e9710f47a54f9d89ae3e7281fc50d0df53bce0908ef29cb30c641a6419d8e1606742a984a1094639620cec4ff09fa0ca40ce83290df13a162958e84a043147c810503d899a01bc781503b80c60eca81cc61b1d970c9c37e4db1822236c47654f3d87023cf281bc217049a1b5437f50358d1e1a344d05031a0620864117822d17fd40c68188beb046633aa819c219046208b469a5031843a086c5f645b9898a16e279ec06f1e7940be3738e310a7916e625f84cd11f116de2dc85b7096d40ae815842491d340bc81684c5099a1324474502f8976130425e88e8a05b23f42638a64a057094421143d78f3e0f5a401c8030a7939967328d94a053263c49d831314e5409e1af8472a04b112c2aa502389ce13940a942ad82160ab2810c4510aa9407e26b8552a03b0e7466c501b82c23eda1b8c2ab04fa080a080c37102022e8a80cc429093e153a7fecffd0761405e165869d1fcd200e40187c2a02b1d3c7ef501380160202808c0910041403e05e842a86430c8415f832d04ce0aac12282fca01b17ec002500b889618d432e50098d4a3fca803c6330df5401627d854ea00719c43dd8da2a0033a043e14fff888a109a7fec0391c293fee1ad85129ff3168c3444ff785a608227fac2c706953fce31986fc9fe31c247f7c31d1fdb18cc6dd4feb86ba0ff27f4c70f1f4b0b2c7d24fe78e1e38ca7f2c2d706953f8e16b8fe186320d2a7efc5170a793f7631884229fb71c541a54fd9864e18fc37e4fd7896a068a7eac21103d200827e9c2cb03ba0aac1a5827f0d7a08127e8c28f052609a40e78fb500413ef615f8fbc9f9f367418681590f8637bc765477d8efa1dec3ab8fcd90122e125e4c15906221b445e44fcb83ba08127e4c1d104093f1e2eb85e30afd3f160ef82029f871f9c1494fc18b3617d42bf4fbf86160d2a7dec31706953eee31f825a9f73002c7da4fb78dae0c027dac527014237ea7abc0af1eae103a7d9c0cf031202640aa81829f6313c41eb4faf84260c0a7d6c0af019d3eae05781889f53149c2894fa78f8e1d243e18779021604cc09b80df00c60a3c104825d03a60a827a3c1591e8d2a261e3852707fa0fec0b78a889f4b0c7c1a54fa38bce1b127d0c59d06f13b860888ee09e0302bc78047978f2e1fe27aecf5d03113e7e1c680bb1bad3e762f4845307713a9e3818ea69f370f242014f9985b205227cbc6d70dfd3e5625883b89f270e142114f9180e604640a54f8f80e604647b24f8d894212d40a54f8b807e0dda7c4c4b502993e1e05180209f0b143c2004f83807e16841bd4f81815e06327bfc4e10bce0b8c3654f7d8a2e12ec21c835f1ded3abe2f38eae9ef70dec2ce84009ef3068c7bbc0b1016e00827bac0a71ee711141e28ef89ee3149c6e5817e9e5f0e047974db7888a36da7b7c32f0dfd3db638086990d953dae0ef80609ed31a6437b4f678bc215fa7b2c4e105c6053a7b1c5a51c293d861458de105253d7e25a81508f93))) (q (q (ReplayFast.packedGroup 6 0x792351c70906951a7e351869f1cae38fc37d50cf85260a2c3358688a1870d5c29290bd8206120a84ec46506b2138434c84b6a02b058418e8fb69f6b0b541a44b1d8a4a2c727c0c4cf0a3a392a7b3c2e10d321c148584e4186ae2c72712c6dd0a25380e07b817a9bd314440bf4da58a2e200a24bc3110dc6062e24b818a96b7072c111823b21310bd617a8512965b137c1ab83590bd2369257ec6a515f92c9e1888f80963b135484e43d78a3210c41df83d71fbd2c660ac8af6960714942414aff89c211941ac869d15fb046c25b4afb85c238f257bd01503152bce09182b283cb0aac0f181e502d62bc66e9830095c31c047b44ad99ea6183c2fb86f695ab14742414ad188fe0dea563c5d51ecd17f62da85fd0afd2b0e290877c956b170c7e54ab389ca13cc701484583ba431a363c37b07f513de42281510a0a140c27b849d152a089c43785fb0e5a217c1a5830104de1b1c2b3835715660a0424186110e1e1a22559c227152a21bc0a8885f108a2a9688b83488d8f21bc54a808b044e21140a8885f21e243bc12381df0e5a140c282830104de09b42fd81c70d8e2b82437c86f162a08b457b486f8436446a42fc3190e5921168918151068e2b3a363c5050a0600cc86f82590116008410b826d06010df6004826180260292113d119045a08d45814151844e2a541308150854b00fc2ce837c84c3089c54a82a515f6086c11a8af704c22c0a152c227152a08b410c9119162a0986396832b1c8105461138acf158e089c42f815100fe098400e800b00262b4412e81c90a6614c48758fb508aa0aa4422886f156637a415286c713ee10ec4f642a58bce08140e982a482a312bc24e910d02a1217e298853715e109861138ad915a22b0c178826d03922b1c2828531095e14dc27b849d10be082c10181df04c2008401d814f2241217e0e482270a6614c429b803321be2b54010885f10ca207c87e8437015e06e45528ab500fe436c8194ad5844e14c429b8af29587089c56c8ad104de09b40e48ac70a0a140c298853715860c0c56a808b04262b84019802115e701cc578c1b9159d2b8610582030b76077c2bf80210b2a00ec1494ad98a6a14dc19f90f91585098643685e704c12b5629a853710f2207c189882e95a32b1c113828b044e43ac5674ac7844e44445674ac395fa08b459f4ab38a6614c44b089650862257a437c5330a6214dc49289290862248a422c5330a6a14c450e8a0b086227fa363d023140e10c44fd42a9a24a2bfa130c5350a6214dc43742278a6214dc130910f04c2073c0e881c3095a127455990c315a2089c13f90f3055242f48938ac3108a2c5410f8b5306fa2d6c3634845838612b424e821b165a2b1c11a8b2706fa2c7423786c790c644c401086c9010e07cc867825685532b441308ab305521b1c87c8b3f04362c62363c4ad0a6212bc29b849d056607c456a42a995a2089c879827f04c22acc86181cf03a2070c2828503095a14d429b849d067e2b0c154811f0d422114010808704ae2b5c89786c721c21b2256bc62f0c5215fa568c2611566430c0e785050a6a14dc0458ad115ae0cfc561811f22392b5e56882611566430c04582170c0214c42578537093a06e40a781f1220d2b560a781b890df21e4432881f105e408c4374ad184c22acc86181cf0386449c0458ac310ee0082561c531095e14dc24e81b900e6053a559d0eb04c1089e2828503095a12bc1828ab315860abc87c8b3f044e2c62561c4ad0a6a12bc29b833f03ba0ac2559c5030a0a0c142568535095e14dc89a913705620cfa130c1d115ba442410d823515aa2bbc2fd872d1c4a0b945618ad9222a09f41448ad7226a2bcc121824b049219845688af1156609846ff90d495872b8427b849d05820b6c14182851586120c579846f226144d62828503060244d289bc5050a0614d429b8305226a077419f5135895a12bc15790f916ca2cfa899cadd046a2bba5adcacb16b611bc5a151318a6a14c429b8a15141a249c4b19023142144be29a85310e3a447a552caff164208845a34227844e2a92896c27d060144ae0e481c706090a9634982a4959f2b741168ace9bcf06f46f35129895612bc7b551278a0a12bc13680dca24b08b45a35123960e08b45b15121837205fa88fcb631663086c598511d838e085c2ba8020a237086457d511996a608c457d511782e60a4a88ac50509ee05fa5b2c23504362d923c6c78d01c92d965b2872d1631444e1248304952b444c551822d1529444e117823315f544462988537221f0b640dc510da1d6053a885c1591009442628284f70301441e86f825aa20b14d429b910512b22794189891ea20b14d429b910513420c344a4510586220c3c48b48458a6a14c429b884510f2219440f90e710c5438632490e0a207015c0298256a20314d429b884510f20c4440f50ff924e0d7c49050fd815e2aca87cc5350a6e43e448c90fba1ca24c287cc5350a6e244c4b6894b8622252a87bc55904c543d613b8300a18f12b425790c69c8314142818e40a1e302448784ee18d263b82879c4f7093a09f413f8e4ea1e314cc29b82452166080a877c205219e096a3bac77521a943b60f08204a1d714c429b90e981ee06e2873c51717912466189830f1231433602590cca1cb0c344d850e385361d02870c5350a621c6a86fc5330a6e430286ec7670e81) (ReplayFast.packedGroup 6 0x14fc3e18def107631cc2d686749077131429f87c70e9225bc4c888bb00de042409b82b506c50d5667a89790dbe01341aa883b0a322f2433989bc99eb01341e88c73118619cc4bb4979809a25e42d6890f0ce629024bcc05112f22314339c06f07490136339804c990345046a34c7f8d1a3c2c8aa86d111a919ce15f8673120129561888f0c92030c7c1a446759202275c084910b02b20c2c0c480a7015e077433a8a548ce710f43394c73857e0c5c41b46738b5a19cc2d6831f0a32131429f87cf0e721f0c71782bf07a220dc4a4868d11f7247c04f86d10dc2186c2f481dd1d5a096c0318f288ce719cc41dc51907a20c7c15f88370f8323543e0890e8ce71464262853f0f8a1e7c3e18def057e19cc41d834b1afa0c2c11982351f62201241dc519098a14fc3e787390f8637bc15f83d1068a20dc3c48bc910ae215404f85e903ba3f2c75682ab03a2018c1358ad7019e029c12d4789821227940ac8189014e02bc0ee8a630ceb18d412d467382121464262853f0f8638bc6f782bf089219cc7de834b06162acc885818f1e1602bc4e646738a32131429f87cf0e720afc32a8675179219cc3c4483782c2099c74a82fd0516060c3c5c08b11f51e264e5874d83ba1fda33aca630ce7027c7d680631d5916b6191870920110136026868d0a7701444d0404d887a01344c74363864e1a8a026c04d06ab1464028831592b2245c3e089a080a30c9c16986a2809b117c28c84c50a7e1f1c3a487bb0f8a1e7c3e183930a52014435a86b70cea19cc4618917106e20ec0848d990a76126423780e301c201942d685c9009a1f5477483d480a31464262853f0f8a1e7c1c982b500a21abc2f48fe106aa11bc18a435598fe31e4329823519010c5628c809f1b2e371c1de89850613112488c405185ca0c644618519098a14fc3e285cb08e20d841b1835d1dba1f1c3dd86b308be1f3c39c8529025a04bc24c85ad0b921f543eb874d0eba1e240e081bb061201446398cf504fe3532028c78b013e033c0288355015e0c522afc709063a0d2a150c2a10abe288407b83d1034a045c6ea8e79215200cc79c43a5898a146421c853d0f8e1d243ce85cd06be0e941d086af092a14ea2afc2a10abe288247dc03d0149157e2af88fb14e9262e346899a91f738e44cc8a3920f224222afca751e96157c4c580df098a040c47d82b7021639924c5ce390206262a2afcf4b22ce19c471c8df911f6262c08582b70ce237e40d3851907a21aac21e8d950a761f1c03187bb05a619941498cbf0b861f9c2af87149e973f0c06f916912120adc0858f4aa2d338e44cc503782b640dc6cd4fc3a2ce38e40d3899912120adc085846b0ce20f447a5846f05a63f0c65c5037833e021c81b51679c7224244cc8da30ff21f2c6ca42a1854228827aac3b71eaa0ed273cc1b101ee39e28b2c0f722c9173621c835f0b9a14f28b2c4d5224e389c8888dcaa2c718fc74bc6ff0a1a39be213842b070a11726f1c5350dae378c181437183ba0dc26aacf611f95335615b8d988593170c7d342a194ea250c150890922c606c41648e9714d629d41e88e6f09be28e46aa843906be117466a51638a322664262853f20461f0c53f8def1eb6277c18e877983623ed2150ca750a3236543e187c71bde1de43dd87490542266453a810922c6277c5e48159221629fc0c4830b014e02bc52e8fbb83ba3eea8b1c2bf0d563a6c18b8fda8543042434782b720463d6c53f89df063a406c12e82a103a60b4c8ac51619c1612228afc1c30515442626a91089d5b0b1c756515da1e200f4019820aa2b7042406f812f1f65456626681370d6e018c2e18208a2af07447e5515595661b8a8a9c1d1052545460f18208975f12842518baea29f042472e4d559f1635541bb4dd189ae111c6e84d63998215346b1514d877e02bc0c48f2d0819388e08581331b621d142798e2f1c4545268a48cc8a2973c2c2798804a29336242a68d768fef0cac3fb50bd8a42133c85e51478ba2177472b51458c660ce412d51438d1e1a344b6510d81ee44326aac0ff02f534966928d3d1aaa0bac6b24d25a28634d41738d24a2870bb41748d50a28334ac3578d48a27f02bc493513d86b2119425b513b963a13547739108a27309b489bc11501b944d624d84a902993e262508f88a2630464030512f87123daa6b3c4fd0a2205f26b0c1c9038a0ac2639cc731ac211bc6b3512781ee2c7429284d5221216841bc8e3b02f53a660af80f705b23a240a44bc786662f1c74c8f96a24b05740e482750af2372a890c5530aa2114c38b511b88be146c3cc51198c6a3e4a166c3390d4a046c1668ec0903b0a4c145866b04e9206e40d881d0041445641188250041444608c80750295443e0b08e2aa21b01fc7cc510981f237da883c0f705b2053287cc52502c243ce081817e9b7f18d46df50f184220292875c52121d543be24f8550a1d7133c0818e4ea1c3146c813503782420354010502d812240da77ec1111df9211618f88449dbb145c76e4f038bf642b2755c5b9205919962668eaa88c31334781438388c219921aac35507051cae1aa872aa13b14d484e4ad18b422b4284ac51f212902ce1e680b29e0b149c7824e9b865e3a6a753c4d91d4d3bde25d85171ded2b562678ad4958706cc561419d835e067286fc26f1ca9436e0ad81a502fd079613381d1039e)) (q (ReplayFast.packedGroup 6 0x3e483785251c82135458e83d11c4e0f4476a8e229c4f04048888e2705aa3acc8b29125038642ba76ac1b1224d388e7118ed486eb0ddc1ba8e0b0072165c1054e239c461a8c4844e2385a6388a72ec1091cba275227ac49909e9388e2668521036a3ec436f8edd1cee3a441a4835101be0c2c3898e2313313b760da8edd0e260d427d8cfb11f7b1c2c6ef4fb18d4629fa7d3c03b0f113d46848828c9e97158c2b286dc9e9300fc0c14f4189e201dc1054f298ac21aa278cc15f042d3c2e2678e5f1dce2b523f0c3ad0fc20de2774c1710a253b7653f89091176277a76cc5fb042d3b560c3804c932f3b54188830d132d3b564ee831312a5399625084a30561388e15b8e229c7f0eac76a4dbf85a60d226ccc1610dae0c0a6cbc6690db935561c48077076d3536057840c99eb33d465e4d258ac615cc344498b8d1e262a67acc6b025e2e3a578c0330f112ad62d0803f1c29256e0848faa916708b468a48958a4a0a1463f484f893a144a426c27f1a491ff629a8df50116144c36a82168f83077412946a3836a1c4c6ee431587120ee2026c04d01be0a8418a86a30f821ff47f89023121d1ff602683150d46037c3e08103109d10c621890808f8304446ca82b71cc641a2351c9050542013418a80df099a0adc3e08ff10d4629ea3e0c315009a037c15b811120d21d146f78f5b13b51a8e1898e22862b0134150884d062a230c150804d109a0c5435182bf062e03c407f826705fa0aac40c88171fa91e2604580a48d470c542d685190f810c5626280df021236543e187c71c5e1d246cc8131056a018c18a81610f121a8c3469155061620f441c86730bd2082c104827d03a2078457846a38d460c744d046a38d4626823c4cd95098a037c3e387491b320ad418b87fc862b131406f8d950f8e1d246cc87c31c5e37bc28c8789062a0c2c559910b1e160c9c4ad4315856a1a8c18a47898212131406f8d950f8e1d2409880631b320ad43e18e2f112a16b418f8d950f8637bc3c448958d1a45541858370909b2414150804d109a03c407f8995057e099c18b82fd0556225c44a8fd4909b22cc2d68994809b013449f884d009a0a8455a89051fe2044453d831316320b4c14f4cf38a4a31fe6fc916098e70b4c7f04ba38b361a2255ac905156a276a58cc7531f990a7e15b868f0f761dec6d1829f0ce209741474ab5861a0adc088868f05a63d6c3a987bb0e921dec8239158932334ec1168cf292f30c9c6b4496f871a10aa49ac341199d2136026884d127d24ce55a86b291f71494289484d809a213448248bb8d1a453a45cc43b07024532426c04d054221344ca48b393b604247678a7a909b21340848ecf057e0e5c53d484d87a231cc4ed483b8122096a401c0bb0041013602682a1116622e440184c50a3210f429e87c3109a20ea45cc803098a14647f8843d0a7a1f0c6f78f5b11a922ce40188b0909f044447f88d5087a0c3458c483b9bde400441d484d898a14647f89001121d20ee7ad88d6900736543e387bb0cca368c262868f056e1cae2e1867105a63e9a278c4f104151b860ee82548d3f29047a389bc8ceb38ec878467380de25da29dc06f129910e61888c7e880b11246df43638bd23ab21aac69f1fe501361aa88b105420d541b1804d0a4a131428c83d1122e0afc76c86710d0e19fc202868d0a761b4449984391b2a200c3e3830b0f76077435982ab0b8609fc102453b87a231cc48f44059292208c41283230ce50d8e1e8891718e616b44a4891f0da21a341e88c73098a146421e8d9510061f0c3e7830b1c5e1ce447d4355854201341aa8363080a14ec1e88c730a322f2446a453b863e14ea339c7090d4a38fc37e453b857e0d2c384890e880b36543e387bb098a0f4429282bf1db219c429d868d0d66170c63987c31c5e31fc18583d1057e101229dc31f1b2a1f0c6f783d1057e31cc1a587090f1110167a081dd0783128420243638a3214ec36f83150d1a131428c843d0a7a1f143cf87c31c5e14941e8816120de060c04c83631e8a1224461868d098a146421e853d0f8638bc8aa830b0d1a131428c843d0a7a1f1c3dd86710d6a1acc15a85c3078113c67a8808087830f44787820b039e09fc1d2cf1901490d8e1e886871db212241a3835d0b3a165c1ea865709de3d221aac04d1bf22e8c1ae83550b5a0e941e88c730a322f2446a868d098a19c428c853f0f8e1eec3598393013e0d8a1d2c3a5121d0ef60ae811e874b1464262853f0f8637bc1e88c7313ca442c1858519098a14fc3e18def07a231cc3c4439786461a8a1aac04d17460d746fc86710a4a131428c853f0f8e1eec1aa86df0d1a1acc18a8519098a14fc3e2879f072605840c18099072e10f46cb8dc7077a0c2445c439781321a3426283638a3214fc3e18e2f02121f143cf8def0a5210f46cb8dc709e213bc27483c103121b843da80ad0b561cac3f1861e86ab1464262853f0f8e1eec33889a106c60ad435a868b0e1204ae1938ff2809b0d5449d804d06aa19cc4588519098a14fc3e387bb0f861a3422f852912663df41d2812b025e0e5a339c9170b5a24d433988b286ab01341aa867510761a3426285190d5614fc5e487c3119a21344a889b5109e37bc3d18e2f021210f415f8f2f22aa271c18581dd0c6a0aac12d8269016a02ec01081cf1aa920ee1e88c73131d19d6262851907a2) (ReplayFast.packedGroup 6 0x18c0e94ecb8c623b2a0e9c1d30bd23fda8b5c8d5061a45aa7eec3c5088a3f728b6c4b1094e1284293853502de144c1e383e31d06176c1d8516b91aa23fc47b8159086e2bda8b3c1030b7d3fc67f883fc92fb25f48118a4e900f061c0268a4c85df0bbc4034fd585b23f52739c4a9023239ca7afc1d30c36095a78fc4a11ebd1e1e0b58f1f00410bbe3c382eea2cb0a844fc516182c244aa872c94b21ca25b28aac22519393dbe3528f6e95a3010c568514b8caa333a89fc78f0ed93b9e2418ee71c9d3fb60778fec820b04146fc51398392071c17e5121844232a288dc381085e0e82888c7ab0eb20622879c59d0c2143be15b800712bd428e2b58610a04f03dc8544db3821236cc0c446a18afe19fc35049a5934a3b3c4ff502580a600827fec1090222230a7f6c16922713dee7bd83fc9fab01e407d81489b7b13ec6de4fcd84f2406a7cec527221d3d2629290f29e0313f40bf4ebb8cfe19ba759c6d7106d397e72f8ad49d4b147c228855097670b0c5d94e6982b22c9a72fc3eb02f5378e6c983ce8fdf1fbc318844b09f613f421184b10ded30c60ee86a506720aca4f5ce471f2d1e463e1879102a5268e1b58b1c92cf1294289495d8666406a430c51f088643bc7724859887e428a421c57f0c1621061e382130c0d1e46273853e821b1e44086871e906f18cc8a047e18e0e4082143c7a31ead026e0848188811b19147cb400781363f5400381b307a2023489384db01f206cc1e88b1d0a42154472f85a10fc2052c08c814906ae040414388731b95001e046800701363f540d98521221e26a40ac8e9312c60c34088868f09b6154456183d10d5620dc4f584c910821c5c07b886110c6136c29081b30aa22b0c298845705b2441c7c89135029212cc08a807900423a3c1e68f1d010e1bac2154841885a061c2258a01227e41ac0c8400781363f5426d8521036615445618129011a1aac42c8e93221e257438b9143089628a44a589671086268c4d38841000d259e29781590da21b8c403911b077e28224a5c3131295257604d8fd50366148442c84db011a1aac89047a186be1e8242ccfd501362b0c383808d144120de0d9910c8f6314840d9910e8f4312fc28d84708e973f3474143d590b2144a197c7ad0f6238bc3d08eb30dc50cae58e913b0a4a03e47a4410f865620da086c7190c9a0276352832f1f2d026e046874b1fa9001e28d84bf08be10cc1df852f07020d7c3a187a50f4e1e7c2e5849907aa409c086810f013a026c00348b989ae111c2a7485b8d4a0ce488848598dae378c416c3030fe718141e747f19ba6144a3cbc35d21791d2e1d288e28e8f018c7ce474388760efc78042ff8d1a0bfa393c3331fd91ade26b8385088e0eca23ac2a503050f661ac8726874b0f641d2852120490e961ec88b9074a0adc4b586ab09ae148489082b5056e1d1c8a583d104ce28a43468a2108a617a423a86710d5e0a3c146817303a23af404f8a09086630c223ac51b09ae0424266852f0d6e1d0c06f806308e91ade133828b039e1ada3a3c101020625ac35bc1610a4221640c143a587b222e43a58a1308be135c08484cd0a5e0e948a18a29144225ac2298b190f761d243f88498874b135c2908a130a360f4451483a508a628821d2c68d08be0424266852f0f2e19c41d280df20d21d143a387330f6a172c3fd837f08e63aec35b43a584ce05840c18291007a0e923cbc45f099a1fcc35a837f0f2d1fc61bf86b7026e170c752474b87b2135c45c81610212133429083d10202430c87581031f9a19c40c1885b22861ad43f887f90f761d2c09b806314523ec458c830b12ce20b487883031ba60e1c7ce485b82c214840818183020221661e887b384ce0e9619583a487b30f6415b82b511720f440b08ffd0f66037c734885b10b22574133828b06560792734c8b902c214841e88ffd07b20ad415b87b301be060c04c812f2296146c266835f12d610ec133879b051628240e58f0f1442112c5cc47b3821213344f9914b0a36409c3d987331cd1452e3a6896287b322e41e881611ffa042426683d901be27cc83487470b96452a7c5c2c10e990f661e881611ffa04242668521030602647c589f31442284c1af843b00de146c09b879b0e8e28243cf844b07b208d46b54ffd82063ff28a5d0e11425384e1608e129ffb14847fe514587023cc27fec1831e17133c71d8f0a9d7b111c1c284d71ffa37423f9c4cd0d6a1fcc3fc85cb0e9611c475e8136a2831a9419c86fea2331a9419c8ff2a2231c1c7f950cf889642be31a86589173042429089af02b23b3c51488b9204a27ca45cc1090a4222e450487ef144140968408a208fdf1c1c318844b204a1fbc2a7509183ba4512840c7071cf941be2f48658a08f08646804007800e1cfc0724e2389fa388a804c2930b36433a7f8c50f03053f560468a1a9f9b1a1c6fb4fc3871e17027d8cdef1c5e452a746c15f0a2537a627e8de89c4714440c1408d87a2388c0d8808d01ee38d474c90a89c4f141c2154e258af215d41ad8e2494b3159c2b785ec946b15a42b881c5038617b4102408d9c4606c404682d506a1023671181b105aa3a3471180f7215239e401980631c4e299c25f81b10d561c5404c851b07a2443451a80a506be10ec043808d0f36296476a849f1dbb12cc8834ed5885619342124eb389de0f52713ce230362)))) (q (q (q (ReplayFast.packedGroup 6 0x7a43fb43a78392457a03dc67301ee013403d8d9d13e64174509407b8f8638bc0288673058603dc1de804d0e56295408d8527144227cc43b88731452113c26f8dcd00ea01ec41b91190042372c284850d1b860e9c782472b80a219cc07b8527009a1cac3cac5bf135d1cae161811b01ee0ef405080a313e621dc4398dcd00ea0082028c051009a2882339c04d0a72061c0dc44738e7e1e52238c51708e110e6234846704e9074e89589ea80a30134028868f12d501460c38539009a06e407b84c503a625ac4d780511eb641746f789f30f860ab20e9c1870a7201340dc80f70a4e16fc0a88161030e14e402681b90a4e1314355852f12d621cc43b8111204628a436b81d31426117c6ce87c30f6a0dfc7ee8bc71412129c1c0851313e60f7c8b641d38a4e118c39d8b1c80a325ac5098fcf135d013629c8187036201340e9805111e50ab621f854280a3074c02881b1055a10e446a90e711fd10e636f84c50206417421c88ed101a10fc3e58542855b06c402881d31f16408c46141d380a206c40e981091d9e14e40c3804d138a14e40c3804d1f16408c4bf41d38a4e014415681d302c21cac23981092046131441c883d0ef6261421b80af0a861f0c6f787a31e5e1f344bb837f089e0dac26885e9076111ce084868d098a149c811852f131e117c28b8d9d0f861f143e387cf1bde1ed42e587bb0e921ce41bf82d308e6037c2df80a10fe219cc4508985088a3d0a3f8c83d107205842938109098a061c2279087130a10dc057915b22b21fe40ef80be88e704c423980630ce60d742278ed28e5701441568f8b03a70424767902303a625621b8c3c51ffd074e0848ecf03a60c7c42b88550a4e042426282bf02060d2c82e89bd087e01bc2a187c30f9e1cac6f78739014e3eca0e9c1090d1a1314767831f10ae215436f852f1cba117c6ce82bf0f861f1c1a58def0f6a1eec3a481dd06e21cac15589331fa202ec02989cb1d5a0e042f4869e80a3014429c81b1030e013447980510362074c487477b88c614cc1e284450c5a1fc2277c5331d3d0c8e21b80af0f4637bc27984ef1eb9074e15687091fde0c8c0d882ad0e1227540e9810320ba131446188d511ee3ff43bd88ed0d1e41ac7ad41d3864606c4156870913aa230c47b8ffd086e074a4cdcf7503110b261e2830880a3014429c81b1030e01341648a5092fb14cc1e284450c5a36dc306860b1ce9228621b80af1f650b264508051098a26844be87c70f76368c33882c891433e2c02885390362061c0268a51057e0c7c156834b00a2042426288a1114a27940ac897d0f8637bc0c480a70e5525f66ce854315ee29ca395c1dd0556096c135864922ae2b5a028c05105590c8e2d682ad855a06c448442ad8a7206c40c3804d064604247b7897d055a408c7678955063214e43558715212d0ab64c584c5133641e415b8a3b055a29b46ce87c70f76368c3958664926719c413f8932945f0f142208a2e979b10fc0378bcc9fd700bc3c9836485931f1c3dd89a1206a0adc1644eed87e20f942114803816a200a1b8c0df1dda0dc27b7c6ab0a720c8c38a916e8873243c21c88d49d37149c06f81731fd611ca6bdc7930fad0c8e0d883231211201e0578f58864706c429c8323100d1fe68bd8c5a864704246bd8323133241e415b8da314721fe415687cb0f933674535432386461b5c2628f6f0c3618fc52e8437015e0a8c7ab87c90a8535ee26286711af6266483c868f056e28e41568a6b1b3a1f1c3dd82c98cca0b4c1644e978a4a459a244c52702c2118c8b381030e7612226bdce9b06452e9e3e882b291e309fc6bd43238362131429c832311e22e9c0ac91712116150c3e18def1eb60c9c461863f0d4a3a5c37e80a7068e45cc0c45171974e056447883230a7204248b8910b03120c2c053863f04b23a5c2588df5085545c66f787c31b2a29321dec0f107792e9e29c81b1064645c2478c3230362131429c818722f205640268a4311e210dc0578109174d45ee0618136a2f314e48b8c187009a270a618d15b026125ce33282b7059122fe15f8c3086470c8c21b843f14ba18fc4c08a3886470c8c45f81b111a20c9c31f8981137241e48bb8954917f13142a187c31bde3d6c0ac8323078a1f1c3a4852703620c9c31f898122e225cc45f806f021204c40c480df014e10ac12c84b1094a1bfc28887fd030545c631f832702b21a9437e83470c7e45cc0c480a71da126061e284411f250c8e26285430f861e8c6f781b113020c8c8b888d1139204247ab861b22ef1a940ee825b22eb40b412a5171898a150c3e18def02b245c447a80af03120afc8b9c107186145c60ac87c31bde04240c480af14b926063e18def13be05647ad88bf12b626028b7c31f1fe942163aa8def0f521f0c842840ca2d714cc3168e749d9710dc28c853d0f8637bc3d18eca8fe30dcc3f85087888a0f143168533070a3c6c73a860d06da36da73ac57f1ba639d27fbc4e70a793b2e1df80af1eb936c60538ef8945f149c5174af78a4e10b421b843f14c629041e28a2f86d641740b983fc8ef710dc3bd49d59fba12c4765477b898a272c47b843f02b228bc82e8985061a0adc06f8db085471d546f787a90f86421a0e9c40722d6074c4ea80af1fbe1f0c6f782d31f7e063a0e9c2b70d1e13140ac8f5b061a2bdc3a987490ef641ac23082a31462) (ReplayFast.packedGroup 6 0x122446b81870a72232c0dc44898bca1e8c6f7870f0212122474089cd086e2f5c7ab4489898e1f142e582df09ba17943878fe70d8a12c434e8671076212244a848b593c6074c45a8d9d10b226d245ac1d3030e14e40dc836311d2235c3878e811f4a22d2474c1d3030e14e40dc836311d211141e28527098e042438789bb087e01bc5e68933056a029c21285e7093e3c9a474c8eb120e232c74088eb0e1e23a47f4894e93c712141b149bf89a61c3c22785e506d60ec425882df0d9526ee4df8e810e1e3e944a648c990b2150c26388c8920f1e8c6f788d7137e45144e648eb886e10fc4d948cb9d021c3c45a88cb05963efc55948e982121e8c6f78ab31e5e0c2c7fa894c8d67131c2a18497886e296a1b9c1591c5e37bc368849686c701441b188e912fe0dcc3e19055120d0dce02881d306c60dcc5308def0d6637040538e9f13c11ace02886b291d301440e9836306e6298451786b38d6614e438a818722de06e21b9c43711da1f0c6f78ecf13c10d8e0e9852700a20d8c1e2844506e60c244bf853911d214fc3e18def11d610fc76988d31b4236c449948eb947e23ac7a389ba86e701440e98363145e1acc0c385390372278c1b94ed39b623a7e0ac818d03120c4474f49e38a66118c29385111c4a111415f83bd02060e9c0c180a1014600841c68f1b133f365c36e86a18cda0a3a1b9c37308c60f14222862d0a4e13bc0b6816f07fa10041ab860b057e0e9c35046b393c61acc6f787c310b228f2359cf5b11823d1c4cf4363830e14e40dc81d30a4e01443598a61086e23b43e18def1d9e234c2638437015e24cc03183631b413b3e0578159164e062474fc109121936864dd806f11a51ace0e9805114c210dc47687c31bde1acc4bf89e317923d6c4cf49e391a6255c0a989e28d6701440e9810308d6298421b88ed0f862acc3d18def20ba1acc088830d1e5e26ea4bac11112e9353621b8ab3217d123605784371b42150c27384e3091a06347968d4c9ccf444c18048918922224272ec4e70a8122460579111081d074e0e981b111222882720c63f178938ee07b85be912322440e981b100a23adc512489183a606c44488a2094df3a045374de187024212448c1d30362014451281d30362399c4484ab3886e23ca448c1610a4e12145148ab31bc21f0c6ce88911126294c843885914612ace0c38de10f8636744c7902915653786740896a9b4310dc2a088f30f8530c632a864f07fd2fb6293818307d6120a5ebc61b0cb92f161998f968dcf179c365418b9bde38bc37286e709e6062a5c2c2cf0d91259e167896695ef08dc5f64ab3815e10dc77e88f309ca29be3e1854094ab07841044a518db21b6c5638dd30d361b224f5c35b06ae100a4e2c5eb1d5926862f3820a931b03245eb47a19502054c4ce46b3931a10dc82e86b28d0f17ac1dc448986ba11c218ec3c512dd074e3d081870a7206e402881d3178a242a0e9c4c70212061c29c81b9063a406c13681610dae0c0c89585270a6a21541098211100a12243e487c70e92074c0c180df01fe09f413c81310042018c7e241d3830e14e40dc831d02c21b5c80d826f04da44ac293853510aa05cc05181d30d0e00824bfc51714dd1a1e0c3853903720c7480d8bc50d0e25de169915283a71b5c8958e8303a51a1e13d827f1bc23d02244c1610dae0c741818213203609bc89585270a6a2154081825d09121a1c0e948058e12401a3e5c7cb0eae4154273880482a7131c08483130d26400455984e702a525d6349815292cf1a742f38baf0d9125662698e508f433e2c3d0406d80da038c09847a18f4201444ac87c9090a29f24acc7a10f8638bc6f78999170a29fa499c1090f9e1ce43e387490f8637bc61881368f433e2c0c38539037201443d0474b8db6189c3a548f38f4637bc05788a1831e063424a8ede8f43149c0b08319227222843d987a10f2223b2450c63511421d2a476c543098e242a450c50d088a3b9431683591ba618341fd85970cb11e8618c87c30f421ece3878fe48f4326747178def170a2a023c8c43714c11d2e29983c5088a259c77246b38f4637bc4ba88c1228a260a33acab3021213143468fb10f210e0e01e8f3880a301340288539030e43a212ec4a121861d2a087c25d070501460c38539009a06e4028810f098a1ecc3e18def1eb619d4166896a8ceb13143d987c31c5e2954514410f809a0144087853922c9043e087804d00a2061c29c81b90cea26bc262804d00a21ecc3e285cb030e14e40dc86ab02c22f1c36b833322560c0c10989fd10ee284c74186b31b4227ca359c7a10ce20b648a9410f809a26bc0268051030e14e40dc86b30586043a359ca29204625aa33ac4d50d6626bc29281610dae16fc199867506051ace26286b30f6714fc28c89fc8d6726bc26a85250b7e38ec3d9852509aa16fc71d87c70f760544884867f0ce21a1c7208463098a450c35a82b5074e2b5c78e86db098a1f1c3dd91430d66170c35585390e32185c32b40978792025a42ac4651ff520e609e8208906f367453947f99ff20a2a3f8ca2f11ed1f3621b89e88f2b2c741b589f28e5710fc4f74673886e2802156c40307fe0f1422d407b9b0e087c69c4051898a01ec15680510ce601343e18e2f0e5629541668a288e5719cc07b8527009a1e5402886730586013405080a3077a21dc43989af0042)) (q (ReplayFast.packedGroup 6 0x1e8c31d83630b96062430d8701020e124424a86ff213a1034284850d0a22138c6e1848514260acc1c3896b05a23584157848d1cae1b241b682810b36053c1d483fa85670c2c18681b10a72116c74d896b0d3214d427082d10566053c02b85bd072114f60d881d3135d123e0e98137036226ba246c5df0ba6395a0c7c1370362074c0c7848d0a7a3f7c3438a6302b21b4424785428d0f271c4d18859136514f609b81b1031e1f0c29e867b86e6282a29ec1d3031e272a246c9a70622282a0c7c137036202b429e8fdf031e123418884851429063e29e8fdf026e06c405681d3090a26a20c6c18f031a12447fb453d815e04dc0d880ad0f8637bc479830b0a7a05647ad8e69031225b4083869d05a23b0229ec1d3015a04dc0d887c311e614f4168869d0616046c760463b8f4637bc403453d929626c209bc0ad015214e40c381b900da14f421b843f11ce04dc47a453d815202b447b806d0a72061c0dc87050d320d8c3e180a90a4e12347ef869906161be437e86d311fe205c40c853d1c8d18e62a0854309c622421b1c0af1bde1e8c479830b0dfa186c7ac40ad80a21e440288a610d020d8c31c80ad0362014418682cd12d118e605681b103a601444d6863900a202b40d88a068c7301440d8863b0c7219ea340c8f30cf71f0c246463b8622289a31ccdef1cd2289a056c0a900a2242a054c12900da14e40c381b901521c1434c8fd9015914f634084d30fb502a609480a88a7701dc89744c382c2449224bc327100911c625d8470891312f48704481874e3f42217c5251e9907960e181e485970c7c7e942a3886a41aa143c1fd0ffd0976217879a815b01b405481870a7206e4263852704ba02b46f787c305460a1c26e86990e0a14d419386fd0df218ec28685110da60b2c2168887110a391c1b690a507f50b2e7ef8a53111a223c33d8480850f1a643828286854702b46f787c304ba01b40548699030e14e40dc8705098e0a1c1658fdf090a294a143c0af086e40e415140ad84ba01b40548699030e14e40dc87050212074c05681591eb606240578286859710fc5164287a2de2612056c7f5015a272a12ec1870a7206e4036812b015104de34c82d71fcd04ae34c8705025502b608480af0312063c273830b1d921bf43e1861b050d02a6084806d030e14e40dc836302b202a40568a2f1b8204dc05381891bde1f0c3e440ad81520d8c028825d015a125c6f787c31d923cac4bf40ad80a201b41b182cb04ba37bc3e187530e9202a42638109030e14e40dc844f015a14f421b888b11120c9c40286331fe61b5432d860d1d0502b6263897f113602b212ec15902120972165c36302b2042403681870a7206e402887090d661f0c6f7825d831202bc53040a986c6131c084806d030e14e40dc8051091202a409b84c305961d4c6f787490f863b244bf889b147a01bc09880df064e18fc37d86fd0daa0972165c3c502b2042488581890616029c16540a982b2042405481890a7602bc52d40a994c2131c0548a3c8a7705647ad8189015e44644c1448986c60564084806d030e14e40dc80510e12130c47687c31bde3d6c0c480a7015e122452d44c3887e28da244c3451f7626721b1c1d300a22782165c63f03173d3c37e41378e122752080c31102b202bc21b8b270e9e421205ac4c3015102b61b5810120ba134478280df01e60f6481d8130815310fc0578de080db122405a806d0152243c1b18489016a01b40548159021212145368d9d0f8637bc0c480a7015e370452f40a997921b4418883730a2e1f0c24680a90fe223fa054c7cb101a1b9430d898114b901b605a84890316243c0288363091202d40c582cb090a056408484c70a861f0c6f78189015a02a47ad87c70e92074c29d813702622904451889f00da29ca29dc06f0d3d0b2e21f8a3a83170dcc3e18859147102d6244836303a614ec4f281d311a218e40c385390372074c29381530d0e10b43fa885310a225544e883c51b822604165869d1b3a186c3e1818b061602d412782b30fa2028c7634687898e061c29c81b90a86209c6e080a708820e1426384dd0a4e24cc0318686904f074c0a984c70a86255429384c7139202bc4998063138918e60c385390372074c517905d0902037c3fa863911a91fd621b89c88c73054c26381090a861f1c4aa87490262018c8b786bd1d5914ee0e989e503a614ec24488d08a770d8c028852703a6061c29c81b9091222d446489e30f863a0429d869d0596042441b88490c7226f2036c06d01c2212a31cc527098e074c45a806f1266029c02887c31d0214ec18f852703ba0aac159825304b609ac25486390dba3c64277453b898e04243e38749116a25444a6853b104e20a403687f4909703a43c082ba9093131c08488b511921f1c3a489c713662124425806d00de1fd65e6813101c20aec3fa8932916b10fc4dc48378f4637bc79789b889130d8c0c38539037212243e188b5118a26fc80b8d9d131e3b8441b48c589121f0c42c8d9d06c6121451848b589121f0c6ce8363030e14e40dc81d3116a26fc80b89d7119a054c4a848b590b226f2244c363030e14e40dc8def09120dcc0ac88c50212266c45a48c59eb61c3c7d288c4916b3d6c0ac870f0212442c0c4830b015e261c165834a8913278c1b181d3116a0b242448d9d119a271c26390ba8913113c0c385390372) (ReplayFast.packedGroup 6 0x1a224dec10b056e41a473190889377113c32e49b98bce195a246c4a3064a12321b7c3b9076a0dbc1ec49b5817a3dca3c3d1610f0d26ce28983df1e390b3e34e82cf136125de28783fa92b3069c169897720a605ec4ac8cb88fdf1c1c3f74317862e3c5a4d8c4d90e1a1b9a4d4c4d91bb5235608b88d4934f0afc73b474f82461a7479142a3854612642768faa874702bc21a838102123cec3a74205899601bc1d1418d838a070c10240b5815e02d4559818c8d2f1a6c34b89a68d9b12d46d3807f0d9a37324d3c65f1f8219724d1ce0704b10e460138390824f005c00f81272279266e07b83a68ef7148c3bd498f8b26190c30845c58b0e0e641b28d7b0b89261e1f58e3e80e304bc0118070930b16bc2e490b51be11cee01f873b1e39260e14c874092ff16bc1ce858b216e379a3f5c7670fd503ae70d802f08de03aa4b4c5af009e42e2468c5af009e23424b0cc83191a08a46424959807e0de46fc8e148f2b1e5411d915492ab16bc4684951820633ca390cce719c21abc65f4049809211ce2398233043a3272239cbe504362f8a041c5730c2d01260248083043618ea075c47301d506fe1c9808081070124641822d193901264508615009200f40528087187e22840638ca30ca632a2024c03d014a228402481790436167c56d8add1c3a364a024c1bf007a0294043815f010622842cf86150c2e17d44a8827f02fe149455a8d250d56179c4aa8353043631a46208ccb1956331c01780d30b0e16ac2e387d50ece1c8486a8049192607c45c44951914200f4052861519e63d8c4a889558436330a4a8c08712a2086c6348c41195609dc65b8ccd08de030c0638b89198a07fc329883706a21b145084951843631a466686618b1a1982450c8a1194e086c66448a1846a087c64e466188de00bc33048058d3a3b021bbd13b06ed1e960d988048ea31e943a888a0929f011483a494d80de10d406749339de612da0c5d03f0315241e342895891ef17ac47548f580f2053a3ffc1a50ffd23ce0f982568bff040c6fb43cf8bfe0f3a476cac308ae1c5a475c4dd077123a60e481c505550e462c3839091cf059c36b8335060523560d28dd491a3076485a85c6919b014400348cb867a02f437f850d0a2210ac25981a291933ddc124904490f3427443c48c583ba4244319917490a737d42fd8a8b042d201e1058209039e077c3c3470b85b63e8a183c1c9038e0c1a22bcac30e161c1c0d988070a6a03dc22b8d6710a522264fc892b000e287a429c0f70366136c16c910d220e3f5451a886d10a5115e07b84db03663e4426d81b315862014290870708ae03dc749910f100e0b6488691071faa22d451a81151112008458e88c488af443404380a1003a006c00c800b0a6a115c76e8dc50dd639cc88348c58af209d409b48c180ba095245ac0f71f31228e10b857304e9227e05f825691371a2414848918a6a2bf2445cde30a2522261f583ad224e0dda443c561214522166928efe90a714840d9811910963a3a428c3f10c29212e08a8e729093373c20983ce907740cc67e821f19d520de6c686af1b0520a625a87f88c4f189c7c947d98b8e0af40a3c7830fb104ee0a3813b096d209e07b8136901b0c941a648098e264082343c0ff0d0d154e29081a90aa5201e3818ac2900b136c77147ff822e1fe607b82dd1c791fd619883008e570cdc39547f1864a3ae2099c10b056e04ca3f6cfd70dfd1f6e254849b1b3d1f46306857e8f971a0c2c986c48f930c6410b43678b1a0d9a33bc59706f50d9e23783670fda19e2330c66101a619da3d7cc8f2242333a3cdc2eb19820b9c1768c9c8f2b33241108ca685d70b9c1758c9e8eeb1dd40dd479193da10d45014757842e095a111c223213208fc1148bea8b1f163c01681ba8ea716240dd474f899639ea0cdc6350cb5058e0b1819a8e57048c05e86fd82b6068a0dbc1b70ef91bee669908f1969039606980e48dcb1acc7aa845c8da72f041ce8d72801f006c00780a48d67137426c845c8d3f1b5c38a434f864a0d3a343c173206d19ee2c38de706ca1e4c3b2467388ba06d44f7463b990a14f610c8c9c89c714f427143d5866a059c36b853507a918e641d8216862f059c36b8db51ca5079618b81e48bcb180c10b45df8a6e056c42a440f8f4638bc20745d38a42153a2e5c5fb0bee0c0a2a0c15b033d14f6118822d045e3082271c4e3046a2bda271cbf3046633f224ac519087a1502207c411081e124c7904191892a1b8c404880d09321d5c2768190892b13cc2758deb032112460d487ae891f10dc31d87c31cba18e20c6c7c3031912360d48d9a87531b5c37b4391873a0d921b1c2df06a10ace3958a16855f0b84858418989b21c0c2a941378ff20a3a036c13700da06c46ce8188826f0acc09b82cd0f8637bc1578f5b026e06c44b542d181760c72159c7c3055e04dc0d8837314510abe29e8136831f1a643808f7e826f1f0c6f780ad0152074c0288539030e06e403681371eb6041c19388c10c7e45da09bc06d0a72061c0dc80ad0152074c02888d3020f1c1434c8fd8815b041c0568137086e10fc0d881d3134e27a450289a30bca19cc71684e11bde3d6c4b082d11eda19ea083c107026e06c450441078d0204dc0d881071fbe062642c87951425041e056818f0616123c1868159015e1a6409b84e10362149c3e187c51bde))) (q (q (ReplayFast.packedGroup 6 0x2a0c4068ab7018e2c7c09483f103fe3c3c59183930d5e0d9a15ecac505a62c44410881515ea070c2338463161e206c09b86ab057a1dfc3c087670e7a03940118a83101a07c40ff8ab716124324591481b85a62c444108b13102a2bd40e1812f15062b4c40681f103fe2adc5848b23053243243b28dfd10360702412c2351649208658982331531206e173881b162d009e1ce8026903f142c27c818290370d145974815845a2c4a409c281030520462cd8722901f05cc569480d806611942348087204908a64068b0104522bd2406c23b04422c92402cac9025e2a123f9c49b109d1fb629384008f6316cc86a913f0c3d1d5e6bb80c718c503a606980e88ea3086c6104721887e28aa340c46311f512f625e8e8a8cf7149c7bd441d8a66129420e8512855b0ab422e42f585ee0bd233ac521203d189e0b38fb686cf00bc1b34027804e19ea099c4cd02651236265848c816b10d405a46238e1e0d8a245c5190915006e00e801a8adf17d44c7455385aa266a1e5c3cb0c4d025604a87f2853f042c14f4481858212020f6c8e903d914760b78e98801300247a0401b80363ee2262c51d1e1510c608188948643149c2928e14833b136c270871e831700fc15283f720b23e82093cda9096a394a080c33d0c7e02f40c588cb0dd21fb2026c8770cea04040c38681111e007400b8127064210c405f88970a4e06740268e9101be13143558819015e10dc2468c45189621fc2278714886319d408086810aa6013487c85790d021aac2b386890202154c0268187111e007400b80bf0eae04041908017030e007405f86810aa601342628675111e0d5c4d3888308621f1c3a48893103220f40578cd508de310a2a9c1270202188c34043218642004400e80a5204d0c8633a81b11f39049e33a87b102021a0429c80070202061c34086ab0cea215436b85790ade06d429089a70d5214c409384d709723a4406f888f0642204c43d848d886a3cf2190c1870d56215436b85790ade159c0da8521134e1aa4298812706ae0d6c2ba88090c220fec2a3848c820304041908856869f119471243218642225c44c8825069e128c2a9871310ed0d3e41281a91cb62092190c82510ee1fc4340810106420d3c40788471c7241e441546658d1e042c3da434f834e0d3a2a1ce4b0512120a1a7c31b1b7d0c861a7867106ae1d4444784370cea0c8440c834f06361a0426283570a861f1c3dd87490e4220cc3328461034e366c2e1907c8e431a0426285430f8e1d241908671098a20f415b813301be11bc4ac434f869e206444986811c7236743e387bb1b4620f237dc2c30fed1a0644e81011132215c34088768d4713741db46818e1e3f8a33ac10110ad067636b853506b611940b08fa882031a0443b88990d46225c0ce805111320404390867505ca007c2bc827510ee15d400e8709100a0c2c10b86fa900b3a1c43b4721833a226408088770b5a19d640c88a5062219d2246c2230af2159c34481b50a42407c52c82d30e41040643b8101091a0c7c3bc4757815e3122246c2e5003e15e413a8826833b20940ce8877111e1d5c24681a720ae38e40ad853705ca119471289e90a2a149429385b9114a1a3441e889711060c3c86947999a6208b467645cd834e2032246c87706531c4c2468552833b21dc1728465065214c42908825033a1732194c82510ee069c3cc83291b7d1e6643b8101034e1c541a6832510ed1d5e3f888768ea31344838468182022272311c0071101177e22d8f7a8b9b056c71244cf86721a9446243bf9a76087c6c4434f89a2430a16fcad505123e02111c4cf2185046e0ac81092299040643b81010e0a0b7c193834a8203046c40c8101111e0d3c21b88a505ca131c2a187c306e620942ba85790dba088c4414101869e223c21b851902360efc4088ec90f8638bc45284c70202207c758874f105d0efe1a7888f0236229428c8437077e20542638ec902021f0c4108e2f1d6245a2245c4bb0b990efe44788a5069e1c3c16b8351034e1b4484b830b077e20921a7ca0b112d0bae66082eb19590abe0ac895a8447149c2ef41ab96b6088a08dc1ab02360abc07b81b105c20b9400f8579052a09d40a481ff05150abe0d582e105ca007c2bc811b052a09d42ba801d0ade005c7b382af0c820d3c08b80bf1cf203dc1458575003a07c43ab434f835606c43fc42af83621c3c41482ae8357046c505888f06ae219421b81ab103e045c43c86d10d260c3c58e8863097636920d5c865086e0c34340411b89c2282c172888f08ca0d6400e801703562194417811b11222bfc31188792202207c05f86d121fa0efc036885c8357282c0d5831f0616223c008801f003a005c41a8437142906ae1708a0b111e004400f801d002e0d3c41a843709161c3c0c78b2d035620fc418881b062202d2245c999069f0b8408d8804835706ac1a743bf8a320efc21b852b02b202bc3a88ecb09161e6250ac681064a206a505cbcf10ed27a636888a493cb13643868e6c93c7407467049d78d321c045e149d589b21c0c2a948558a6214840b088548e9f0b143a749d182c20cfa4b0c4d50905209e1ab857905aa2c7441347958f2a2582311c69d0a6e048c89e4621928a02bc52f455b8c42156c3114205821208124e6c69d0d4a1c724e5c24906950dde1f58376938f149c0c049c5818231924dfc6671e52) (ReplayFast.packedGroup 6 0x244c4928665124104c64fb80071431046e1c0811a825704ac5c185ad115a333c0d88fa5179e265c47b85e71f4619c4477813113ba27044a989b71d021eb425e8485139d04c653d83731dc21d143d6897b12e222f425e84cb00de04244c481310a4a134c50b8a2c91df38cc34589db14f63b848a788bc915b2f3c49f45ad96f604ac2d6890302b2333c0d88a4914f20c443688975179916b6095891b128224f466781b1115a45bc48a830f126904ae5c1812b16f62e0c5158bd711de240c2d68bc312f2264a5e1c00717852f5e51588ad127a16b448a82b705a6357a4ecc33f21ca35a24d2c007134924c6498833f122624646b448e191b2001c47049039382001c4ec48ef920623ba524c8cd1492270445d88ee979b35a418f8992978725ec1868935856e24d25c1cb8314412e164958a7f062226aa5c1ca7516f706d46674b758372333a481c00712052d6e2c18954923f247c75889168acb15947044b2f8c061b72596d0ff12452cae3f48998964f0f1c6fa87c9147d2c961178c8489e300cc2784665a07a0e043328744810715940414935964a23de47b834312692c9665b8d5f068a3562591c31312e923de47b8d68862f12a42538316907316cc0ec913f0c3904fe09f88388017002c591477d9ca2382a0d6c1ad09b61df2505c1e114152c8e1e48f7a963f16440dd4ac58fa20fea3bec51f1d4a1c5c3be4377807e0dda30fc5b30c3d2126283884883cb0b040f248418db621024c3c249205923ee1ac88fa853f1b6414f48298b3620a2408c6451021006e009801a8c6300fc4c343cb88920f2a315c62b0c4a18c4026857e900f2b1440347d98b561f620c8c52d0321212e257884a909313ec42443a582520e92332c4cd0cc9046e219811a92d316244b448c9838e2322102c43504092b5e1ec83b89087374c56b8842881310243d84b1b81822e0a584cef316112c5e1368eda95b303046334a2d81be3b9a25bc419096d23ee2b3857915b10c1e72b86fe83c70c1c51685dd11f5049609281e305612c567cf816b13d1268e46289a29627437c588ca7317892c260b3833116112c3e72a8a7296130c1c7bc4aff8d3a2e1257ec42500992bde2e7865c95eb07140e3825295e71a9c3084add8c6a2b4a366c2491ac901fe25885e700fe1b3256cc8c506b6403c02648b99b7a22e2569c4431dc92b160e281c3040521763838e6c81f703ec42e4ab78a3e110c75f4ab380fa081a19dc6a506762bca551cc69198611bc6664a9b867a096a54cc33d04b12a0e1ef83ef0a2517162d585c494e718fc0268e4694db395c7b44a638d321a0c33e8e470dfe096c0f08e5694c319642a6865694b71d0c7968e688eab2f640638c348e6f1d5439b80ce94b31a648528ad894a739bc22c4a41982a0d1c6134a3f8a1a143c1804979861a25e251ec4fd0a1a0ff247bc34719811f4630587d080ff113c03f88f6947716642d186c8946f113c8374a358d321bfa517c4b509460b6c2f386c8945b082487a8206945706c46674a27812a0bd250bd0731e7d27a628f84ee934f06d4404479995aa0fac3e942218f3227a411089a693d327a467c46a98cce1aa250ac49f09421702447c88f1a7608cc6074a0b918a09524f4c21b0f31269e10c8d308c7718ec4c8c22d0436320a4c7c9910436411a4c6c35906b6108c026483b907640cc10d823519e125664ac8233046a305a4accc15046e3572132c26d04c923fe4cb891512360c3c4a048fb8ba215fa47acc19045a2fba25ec51b0979232e0e388c48eeb00c42c88774918b18d40268ad6912b2254612821d1a712256119821b1819223e10e821b184d22064408b1504662a6a440c21d04362a8a3a8c881111e08743a8488f910234d41198c08910308d411b821f17fd21ee045911c90f317942894865819a030c4c6486399be335c1cc8cda90671584775481d8c7e116a3cdc16106051be60a681151039130e145881d02fe005426142eb85d61e6c41982e91931155634c86f8853f09bc337414b8aa2155426c8716822f045c0d2814a82671d2414f80df0265217616c88f490ab048c19b8f788d871b0c2a683b48c4f0cd4313484f908e000c0618c44908f031c0668b7a907f09c4337483589a612da2dcc5231d7d130675585b90976130448148338f3632aa417cd69105e354a418c1c5038e0952417c2ed1a751df60d6877c8343167c0d0482b8cb21c6a414c46708c61a22413c5fb0c2d20961198b5e90430a644cc481ba01a0af240ac5fb16e9203e11b8b4e8fd7141c23184f90fce38141d584008f03071c23384650bf6167c2bf477f8f061da22c2c5ab0b0a1abc2e34679853219862d9874086cf153438c42bd857a203c41042bd962620945628821102a2bd423182a516360af413b8285161e198459542bd902a2bd415e84a709522c441b3827f161e19e40f88b0905620a644b54679958a0af458884a909362a0c0a7812f11c50d9e588882108c60a9458d82bd158a12a424d8b2b06ce11bc2c688dd0cf2053a15ecac5102a2bd423184a909360b4c58882bd04fe2cac1b3877f163611bc2c68679029e23fa33cc821102a2bd40e1880d03fe07c455b8b2316121abc86487eb0cf11dfe4108b1308c60a9441243679622208440a8af50386118c0978a83101a2adc1b38b1b1c0a0eb40638b1e86cf2cac5898825102a2bd40e18821025e)) (q (ReplayFast.packedGroup 6 0x26c657c822f154125ee4bd817a935b2f7460d846f184926960d3817a932f016421549779d0625da4c9c4a9029d26264c080be930b02846f98f7092f7060c0ad81b892f3318c10f8c5486d70dac6f64977a28e1bda3eec0550fb925d636f883892e313fc4bb496989a61374702473189fa1cc24a9c4ff1f0925067c183fa863b116c18e845c900b201459b493d836238aa49ac9351ada0e7c5db493587320e6c5dd483588c620d22dcce0b0b72381241bc925106d24761878313123924ce29b893292633bcc6ea41a39de6068a496c1771bc607e2492c0cd01923072139c2731772031c5bf46d38da63102262c1730989248617d866d04e913c6278820a923719a417b8b2e922b2b4c24f9094920700f4022840291ef0244477c0bf00b6385a45ec4a70a121bda43cc4a703f121b60da817a906f2dcc0658002904f209c5b980c116fd209e06180c917a9016e02d80be8f7b03346624197832e06e23d6cb59168211bc56446d381862e220f4c1e90f5919961188d7e897b32141188cc886f3050c664437587260de2139c0cd0186317a11ec2f510f107e60bb816f0a2507660e38dd30bc904c609780e480ff08f4613403180fe0f44098827306ea35f401881f91b0607c469081d91ae60fdc0658c2683b316bc2c3839903b10d962d781d98b921f543eb87670f260764000c00106c900c601883751afa09cc03f8d0103f2360c84d898f048e09341fb8d2118ca35cc1cc896883f309cc2b7803186ea35f4139813100fe0f446c5898d0062070c01b81ff1b0619740f88d21201a34ec44785f307ee10246b98c650b0e0e64029808721b2008407887d71fd631f2018cd8b07a22d7c5b18d012136263c1fb8d73006216440fc8d8308ab0e64304836483f30fe41f2872d05ea17ec0e380330b2607e412d805302d639d42e88e4c86eb09cc03f83f1184e2714098845504e600dc0fd8d5f03e2348403f83f1111e0fb40488ed904923e2c6b4829b1332113c1ba445584e601fc1f8909a84e7362422a82731afa12f41df824d018e319225ec4bd04e6197c6be8d890cca04c46c5898d0be20efc04581f11a42102463281fb1abe00dc0e18053049200846b4829b077a2662139cd89097a1994098807f08aa36246c18583006e0f445af8b6307de0fac1ef8d7304e60efc0458247049a18046908c650496085c86488d102c21d944d987930db20bec36982850506363470d8c7c8da735a46908d53053a070c6af82ab106e26642d188c484e736246c185831b16195c2f881f1077e07ec0458d8b1a42360c01b81c316be2d8c6af827318ca096c46887b105ea1aac41b8407042e0a2469282df20bd09ce6af808b16be2d8c0298249139635a4436829b1b9600844cc8b2b136609cc2f244bd8cca07fc098cbc1026212f403f83f10b17032461341319b1204c422ac237184d04c66c4813117820efc25e8bc100fe0fac22a8d8b049a030c63244559ae6162c5e0807f07a211546c186d3072218266bd90d888ab17c42c5807f07a207cc69090cd0eca1ef43044131978201fc332909b07e212f203fc07f08aa209c09888ef03fe360c0f88d210b3e00cc29c8789014a34ec043861518ca43243b6878f117a07fc6c1859f2156191c6b98d8b0b0e36bc4c2840705c523be09880330f12263a098c8ef0261191e3238f5291df00f405280870c27184c63248bd8cba22b62fa86168c27030c5e04131978204c425ec0cd1af904c65e08d01004a14e40988d830b12184c1c981bb0b121d843dc80c321b2319425e8d8a8c2734042c48bc108ba191c6c5832b0da643643ea87670186263c3098c648263164c32881308e4310f4390482788aa199401e8789077d1eb61de80208ccb36241188d008c2743341228d208b9b00fc3c444bd8c8e410222ac32d2136167c413888e86eb17ec61380cb018235f4632864704923ccc71d8638865b309c11b8d88865716747a241318c2617ec4c7411b85363b3203fc07f0a42046c0b08b5f16c604c419583bf131e1a9c856432b84260cb46c4832b215a426a195c32d1b122d8c5af85210656084c73e8ac31e1e185c2ee81a122ba09143d6432d846208dc6808c27007a43c2195c2490496289c2259018826301fc08d8a21036a396203fca7500fe046c098832d1c7237240588664826329d403f811b0662173409889f7013e309c2f3870b05b6457417e827f131d0b8e1c9845482630cc475c85cd13ee259446f8a19056e357c3d680bd0162280c04f8433184e35f40528455006600f42f48207048a263a03fc11b14ea22b46398b7502c204c41718eaf1efe01fc1958375097a35ca456cc731251216e01981828f5b319406080c3184e2f0401981f521e2094a25ec9f7141a0d7c4f6412b943a0c4c4b2411b823604ac25e466593ee280c2198d7d08aa07742f4809f184e029401e8ab2897b046c66781a714350b3e3698d82825706a4667410182b6040208dcb830256286c25e86650f5a0b3c2908e7d1586238408489a513f626b44f8811b0876112c6be47ad8a4239f456188a9124624840378bc1013e3c3c6134665897a216c50d44bd897a276449844bd943612f42d6c69905b626c225eca1b0fde148473e8ac3097a23842d690ef135a046e4fd89f10236281a2d6c5ad000e279c1d189f48b5b27c41d18a06897b2d845ae8ac30a4239f43f788a9125a) (ReplayFast.packedGroup 6 0x8d46a3446f975e08cc11a8c2d187611bc5ef49ad912a2d744d6821d18de11bc6974b5d84662d72534c2a114d12ebe4d6823718f635bc2378d86974f05e47744b939aee08c467c42ef82b20bba5bac6010afd00460088b749613004458448e9802223a2401c01110050eee00883ba9707004483f40fb802203ea183c011060d25de00889768f9700443e54985802226120f4c01103d1076600881d8926700444994931802224c20d1c011034529b60088a6c958b004456249a38022268a0f1c01103c5210e0088842962b004458a46f980221be23e8c0110fa12b1e0088e6090ab004442a4aa380223de21aac01106a91a5e0088696900f00444034a7980223bca464c01111910416008810490970044425478780221e1a0f2c01103c925f6008897c94a300445284a578022421a523c0111ce9290e008916a8ef700443bd468780221a1a4f5c011228d17f600885fc931b004456340d78022035a0b5c01102d5059600881648903004424048bf80223f1a452c0111ee122760088e44913300446f945d98022176244bc0111d05224e0088e5683db00440f64883802237ea43fc0111b9521de0088dd28aff00442bf40218022008242cc21b1901215e2cb801c8ccb215c3328cfa90af08b411a8d10907b086c5c948199b761a6438f473789c21b222bec4a7095a1dca2bcc0a1014615d60088ef31b35159e00888870c2215dc2fa8a6c80ff01fc6808bf5047e345203fc56700fe36222b3c23b047230f2219c567086610dc523456794ae10f45214373980e08cc699435b9db62bf21abc6d722c10c260b98222858f1b0438c4223838e041e0e19030809b02bc39b895a803f14840d49042803b13f482740178022071c808401190ee00440268223112d004602690c309a221fc42c804d2186128c008801f003a005c3e18107107a38e488a82c7061222fc452430986e62ebc42b4107809a430c268887f06ae2c7440c9079020e2272026c8990aea22644f588831126041c44e88970af2159c344804d06ae00441ad801f003a005c2be83090c6a445443f898d119a0d7c7be8cd901be194c551823519ad27ae5d388988aeb01342258b8288cb0afc13a436382b606a4735410790ee00442ba801d179a041c05287510f921ecc44c4107979a0134299801106b615d42bc8465003e007400b852713d6041c3828363223a1b740fc88a086c70d8c083870506ae01342938bcd1b6e2f3c18c8a7886c72f3c0d38bc2820f3f8c5e6852713d60134299835b0aea15e423281070dba07e41b14107820e01325e6c5750ace185c5d386109787004400f801d002e44540e9889697770cfc38d890d19a52ece13a828e974f01342228b838c6a26325bdca3b14552dd67f680f70a4e006c7c38e3a94771a0c51d8292946728cc13587e896df0fac6aa4b2783a22c9a400d04515fa15022f0c2db0bc23f22177c31105de3c32207c437098e103c4004b0984222c22473ce5f0c310cd619a88e696c308d410f8d331a721abc69443bf877e086c11a8d4a93df10d44f74b5d84362f6c2378c0296b30d1c25ec4bd045a08d46464a5597ca08b45f04a3394e6027207ec27f01f918de41d84e30116085c2f28637228112ee34984bb205d17562ea8a5493c3316c62b829918a513962728b228e431c8451948e991d22782519ca330876291a4f0c1e9174d24de21b89368a5f14bc06180c917b1251e028891682670c4c0994487890e251a4b9c9e116b22672099c13316310c5603b83148d1f0a4c06c828c88571a3c3e3900312e50eee21584b3071a0eea215cdc50856143c0d147a1920a1e8449f48d391a6014445348d7914e0c4c46b4b59928e3b845404b2b820605ea3d0c8bb14ed1df669f8d5689ab0a0c63f44878f42242a07ec27d0efa121a07dc4d501fa03ec8464b278d060a4a58dc46f1b8d1f3621f87cc96273814568828c962310dc5024a1d83923aa24f8c44907690c5e19a8316860f0784123830691cf049c4f888e692e71f1c3dd8972813b027450e4a6387922c9a1acc3591b5921262c190d8899f3acc26745018a022122422c84502a123ee863815086570fdc195457d8afa23ea4d1caf513451be657a8a6289873a4426146c389ae1b0a35dcbb30df11a5e35d869695fb02f40268f768db71b6c7d74ad3a0623b642714a7986920d3416b87149493113c828434f886e27d20bec52702fa0d3c783470b8e1e1c2a516c4ff1d3928ae34c8b110cfa2c4a513c1e1040d287619c917684bb01bc12e4a0793e6281c4714a199bea09242154131804604c2297cb1b16f11326265806f08763b0a151c381099214bc088868f05463c4250bc3a31c920812506c50d1c85281e5128a09125e280e1c084350a56133408480af0746081478886ad054525b679a8f12929701646eb46d180de27ba177c6d105dd243648690fb12d92466497831312d524364a58918918f231c18888a8915f243445749f1849a413248cc91912252436486831111a527b64a180071499279e06380cb16dd238647088a8939f14840d48eef0aa11dfe3bf82b8926b24d44e749d98ac227624eec46703f11f2e3e58e611c6527662b5861693a310cc21e8a02925304547b2412b825624a24e7cd7517720e746b549cb843a30720b1c5271fe1047608e81629383056c4e8435986b20d6c57e49778b2625da4dbc0132025))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c1e687d12062381433f90ea81af11441e28ef908a20b2417f83c50c5a147c2988add0c6a12cc252886101ae193c19580a302e605bc0fc9077158a200c33680dc81af147c6db8451078a100401f837108462184043849f09660e340b9816f01ae433c41d8677038603f447a42ff878a147c4a542a3a1ba1f520c8c191134e28220c8c9a7125e0a8c4d380af05fe27cc08884510f4a19ec4f28a2511c628a434684cd056e3bf4189819109e60dfc3a38db285ff269c33d89e5144a28a44b582ff1f1626ba151c2a3134e24ba151c4510f4a2794228867b0742242c057843507260a8c4618a070e2645ba1d0c0af070210d41c9852b0212280c265820500de0e8c7888a810e4a1e744db90b307422af42c384990d221a4c3c282ba8cf7217425084510e0e1f4c3f0851f210227944f58a0d0cf6028c4bb856306f519ee52b867b0086388c7214a5787c2138a506c9eb08a2147c38387d30fc22174250849b13ca14c45448a0d12ef05cc4bb81c90ad2226e2bd889a92ef18cc32d89770cb92956030802093d7114428f90810e0e1f4c3f0885d0942126c2988e05141a05bc0e189eb0c66196a4f5c60d0ee60d544f586f50cb9283650683fc948705cc84d46c7839a37d42b186c694630bec597422984522c0411a8af8845308b41188b4e844b08a415e8b4f044a2be21b6c3e306da291a4f6cdf503f127a60ec873a92db27f421d89f2929f27b406380cb17a521964238c4501862e2a202c86512da1c921e6c0d7080a112c31a8429071a109c27d850f0f4a216c1e68371038e1f940c1878b129e1c9413980c7045a2df24a7c0c3019a09cc1168c4e90b73c5442d80808fcb03fc07880208a97152c11882351729152e5ce822d1779035e31a80d70a42152c22582490122071c2e885dd03b21f9420e84231e3637d44a78a3e8fcb1484298850b0a1e05842118ad3093e07e42a8454b889618d406b8245017602442a54733878a1834521454b8cb2402c76c82070bf6112c3d2854b1e6a16744c086168a970584290844b0f4a071c4be8af1030639ac78a854b0fc91ade1168d068be708b45cb45b9845a34121e5ca5504662c921c5c5930c2d05ae07880ff002d035e2258635012205ac76c865b0e1a1964122824901760c142f281ff07963c6c25281fd01ae1e2c430816f13d1035e0488ed90b720b7c692852101223b6455b85e5038e107435b80d7002e036c147416b889618d42f980bb0122084c0b5838b0c2e084c22586350be609240e3873309f63a54316894f84de15fa399c635089619640ff8091017605ac1c582130be609240e387330a1a28fc13f86b704ca005a35bc041008a253c23786b7148a20dc04f877b087628c23bdc23518651cce2258161148517ce2cf87328717071c772851f156e0f14252838b0b3e0ff40ec8045162905ae0e3803d0f1605ac28f877b14ae38144be420f8852109c24f9004810b17cc042820e93cf021c02e8020800725b443280029327126c4c945018cbe140432b496d90ca279a209c5b516e90b0e13382c305150f3e20983ce9297252c4b680809297014c4a54afb8a6a373c7b44a5f99320a6464d4a5d912e02360468354949b19b436e46438c86193c4bb4a39871a21fa4f6cbe7018231124f0c6450dfd0ace4f689e1056527b621e8a7493c329d4588898113f1272644b8bc4827704ec0dc49c390063dca4c5c6a70b3a185a40cc8191f2d23d606e8020917722ec11a821b1a7922ee6b2821f1a591fee10b816703451fc62cf87228e9b196432d85e70e311cce2cc86588e2317042bf46b59832087469646218e32223a22ac58708a915e64f5865688e32f2c23844bb82b615e44e342c5858a1d320dbc01f036e0d8a18dc527034e388418d8578801f003c29c8714885f27e41508a1e85ab134c342828f052617ac07e41b786621a1a007ca750a422f3c16a800f12121fc40db400f8976250c00f8363001e10ba25dc1b51d4228e425d8943099601bc0da8e3922d2007c1b1898b02160adc06f80a3014204d439987fb0d6a19c41698a1d14f2420a16aca75036a14845e7818705aa154424f84d70c4229f44f68a39140629741e2902b1b7d188653a82d50f4a242216aca750976001c3108909149a06d407b82d50146380a16ac521036a05fc288817b09b6154c16a884b0299188653a84bb000e1884526844d1471188653a84bb140606d4310844314be22ec4e486bb863236fa310c00714ea06d42908a4f1176270c748906700761e2402444bb979e29f2257cc1911ea08d484f8c28885f0c9434343058c720952170cafd126105f617087050e221ffc0d880f715f63e240a481190aa605f40b08e912152261427e80330c2a1e24182883b03fe09fc39b417d8aa606c457d811905c20524813803310fe3c0417081b102922bec08c90270066045443d84b3095e38dc4cc8f8909c2061c43f884b004210bc0be84fb0a2a021c35d81ff0e6e44340f88fb504fe1174390830b2056278412b8a7514d6188430d84ba8fff250c3ff87f192861fc4476871e930b028c4c245c5805e17125edcac70d91086615e821b04322be25ecc235186d11960b0815d08c92f5e01d81710ee63c725eac73d01c92f3611a8be891a708cc10d8bfa919f234c4674bc397862dc6119821b16e12f0e119821b17fa04bc5ed4baf9aba1abc6bf4b5d8436) (ReplayFast.packedGroup 6 0x242235acfdb0cf1163617683f1007a070c234849b05fe022c6aa802088ab0a0c02082ed089a113c0e1850709f21154201817301420bfc2c681ff03e617ac383867904920d2233cc71f0b8f2dac11a8b5e8b1b126c28384f908aa100c0e180a11aaa1f9224bc2f30579115617683f1089e0bcc40d43d3955a2a9c54f8a9715522a442c686af11a10bce10e821b15410bb6252849b076607fc1d84147907a26c2015c147005617ec04186170b3e164c2cd82ed069206c41798fcb1ea10bce2fd86170b3e166c2c982930d1e071c1058009042200d401042ed863e115212fc1e10c71051e0a382f321360bcc0a383470795051e781802b85e640c4015828505e640c42cf88ad05e640c4015828904fe051c469825f0c2a073c33b859f04461ad417688830a4a0c840418689122a1aac2f388c30b56161c2e387d90faa2f0c3b381f10cf22172176c61505e640c401582891c4609fc0a388d302f606d44d290a9111e0d1438782d70f360b9c46791031785097e1198147828e0bcc5ff8d3b0c2a194c0658808828f0bcc818802b0512388c13f817b036a2694854821d1262086c5ee8a4101a6223c40883450d6a185416b879b0e1e193c14b82ed119e230c12f812f0b56383c5b9876903e2438c42e402b8c2a0bcc81889510fce051c4b0888f0056194c3278645043a08cc4048d3307a634da1b9c21d06e5051e1798049111e125c1799031050619dc13e8931112a0d14327864505ae230c35a8297028d125e179817b10c20bcc44a903112a21f9c4d68a4502f6027c0da89a52152388c33b86150e1622ac47c893914ca365424b87c314e237bc7a389d306321e6a47cc6af111e193c46148ab91f222ac02888fc92c308741198d2e92970b9c469493191a630420a3c6af0b0a051c15d485d90ba2fda48ac21b18051ad635a8c0a9187301c10d8c1e90c30d1c447485d84362fe235ac21b18450b5e16b86b4908f2c145838512907b08b45494455851a0bc47a843d387a61152404c9cb1a61188e3118b47168a1a9a373cb2904362d5a278c22d10790bce16982f30c290d0e25384ad10b50bce1a182f31e06217c55242f38dce19141a18049068a0bcc01e84f08dcf1b9c7f0872c8dcf0d0c50e837d0dce00f4856887f1bba1fbe0bb85f70bf21fbc5af8b630d4d1fbe59887af893a07e2373c343052605cc3d74623893a1a9c10d8b20893b086c15e43438b36020c30a834302e63bd438783508687166c30b85f50bee17ec1a18d2508c6149424e817d007a188c0bf85051e39188e1a284f19e72096224ec59b0c2e0d0c69284630bee17e42fd8ddd223e07e21a1c5f70bf218543878343093a07e4311449d893a12b437343438936129c37342d78466086c600417d86860b5c0be883b0ca640c417989d907ee15c432782210e12204427890f9068a05cc17e80a101462c0c1368021093e128433dc1eb0b8113c681889d907ee0fe42b8856d0ad6086443786dd0ee62f5c241816f0146229424f84a10b82017402b8846868720ec0be870f05e6166c10c903110de1a2433d866907f22f5c169900885af20ec0be82f3043221bc16b859b0686130e30b85250d4d0d0e081834285af20ec0be82f3043240c443784ff0a222f5c16b83438b36182c1c682d305150b5e818816f009105f6818883b05e618541fb8eff0bee221c3f78811043221bc5eb817d05ae221456a905d09061c546d584a10dfe0d0c27842d790760bcc8188eff0bee086443787ef17ae18542cd885b05ae05bc0518349063e130a0bed0310c2a0fdc3f7896102fa2212179c2d3107640c440487ef043221bc42e834905262f5c28886ed10b63d2c179828c90bb0b4c88b903090b71fbc57948098e120864818886f10760b4c5528293051a05e40b88bd70d4e0bcc526480783be09523f7c3f90c291dfe05180a10041154e2a9868c88671c84784843282370a6c3bf811a8fc300bc22a4785986e1abc61d474b87822bfa3a3c527138e419c0af8ed88e8b05840ae8bb28e67010401e817a8e0f12a4252846914a91a7e24f84a300c11a5e0b0869f0a251a3629389850d191a46343801e8d1b21fc0c0467b81062e8a33bcbfd04363052316c019001a0292296c3f91d2114ae019803b0291147e0b984e28a373afc3a5873289db025482d883a89d7014c42d44bf82fe3e9c0c044b98e063da212eca1d14a10446088825c89331b5457d4491943a2f6a244c1c7161106be2b881ae88af19b45184451838a279a209c1c708250e8616d8b26871b0724335857e86e300f41fb80a4865f099440341e9838a07a2194c6b90d2d097612e84ed09d62c8a12ec52d0d26126458c41ad8ad2070c2bb8617107504d619481348323232449841358a4206a46ec8a2502b606a409a8f49142504d61b180990922035c25f813513e628a44fe87ef08ae146c1af8a0904ba238a09ac49113e61a341b18099003e037c24880d712da27f4439851b09120d7c343830b065d035e4f2867b01ae06440d688e306e23a9425c845113ca19ec06b81911d4227cc0378619003e273c1b1803b1452289434681351ce225aa09aca1308be21cc51280df056e042c09a874501e23a145c18a0886e306a406b42ff857a086c10f8b4e859300f401b8836835f15b42b08a0a832306bc40440d78322114431a89150f4a0b2422883c50c5a147c06b8ebf07fa)) (q (ReplayFast.packedGroup 6 0x5f42f1c5110a0a142c27f82f910a509e613c8e9102fe07342b984648a83366c2a08335096a261a299cb590a65153e36b85e48a6720ec271853305e22a922a1c48714ed14ce41d84e3011608a41138df5039a17942b98f51063e07e41a444b78a6612da28fc4a508ce1c42276c9d113ed139e5888a7489cb29bc27384e4888f09e47c643cf879e30f411a8c26879f08dc1198d8886830a9c86b42d982ce0cc413284890605003e114883b044e138c0bb801f144206d40d3831914ea003c0e982d306961a5c1ef83c5126e1ad200fc08b1bea17940fc400f803e138c41d878915e2152c06686b505b200fc007904b1566082c121824505a61bf450f89f9119a24aa00fc4e310762bc42a580cd0d6a0b640078789007e1acc35186e50962153436186cb04f6007a007c4e310762bc42a582d90bd6138c41d8af10a960b6411482270116175c2f181d903f237d41e784ed08aa111c217883b044e138c0fc860501160b4c3e4800e85b305cc0b7845d0ce638d40378908841f150c118823519fd007e41d86d1049609241a082290a3e089c271816f02ee14ac14882db12361c5c16c81f91bea1fd40dc820f003e14e414882db12362a0c444420f8d6a153c10784d70d211b46114851f1076138c04582270da205bc0bb852b0f221434169873705220b6416d81b90e2e1e042a787d3014a135c4a0479182de0c044f646d185a6138c68182290a3e20ec045822702de05dc295873705220b6416d82c103720d9c486854904261e040528799089a42544df883311de190412d81f512121b442a547818a72138c05188888e6f06a438d8723806208d4459470394f22a8a2a1cd85045a344a295c95d0ff9136e25085428357024404381aa811b166c44b85351dfe214c199808c850f166c3968811139106ce029805704a6384412d4149933603dc0d984db0a4214c40bd817f226a3e240a4852b050d1bde0e181c710751b5641685128a3b06cc36a88ed01ae147236ac1b30a4203dc7158e0305ba1fe41d385110a56212a28ec5211c56147470146b5972608d41168d0c8d2327bc50246798142271a33ac5271701191e401896f004103d64c2868d01ea05ea2e6c961122916b629085be8b1b0ccc6cc456793ea02bc49144d98d3a136436540ad94ce02b449d44bf897e3a44293878b20c912fe0b0827d02f244b417e801d097d155648c8a288a77245c0568994897305dc4d944af925e28940288a1a89332a04028894888eb251c4ce4455838e084c4e4414382860a4a11dc33302c21b6c4e440c58476343c62880c5173d0f4e6be8c65018a2f021d9c3eb0b990ea60e4889a862b3d9425a8736861b08e455742f38f9a1e42013cd7f004e35ba176c9df13320c344a141898a420bcc17681890cfa1a0c5394189862a062441d84e301161c0c34c83a90bca12e20c4c70309b20bcc34c8189050a1b2a0c4c2f30b461c0c17683b303120c5433e898d0a6a15ac36a849914da143c20981f90ea10ece18a82f30e06119c45e83b30b2a104c17f43b385e61c0c34c84d90d960a1438188bd062a20ec284824b0aa90c5638184d90d3242942d68566828f051c11989b085e70b6c75342ed838e070c26c85ad0e060bb46dc8a5903560bcc33a42ed93aa071c0e185ad0e061364290818905da425452c81ab05e705cc16d83a685db1c0c26c8ac30d3222344118817142e21f215ec69106c50ac60298020850f1f7443f421580e60082092c125050e085423190a7050a0a2415e827f0bd21c2c11a82ec850f049410a804508c61f9c0e18289050d049609281fd042a011409284630fce070c1418286824b0494158812508c6085428584f904fa11d417942bd842a0af42eb878085e711a409282f304ce085402284a709521fac17f887b0a76092479242f3824a085418a846908ce09d42d284a70eee17a415e82f108263e5c510800f801e0d2a15ec463057a0bfc15282f2862b0494158c27d042a011423187e703860a1e285846909f2126c0c1801b07d60c54010425792d60adc4714125842a011423187e7038611a4253849b04ae0bfc14382ed046a2cdc5998aa107d6022c0108125062a17a40f9899905322c2a12bc215094e1ddc23187e70b4a1294254849b054a0fa417982bd0f02175c1dc81f1056217041d982570e450ece59b8233153d095e322882504ad0bb610a804508c61f9c0e18469094e126c59c8b3505fe0a1c55583eb0116008409283150bd207cc4108b0c84af2ab454e8aa9152e0a64357899c842b129c24d825705060a2410a84a507620edc32382f3057a0104176846903a235540f8801707a60a1c2c68780850f08cc40742158c8e0bcc15e825704fa0a24141804105da070c23384a5094e12a424d81ff0b32104c1d984550eee07cc14385e9117e0bcc15e850b0a12129c27c84bf0d6a19e41b1854d0dee12bc10a8706895f0bcc15e850b0a120924733890d095e08cc59e46b58a1613e425f850708d206d422c880314a5191e12b82ed02e61e2c024458d8c8e170222ac651213d095e40f858d0386129424d825707662d1440680c71571095e22a803d05da0bfc79c859f0c8e2ae4061825703e22a122c6c81f093a11563c582ed8a1613e422a818305da113422781c30a12119c253803d07e216340ff859903fa07cc2f582ff0116104c38382490dfe1ad2385c993100a) (ReplayFast.packedGroup 6 0x15c0239053097a07fc0178cc9196e324c6208cc719962d6c20488390d561abc66286df199a0fac19f827f1cca120c344402f8066022c5788527001205fc0b081cd0e5a00040a58e110bde15cc0e388a500ae011c00a82a3097e00bc14a8299138209d44ba8cb2805f2bc4019808b038e002445280570a4e05fc0b0872d097e073425e8e1103fe17bc0aa8053008e0f4419c865907d607543b287690eda1e0c3dc878f0f2606f411a82bb05722ba45768cd718d6311c66f8ce30d5a13341a98587005e04b42d785c90f6218743db8369072a102c367846d09e912fe11a8c9686732bc4019808b038e0024452852702fe05843968001029601dc708850505a2016402a890913320ce425f845b139a1c7441a86c6897f149c0bf81610e5a14142859053038e00cc452800111ce1b1c2a387dd0d1624ac4d5914f14450a8e11a8cbc829700cc0458af10a4e05fc0b081c703662292004c00100120a8c89984bd03fe000400482a302e22bc425f827d03b6035c293808b047a14ac1ef814a897f2bc400081db0a4e022c125823d1bea0f7c199882a8547022c0b88af10a4e071c2fd83e50e5a0bdc125857d0546016421281ff0b3e41840a88a46884b2b3c5d38acd045a2b6a151c1c70fc9002604581c70fca014c02c805701162bc40d9825b04260a8c25f83e507e21914212856f110e00247e68640897f12f4151c08b00a606cc02b825b04260a8c322800485470a240458af1038e014c0d9805704b607ec0ff80770426000489981db0b96035c1518e0503a209f425f8b0f0a8e124438b45cb811606cc57880330a4e014c02b825b00ee05c400085bb0b963dcc1798cdb046a33122e5c0010e3609f480d45bb811626cc326854f0e35154e03985528a7b174438a4533947e37d2296c23316ed148e55d8235157d12065468235150911965b4823516910dce5b3823516810d2610d8ba885bf086c638427984f22d8442c8bae854718641f582de84f301ec11a821b1a9109a6389861081d30dcc46140ab83be09a2000c46500020a8c07484bd0f16119400082a301d2022c293817f1d22085c2b98279097a00f42b182d3051e02ac0e388a503be082435e8dbf04921a7c3448b0307d6213a151c46502e205e405580010116071c3f286bb1bea3b642f284bd03b60a0c2898349049244a20edcaeb046a2b6a055c00108ca02ac0ed84bc81d31cb4296802a8157000423282d303b607fc019808b06921f242b985ef0c0618040f882a3046a337c5778ce315d6325c0de8249188e432402784090f6202ac3b28cdb0f120fac5418cd704f205c41a98cb101d231aa151c08b06921f240f881ff03b6180401985ef1992331c65b8ccb1926160c0de824918822344864804f08121ec405586af0eca3314666878907d60a2413f8cc318d232ac1a980e9805e03a20edc85f1b7d000623288a10056036c1fb83f1000214f46428cc51956330c1698cb70f7a2e240ff81f1198e324c2c383990b5e0a6415185c88003228401583d108ca0fc41fb80db13220b4c10d8ca3194200040668b86800307fc0f88ca51922161c1cc85af14be17243ea87d70ece1e4c00081da88cb11cc1c6874700550e361c68cc904662fa21c6c38d047e2f321c6c23717c90d0e43f86790fc909c645580a91275079e3f38ea11c09036e04e81e701b60724101808902de0b4c1a48161007a00842f1831f03be09d42b2864f0c8a09a6881820883db193c3228fc30fa1079e04e802b04fe09f40f38481013a00ac13e820305a6079c13483f9007a167c009817f068a06d40f641e7813a080c01583e507f20b4c13e827f0b3e05fc1a281b5034e079c1a182710ae617d42fb85fb0b961bfc3f9843904ea1c5427780150d92432c4794271813a00140f3c09d04fa00ac10183f902fe0d14050803d0b3e072432786450c16079c1c684ad095641843e8826f04e21cb4182845104b1079e30584a708d2119c28f802103ce1f421c6c09d04fa00ac10183f902fe0d141f281c90d6607e433681af0fa108ae0228969120e381403b85eb15ad080e04e8203008a00ac1f9827d04ee167c0e4817b003621b42df818311060d1476c80db03da09d42b28645100d07b613581ed1c26182c34e86a50e29080e04e827d0056149c0bd801b0b7e058c0c183451db2194c06d87f10aca1b8413a409d813a05f481884e30bf6178c015859b1dfe0e3438788330a46204a0bec09d02fa08ac0b782030056166c1f285fb0e5a18441c682fb09ee1c3c3408832840708ac0bb81b1034e0d1c1a2816f02fa022c04e866b044e08a400f82fb0406028c277826d0f0e1194859805704b600242ca841288cb080c0518227045605f4114801f068a0bec1368787068e3f12101c2290456089c0be801f04260d1c04e8af108ca16541c685bb040511961158229044e05f400f834722b909e606d82f908ca240413a422b813a05f425e866b0056166c1fc85e310be05fc7148ef4813b05f4299802b04f20bec2f284570cda006c375809d045509e629985e30056149c13c818301b2181213cc5330056149c396826f0d8609e434846c3868e445a302c4f70a66178c2fd802b0a4e051c4e381831c32214c1a280ff0f0e19cc29985e30056271c1a3860500111ace39682fb0ee51a461a482f1063e3d42302c5330056149c302467398623932302c533127a))) (q (q (ReplayFast.packedGroup 6 0x14c00b85ab051231ec13f8d511db6260c14c90b30eca1db412484071bfa1e3c6b287e90ab607041888912804b16ac00481cb169a2d44864804f0eca1da43b68dfd0f721e3c2c28d87051231ec13f8d510532034c0e082630ab2157433188d121b21ec430e86b107020bbc01287b50ee203041204025825a044a004cb53169e0024014883b09c606ac6648025177a1bdc158803302e62bc40b78177003e12e417d8edb226e42cc22084ea804b036468f800909c600a467e80250071039e0fc82fb003d03660048081848a20ea03ac42d229100e686687650eba01d4016c3eb007e3ce2014c081177a00a40cd800901022ef4014861b09c620ec1008cfd1afe162437b82b1006606ac0298b4f16a60de47998393014a21fc1e889810a4e06141248365216635bc3438edb05f61cea014c00901022ef46ae805319fa2d3c5a9802918f600b441d809101b2039c2c781bb1b0e16042c88d6f075e429c01c8f3508f611dc00b81150b6e0534271816f13d1039e00482451a3e33f43ad87670319036641d8cfd005231ec016800901022ef40298d771afe16242d587530ebe1d84149873f0f7217241c983991ade00e42d0837b1e6a005c235812901a2039a014cd5d03ae1d6c41d8081177a00d40048053048a005c68f80d101b2354414c86610eca00a46fe90f683af00246ae8cfd0ece20ec1228d1f031b075c366402980a633f40dd8029184205cc0b58794810303346bb400998c600240618bbc80eb2c7c6b74057825e31ec0b98cc88013138c30d87570102015c03a80331076022c5a78b53014a0fbc1ef825b1b1208f40b7800880eb33f404080571a3e1d5c2718c6300ea0ddc0fb40818eae080c2718033107606346bf826904320202134c44f15e1086637b803319fa20ec045802101a204a444c8c7b005a1d4c016878c8407318c10180c71aed080e27180330406015c0fa8d5d1076022c37b8b4f16a6029443f85270486077454181851aca266417d82971aa1080e271883b18c633f468f83b303ef1dd46b741ed87262b420f5c9c9042d066e0fa8d1e831b19546c441439e06035c80641339d6e2f1a08ec18d212502b6056834b0506290c1a640ad80560bf42fd9139011a00041a3828d0b3e40340f2826914ba1ecc3298173063605840d8851b015a130429d811d03a63674243842b1161047649f8a77120a04cc53d408d8b360a240a1822320622a540a385fb1dfe185c046819b023a0a0453181eb05ea1ecc41988771c1907ae1448143011a047484d820300020d1474a411d833602341448143206217ec2cd8617028e2a5411185270bf63bfc2cd811d053e0c9c1aa419b8512050c81885fb1dfe166c30b808d08fe11f484d86530406298c1fe411d8bf63bfc2cd8853053e224c3808832811b0a240a190310bf6166c30b85271dfe426c0a38a950446023438086b9053e084433e87d1023a1f92046c5fb0b36185c2938eff01ae3bd438c866901190636116823317e1050e0c682890286185477f886f04320f942fb8ba6831b06341448143131d0636144814310de08640f5819b031907ae2fb85f9174d06361448143043221bc327859b0c2e0f940c68ba70cd23bd20c6c6c1174e19a40c6857e8337194c01d857113b207ac1948173033507ae2b6859b1de9050e0e385fb0b36082c30b83f107ca0fe40a182870c9e0fdc06b81cd00760a240b8817312fa000438c83290d7e066c52384ab05520ec4179419b8ada04741a14143828615b43178af71de9050e0b9808b05120764212411d83d607b2062c4a70a3d00562138423083a127c0b78550801b138c1a9840b08da138c1d2800d1076089c11480c50e320584045854f0e7618cc22a85dd0b4d003641d84e3011611b406283a508161c642a78229044e1bdc00f8df50c6e2e9c14888a3002a0034452862c818b138c41d8229044e03143938394818b138c41d808b0452089c37b811d0336031422b803315e2149c0a181b310fe06120a1c83b09c62bc4019808b0452089c37b83a508da05841098a830cb609343fd84bd02e6050c0dc411d89c620ec0458229044e11b4124824b0cb604740b082f705e22a0c148803b0149047604585e5003e37d42418ba705260d0408e82a6818b138c41d8229044e066c06283948337138c19f8290818b138c19f822902c220ec17d84e3044e0da427d829302fe066c25c865b049a0f4c06288b2833713ec17d81610116028c36a8501033618d420a81f704b50da641d82fb09c608a4113836889070a4427b8ba6874b0e9406b846d13f90e96236840b0a7204d406b851d11c224bc1d28a2488db138c41d808b08da089c11484bf0f12149c241817102e639640c244bf8076120e169829288db0d1c88b8000868f0d1c000440b89c60cfc204c2db05250a9e15382f111450e5600f84bc86d307e425e435382ee12f219fc17309790ce62f385eb05aa3814197c46f14d50ac6019808705610aee2b485770c1e1bda15cc4a11f290a8e63a8c6d18f225fc63d429f842e365c6fa8a8a84eb035c316420b8b3638020eac20903c2082c0e88877065d06f614f857e835b08cc61c4153846630ba0a5c1c7035900be471892f12d6286c0a98a2880132bc4293800902fe0584396802f03f612f2017c03301162bc4293800902fe0584000814b039a17bc2b985631c221cb40e388a500a6) (ReplayFast.packedGroup 6 0x2a3c0618ac0842b022c70889b883d307a41a383ce83d30f3c00081a70ea207a40a68df509c61bdc07681d1039e0854127826314661fa40ee871504fe09f41e085ff1106004c0d982090caa17a43f68e050481098e076902709c60f3c3a8800103d2069c127895904c61c24134c90913320adc53e426392b212644b98475061e0adc46b425192ae0144488424f829a1c3c382824f0fd20b2c0ee827d04a108561e78001034e1d440f4814d09c605d410a870f0e0a093c16581dd04a30ce43a5424f9332247453f4215879e00040ba84e303a2073c19085250a4e13f40d3814d204e03b4120824f0d12199c1288709042a1bfa128c5150a4a130429f87c31c5e12644b984752046247a127c3cf0002069c3a881e908de291453487092051090627181cf03a21d4437b83bd14661fa40ee871504fe09ac465846f1da2291400b8053087a082432a8200847f073c0e883210fce040c44142198e42080210ac4e303a2073c3a88df50dee18041268e11041a10b410a85270806006c1ae80df0512040c77b837b04e22b1c3bb421588b2117431f863d0e2a15fc563867d0eed083610087ed08650806100820d046e3072106c23f0ef508060048233186505f60008173068e05f414541f780020d420f4c14d039608cc10140ed94ea07a484b80ed03ee195c12583be83ef179c53b40ed840207a40fb909705a60d440d883bf1bea092c121865703fe00c44828995056e256401e808b02de05dc07682351675063610d818c83d30004384870f0362069c0f44203983208d4614420189ee080c00082011075080e16984f710760d44100c4e30452007a0fbc31f1c721de415f87b3072e07a64ed87a114f5072e0e5800883af00f404581e911d20aac47d84a701cd072e59f8b3d046e007c60c41c1846e307a0ddc237182106ae4e28c26834300142fb87f1029a1c1437f84db1109066e3f488fe831b08d469541658306220c28780770bbd05361a280008293059c1988302828b0f2474641318142028c170409782be025a096d045038a11440b240d9931e17ec06c838a823f426c4c785fb038e022c06c811f048a077c30b859b0fca0a4c0fa8613045a2e7c0618c50823f17ec57881a10c2d036684d898f0e5a0f9489183f90c1a182c0e383f101b1044e2f186b281b341b406c40ed838e08f4124870681b3058452340d383f6223c1a585fb204e26dc3e440c7818e034c1cd821b1755034e10d8d42818f086c6a2400b8c16149c16982170696006c121810304121944005408591261c6203ac6891dea2c0a02bc6f70dda15e2027c08b0a9e00a629a88790dfd009e7f68214804b226489b4009804e013c63180c3177a00246c2805703fe35fc0148d890c9a00940f88d1f21921db43dc807508ba27e41c982a10aad01d602b804f18c6030c5de80250012361401380291b1219340f88d1f03fe35fc0608c2107a20fac6b7858711a20d943558393103a1c7202bc04f18c6030461080c3177a00cc66480291b12009c01280091b0a2d3c5a9883b01160294293816f0b75013e0048d85049a00246c28029004e362432690410836029c0128b4f16a61d4453a8a05091e24ac3ff815b12122a0c20786eb144500a603a8027804a1bdc0048d85169e2d4c6bb80cb018e03346108c63177a3324043803304a23594013851d02de05dc0d48f331b9e42cc26b824d0c7a107c21086350c7e20ec0ff83b10b4a291c5c24027801236146bb80c718c603345de8251004e07ec126883a804f35746bb8cc9019630840b98d89018e318c37b80cd177a0ac40298025001236145a78b531aca009c3248d7f0c6a432c1798edb049a093c1c9883b1a3e0a6c2d787410eda1ee42ab827f04f1009e273841f03f21bac38d40258dee00246c28025049a20ec3a880871992069c0b78173004e36246bb8347068a03346ae8d65177a07c415890b31a3e18d414d811f1331009e0048d850836021c06981a71b1242cc3268347177a242402b8d5c804b034c0048d85169e2d4c63180c3018e03045de8cc91aee308401981b5034e05bc25c8d890c9a1bac1a2890914ea35944a18a7f062602a44cc8af10f8100260128d770012186c06580c7019a0b246108c63177a3324043838300a607fc01c865905661e940d489891e65009600480271a3e07cc6bf8025177a030c63180c918420e0c01683d11ade0e442c3839d0c11009e0128bbd019230840618c630012332486687650e7a1e4c1c1802d02e60f446b78c7b004e386c0fe8d871aba09fc0988d50804b002401481ff1afe16ac0278c6303e2347c86887650eda1dbc3dc8cc91b120d1c1a28d5d004a16141068085109a361a069c1b100023622027c61b001200a40ff8d7f006e00e46108d89000206c40f88f331a3e0e4c1d68d6f013e161c1b24039806e070c0438383007226048598325034e15d201ccf330362154a014c009038600a43a88039056200dc0698f33022a186c0fd804f010e014c5a78b53070621fc0a480ed07de1a344d98d8921b6051485984b704aa1114379871a81a700240ff8d7f009e347c01c80290ea20e4c1d68d6f0b0e0d941e88382809f07c40044039805200247af81f11a3d00a6106800903fe35fc2d581fb03e2357468f802518c600a46c385850faa1d9c87186cc8053002401b820d03fe35fc0fd8d5d03e2347c0128c630122)) (q (ReplayFast.packedGroup 6 0x2c0cdc2910d820a2a0b2c0010dae1c64002414d85b63db20a0c22119de0e7c27889348107020c2cd84c3174504fe27181cd107504e61c7867a822b149c0c140ef82b6068a076c87f11e9036e00084ed087a0d3a069c69916f502ae08a80ef029d02a605490310416138a054c00104460a2414281cf015202ac3a887f10e3e1af40f440ab8a4e000405480ab039e0a142d182230e3e1c6c80686b90d7a28ac4c38df50df2100c200824306f60eb410440bb8412077c43f40a98b4602a444740ab80021a1438f888f201a0f3a054ce01079d027627e85110301002e046828c800b047c3914001800a002c04e8001068e02a2005c2d3001606d40fb400b9fc2002a054c28b051a05cc04684e280a31b14365869b113900e61ee8df50ea100160028319001605346ef4005a12e000400281b500150016002803d0386074401c8789070602a43cd403982c21b6c00081b5034e07440288005068e070c05080d304fe383436c8877015607840ea80390c7a02ea01cc03904b502ee85980ba81a700140b086db000205cc0da81a703a201441a381c3051e09bc136857f015607840ea82b10177096c3178a7503a6250a056c2350f5902ae4c6853c815321dc02ec1e104a5014636b879b202a084c0e181d104de29cc4e44005800a3ef402890150015001600081b5068e070c005805d0152074417e8e95147e180c05587b3158e0014711828904ba1ddc4b48403055a0862055c00b00ba3a5405582890b7d02ae0e8800b038602a443b87150ba216a402e85030a123a540f282e5015600041a3828f01763a5c056895903c2034c00482330f0a150a069c235046e06ec612820317f242846ff90e28177050409f81390b7902ae0d380008153002c706805d80a2002c13b8fe080a309fc13b827d0016099c0a680db0ea20be4028855f1d2e060c4d285270fce11bc522809f2052080a028c0510e2a017437780db0ea2093400580db0ea20be40a6827d0306149c27d916308b2083202ec0510e2a002c06d87510386084c0e889c880a309fc13b827d0016014406d875103a2017416a84d30426124202ec27d04fe014406d800b0ea20be40e781d10e1e060c190832e80a331cc005402b846608dc004401b89c620ec11482270729002e028805d0b3e00ac16981f7003602ac1a580a9111e034c700824b1492002a054c59f03861cb41f2816f02e6447c3f780050152267c3d740ab80360b4c0fb805d00a2036c055872d02e60a3c408849d03ee05cc0b7872d029a069c0158527017613bc12740bb8b3e140c2fb885b0e12267a055c0bb05a6014401586530c8a182c05580db029a006c02e80ed1db218e404881f1000503b6387814d03ee069c46982d705ce066c3f48251052e08cc33b40bb8156014406d814d00360b4c0fb81b100ba073c0e1802b0a4e1fc4002900d0e2a05f42fc82d7090a05b443f80bb01d902ae02880db029a006c16981f7034e06c402e81cf038600ac29387050e1240340be88d305ae057c0b6887f05ce233c0d98bc280370b4c0fb805d039e070c028802b0a4e006c018814d01b61c1438487f1000a403444385650bee17e4014817d02da21fc147813703420dac055401b803600c2069c1ff0b3e00ac44780d31c02092c4dd401b85a607dc02e81cf00a2167c0e1802b0a4e036c0b2801b051e3b6440882410d561c3c35e80050396149c1e883f707e205bc311821515e62b245aa8b410b8a2d2210acacb042a1b9a120c81100363b641e887151052182c329864f1b2e07a41fb83e503f22b2c3738b47042b2d2c3f08b4283d3149c0e5c0ab1105059616981f700ba0144015852702e605b40be870f02c905f6002900d0bee17e444084970a25059616981f702e6053402e805100561c5430586450ca620dc0f8830481db149c7108bc31296241403688a6817705940298996815314d41f883e50c16190c32e862b0dea277202ec05d206205f44c7405d80a200ac76c801b011a01741a380db05190176028872d213501460f480ed05a601740fb81a702de05dc05480bb003e1ff410a82270f162d8c4ef884507a2072c4cc8051123a251205dc08b1c2211a42318229024a00f43c586c710f6116c05d831c842b07a405482d303ee007c4228235220a072c5b6411b84b2002410f8c6e815307a4169805d023603b2028c1b11212014418880a914961c14527411b877e07dc0d3811b1285075e10f8d28823707dc0d88051029a22ec0d389df0622046c41d803d01523ce43e082ec8237242c382890e80bb0b4c0f480ed042a00040a6817d0e121c3c0d881a702e6075c45d805d031a090412c812f0236098e11a834884b308d416f4241915e0144458411b83e2095412986352181017600481e905a60854000817d034e075c0b9821f1a5231bc0a6805d04b2094c32681f104e501760a688bb0706017431a844504aa07cc32c405d810e432c8598241008e01745d286491a2e04bc08d8d32849f0964120c8c12195075e0f4821502fa00f4000817302ee05bc387814d05a637d40e6808b0bca38443c581d70ae61fcc51b824f17da04dc21c824101cd093e000817702de37d404585e50d8e1a04120d105039705340008b650395085616981e906960d440b7817702e60efc6fa81cd011617947088249063e15cc3f986570cb60ecc5818215026e3d8421c80e703fe) (ReplayFast.packedGroup 6 0x77c287815d1c22191c0ad85110a1613fc104828300be05ea16acbbf1ae20e746c042c1974234641ce8d1c80bf082416d82c11c221bdc78e831b00be0b5425082ef16de0ee218dc69f05de2dbc1b742d591ee261c17784d7146e0b52160c2c122a10c661da893503650c4e2e8857e83cf18640f3431182020c5c1ea407780ee06ca0eac2db0bce0752187c2db13410ace1c281b28267135c0d9401985f20aca00ac3cd0032005441d4001800204ca186c0010b750c16000855482570004095402f800200ba17cc0010a390bce0008566858f000416342f1800212ba177c001140d0bb6000874c85c3000440c42df800210ba16bc0010c410ace00082b28277000409d42d580022eea169c001118d0b4600088e0859700045c241978002065a164c00116590afe0008366833b00040ce410d8002043215cc001178d0ade0008872855b000443a42ab800221c2154c00110d10a9e00088668543000443541b9800206e214fc00112d50a6e00089fe852f00044fa428f8002248a146c00113f50a1e000895e850300044fb42798002280213ac001140909c600088da84db000446e426b8002258a12fc00114210976000871e84af000450442518002288211cc001143508960008a12843300044fe41ef800223620f5c00111c5079600088de835f000445b4199800223920a8c0010e31051e00087168283000438d40fd800228a207dc001125503a60008926817700044974093800222a2044c001143d02160008a0e80ff00045114057800226ba022c00112c9006600c844b002a42ba00cc3cd0c6a23cc06b8015079a0e0c3a8401588960054327859301ae185c78d849f0ba50056805801500ae005406b844b0032374485681b30bf640c40748e0b126a2dc41ce85cc802b191400c8dd10896035c19583cd028242b42fc85f70a42005200cc07f008a1914225803301ae006479c8ea2808b01fc022844b0ad209d415888b9003101fe03f900b0a8a015c111844b01ae14c42cf80370286185c24b8f1b14721a9a03fc07f0b3e015a03fc44b01ae185c78d849f1dc5015e1e69030808b112c3e980d71d7a006606b87a51e1d002e00584ff0a161414288804507ee006403f903080330114305859d07d2015c00c85e712d2079456382590c8a1a1444e8e05070e1d8c0f885c08033000402283f70032002c28885050a1613fc06b862100ff058442940458002006400580d700c2254c271844f0b4a01141bd84850e320f3a030c001001602241f5801901ae05840b788a11c221d3200cc01900af1bdc1fb82228033002c00c860b0c4a28dc02b84e3007e0fac35a800101ae0bcc0ae89c280af000400c86250c16002c288850f0c0e024c5708a37008a38140ae815b10fe0b44503811901f5006600c860d0b4a168400640198016015c00c888f07ee0efa00cc6330002002c02b801907ee20ec04483eb007e1c0444b85110a1e13fc32c8a370dfe07fc0f985d11c0a15fc33f8ebb107e39fc07e8021093e128c03084230332281a02bc0930c6607aa00cc8970016035c3a890310c8619140228019017640c400080450a0a142c27f887f00ee01cc3ee897b08f2381200cc3e9001613fc14181fb03de09dc1428e550fa228541298e4f1c09002e00080d70432015c2ce860b07e601fc3228223001605440a380850e321bb400c81ae828f25a4112825880331b5c37686e9060e18e2005c0d700ae1674305807f0432088c0a390310032059417d800a8033000432786451db23f2c00c89210016021438c81e10dda18e2005c2db001501fe02b823900fe0546000824102a2386203fc0570472086403f423980ae047c02b83f30b3a0fa410c82391c0a43142f481c30c161f2c32e82510002197406b8621049a06ac119875484a728543b142398432040c71142258512060a02bc001044a08e422780d704320f9c120815107b6144c02b83ce84a31bd41aa40579c0a16943268751090a00040e180850e32180c02b86d704bd08e611c8219079d08e600082190e6208940a88241008a16940e180d70a4e060c3f6814501e2040c13e828305121f9458983c707b201dc2f482b911d619bc38c862b0cf615fa112c21909c501fe03f8ab1160e08e45b1407f87c201fa0a3ca9509c6051c70c407f80fe0fcc70c8847061a2d7a06cc64f01b1086610c83f707d60fd406b822503861694128825304ae21dc44980010a0614243a68dcf1b2e096438c83be84b3179c16d849084af18bc2e883eb07ee1962129c0010116153c0ec862f0e99094611285a503860864128808b0bca076436c85d103c2231450a4251844a25a42d281c304320fdc06b82510002174404283be84a3000411289690b4a070c10c83f707d6035c32f86590c5e0212127c0011449089610c83f707d600342d0800d0cd2035c37b883b011617940ec8165118a173c32c421987ee0f8c1f5803f07ea1fcc10c84a508d2118c1208225038e022c00680211f0601dc831424188c60494702421987c60fd4289821580020542106c6690d4105060a0820b876a06ca101c0010e3e223c1e7900d213507de2b481c3075107a66708cdd073233620f2c2db00a1074e1e28f930365072e71588b51faa01cc43f41bb9c623bc20dac21f001106ce00089f28363000438f8030834f000412b4109821210dc8248faa834300cc01b84e28017)))) (q (q (q (ReplayFast.packedGroup 6 0x166402d820d0bfa03ac69b807b219a09fc3b28bd51a450186028804b007a006437b808b07661e2c29383df00be084c0b082f51366153c36c82fb00c207f42cc898d03b217440688147217a04dc0b98cce80c30124028404b80320024028854b10760ecc11880c3009212f4626824d041e17c41228ce9009620e436f87230caa15340a0401980ce0064066854a8033019c0308009042a006406681c080c303345c4401980c201441398383049a05bc1228527024a019c37b805f0426006418c825306d9006606681fd0bd217ac5d887f7003209a2033c06107260144139800917721ad4662821f02e634c463b824d1af2091468d804b219a1dac3b687350f7201c44248d5b03fa35d2030c05104e600240d9821f00d22d1c5a28bb90d6a33146988067070605cc12683d118ee35e412282490be2346c86688390eca1b7c3c98d7d00c200746b587911c3623c2030c0611c0a12140a340698012087c0288273019a10d45428a870a9602045d28b89049a2efc12282490be22e845da85b30c3e1f7c394866121c60a745d88bad03fa039c1f1831880b700240e0811b025e075a028c05b0b16016c04280690112032c1f680510192209c05790310b3e11cc44080a904461fc40a081b102fa221c2b288930d3228d40478193032e05b40ce88ef083204ec4488744815f17ec048824d042e092405740c98a9a03245f24089904e032c3a88105071a153407681410492032c082838d0a9a209c3a8824d0122153c51a824501120972034c827019601a43a880fb071a0cb412680910a9a080c0a0854f049228d2076c75101da209a082c58b00b503ee41380690ea203b602d858b048a02260658655020901a60348614810b0324550406980b6032c329858a80b7032c5b98237045e08740048b95174a3c0c806805187d2194432980ec80930c6402d82a900d22a14543808507de0fc41ef80090a96087c01e8ba500be058410982f501a206dc17c844d1d6a03ec48481b304ea280c1d18b890092022415a854900a10346018830d015f0b840a0405f8116061400f805e810b1854040c0090a96087c3c58ba480b70c64040805b176e035c00a8453026a0df40d990cb0da62dfc26282f305920d7c057827880b70c640408a85150e2f0402d8653038a00242a5821f007a2e943c4808b07be091412186d301de05cc0b784b901ce06e42a7913702a23e3c01040818632030c018805b0ca60024118821f010a03441c1808081a3113c12282710365021662e8c6112f231341ce878b00d7113c0d940698062030c18c82a9009205c41f783f107be0024118806912f23134369852315723174630808b007a05cc00f80e7073a1a5c04281b280d30c64018804902e2028c12e831902e20fc40048a750552030c03481b308b601bc0358803121205cc4944069810e14a415382a1055210b422084dd0d4609d46aa837f07b2432c06881870e9e1ffc4cc8909021601a40328ef1098e1f0c3d18411081a17c427483c30f6a1cbc34986950fc618720b8c6e505bd012618c854d0da601ac0d9844d070641ec02440f397820014061838318c903b622782cf03650396375814080b70414079865300b620ec25e854d02e603941ef8227003608a40b881f881cb03cc02d81050ca612f42a6883b0012089c00d82290766084c0cc89f1036608c4076405b81e6016c06b854d08a606cc705806a80b70414079805b04120fac22781b300d72e24663839d1985016e079864d020a08241f5844f03660b54160844507be0fbc01e86530dee06d40358a85150e2e94045817301ce05bc295823d04b60afc1ad81b900b63d92035c0090be2019c037806b219a20e43b286df0e7a09c40b982a303ce2d2c5a480e701ca353a0f3c1e716b509c6699839d1a5d06d6079865303690826082803d01e6194c004878b0382087c0618f3918a9070610f8ba4820b03cc3298009041206cc11b8653001207041ce80c91836002c0824209801207042c18393041216bc2e487d50ece379c11bc23716e508265d080c917f1041627187e708620822079c31904e6032c01f8087040e0dc40e185a50cb209c470587e709a20ee456b84b30712057407980dd020a19ac462427180160c62065c9251772032c5b9422b850a13520f3c6ab02a107963298140833728d40a0419982e60254496817181ce066c0b241558c9e2052084c89702a103b62a58665073a33da05accc519860e6466340858bd61a8c825838901d901fe0bd87330116017c0bf85270149017e39986f709fe055428585050a1e14440af815b02ba058443f8e11042e191c2b588b500be01fc05a817b0c62079c78e800b04560dac484808504ea03ec53a8517021101fe03f80b582e20e3203fc05f03fa22d403f81b30bd2242467a8235050501fe0bd815f02c2085c2b1805f03fa1ccc45a85050dee15cc2b5850f02ba3844323815b0a22142c27f807f033233d478e890905a6024c13880d7016a07920ccc6f70e6613fc28585050a1e14440ad815d02c2057c7088647042e158c2b58573116a017c0fe807f0dbe0e4c0bd82351e3a1b4c1fd8249085a452c2f6845b0596358c4d4407f872605ec0cc823500fd0a0e65b8c69025e2e2203fcf1d0da60fec124914b0bda28d403f4199872633d448481990bb20bba0efc1890331017e0af873302c222d428286f710fe) (ReplayFast.packedGroup 6 0x4e617482e71a4d04ce0e481c72272015c3be882e82270c2457e40f580c6082a05fc33300ad005600a8250816b16940b2409185e2069419d8090815b00cc13081be8123069c127408f8cae0942044c4a30966053a043c43b087e0a02030c2db02a1011636b8150802f011403080170c760f2c25e85fb07ee022c043824d011e0704044807700fa02fa047c2b31dd9021e00b84bd0c760f2c0e38061008a219403b807d011d005e03080450386021c00b8473007a0fe41fb80f501220064105821b01ba04ec12e8ca8812301dc0c540178386403409d800b041601dc01b808f129e012c00b408f87f20f94045872d012200840788de8810f070c0308045071a228401e8087049a092c432807704a2149c452800b07f609f42994087837a021609d825080c301140428061071a1e2c4504061808a02140308f030b3e11cc30b803d0bea17e405280870266109c06d40858c760f2c25e808b0bf6185430b813b0b3a3a240444045808a0184042863b097a17ec30a86170bba02b2042c04500c202141c68113007a07441ba4085808a0184781859f08e600f41ba8085043602d2042cca107320e6c65281ff170d01866628085046a086c66d8f03194501160228ae5198a2b8c0428235043608cc0e18cdb19462f9c2cf85fb201a1cb40a1803d07f20f9417a817d19ba05443278645158e018409c818a808b023c02281130257002c1284113822608d405ac0b503fe0062089c86319ae07fc1cd8b8e808b0944022874708e50116047803d042a0f941fb83f90b3e070c06b81c5016a07a410d8645008a328456f872d08aa0bd47c5880119a210fc095404587320e6c5c68ae7194a07ec0f881130e5a32ec64a8caf0fee0a6421f8044838b07fc3278b9107363362047c63b079612f42fd83f70382023a056c59d011f023c05a8399015904ce29081330aa102fe46480be8383036472641bd8cb209420dbc2eb03330bf402b41038a4a040c0c140f5826603442a840f381ae094203cc07900e6149c07980f481f303e40cc41b58a4e064a0d9c15b037106c61598429035b18d4128414d829a09420cec4cf04a106662928182820b29e401081051ed5065e16d825c8327056c0d28e2a8317062c45240c38386030a047c08f198d02160428cc4804b0574012418b81fe0d0a0c3c2dd062905f689c8a5c80730f7c01c417784c600620a2c527028905c61ab823a829312240a440af89f202ba0a6c5e70299025e050809682df111c78f416d82ce1fd20b4c39308b505961c9837a82a70ee40d9414f876206ca0a5c4490365051e1d581b2827717a40d9407d80fa06ca09bc5d7036504962ed81b2820b0e240d940fb89ba06ca011c1c5004503ce09e888281db14342878095060503ae2528e2681bb17ac0d940d388a606ca068c44d036500265ae8009043e34ca066c8090466086c60240af8a0e09041fd405f842a017a048c211015e008200bc5fb0122005c1248265042d031e063801881130ed40d98019019a022435b839b045a2e6a066c3b50366006406680d1073e16e2068c5f3003103361cc839d0e49032600c8153073a0322065c1ad1b0503261198b7880f701ec00c40c38b320c4a057c21508d205a411e8264815b08b4643408f845a322a044c22d1a1502161168c88810336445e8839d1b1d00ae0158bd9183d01ee11a852c80eb00ac6168235183501c629c82d080d3001478183ce80cf137c0d94061913a2b1c0de403f93c62e42007c39d0736199432a86b4801b00fc007822909c6085403380f70036058416184bd02ee01a4006807102ca018439d84a1096a2c740a789bf04f62572038c00f00ce03dc00d8069007e0c3a034c6f700b61c8c12e819d05ba034a033c01b0dee138c41d800f00ce01a40ad803f04260cc403882fb04ce09bc03a805b001a07540f1806103c21aa203ac3310a8205dc18840719076138c04586f7001e019c034837d0fca0a2c148901b058e1c8a034c15b0116028c034403f801e20ec271808b0dee068400d8161007e019c034ca7906620b64551868705f60372033c1b9097900fe00d883b09c6022c013c6f7004d003e25e82151076138c114801f0426019c0348071001e005406b8789125a00fc36c90bd0d1216545308247040d01c6034800d001d01a627181730812019c10a883b09c608a400f82130dee227433e898d144d019e10a883b09c608a400f82130dee019c034889d0cfa263416d90ec80d305cc20440679076138c57880d7001d014611a805080c30ae40a8872280b705043914051845a3422025c00b147900b635181b2804f01e4013402384860c1a00cc01900a200b4152846306560fdc01f86150296012c01185e90315008e0288019005a0fdc011404b8b3a0c84255838910fe262a024c3b7036500b601683190032164c024801900a2016c00c8051150a2a1c0258b8880b703343de8b47168a012e0b7885a809300643278d7d019a2f02016c01900a20fc4011805110a20062011c65301e50066028804b042a016c01181f30032012401683eb076625e4061808080b7012c00480510936118c2338481024a090402481b303b607f42cc817300de1f6c385826d0bce01d4056402380c222840308051009600f400c817302ee05bc4d980090382046c011804b00321bdc028821f0186345c4bc802d070634bc02483d103fa)) (q (ReplayFast.packedGroup 6 0x1363868250808f195412840458ca60942020c64d04a100fe3248250807318cc12840378c520942015c5e704a100a60b38056804f174412840258cb60942009c64f04a100460b08056801f09bc02b400b8662015a004c0090a4e003c0798011138e060c01280130016100c0158039027a06e4198802280270094004800f09c6149c0088183008203cc1e7814102d20f140808403016602d2008c009001e03cc1e784e30ea2149c111850f0a22057c0b08a2d12063844005809d0286080c054814105b605a43788969028e1b22007c25107d2002411180d700d6194c328811f111e032c3a380c9006e01e40df81b90026014c07c8ed880130fc437b83eb01420024079800f0022006c0ff8215004e384400f808f08d220341b9846503e21dfc2c3825b008e01cc0dc833d02a21aac07f4027842a00241f880110036003c07980a301420f7c1f782ff077e07e4013810901ca1bb40f88254804f1114035864d220606fc0c981f1113d004600780630012028c05083f10dee0fbc2168011026203c4829401180ae085437b80990176076c45081591c22061404e81cb04ae01340f5400f81e600241f886f707de0034007801103b6017c450401182e60bc40dc82dd09c23d9405581190efd003e1f88009042a03cc05180a10dee0fbc0ad819303d6003c0b98011030a11a4240806f00e9004600c8177077e046c037812f00d6065c0c6400f8dee0644450400981e600940b08011007e00240008e4102d100260b08011004e0fc4233800902a2171a004c161002200fc01483df07de1fcc00783f10dee00241258251225a38344628277147500fe2538102801300a410981610022002400781ff07e21bdc10a8a8303e21784062402982c200441f882ff004f085454140118012028c05083f10dae004408483bf00d619348818027037d0046008802580d60942008c3f10142028c004800f0dae115c37b801105ee1b6437b81f104a2096c0e888c480230ac40298025037d003e1f8800c801305841f883eb003200242a582270452014454186d7002203cc391800f00b5004603580d100b500260b080a301420fc437b83df002214dc07c833100461c0c400835b08d2039c0044011807e05cc08283df07e201842b085630b460044047854d0372061c15f8045066600a2008c0090032028c05083f10dee0f7c1f5824d048e1c1c08380110c8201ac3268235010100462218417037244c4008400980320fc4004817680c30854082816107e21bdc1ef83ef00c2044c317825080c308540b083f10dee0f7c1f7884102e2023c523854d057e01842ea410582c20fc437b83df07de0412089ca470c020bfc6e7403f82c20fc437b83df07de00fc082c599042a094432585d11082291a01fc3ef02c205fc1f886f707be0fac079821504fa094403588a103b600fc17a895d03aa054203acafd020900ae03d8075079e0e7432a802a80131d441f5821b046a09446a0806b073a0efc32a8008821305041df41078a6a1b5c0fc4103895a2a0a07fc955161a08d458540f98662059c57a81a281ab16b402b40d3824e015a060cb2b0366040a059c52501f206e40c0409d8a1e057432340318a6e00c204bc14b04a10226313805680d32b1c084403581a60942018c5310371008e08984b3004600c40e382bd00d2015c0448035011a189c51f8ed5028102360ad8089033e05d401881c70226048409180d5095214dc4908de50fc900d603480570062071c08984b5096612a42518035042224ca01ac031038e022434380350a5d022605e802280d3008c05e80890062071c343808d09c609f4034408d8046044c25984a902b6067c0ba80890062071c34382bd096a128c0e3853709c6010449983590776379432680e4811300c40e386870046044c09084b31d7202f4044808d0a5e19143298428811b00d40df814b06b102260118031038e0af4343900d0202050484d40698356023417380c0806300c408980ff004602cc0838a78806305cc34381c9036d008e0188023022612a40ad853700d205cc01d868702f204b42bb857b2272222c12a82bb0c661b72034c03100461d4430a803120621d442cf8023022612a40ad853700d205d470f4069a0620d8c3a88113096a02741448a2f111e278416b4031822604840b581c70d0e008c018804380d218541e7403182b6067c0ba81c70d0e0af40118113024212cc25484a31d7214dc0188035037e010c27181550c2a262c3298088808700d475c8113024206fc15e8687096a128c0f881fb03fe08fc144825b0d92022432682028063101417184590ca61954271823f0091008e08981210246035425485370046072425d81950fca051449080968047044c25a84b30952128c01181330d0e12ec0ca8031008614bc04680c1006a0b9c49981398422015a060cad91855023662c80c11825010e09c81988047044c25a84b30952128c0ad8537029e067c0b981a9061202340218933028a025c301800b02821bac54d90f309c61694011408d82b6053c0cf81a902e6149c08984b5096612a4251853702ca051404b8f9b1e0a180c32981e504ba05a43758a9b011a19cc36481f5009105960ad814f033e0c2408981210fc9053e08981950976071c0db411381e203fc6cd81130df9050e0cd825c82770114180413982721df2099c1c9038e44e402b882f0266) (ReplayFast.packedGroup 6 0x19c40948007092a1f1c3dd80050182097c6d1872b04d50016001800100220014031806f012e0acc0048ab508ee02140a94009810a082a002c099002a12543e78739087a033c0538009002a001401f40098022005404c84950f9e1ce421e80cf014e04a4013803e8003001c11c80010006001c0438011025200140138013004a00240dc8041008a0b8c0d08751037e015405c80590dfa040c00540058022131c014853f0f9e1ce40018007010e0044037800f003208d4116821b04662e6406782e3014e00740028bd11e062eaa00ec011025200c400381b900820114075807b02ee152c045801f007a015a007c019002e2e440228235171d00060018001087a0862000c001053e0674007401b802202ec15782568003000c007801d02020cf401c8001002e002400d8095009d006e001800904422a6401e803a80030074007833d004604040628001005e0014022801a805f000c00884c7005214fc3e387bb0f8a1e7c679824f0432089412b89bd1b46027c58d40018006003c19e8023020203140ad85350022131c014853f0f8e1d2400380530166048408f8001011203b40938047008a039c25084b10d02138c3f3804908de018c230825e803b000c00785350022131c014853f0f8637bc09480070372005c04b80bb1eb6014c059811f0002011404a84a7002612f45d38af100fd003e00e8011098e00a429f87c31c5e04a400380fd005e0a7c0ad8eb10016008c082800f01f60e84096401d803a056c7628043016202dc07d8033049d007607e8011098e00a429f87c31bde04a400381b901763d1c054801c8087056c76280b1016e00cc021824e80670adc00386ab02a20ef4019404381ba2bfa01fc097036100ee05880a4806f03ec0a640338042073c0024011800600cc0f58067002223540d28007002e02f4171403383d603dc0018011022e06940bd80331e722352008c01103d5005600382388023001c11c80110175003e0018007001e0544002803d215a029409c83be802300540088035092a1f0c6f78f5b053e0b3407e4011802a000c008800701fa02d40598079017e047c178813300262bc40b7401580522f2401a843d09ca005414f403580060862014c0030a32086200ac1dd01fd001e0018539005200540038218802b148400a8073049d00a608d80ba802b000c01a82f902360054014828f052e07bc1c084cb0746280c10282b5051a170c0c4804d0536136408882868053005412b811b006a00a43a180ba8053000c01a82f9023614e43d587590e7200a401d803703be0b4201bc06f055e00da01dc7a70f3a00d41c082f9023600fa014c7a70f3a00d41c082f9023600a401d803f8126132c03784c922361e5c074403b80061eac17c811b007601c40d78a5b026100ee39c875900de3d1c01bc48d1f5a037c04c80d480531eac3ac82f9023600a427981eb12b602ea014c7a910161a4c14a86df02360c143714027800602b2012c0030086223a00ec151000a000c667821b046a32a47818ce48027000c1c684731e060f2a007c00305ae054402140098006033408e8f030401000e0798003047210dc21f8257001206b40e9400381e6003c0018239067a002c19b81b501fa0a7c0f581bb1d61003e0798009002e06e417880bb047202d4036400382b6008c095800902c6026433a8eb91e0a03cc00182b703d608e406880ef1de2095c05387cf0e72253407a80ce8007003c00181fd0019003e00181fd01b1000e001800901e6149c0078013025600ac4b883fb02a20f1c02f812f03fe07cc00c8177010a063403780911c5607aa007c009001e00941e7803702260efa007c0090256036478280c903fe031c04240038006003c009803f001a0024293812b07f60f1c07980c301f20462007c52701e600140078215003a032c05581b8803b01442cc81c30022009a007c0050b3204ac00483bf07f60094209800f049614ca001c0290012039400181c3074e287404081ed01b20072001c03b00b603940148537001204ac0308025000a01440ff80c70006009e1fc83e5004e028a001c00500520024001804b0492048c046811480c3016c01d8013001a04ac009853701e60024057802b0232018454480d2807700242cc85950b26165c3478293003a0ffc01d810680b700242da856f0dee01a442b805a80d300fc0348599000901a62b780d680c30544034806081cb049409b8135001620c402d810901c904d609281370ade1bdc02d80d78dee035c084c00f024503e6007810880af03e402b40ed81da015a099c13b00ad049609282508187030c128404b80960942098c2c500ad04be172813e800b0014128412d84b20942093c31700ad000602b800104a1036606c825080370b9400d401f85ca007a091c16d00ad048619a8056823f163402b411b826a094208cc2ed04a1044e17281cc821b2c5c02b410992ba015a083c14900ad041636d805682070b9450c40ff8df6015a078c05713460942072c0571086094206bc8c504a103464da82508197419c02b40c985ca3b62062c9d704a102d60c782508167015c3938250815738ec02b40a980ae259c12840a3948e015a050d09104a102767488056811f043402b4081a256015a03cc2b900ad01d687c805680e73bec128406b9d2a015a030ce5300ad017e1728df480b721dc02b40538dae015a028c60b04a1))) (q (q (ReplayFast.packedGroup 3 0x3f4112848b006d00260018005000219f43418485001200ac0088015098e00a429f87c30a5219c400782b70432089414f848b08be1efc238810b0d261ed406f835d06fe0434016807700fa0084058813900160174078400f8012004400a84c7005214fc3e18e2f1d620a7a004c74f000b00540028d9d0f8e1eec004800d800219c4008824f1b460a7a004c0010ce2001400a80350916021423587bf01be07dc0ad83bd1f96073c42a4005800a0894001815b0002001c008812901821494231801501b63bc43e387bb0a6e19c4041800d049e09fc0e7822b1b46029414f808b1e6e05441df40058006086400880150002) (ReplayFast.packedGroup 2 0x256c24783231e620f5c04e830b00ca055c2f885b1092601ac0878ed6800b00043428005002a004424a87c31bde04a400380030372005c28c80bb0012023c0ac809b014e0282004c011000602ec09480070372005407e8bc900e9001600a84950f8e1eec242800c8007000c0028015000219c424280090432)) (q (ReplayFast.packedGroup 1 0x540008671006a125421e80050f861f1c3e780171bde1e8c39c82ab055a02ec11287bf08e2038424580df01c60d8404b817b04ae006c04c8d4d1f5a) (ReplayFast.packedGroup 0 0x2204a400380030372))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27072 : (runProg 6 (evenMask 217) (s27072,get4 s27072 0) p27072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6279 := (m.poolC false [15, 53] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h62 h64 h78 h84 h87 h88 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u32 := (R u24 (R u22 (R u8 Z1215 8) 22) 24)
  have u56 := (R u24 (R u22 (R u8 Z1217 8) 22) 24)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1035 84),(R Z5768 u32 32),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1993,Z6963,Z1993,Z1993⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z189 u72 72),Z4632,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1343 90),(R (R Z5872 u62 62) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2202,Z7283,Z2202,Z2202⟩,Z2986⟩,⟨⟨(R u78 Z503 78),Z5046,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1515 u94 94),Z6334,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z7460 u64 64) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3295⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R Z5689 u56 56),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u43 Z1789 43),Z6742,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7788 u94 94),Z2522,Z2522⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1100 22),(R (R (R (R Z5784 u32 32) u56 56) u62 62) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2041,(R Z7005 u94 94),Z2041,Z2041⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨(R u78 Z282 78),(R (R Z4730 u62 62) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1384,(R Z6066 u94 94),Z1384,Z1384⟩,⟨(R u107 Z2229 107),(R Z7325 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z556 107),(R Z5268 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1604,Z6428,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7538 u64 64) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3317⟩,⟨⟨Z775,(R (R Z5707 u62 62) u126 126),Z775,Z775⟩,⟨Z1859,(R Z6797 u94 94),Z1859,Z1859⟩,(R u113 Z2556 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4513 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1120 22),(R (R Z5816 u62 62) u126 126),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z2076,(R (R Z7059 u16 16) u94 94),Z2076,Z2076⟩,Z2834⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4999,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z6168 u64 64),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2246 43),(R (R Z7362 u16 16) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3091⟩,⟨⟨Z604,Z5306,Z604,Z604⟩,⟨Z1657,(R Z6574 u94 94),Z1657,Z1657⟩,⟨(R (R Z2459 u16 16) u64 64),Z7614,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5727,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1898 45),(R (R Z6855 u64 64) u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2626,Z3756⟩⟩,⟨⟨⟨Z139,(R Z4566 u32 32),Z139,Z139⟩,⟨(R Z1276 u26 26),(R (R Z5850 u62 62) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7140 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨Z463,(R Z5018 u32 32),Z463,Z463⟩,⟨Z1458,(R Z6268 u16 16),Z1458,Z1458⟩,⟨(R u107 Z2278 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5665 u32 32),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1748,(R (R Z6599 u64 64) u94 94),Z1748,Z1748⟩,⟨(R u113 Z2506 113),(R Z7769 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z5750 u62 62) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1975,(R Z6917 u16 16),Z1975,Z1975⟩,(R u84 Z2669 84),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z5772 u32 32) u62 62) u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2006,Z6967,Z2006,Z2006⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R u65 Z225 65),Z4662,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1353 90),Z6006,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2206,(R Z7301 u16 16),Z2206,Z2206⟩,(R Z2993 u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5052 u56 56) u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62),Z6350,(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62),(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62)⟩,⟨(R u109 Z2323 109),Z7470,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3299⟩,⟨⟨(R Z746 u16 16),Z5693,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z6770 u16 16) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R (R Z7793 u64 64) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4471,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1104 22),(R (R (R Z5788 u32 32) u62 62) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2047,Z7012,Z2047,Z2047⟩,(R u87 Z2817 87)⟩,⟨⟨(R u8 Z302 8),(R Z4927 u32 32),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1397,Z6082,Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3047⟩,⟨⟨Z565,(R Z5272 u32 32),Z565,Z565⟩,⟨Z1608,Z6440,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7588 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3322⟩,⟨⟨(R u78 Z807 78),(R Z5711 u32 32),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1870,Z6814,Z1870,Z1870⟩,Z2575,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4525,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1188 87),Z5831,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2081,(R Z7066 u16 16),Z2081,Z2081⟩,Z2871⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5003,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1445,(R Z6198 u94 94),Z1445,Z1445⟩,⟨(R u43 Z2250 43),(R (R Z7366 u16 16) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3102⟩,⟨⟨Z612,(R (R Z5312 u62 62) u126 126),Z612,Z612⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z6582 u94 94),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨Z2479,Z7628,Z2479,Z2479⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5734 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),Z6870,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2651 u20 20) u56 56),Z3761⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4574 u32 32) u56 56),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1283 90),(R Z5857 u56 56),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7179 u16 16) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5024,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1468,(R Z6277 u16 16),Z1468,Z1468⟩,⟨(R u45 Z2306 45),(R Z7402 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3238⟩,⟨⟨(R u109 Z663 109),(R Z5669 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1756,Z6674,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3503⟩,⟨⟨(R u87 Z979 87),(R Z5754 u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1981,(R Z6928 u16 16),Z1981,Z1981⟩,(R u84 Z2673 84),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4084 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1082 87),(R Z5776 u32 32),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2021,(R Z6983 u94 94),Z2021,Z2021⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z4686 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z6030,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2214 43),(R Z7307 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u43 Z531 43),Z5247,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1588,Z6410,Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z7479,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3309⟩,⟨⟨Z750,Z5697,Z750,Z750⟩,⟨Z1833,(R (R Z6778 u16 16) u64 64),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z7845 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4480,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R Z5805 u62 62) u126 126),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z2051,Z7022,Z2051,Z2051⟩,Z2821⟩,⟨⟨(R u87 Z340 87),(R (R Z4935 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1410,(R Z6100 u64 64),Z1410,Z1410⟩,⟨(R u107 Z2238 107),(R Z7349 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3072⟩,⟨⟨(R Z587 u16 16),(R Z5276 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1612 87),(R Z6448 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7599 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3326⟩,⟨⟨(R u78 Z815 78),(R Z5716 u32 32),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1884,(R Z6839 u94 94),Z1884,Z1884⟩,(R u49 Z2587 49),Z3712⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4538 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1194 87),(R (R Z5837 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2089,(R Z7081 u64 64),Z2089,Z2089⟩,Z2878⟩,⟨⟨Z406,(R Z5008 u56 56),Z406,Z406⟩,⟨Z1449,(R Z6240 u16 16),Z1449,Z1449⟩,⟨(R u107 Z2270 107),(R Z7370 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z616,Z5657,Z616,Z616⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6587 u94 94),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨Z2483,(R Z7701 u94 94),Z2483,Z2483⟩,Z3462⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5739 u56 56),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1943,(R Z6880 u64 64),Z1943,Z1943⟩,(R u84 Z2661 84),Z3767⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4581 u32 32) u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1290 90),Z5861,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2176,Z7223,Z2176,Z2176⟩,Z2946⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5032 u56 56),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1503,(R Z6284 u16 16),Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z7419,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3244⟩,⟨⟨(R u78 Z702 78),Z5675,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1772,Z6718,Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R Z7779 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3527⟩,⟨⟨(R u84 Z1018 84),(R Z5758 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1985,Z6940,Z1985,Z1985⟩,(R u49 Z2682 49),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4116 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),(R Z5780 u32 32),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z2029,(R Z7001 u94 94),Z2029,Z2029⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨Z247,(R (R (R Z4716 u56 56) u62 62) u126 126),Z247,Z247⟩,⟨Z1362,Z6050,Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R Z7321 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z547 107),(R Z5258 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1600 87),Z6420,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),(R Z7532 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3313 u126 126)⟩,⟨⟨Z764,(R (R (R Z5703 u56 56) u62 62) u126 126),Z764,Z764⟩,⟨Z1849,Z6787,Z1849,Z1849⟩,(R u113 Z2552 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4506 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1112 22),(R (R (R Z5812 u56 56) u62 62) u126 126),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2060,(R Z7030 u64 64),Z2060,Z2060⟩,(R u87 Z2829 87)⟩,⟨⟨Z344,Z4995,Z344,Z344⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R Z6134 u94 94),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨Z2242,(R Z7355 u16 16),Z2242,Z2242⟩,Z3079⟩,⟨⟨Z592,Z5300,Z592,Z592⟩,⟨(R u87 Z1616 87),Z6554,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2435,(R Z7603 u94 94),Z2435,Z2435⟩,Z3399⟩,⟨⟨(R Z828 u72 72),(R Z5721 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1888,(R Z6850 u94 94),Z1888,Z1888⟩,(R u113 Z2604 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4554 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5845 u62 62) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2099 u72 72),(R Z7127 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u65 Z440 65),(R Z5013 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z6256 u16 16),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2274 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z5661 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6594 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),(R Z7733 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3467⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5744,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1969,(R Z6900 u64 64),Z1969,Z1969⟩,Z2665,Z3797⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4588 u32 32),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1336 90),Z5867,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2196,(R Z7260 u94 94),Z2196,Z2196⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u78 Z498 78),Z5042,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1509,(R Z6314 u94 94),Z1509,Z1509⟩,⟨(R u109 Z2314 109),(R Z7455 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3260⟩,⟨⟨(R u78 Z715 78),Z5679,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1780,(R Z6730 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z7784 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩,⟨⟨(R u84 Z1025 84),(R (R Z5764 u32 32) u56 56),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1989,(R Z6950 u94 94),Z1989,Z1989⟩,(R u113 Z2713 113),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5769 u32 32),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1994,Z6964,Z1994,Z1994⟩,(R u113 Z2725 113)⟩,⟨⟨Z194,(R (R Z4644 u62 62) u126 126),Z194,Z194⟩,⟨(R u90 Z1347 90),Z5978,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,(R Z7294 u16 16),Z2203,Z2203⟩,(R u90 Z2987 90)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5048,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1516 u94 94),Z6336,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2320 109),Z7464,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3296⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5690,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1807,(R Z6747 u64 64),Z1807,Z1807⟩,⟨(R u49 Z2523 49),(R (R Z7790 u64 64) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4246 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1101 22),(R (R Z5785 u32 32) u56 56),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2043,(R Z7006 u94 94),Z2043,Z2043⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨(R u78 Z291 78),(R (R Z4731 u62 62) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1385,(R Z6068 u94 94),Z1385,Z1385⟩,⟨(R u107 Z2230 107),(R Z7326 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z557 107),(R Z5269 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1605,Z6430,Z1605,Z1605⟩,⟨(R u109 Z2360 109),(R Z7579 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩,⟨⟨Z776,(R Z5708 u32 32),Z776,Z776⟩,⟨Z1862,Z6800,Z1862,Z1862⟩,(R u113 Z2557 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4515 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1185 87),(R Z5819 u56 56),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2077,(R Z7061 u16 16),Z2077,Z2077⟩,Z2867⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5000 u62 62) u126 126),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u90 Z1442 90),(R Z6172 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2247 43),(R (R Z7363 u16 16) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3099⟩,⟨⟨Z608,(R (R (R Z5308 u56 56) u62 62) u126 126),Z608,Z608⟩,⟨Z1658,(R Z6576 u94 94),Z1658,Z1658⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7617 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5728 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1905 45),Z6857,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2628,Z3758⟩⟩,⟨⟨⟨Z141,(R Z4568 u32 32),Z141,Z141⟩,⟨(R Z1278 u26 26),(R (R Z5852 u62 62) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7141 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2908 49)⟩,⟨⟨Z474,(R (R (R Z5019 u32 32) u62 62) u126 126),Z474,Z474⟩,⟨(R u84 Z1459 84),(R Z6270 u16 16),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 Z2299 45),(R Z7392 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z5666 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1749,(R (R Z6600 u64 64) u94 94),Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R Z7770 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨(R u84 Z970 84),Z5751,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1976,(R Z6919 u16 16),Z1976,Z1976⟩,(R u84 Z2670 84),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5773 u32 32),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2012,Z6968,Z2012,Z2012⟩,Z2763⟩,⟨⟨(R u65 Z226 65),Z4664,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z6008,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2210 43),(R Z7302 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2999⟩,⟨⟨(R u43 Z522 43),(R (R Z5054 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1572,(R Z6366 u94 94),Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z7474,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3300⟩,⟨⟨(R Z747 u16 16),(R Z5694 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),(R Z6773 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R (R Z7795 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1105 22),(R Z5792 u56 56),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2048,(R Z7015 u64 64),Z2048,Z2048⟩,Z2818⟩,⟨⟨(R u8 Z304 8),Z4931,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1407,Z6086,Z1407,Z1407⟩,⟨(R u107 Z2235 107),(R (R Z7344 u16 16) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3052⟩,⟨⟨Z567,(R (R Z5273 u32 32) u56 56),Z567,Z567⟩,⟨(R u87 Z1609 87),Z6442,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7593,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3323⟩,⟨⟨Z809,(R (R Z5713 u32 32) u56 56),Z809,Z809⟩,⟨Z1875,(R Z6817 u64 64),Z1875,Z1875⟩,(R u49 Z2576 49),Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4527,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1189 87),(R Z5832 u56 56),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2083,(R (R Z7067 u16 16) u64 64),Z2083,Z2083⟩,Z2872⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5005,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1446,(R Z6200 u94 94),Z1446,Z1446⟩,⟨(R u43 Z2251 43),(R (R Z7367 u16 16) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3103⟩,⟨⟨Z613,(R Z5653 u32 32),Z613,Z613⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z6584 u94 94),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨Z2480,(R Z7629 u64 64),Z2480,Z2480⟩,Z3437⟩,⟨⟨Z883,(R (R Z5736 u62 62) u126 126),Z883,Z883⟩,⟨(R u109 Z1930 109),Z6871,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2653 u20 20) u56 56),Z3762⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z4575 u32 32) u56 56),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u90 Z1284 90),(R (R (R Z5858 u56 56) u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2155,(R Z7184 u16 16),Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5026,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,(R Z6278 u16 16),Z1471,Z1471⟩,⟨(R u45 Z2307 45),(R Z7414 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3239⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5670 u32 32) u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1768,(R Z6698 u64 64),Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R Z7776 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩,⟨⟨(R u87 Z981 87),(R Z5755 u32 32),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1982,Z6933,Z1982,Z1982⟩,(R u84 Z2674 84),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z5777 u32 32) u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2025,(R Z6991 u64 64),Z2025,Z2025⟩,(R Z2783 u86 86)⟩,⟨⟨(R u65 Z237 65),(R (R Z4688 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z6042,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z7311 u16 16) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z533,(R Z5248 u32 32),Z533,Z533⟩,⟨Z1591,(R Z6414 u94 94),Z1591,Z1591⟩,⟨(R u109 Z2328 109),Z7483,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3310⟩,⟨⟨Z752,Z5699,Z752,Z752⟩,⟨Z1837,Z6780,Z1837,Z1837⟩,(R u113 Z2549 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4492,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u22 Z1109 22) 24),(R Z5807 u56 56),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u8 Z2053 8),Z7023,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 Z2822 87)⟩,⟨⟨Z341,Z4936,Z341,Z341⟩,⟨Z1411,(R Z6108 u16 16),Z1411,Z1411⟩,⟨(R u107 Z2239 107),(R Z7350 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5283 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1613 87),(R Z6498 u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7600 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3339⟩,⟨⟨(R u78 Z816 78),Z5718,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1885,Z6842,Z1885,Z1885⟩,(R u49 Z2588 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4540 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5841 u62 62) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2092,Z7089,Z2092,Z2092⟩,Z2880⟩,⟨⟨(R u1 Z414 1),Z5009,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z6242 u16 16),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2271 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z617,Z5658,Z617,Z617⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6588 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2484,(R (R Z7704 u64 64) u94 94),Z2484,Z2484⟩,Z3463⟩,⟨⟨Z936,Z5740,Z936,Z936⟩,⟨Z1956,(R Z6885 u16 16),Z1956,Z1956⟩,Z2662,Z3773⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z4582 u32 32) u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1292,(R (R Z5862 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2177,(R Z7257 u94 94),Z2177,Z2177⟩,Z2949⟩,⟨⟨(R u78 Z492 78),(R (R Z5034 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1505,(R Z6288 u16 16),Z1505,Z1505⟩,⟨(R u45 Z2311 45),(R Z7422 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3250⟩,⟨⟨(R u78 Z708 78),(R Z5676 u56 56),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1774,(R Z6722 u94 94),Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5759 u32 32) u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1986,Z6942,Z1986,Z1986⟩,(R u49 Z2694 49),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R (R (R Z5781 u32 32) u62 62) u126 126),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z2032,(R Z7002 u94 94),Z2032,Z2032⟩,Z2787⟩,⟨⟨(R u8 Z251 8),(R (R Z4722 u62 62) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1365,Z6052,Z1365,Z1365⟩,⟨(R u107 Z2226 107),(R Z7322 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z548 107),Z5263,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1601,Z6422,Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R Z7533 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3314 u126 126)⟩,⟨⟨Z772,(R Z5704 u56 56),Z772,Z772⟩,⟨Z1850,Z6788,Z1850,Z1850⟩,(R u113 Z2553 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4507 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1113 22),(R Z5813 u56 56),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u8 Z2062 8),Z7032,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u87 Z345 87),Z4996,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R Z6136 u94 94),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u43 Z2243 43),(R Z7357 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3080⟩,⟨⟨Z597,(R (R Z5301 u62 62) u126 126),Z597,Z597⟩,⟨Z1617,Z6556,Z1617,Z1617⟩,⟨(R Z2456 u64 64),(R (R Z7604 u64 64) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5722,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R Z6851 u94 94),Z1889,Z1889⟩,(R u113 Z2605 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4556 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5847 u56 56),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2100 u72 72),Z7131,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u65 Z449 65),(R Z5014 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z6258 u16 16) u94 94),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2275 107),(R Z7384 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5662,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6596 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7735 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3488⟩,⟨⟨(R Z960 u20 20),(R (R Z5745 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1970,Z6904,Z1970,Z1970⟩,Z2666,Z3800⟩⟩,⟨⟨⟨Z182,Z4592,Z182,Z182⟩,⟨(R u90 Z1337 90),(R (R Z5868 u62 62) u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2198,(R Z7261 u94 94),Z2198,Z2198⟩,Z2975⟩,⟨⟨(R u90 Z499 90),(R Z5043 u56 56),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1510,(R Z6316 u94 94),Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R Z7456 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3261⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5682,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1781,(R Z6732 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z7785 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨(R u84 Z1029 84),(R Z5765 u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1990,Z6960,Z1990,Z1990⟩,(R u113 Z2714 113),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5770 u32 32) u56 56),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1995,Z6965,Z1995,Z1995⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z206 1),(R Z4658 u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1348 90),(R Z5994 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,(R (R Z7298 u16 16) u94 94),Z2204,Z2204⟩,(R u90 Z2988 90)⟩,⟨⟨(R u90 Z505 90),(R (R Z5049 u62 62) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1517 u94 94),(R Z6346 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2321 109),Z7468,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3297⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z5691 u62 62) u126 126),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u107 Z1815 107),Z6758,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z7791 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4248 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1102 22),(R (R (R Z5786 u32 32) u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2044,(R Z7007 u94 94),Z2044,Z2044⟩,Z2815⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4732 u62 62) u126 126),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1386,Z6072,Z1386,Z1386⟩,⟨(R u107 Z2232 107),(R Z7327 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z558 107),(R Z5270 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1606 87),Z6434,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7584,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3319⟩,⟨⟨(R u78 Z804 78),(R Z5709 u32 32),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1863,(R Z6809 u94 94),Z1863,Z1863⟩,(R u113 Z2558 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4516 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1186 87),(R (R Z5826 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2078,(R Z7062 u16 16),Z2078,Z2078⟩,Z2868⟩,⟨⟨(R u8 Z360 8),Z5001,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1443 90),Z6182,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2248 43),(R (R Z7364 u16 16) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3100⟩,⟨⟨Z609,(R Z5309 u56 56),Z609,Z609⟩,⟨Z1661,(R Z6578 u94 94),Z1661,Z1661⟩,⟨Z2477,(R Z7622 u64 64),Z2477,Z2477⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5730 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),Z6863,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2649 u56 56),Z3759⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4572 u32 32),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1279 u26 26),Z5854,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7144 u64 64) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2916⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5020 u32 32),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,(R Z6272 u16 16),Z1466,Z1466⟩,⟨(R u45 Z2300 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z5667 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,Z6616,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z7772 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨(R u84 Z971 84),(R (R Z5752 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1979,(R (R Z6923 u16 16) u94 94),Z1979,Z1979⟩,Z2671,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R Z5774 u32 32),Z1042,Z1042⟩,⟨Z2018,Z6969,Z2018,Z2018⟩,Z2772⟩,⟨⟨(R u65 Z227 65),(R (R Z4666 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6014,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2212 43),(R Z7303 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u43 Z525 43),Z5055,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1584,Z6386,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z7475,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3307⟩,⟨⟨(R Z748 u16 16),Z5695,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R Z6774 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R (R Z7796 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4474 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u22 Z1106 22) 24),(R Z5798 u56 56),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z2049,Z7018,Z2049,Z2049⟩,Z2819⟩,⟨⟨(R u8 Z305 8),Z4932,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1408,Z6094,Z1408,Z1408⟩,⟨(R u107 Z2236 107),(R Z7345 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3061⟩,⟨⟨Z568,(R Z5274 u32 32),Z568,Z568⟩,⟨Z1610,Z6444,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7597 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3324⟩,⟨⟨Z810,(R Z5714 u32 32),Z810,Z810⟩,⟨Z1876,(R Z6830 u94 94),Z1876,Z1876⟩,(R u49 Z2578 49),Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4530,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1190 87),(R (R (R Z5833 u56 56) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2086,(R Z7073 u94 94),Z2086,Z2086⟩,Z2874⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5006,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u84 Z1447 84),(R Z6234 u16 16),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2252 43),(R (R Z7368 u16 16) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3104⟩,⟨⟨Z614,Z5654,Z614,Z614⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6585 u94 94),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2481,(R Z7697 u94 94),Z2481,Z2481⟩,Z3439⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5737,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u109 Z1931 109),Z6872,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2654 u20 20) u56 56),Z3763⟩⟩,⟨⟨⟨Z156,(R (R Z4576 u32 32) u56 56),Z156,Z156⟩,⟨(R u90 Z1286 90),(R Z5859 u56 56),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2173,(R Z7206 u94 94),Z2173,Z2173⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z486 78),(R (R Z5027 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1477,(R Z6279 u16 16),Z1477,Z1477⟩,⟨(R u45 Z2308 45),Z7417,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3241⟩,⟨⟨(R u78 Z698 78),(R Z5671 u32 32),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1769,(R Z6700 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R Z7777 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩,⟨⟨Z982,(R Z5756 u32 32),Z982,Z982⟩,⟨Z1983,(R Z6937 u94 94),Z1983,Z1983⟩,Z2675,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1084 87),(R Z5778 u32 32),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2026,(R Z6992 u94 94),Z2026,Z2026⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z4702 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z6044,Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z7315 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u107 Z542 107),Z5253,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1593 u23 23) u32 32),(R Z6416 u94 94),(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,⟨Z2329,(R Z7485 u64 64),Z2329,Z2329⟩,(R Z3311 u126 126)⟩,⟨⟨Z755,(R (R Z5700 u62 62) u126 126),Z755,Z755⟩,⟨Z1840,(R Z6784 u94 94),Z1840,Z1840⟩,(R u113 Z2550 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (R Z5809 u62 62) u126 126),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u8 Z2056 8),(R Z7026 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 Z2823 87)⟩,⟨⟨(R u87 Z342 87),Z4991,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1413,Z6112,Z1413,Z1413⟩,⟨(R u107 Z2240 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z589,Z5284,Z589,Z589⟩,⟨Z1614,Z6518,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7601 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3357⟩,⟨⟨(R u78 Z819 78),Z5719,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1886,(R Z6848 u94 94),Z1886,Z1886⟩,(R u113 Z2602 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4546 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5842,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2097 u72 72),(R Z7098 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2883⟩,⟨⟨(R u65 Z434 65),(R (R Z5010 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1451 90),(R Z6244 u16 16),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2272 107),(R Z7377 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z618,(R Z5659 u56 56),Z618,Z618⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6590 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2485,Z7708,Z2485,Z2485⟩,Z3464⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z5741 u62 62) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1965,(R Z6892 u94 94),Z1965,Z1965⟩,(R u84 Z2663 84),Z3793⟩⟩,⟨⟨⟨Z176,(R (R (R Z4583 u32 32) u62 62) u126 126),Z176,Z176⟩,⟨Z1306,(R (R (R Z5864 u56 56) u62 62) u126 126),Z1306,Z1306⟩,⟨Z2178,(R Z7258 u94 94),Z2178,Z2178⟩,Z2960⟩,⟨⟨(R u78 Z496 78),(R Z5038 u56 56),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1506,Z6298,Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R Z7453 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3252⟩,⟨⟨(R u78 Z710 78),Z5677,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1778,Z6725,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z7782 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3555⟩,⟨⟨(R u84 Z1023 84),(R Z5761 u32 32),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1987,(R Z6945 u64 64),Z1987,Z1987⟩,(R u113 Z2708 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4208,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z5782 u32 32),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2035,(R Z7003 u94 94),Z2035,Z2035⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u8 Z260 8),(R (R Z4724 u62 62) u126 126),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1371,Z6058,Z1371,Z1371⟩,⟨(R u107 Z2227 107),(R (R Z7323 u16 16) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z551 107),(R Z5264 u56 56),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1602,Z6424,Z1602,Z1602⟩,⟨(R u109 Z2356 109),(R Z7534 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3315⟩,⟨⟨Z773,(R (R Z5705 u62 62) u126 126),Z773,Z773⟩,⟨Z1853,Z6789,Z1853,Z1853⟩,(R u113 Z2554 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4508 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1114 22),(R (R Z5814 u62 62) u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u8 Z2064 8),(R Z7033 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u87 Z346 87),Z4997,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),Z6145,(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨(R u43 Z2244 43),(R Z7358 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3089⟩,⟨⟨Z602,Z5304,Z602,Z602⟩,⟨(R u87 Z1618 87),(R Z6570 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),Z7608,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5723 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R Z6852 u94 94),Z1890,Z1890⟩,(R u113 Z2616 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4560 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R (R Z5848 u56 56) u62 62) u126 126),Z1254,Z1254⟩,⟨(R Z2101 u72 72),(R Z7138 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z2891 u88 88)⟩,⟨⟨Z455,(R Z5015 u32 32),Z455,Z455⟩,⟨(R u90 Z1455 90),(R (R Z6260 u16 16) u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2276 107),(R (R Z7387 u16 16) u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5663 u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1731,(R (R Z6597 u64 64) u94 94),Z1731,Z1731⟩,⟨(R u49 Z2499 49),(R Z7737 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3489⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z5746,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1972,(R Z6908 u94 94),Z1972,Z1972⟩,(R u84 Z2667 84),Z3811⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4614 u62 62) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1341 90),(R (R (R Z5869 u56 56) u62 62) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2200,(R (R Z7264 u64 64) u94 94),Z2200,Z2200⟩,(R u90 Z2976 90)⟩,⟨⟨(R u90 Z501 90),Z5044,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1513 u94 94),Z6320,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2316 109),(R Z7457 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3262⟩,⟨⟨(R u78 Z719 78),(R Z5683 u56 56),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1782,Z6733,Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R (R Z7786 u64 64) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z5766 u32 32) u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1991,Z6961,Z1991,Z1991⟩,(R u113 Z2718 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5771 u32 32),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1996,Z6966,Z1996,Z1996⟩,Z2731⟩,⟨⟨(R u65 Z221 65),(R Z4660 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1349 90),(R Z5996 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,(R Z7300 u16 16),Z2205,Z2205⟩,(R u90 Z2992 90)⟩,⟨⟨Z512,(R Z5051 u56 56),Z512,Z512⟩,⟨Z1518,(R Z6348 u64 64),Z1518,Z1518⟩,⟨(R u109 Z2322 109),Z7469,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3298⟩,⟨⟨Z724,Z5692,Z724,Z724⟩,⟨(R u107 Z1818 107),(R Z6766 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z7792 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4469,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1103 22),(R Z5787 u32 32),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2046,(R (R Z7008 u64 64) u94 94),Z2046,Z2046⟩,Z2816⟩,⟨⟨Z300,Z4926,Z300,Z300⟩,⟨Z1387,Z6074,Z1387,Z1387⟩,⟨(R u107 Z2233 107),(R Z7328 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z559,(R Z5271 u32 32),Z559,Z559⟩,⟨(R u87 Z1607 87),Z6436,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7587 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3320⟩,⟨⟨(R u78 Z806 78),(R Z5710 u32 32),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1867,Z6812,Z1867,Z1867⟩,Z2574,Z3683⟩⟩,⟨⟨⟨Z88,Z4520,Z88,Z88⟩,⟨(R u87 Z1187 87),(R Z5828 u56 56),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2080,(R Z7064 u16 16),Z2080,Z2080⟩,Z2869⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z5002 u32 32),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u84 Z1444 84),Z6184,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2249 43),(R (R Z7365 u16 16) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3101⟩,⟨⟨Z610,(R (R Z5310 u62 62) u126 126),Z610,Z610⟩,⟨Z1670,(R Z6580 u94 94),Z1670,Z1670⟩,⟨Z2478,Z7623,Z2478,Z2478⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5732,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),Z6869,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2650 u20 20) u56 56),Z3760⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4573 u32 32) u56 56),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u90 Z1281 90),(R (R Z5855 u62 62) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7151 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z483 u26 26),Z5022,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1467,(R Z6274 u16 16),Z1467,Z1467⟩,⟨(R u45 Z2301 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5668 u32 32) u56 56),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1755,Z6638,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z7774 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩,⟨⟨(R u84 Z972 84),(R Z5753 u32 32),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1980,(R Z6926 u16 16),Z1980,Z1980⟩,(R u84 Z2672 84),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1068 u23 23),(R (R Z5775 u32 32) u56 56),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2020,(R Z6970 u64 64),Z2020,Z2020⟩,(R Z2781 u126 126)⟩,⟨⟨(R u65 Z231 65),(R (R Z4668 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z6028 u64 64),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z7306 u16 16) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 Z530 43),(R (R Z5056 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1585,Z6406,Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R Z7478 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3308⟩,⟨⟨(R Z749 u16 16),(R (R Z5696 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1830 107),(R Z6775 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z7829 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4476 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u22 Z1107 22) 24),(R (R Z5800 u62 62) u126 126),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2050,(R Z7021 u64 64),Z2050,Z2050⟩,(R u87 Z2820 87)⟩,⟨⟨(R u8 Z309 8),Z4934,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1409,(R Z6098 u64 64),Z1409,Z1409⟩,⟨(R u107 Z2237 107),(R Z7348 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3067⟩,⟨⟨Z579,(R (R (R Z5275 u32 32) u62 62) u126 126),Z579,Z579⟩,⟨Z1611,(R Z6446 u64 64),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7598 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3325⟩,⟨⟨Z813,(R (R (R Z5715 u32 32) u62 62) u126 126),Z813,Z813⟩,⟨Z1879,Z6833,Z1879,Z1879⟩,(R u49 Z2579 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4532,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1193 87),(R Z5834 u56 56),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2087,Z7076,Z2087,Z2087⟩,Z2877⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5007,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1448 84),(R Z6236 u16 16),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2269 107),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z615,Z5656,Z615,Z615⟩,⟨(R Z1676 u88 88),(R Z6586 u94 94),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2482,(R Z7700 u94 94),Z2482,Z2482⟩,Z3460⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5738,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1939,(R Z6873 u64 64),Z1939,Z1939⟩,Z2659,Z3764⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4580 u32 32),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1287 90),(R (R Z5860 u62 62) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,(R Z7218 u94 94),Z2175,Z2175⟩,Z2942⟩,⟨⟨(R u90 Z488 90),Z5031,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1490,(R Z6280 u16 16),Z1490,Z1490⟩,⟨(R u45 Z2309 45),Z7418,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3242⟩,⟨⟨(R u78 Z699 78),Z5674,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z7778 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3519⟩,⟨⟨(R u84 Z1017 84),(R (R Z5757 u32 32) u56 56),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1984,Z6938,Z1984,Z1984⟩,Z2681,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4114 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1093 u86 86),(R (R Z5779 u32 32) u56 56),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2028,Z6997,Z2028,Z2028⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨Z244,(R (R Z4704 u62 62) u126 126),Z244,Z244⟩,⟨Z1361,Z6046,Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R Z7316 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z545 107),(R (R Z5256 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1599,Z6418,Z1599,Z1599⟩,⟨(R u45 Z2330 45),(R Z7492 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3312 u126 126)⟩,⟨⟨Z758,Z5701,Z758,Z758⟩,⟨Z1847,Z6786,Z1847,Z1847⟩,(R u113 Z2551 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4505 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u22 Z1111 22) 24),(R Z5811 u56 56),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u8 Z2058 8),Z7027,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u87 Z343 87),(R Z4992 u32 32),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1423,Z6118,Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R Z7353 u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z590 u16 16),(R Z5294 u56 56),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),(R Z6534 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7602 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3395⟩,⟨⟨Z822,Z5720,Z822,Z822⟩,⟨Z1887,(R Z6849 u94 94),Z1887,Z1887⟩,(R u113 Z2603 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4548 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5843 u56 56),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2098 u72 72),Z7122,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u65 Z437 65),Z5011,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1452 90),(R Z6252 u16 16),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2273 107),(R Z7379 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z633 45),Z5660,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6592 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7711 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3465⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5742,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1967,Z6895,Z1967,Z1967⟩,(R u84 Z2664 84),Z3794⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R Z4584 u32 32) u62 62) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1335 90),(R (R Z5866 u62 62) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2195,(R Z7259 u94 94),Z2195,Z2195⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5040 u62 62) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1507,Z6300,Z1507,Z1507⟩,⟨(R u109 Z2313 109),(R Z7454 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3258⟩,⟨⟨(R u78 Z712 78),(R (R Z5678 u62 62) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1779,Z6727,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z7783 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3559⟩,⟨⟨(R u84 Z1024 84),(R Z5763 u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1988,Z6946,Z1988,Z1988⟩,(R u113 Z2712 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4216 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R (R Z5783 u32 32) u56 56),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z2038,(R Z7004 u94 94),Z2038,Z2038⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R Z4729 u62 62) u126 126),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1383,Z6062,Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R Z7324 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z5266 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1603 87),Z6426,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2357 109),(R Z7535 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3316 u126 126)⟩,⟨⟨Z774,Z5706,Z774,Z774⟩,⟨Z1856,(R Z6792 u64 64),Z1856,Z1856⟩,(R u113 Z2555 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1115 22),Z5815,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u8 Z2067 8),(R Z7055 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z348 u72 72),(R Z4998 u56 56),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1440 90),Z6156,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2245 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3090⟩,⟨⟨Z603,(R (R Z5305 u62 62) u126 126),Z603,Z603⟩,⟨Z1621,(R Z6572 u94 94),Z1621,Z1621⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7611 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5724,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),(R Z6853 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2617 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4564 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1275 u26 26),(R Z5849 u56 56),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7139 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2892 u88 88)⟩,⟨⟨Z459,(R Z5016 u32 32),Z459,Z459⟩,⟨(R u84 Z1457 84),(R Z6266 u16 16),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2277 107),(R Z7388 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3211⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5664 u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1742,(R (R Z6598 u64 64) u94 94),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R Z7740 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3493⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R (R Z5748 u56 56) u62 62) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1973,Z6913,Z1973,Z1973⟩,Z2668,Z3821⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4616 u62 62) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1342 90),(R (R (R Z5871 u56 56) u62 62) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2201,Z7278,Z2201,Z2201⟩,(R u90 Z2982 90)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5045 u62 62) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1514 u94 94),Z6328,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2317 109),(R Z7458 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z5685 u62 62) u126 126),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1784,(R Z6739 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z7787 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3581⟩,⟨⟨(R u84 Z1031 84),(R Z5767 u32 32),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1992,(R Z6962 u94 94),Z1992,Z1992⟩,(R u113 Z2719 113),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27072 ok27072)
