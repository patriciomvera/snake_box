import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s43082 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3375389) (lf 286731) (lf 286731)) (node (lf 86441664369572064459407374) (lf 1008913531397734458) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575611) (lf 918836583665713192) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 93467883945996) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3473749) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131661) (lf 1134986279256391696) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 7527091336166825705524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 134150351650836) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431687) (lf 900827137522073616) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288670225) (lf 7379472332187444281368) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465414) (lf 7822320309438543102010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909391) (lf 129757942218856) (lf 909391) (lf 909391))) (node (node (lf 117110136316053) (lf 116553870237736) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322675) (lf 7084360459103108497438) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 1507411) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255266875) (lf 1044939579503476798) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 954868685058244672) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624272048) (lf 1135019264605519912) (lf 106115624272048) (lf 106115624272048)) (node (lf 16980386013) (lf 828753600296828940) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 7379517363785671557136) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 8265006135112823734324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 134151425392676) (lf 860263) (lf 860263))) (node (node (lf 44533509398543) (lf 864774695835664408) (lf 44533509398543) (lf 44533509398543)) (node (lf 102816485367955) (lf 7600878297068635340824) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071970524325265550) (lf 8265042170506912530496) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657384043480219696) (lf 8707655926492527198244) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671562903) (lf 878301994975412276) (lf 10671562903) (lf 10671562903)) (node (lf 105565532881048) (lf 7379535385880762466334) (lf 105565532881048) (lf 105565532881048)) (node (lf 103367511432038938879508502) (lf 950373882396278832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139105067245805))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 100066766635142) (lf 1135020368882270286) (lf 100066766635142) (lf 100066766635142)) (node (lf 125908377215173) (lf 7379517379178834346028) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709823844560) (lf 8707718963693170966540) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 5167751181) (lf 3539313) (lf 5167751181) (lf 5167751181)) (node (lf 3288653839) (lf 9298023783451228373008) (lf 3288653839) (lf 3288653839)) (node (lf 15772246155) (lf 7379535399074901999670) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 134151828045866) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 837759151492251678) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852171301) (lf 9298023787849274884120) (lf 7852171301) (lf 7852171301)) (node (lf 53331750395921) (lf 9298167929425630068808) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 9002803832771928522790) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056275853246472) (lf 1135006070465912884) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1126004372998013082) (lf 9298086841542593069086) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 78074452492296) (lf 5973385241) (lf 5973385241)) (lf 16980385985))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331913224) (lf 6715326490739862650896) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13893181639) (lf 9298023798844391161900) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 828759097989267470) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973579) (lf 3441021) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567661961230) (lf 9297870665461944008728) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130305886871693) (lf 8265060179407863906358) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824868412175078228012) (lf 15570763880) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 100059182333987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 918821190502776862) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008921229322191048) (lf 1062965519932293132) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974951) (lf 1044936280029069354) (lf 974951) (lf 974951))) (node (node (lf 483355) (lf 1135007172595253302) (lf 483355) (lf 483355)) (node (lf 8389042221) (lf 900818886352863272) (lf 8389042221) (lf 8389042221)) (node (lf 761883) (lf 8560036922513145774088) (lf 761883) (lf 761883)) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 104464276209806) (lf 1135014320964337722) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015911309471) (lf 1135009369000722472) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 107761535320076) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3408215) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315234859) (lf 7379472327789397770256) (lf 7315234859) (lf 7315234859)) (node (lf 110514274869385) (lf 9297978767246163886132) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 8560226080294565445652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 711647915559436422) (lf 878288798956634136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879678096) (lf 6715425574329711493144) (lf 11879678096) (lf 11879678096)) (node (lf 100949364644899552838074382) (lf 7822338323837052616762) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976937) (lf 6494001601647080685604) (lf 7449976937) (lf 7449976937))) (node (node (lf 954862087250813074) (lf 138546786926627) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925142) (lf 7822230222052832739358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 14161576004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980598971) (lf 8560226103384309628990) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483134469) (lf 3440943) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 1008911880586788928) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1135023662652096552) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471756) (lf 7010528436916257636364) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 7084387473004291375120) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 7822320306140008218676) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 114360350015526) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035244958226898321416) (lf 927848735823216664) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133602945163411) (lf 7084387477402337886232) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465229) (lf 8265060184905422045248) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 1062950678135930916) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 864790088797028387) (lf 12282159251) (lf 12282159251)) (node (lf 8254906427) (lf 9297996769550045495326) (lf 8254906427) (lf 8254906427)) (node (lf 1777815) (lf 116010826219570) (lf 1777815) (lf 1777815)) (lf 139104664527069))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 5829855753602429288464) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 9297978762848117375020) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8707908114877520871436) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3375481) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449485327) (lf 8265096187314162008080) (lf 7449485327) (lf 7449485327)) (node (lf 59928551710789) (lf 8264979114614571089974) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 114361021104176) (lf 16040943787) (lf 16040943787))) (node (node (lf 936828446616682632) (lf 878307491057238046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025331) (lf 7822338305145354944536) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436416017) (lf 9298167931624653324364) (lf 5436416017) (lf 5436416017)) (node (lf 134706483601589) (lf 1044936279760633894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094446217) (lf 864791188308672547) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389140539) (lf 810742494416699432) (lf 8389140539) (lf 8389140539)) (node (lf 729161) (lf 96766150443016) (lf 729161) (lf 729161)) (lf 3227907))) (node (node (node (lf 22541666164743) (lf 3391821) (lf 22541666164743) (lf 22541666164743)) (node (lf 90068884532266470469812234) (lf 8264852992934283558928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 9298059827641410191404) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 8781587005880947834894) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 89619861667856) (lf 5301739535) (lf 5301739535)) (node (lf 3288702993) (lf 837753097467265048) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 9298086854736732602422) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 107764890763326) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704425491) (lf 102258474024995) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578662) (lf 1134993975837786142) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 116010825924622) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 8707800044979138199594) (lf 2023655) (lf 2023655))) (node (node (lf 12550660251) (lf 864793393975787578) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 1008905279020367912) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 8560081958509419560968) (lf 1007691) (lf 1007691)) (lf 3440913)))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 864796144299327646) (lf 954868679756480552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 134149814779916) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803497552822404) (lf 3539287) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315267629) (lf 7084360451406527102992) (lf 7315267629) (lf 7315267629)) (node (lf 128107668906181) (lf 7600896326860307644468) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 96768029491236) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394321764486) (lf 878300893584719896) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 7600869289869380583448) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 8265069188806141919290) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449944113) (lf 8781397866791225835556) (lf 7449944113) (lf 7449944113))) (node (node (lf 1677910035) (lf 864785697394393132) (lf 1677910035) (lf 1677910035)) (node (lf 106115288719541) (lf 7084369466302363254814) (lf 106115288719541) (lf 106115288719541)) (node (lf 974937) (lf 15973638254) (lf 974937) (lf 974937)) (node (lf 16846315707) (lf 9003056057440805912656) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1135014321366990912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 7084360466799689891884) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 7674638245168773726220) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 7822257235954015617040) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7181295691) (lf 8265060178308352278580) (lf 7181295691) (lf 7181295691)) (node (lf 15638249672) (lf 97867943788586) (lf 15638249672) (lf 15638249672))) (node (node (lf 10035389090457605734408) (lf 107212987236382) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061900174174208146) (lf 7822257240352062128152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 9298086860234290741312) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 8707908128071660404772) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 918841538447507508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8254873643) (lf 7822284265248361283614) (lf 8254873643) (lf 8254873643)) (node (lf 2023623) (lf 1062965523690389572) (lf 2023623) (lf 2023623)) (lf 2056383))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 6715299469142098378768) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 7822257251347178405932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 96766553096206) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210703) (lf 6346391613663047041048) (lf 4228210703) (lf 4228210703)) (node (lf 59928820162573) (lf 7600923349557583544374) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 134152230699056) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248239752) (lf 954849988058832926) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973625493) (lf 9298113859841822457880) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858316945) (lf 950340894631034892) (lf 114912858316945) (lf 114912858316945)) (node (lf 134705544077493) (lf 8707800042780114944038) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972878684850667668) (lf 918841538581725238) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 483373) (lf 900814488306286632) (lf 483373) (lf 483373)) (node (lf 14564368585) (lf 127552476479496) (lf 14564368585) (lf 14564368585)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 22541666230281) (lf 22541666230281)) (node (lf 837764100167843978) (lf 819734300642836496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535120453701) (lf 7822347323339725979692) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 93468420816916) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080497671) (lf 878300893047848976) (lf 2080497671) (lf 2080497671)) (node (lf 401449) (lf 927825091356852248) (lf 401449) (lf 401449)) (node (lf 8707854109071898132676) (lf 7379562422871689527354) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 130854635290686) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801155093) (lf 105564055535656) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 7084324430306089467934) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 950356288330924052) (lf 1728707) (lf 1728707)) (node (lf 206716105818216) (lf 7674701315354766327856) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 221197) (lf 900822184887869498) (lf 221197) (lf 221197)) (node (lf 35738356211743) (lf 900819985864507432) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 8707908112678497615880) (lf 1810643) (lf 1810643)) (lf 3358995)))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 927847087293972544) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 1008916274136809512) (lf 106115691389105) (lf 106115691389105)) (node (lf 761933) (lf 7674584201973245181964) (lf 761933) (lf 761933))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 8264952072126085890064) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035209) (lf 7379562419573154644020) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 837759151089598488) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319405306755432466) (lf 6863008534118911098904) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071971074416656582) (lf 9298167921729048674362) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1657385143260479568) (lf 8560054952304818077732) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2080563219) (lf 1135001672419401772) (lf 2080563219) (lf 2080563219)) (node (lf 105565532897460) (lf 7822239229252087496734) (lf 105565532897460) (lf 105565532897460)) (node (lf 778311) (lf 116010826121254) (lf 778311) (lf 778311)) (lf 8389566573))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 3691323431) (lf 954875284275494988) (lf 3691323431) (lf 3691323431)) (node (lf 97926681115943859833552900) (lf 8264952087519248678956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 936849886958714892) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3020038157) (lf 3441009) (lf 3020038157) (lf 3020038157)) (node (lf 1062946280693858444) (lf 7527136352371890192400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772262603) (lf 8265096207105371308084) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 114360618450986) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 878300893987373086) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187605) (lf 7527136356769936703512) (lf 3557187605) (lf 3557187605)) (node (lf 53331750395977) (lf 7600977402648716738632) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566549) (lf 828759099599880230) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330573011789929414664) (lf 954870335466537012) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 9298059819944828796958) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 6124949611188743929864) (lf 1777753) (lf 1777753)) (lf 137455464202430))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 8264825971336519286800) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 127552879132686) (lf 1925315) (lf 1925315))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600039) (lf 7084261376612771282968) (lf 7449600039) (lf 7449600039)) (node (lf 100344827885064449117683724) (lf 7822320307239519846454) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 134152364916786) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 819741997224230942) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085556937) (lf 950356287794053132) (lf 123709085556937) (lf 123709085556937)) (node (lf 1103514964915290292) (lf 7010555475006696325162) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 954870335600754742) (lf 1269787) (lf 1269787)) (node (lf 8389140533) (lf 1135001672419213352) (lf 8389140533) (lf 8389140533)) (node (lf 14564270233) (lf 8560027915313891016712) (lf 14564270233) (lf 14564270233)) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 918813493921382416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874249) (lf 9298167914032467279916) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 104463537258516) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370651179753903570950) (lf 837759150552727568) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288703017) (lf 6641602569237720039448) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 8265006138411358617658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 127557308317776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235091) (lf 112161125400616) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 8264916051025648255006) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 11409186858) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971502168) (lf 8560226095687728234544) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10551960965571011592206) (lf 927848738104918074) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341791) (lf 1008906378532012072) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 81373255860236) (lf 1728715) (lf 1728715)) (lf 3424537))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 1135009369000722467) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372703) (lf 927843783054671912) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 96766418878476) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432581) (lf 3490133) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416811) (lf 6641602564839673528336) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 7600878312461798129716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 828752501322055700) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124972175) (lf 918841536031588368) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477585) (lf 7822194189957278826520) (lf 4362477585) (lf 4362477585)) (node (lf 100948774286038799349235726) (lf 8265042167208377647162) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 130857453863016) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136283269) (lf 116561319460904) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 7379508364282998194206) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1728696) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 1044949475108126800) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 954868679756505152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 1008919572671741992) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 8560036924712169029644) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 7822239221555506102288) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 9298023803242437673012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860261) (lf 96768163708966) (lf 860261) (lf 860261))) (node (node (lf 26939175837705) (lf 878307490654584856) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213615283) (lf 7822239225953552613400) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 9298059838636526469184) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 828760198977306660) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 837768490630152227) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 7527109338470707314718) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 1044951123838697520) (lf 1777875) (lf 1777875)) (lf 16980549869))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (node (lf 126456052375714) (lf 1008922877850550356) (lf 126456052375714) (lf 126456052375714)) (node (lf 117111478853765) (lf 7527091331768779194412) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 8781505939988143390732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485351) (lf 7527172381168909221904) (lf 7449485351) (lf 7449485351)) (node (lf 8634004080183119200394) (lf 7527109351664846848054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 97868346441776) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559501) (lf 837756396606275614) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852171285) (lf 8265042148516679974936) (lf 7852171285) (lf 7852171285)) (node (lf 5436448785) (lf 8265069198701746569292) (lf 5436448785) (lf 5436448785)) (node (lf 112434676543674628493180980) (lf 7010564480006927826982) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 84122774184073) (lf 1135014320561684532) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126002723126591642) (lf 8265096195010743402526) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288969) (lf 90169080578056) (lf 6510288969) (lf 6510288969)) (lf 16913268928))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 6862900443329807499280) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 7527172396562072010796) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 7010555459613533536270) (lf 1876069) (lf 1876069))) (node (node (lf 1140973575) (lf 3506557) (lf 1140973575) (lf 1140973575)) (node (lf 11142328850567661928462) (lf 774702701744554008) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130306155323589) (lf 9298077847537477845046) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 15839199340) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 100066497314856) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 927828389891735582) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 1071972719187050508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974903) (lf 7674701312056231444522) (lf 974903) (lf 974903))) (node (node (lf 3959676955) (lf 1135007169977540662) (lf 3959676955) (lf 3959676955)) (node (lf 1024053) (lf 918833285130780712) (lf 1024053) (lf 1024053)) (node (lf 778315) (lf 8781397851398063046664) (lf 778315) (lf 778315)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1335429) (lf 1335429)) (node (lf 104464276177038) (lf 900825483422728227) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819325111) (lf 900825483422728232) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 114358605185036) (lf 6510321741) (lf 6510321741))) (node (node (lf 684626317392527492) (lf 3424599) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964941) (lf 9297933711458680799248) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 7084387492795500675124) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 9002947938064399990804) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600770206283894702214) (lf 107212584583192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564995944592) (lf 6862999526919656341528) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967751) (lf 8265060181606887161914) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976913) (lf 828753601907441700) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087049461892) (lf 138549404860456) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 8264952079822667284510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 14161674320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056435) (lf 8707800055974254477374) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 1008911876090257472) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1135030259721961512) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 8707628891700623392780) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 3228003) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 7379535378184181071888) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 8265042163909842763828) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 127554489745446) (lf 7047028777) (lf 7047028777))) (node (node (lf 82209907429028706310520840) (lf 954870333587488792) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 6863008549520194945170) (lf 7379535382582227583000) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523155985) (lf 9298077853035035983936) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 1098979475154960420) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 864790095440904244) (lf 10671546503) (lf 10671546503)) (node (lf 3959840811) (lf 7379562407478526738462) (lf 3959840811) (lf 3959840811)) (node (lf 1728711) (lf 950367285460631602) (lf 1728711) (lf 1728711)) (lf 1139548161054703836))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 684626310882066448) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840311429) (lf 7084387488397454164012) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 81373390077966) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228210727) (lf 9298113855443775946768) (lf 4228210727) (lf 4228210727)) (node (lf 42336231399437) (lf 9297996782744185028662) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 127555160834096) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638247921714299016) (lf 900827138461597726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 99517816152213) (lf 9298077831044803428376) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 9298167936022699835476) (lf 6510223377) (lf 6510223377)) (node (lf 139104664461525) (lf 1098979475289178150) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280490633) (lf 864791194952532022) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857197) (lf 819749693805658152) (lf 3959857197) (lf 3959857197)) (node (lf 5973286937) (lf 12349145096) (lf 5973286937) (lf 5973286937)) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 3440973) (lf 40134925950983) (lf 40134925950983)) (node (lf 102815948431499) (lf 9297870661063897497616) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503777927) (lf 7822338316140471222316) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 9002947934765865107470) (lf 7047258149) (lf 7047258149))) (node (node (lf 2080497675) (lf 107212047712272) (lf 2080497675) (lf 2080497675)) (node (lf 401453) (lf 864774695634141208) (lf 401453) (lf 401453)) (node (lf 130306960629957) (lf 8265096208204882935862) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 114361960628286) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677893637) (lf 102265520603176) (lf 1677893637) (lf 1677893637)) (node (lf 11437512784544503578646) (lf 6641602572536254922782) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 696403) (lf 1098994317085540366) (lf 696403) (lf 696403)) (node (lf 2023607) (lf 855785096081817648) (lf 2023607) (lf 2023607))) (node (node (lf 12550627475) (lf 864793387533336634) (lf 12550627475) (lf 12550627475)) (node (lf 4362592315) (lf 1135006070465789992) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 1044936277747367944) (lf 614427) (lf 614427)) (lf 3457297)))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 918839888039215168) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 1008911876090232872) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 6272631652368769122316) (lf 8389369941) (lf 8389369941))) (node (node (lf 900803498022609030) (lf 3359067) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416781) (lf 7379508356586416799760) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502109321) (lf 7822257255745224917044) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 97867541135396) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394254614662) (lf 819738698689306648) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284441139) (lf 7822230218754297856024) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 9298086856935755857978) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315726417) (lf 9002758795676143108132) (lf 7315726417) (lf 7315726417))) (node (node (lf 2080579607) (lf 1008900885470511148) (lf 2080579607) (lf 2080579607)) (node (lf 101717107974297) (lf 7379517371482252951582) (lf 101717107974297) (lf 101717107974297)) (node (lf 729111) (lf 16376291444) (lf 729111) (lf 729111)) (lf 16846250171))) (node (node (node (lf 10000343173) (lf 3326259) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 927851487487967304) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412128261) (lf 7379508371979579588652) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517712) (lf 8560081960708442816524) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1140957195) (lf 3309933) (lf 1140957195) (lf 1140957195)) (node (lf 8707655931444491223180) (lf 8264979093723850162192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214667) (lf 9298077846437966217268) (lf 5302214667) (lf 5302214667)) (node (lf 15638233288) (lf 12349423658) (lf 15638233288) (lf 15638233288))) (node (node (lf 79724190736521) (lf 810734797835231262) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 8264979098121896673304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223439) (lf 8265096213702441074752) (lf 6510223439) (lf 6510223439)) (node (lf 8389566579) (lf 8781695104366632828964) (lf 8389566579) (lf 8389566579))) (node (node (lf 1253401) (lf 927848737702264884) (lf 1253401) (lf 1253401)) (node (lf 67624193450035) (lf 8265006123018195828766) (lf 67624193450035) (lf 67624193450035)) (node (lf 1630359) (lf 1098994321514725456) (lf 1630359) (lf 1630359)) (lf 2023663))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 6862873421732043227152) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 8264979109117012951084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 12349194254) (lf 1892547) (lf 1892547))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600043) (lf 6641539518842936737816) (lf 7449600043) (lf 7449600043)) (node (lf 59928551661581) (lf 7822284278442500816950) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 12349489202) (lf 8389501035) (lf 8389501035))) (node (node (lf 3422724115) (lf 954870333990141982) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 9298167903037351002136) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085573321) (lf 9395920908) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135041812513980628) (lf 8707908129171172032550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969822186296669536392) (lf 927848737836482614) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389091373) (lf 918828887084204072) (lf 8389091373) (lf 8389091373)) (node (lf 14564368537) (lf 6125057697579801018376) (lf 14564368537) (lf 14564368537)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 3440975) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204834) (lf 837748699420753936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535120453641) (lf 9298086849239174463532) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 96766955749396) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794823) (lf 819734300642795536) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477585) (lf 954846689523728408) (lf 4362477585) (lf 4362477585)) (node (lf 8117504253868195217548) (lf 7527136375461634375738) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 134153170223166) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5704425477) (lf 105557613084712) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957927) (lf 7379472335485979164702) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 1062965520469164052) (lf 1990867) (lf 1990867)) (node (lf 206716105818200) (lf 8781505959779352690736) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 172045) (lf 900827140340645946) (lf 172045) (lf 172045)) (node (lf 4362592287) (lf 918834384642424872) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 8781695088973470040072) (lf 1810635) (lf 1810635)) (lf 3391763)))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 927847081589628992) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 1135017065582231592) (lf 12953575609) (lf 12953575609)) (node (lf 1024093) (lf 8560027917512914272268) (lf 1024093) (lf 1024093))) (node (node (lf 80396297311661228071944203) (lf 3408225) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318390292645) (lf 9297969740255699828752) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 7527136372163099492404) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 114360215797796) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898509) (lf 878304192119652376) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619602099) (lf 7084369463003828371480) (lf 102816619602099) (lf 102816619602099)) (node (lf 936862535504150670) (lf 7527172407557188288576) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1657385143260479536) (lf 8707628904894762926116) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 2080563207) (lf 1135014320024813612) (lf 2080563207) (lf 2080563207)) (node (lf 864792845495992472) (lf 8264961087021922041886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 974919) (lf 950357389721616432) (lf 974919) (lf 974919)) (lf 14020088513050675347548))) (node (node (node (lf 11074117765) (lf 3244349) (lf 11074117765) (lf 11074117765)) (node (lf 3691307015) (lf 1135019269370642508) (lf 3691307015) (lf 3691307015)) (node (lf 117111747322053) (lf 9297969755648862617644) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 1044936278015803404) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5167521805) (lf 3457393) (lf 5167521805) (lf 5167521805)) (node (lf 3288686631) (lf 7600923328666862616592) (lf 3288686631) (lf 3288686631)) (node (lf 13758980235) (lf 9298113875234985246772) (lf 13758980235) (lf 13758980235)) (node (lf 8255299691) (lf 127554758180906) (lf 8255299691) (lf 8255299691))) (node (node (lf 114908697059465) (lf 819744752982736926) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852171315) (lf 7600923333064909127704) (lf 7852171315) (lf 7852171315)) (node (lf 5436448841) (lf 8265060189303468556360) (lf 5436448841) (lf 5436448841)) (node (lf 8389566517) (lf 7010555472807673069606) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261056275853262868) (lf 1008913530995081268) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 855786745484361882) (lf 7822338308443889827870) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 6493884492663606050824) (lf 6510288981) (lf 6510288981)) (lf 2072801))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 9297843639466133225488) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 7600923344060025405484) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 130851414065166) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449403407) (lf 7526983234382605828120) (lf 7449403407) (lf 7449403407)) (node (lf 100344827939109294114947084) (lf 8265042165009354391606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 12752191550) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 94568939094056) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 837756396002148382) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912724066449) (lf 116010825908236) (lf 114912724066449) (lf 114912724066449)) (node (lf 1135041811574325428) (lf 8560081977201117233194) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 1008906383028650038) (lf 253979) (lf 253979)) (node (lf 532525) (lf 819754091852234792) (lf 532525) (lf 532525)) (node (lf 1008925627771322520) (lf 8781388844198808289288) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293449))) (node (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 927820693310341136) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 6863008549512073887796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 878304191582781456) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 6715389545532692463640) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898083468) (lf 9298023806540972556346) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 129756331606096) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283283) (lf 112163272884264) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 9297933719155262193694) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 14161362986) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 8707908134668730171440) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399830) (lf 954865386523361338) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 1135007169977434152) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403)) (lf 3473689))))) (node (node (node (node (node (lf 1106053) (lf 3440925) (lf 1106053) (lf 1106053)) (node (lf 87421510402190) (lf 1135009371618508858) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953575607) (lf 954865381221548072) (lf 12953575607) (lf 12953575607)) (node (lf 1126020867216195738) (lf 12349177868) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 110510650499205) (lf 3539285) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 6715389541134645952528) (lf 3020251173) (lf 3020251173)) (node (lf 114912455614661) (lf 7822239241346715402292) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 7010555462912068419604) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 1008913528579162128) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766673) (lf 8264916047727113371672) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 9298059835337991585850) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 134155988795496) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 123156241842216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 7527082316872943042590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 1507423) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980599027) (lf 1098992670636671056) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 954870336271843392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 1135020364117164072) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 6494019602851450667020) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403045515) (lf 3539297) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125901) (lf 8264961079325340647440) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 7527172400960118521908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860233) (lf 12349390886) (lf 860233) (lf 860233))) (node (node (lf 44531361882121) (lf 900827138058944536) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 8264961083723387158552) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 7600977398250670227520) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 936849888569327652) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282175639) (lf 837768497676632116) (lf 12282175639) (lf 12282175639)) (node (lf 4228341811) (lf 7822257243650597011486) (lf 4228341811) (lf 4228341811)) (node (lf 1777863) (lf 1062965522348212272) (lf 1777863) (lf 1777863)) (lf 16980549853))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126455045701766) (lf 1135023667417153620) (lf 126455045701766) (lf 126455045701766)) (node (lf 125907571875973) (lf 7822239236948668891180) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 8560226075896518934540) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228259855) (lf 7600959357463881646096) (lf 4228259855) (lf 4228259855)) (node (lf 1679437) (lf 7600896327959819272246) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 12349472816) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559497) (lf 878304192522305566) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740197) (lf 9298059816646293913624) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 8265096220299510841420) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 855785095410728998) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462613) (lf 837769597188259894) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 9298113863140357341214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794713) (lf 91268592222216) (lf 794713) (lf 794713)) (lf 3162371))) (node (node (node (lf 13745036271623) (lf 3490121) (lf 13745036271623) (lf 13745036271623)) (node (lf 7181131819) (lf 7084261372214724771856) (lf 7181131819) (lf 7181131819)) (node (lf 13490512007) (lf 7600959372857044434988) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 936849887092932622) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080514063) (lf 3383707) (lf 2080514063) (lf 2080514063)) (node (lf 1450033) (lf 810731499300388888) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 7822347328837284118582) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 15973417070) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677893651) (lf 100060054863912) (lf 1677893651) (lf 1677893651)) (node (lf 34638307680295) (lf 954849988058611742) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322190992) (lf 1098994316951322636) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023667) (lf 8707718980185845383210) (lf 2023667) (lf 2023667))) (node (node (lf 10671579283) (lf 1135014320695902262) (lf 10671579283) (lf 10671579283)) (node (lf 1024045) (lf 927840484519739432) (lf 1024045) (lf 1024045)) (node (lf 680011) (lf 9002758780282980319240) (lf 680011) (lf 680011)) (lf 3375377)))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 900825489529700416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 918839882200645672) (lf 12819325087) (lf 12819325087)) (node (lf 8389402717) (lf 127552744914956) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379382255801213173892) (lf 3473751) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703013) (lf 6715425569931664982032) (lf 3288703013) (lf 3288703013)) (node (lf 128107132035269) (lf 7379535397975390371892) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463))) (node (node (lf 927820697673220230) (lf 810731499300347928) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12886352016) (lf 7084360455804573614104) (lf 12886352016) (lf 12886352016)) (node (lf 114912858267791) (lf 9298077849736501100602) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976881) (lf 7674593222366639472676) (lf 7449976881) (lf 7449976881))) (node (node (lf 954862087250813060) (lf 138551552344104) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651826838) (lf 9297969747952281223198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 15570985064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 8560226106682844512324) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 810742502000967812) (lf 1008913531800387648) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 6715425585324827770924) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 828759097855049740) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3309923) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 7527109330774125920272) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 9298059832039456702516) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 130853024677926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389090457605750796) (lf 1008913529116033048) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061901273753084066) (lf 7527109335172172431384) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412361) (lf 7822347334334842257472) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 8560226089090658467876) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 864790088998453300) (lf 12282224791) (lf 12282224791)) (node (lf 3959840795) (lf 7527136360068471586846) (lf 3959840795) (lf 3959840795)) (node (lf 2023635) (lf 127557510299752) (lf 2023635) (lf 2023635)) (lf 2056439))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 6346364587667236257808) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377182341) (lf 7379535393577343860780) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 91268994875406) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 2886000655) (lf 9298167898639304491024) (lf 2886000655) (lf 2886000655)) (node (lf 59928551710733) (lf 7379562420672666271798) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 129754184122416) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845489248256140) (lf 927848736225869854) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322573477) (lf 9298086838244058185752) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858317001) (lf 14161084424) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664461493) (lf 8560145025396877279270) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828746454143238280) (lf 864791188510081078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 483381) (lf 837764092583575592) (lf 483381) (lf 483381)) (node (lf 729113) (lf 104462731952136) (lf 729113) (lf 729113)) (lf 3293443))) (node (node (node (lf 13745036271621) (lf 3457357) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167038635) (lf 774698303698042896) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 8265060173910305767468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789794827) (lf 810727101253836816) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477609) (lf 900803493189976088) (lf 4362477609) (lf 4362477609)) (node (lf 130305886822541) (lf 9298113876334496874550) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 127556100358206) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3556974613) (lf 107214866432040) (lf 3556974613) (lf 3556974613)) (node (lf 11437512780695877238806) (lf 6715389548831227346974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 679955) (lf 9932791828) (lf 679955) (lf 679955)) (node (lf 16577781943) (lf 936849889374634032) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 837769590141796392) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 1062950676256882696) (lf 1007643) (lf 1007643)) (lf 3490065)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 918841539252813888) (lf 417827) (lf 417827)) (node (lf 4362592305) (lf 1135012667535654952) (lf 4362592305) (lf 4362592305)) (node (lf 761941) (lf 6493992581253686394892) (lf 761941) (lf 761941))) (node (node (lf 900803498022609028) (lf 3391835) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3020201997) (lf 7527082309176361648144) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 8264979113515059462196) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 12349374500) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 819738699561877528) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 8264952076524132401176) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717199) (lf 8265096210403906191418) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315726385) (lf 6494019616045590200356) (lf 7315726385) (lf 7315726385))) (node (node (lf 1677910023) (lf 1135001672419213347) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719513) (lf 7527091324072197799966) (lf 106115288719513) (lf 106115288719513)) (node (lf 680007) (lf 1044951123033391140) (lf 680007) (lf 680007)) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1008916280780783688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 8707655913298387664908) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167489035) (lf 3285391) (lf 5167489035) (lf 5167489035)) (node (lf 1062946280693907596) (lf 9297996761853464100880) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7181262859) (lf 7822347327737772490804) (lf 7181262859) (lf 7181262859)) (node (lf 1925227) (lf 104465013653546) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 810737553727979550) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 9297996766251510611992) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 9298113881832055013440) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679253) (lf 9003056033251550101540) (lf 7852679253) (lf 7852679253))) (node (node (lf 13745439023113) (lf 954862082686615587) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 9298023791147809767454) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 1099008065611399276) (lf 2023575) (lf 2023575)) (lf 2023615))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 7084234350616960499728) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 9297996777246626889772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 104463134605326) (lf 1892515) (lf 1892515))) (node (node (lf 918813498284261508) (lf 3539321) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436175) (lf 6715326495137909162008) (lf 7449436175) (lf 7449436175)) (node (lf 100344827939109294114947140) (lf 8265006136212335362102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 104465550524466) (lf 7315742797) (lf 7315742797))) (node (node (lf 82814444134824463330082835) (lf 1008913529518686238) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 774706000279437342) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912858284177) (lf 14161117196) (lf 114912858284177) (lf 114912858284177)) (node (lf 1135041812513980596) (lf 8781695105466144456742) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684850667656) (lf 954863182198259747) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1024059) (lf 954857684640038952) (lf 1024059) (lf 1024059)) (node (lf 15101272265) (lf 6493992579054663139336) (lf 15101272265) (lf 15101272265)) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 864770297587630096) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874309) (lf 8265096202707324796972) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 97866467393556) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301723143) (lf 819734301515366416) (lf 5301723143) (lf 5301723143)) (node (lf 532529) (lf 1008889885857480728) (lf 532529) (lf 532529)) (node (lf 8707800064226900869260) (lf 7600923351756606799930) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 114362363281476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704687637) (lf 107215269134376) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 7527046288075924013086) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 1098994317488193556) (lf 1728659) (lf 1728659)) (node (lf 1693418338862825560) (lf 9002866888664269963312) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1279072873453092876) (lf 918841538850160698) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4228341815) (lf 927841584031383592) (lf 4228341815) (lf 4228341815)) (node (lf 2056413) (lf 78074720927756) (lf 2056413) (lf 2056413)) (lf 3375385)))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 927848738507571264) (lf 1466531) (lf 1466531)) (node (lf 12953575601) (lf 954875276826345512) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 8707601870102859120652) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 6863008529720864587792) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 7600923348458071916596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854089) (lf 864774695634100248) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617462112403) (lf 7379517368183718068248) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071971074416656526) (lf 7600959383852160712768) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1657385143260282928) (lf 828759099465662500) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3691241495) (lf 819754091852234787) (lf 3691241495) (lf 3691241495)) (node (lf 101717040857240) (lf 9297978755151535980574) (lf 101717040857240) (lf 101717040857240)) (node (lf 581655) (lf 116010826203184) (lf 581655) (lf 581655)) (lf 16980599029))) (node (node (node (lf 13221601413) (lf 3277117) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 954876383787122766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 6863008545114027376684) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1062950676525318156) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288686607) (lf 7822284257551779889168) (lf 3288686607) (lf 3288686607)) (node (lf 15772278987) (lf 9298167918430513791028) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 129753781469226) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 878301993499017246) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412501) (lf 7822284261949826400280) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 8265069196502723313736) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564565) (lf 8560081975002093977638) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330573011789929414664) (lf 1135006070465789987) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 8265060166213724373022) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 828739306377019400) (lf 5973385289) (lf 5973385289)) (lf 2072769))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 10920940892388331929636) (lf 711647908646338576) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6912860231) (lf 7822284272944942678060) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 134149948997646) (lf 1990851) (lf 1990851))) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600015) (lf 7822131139562495524888) (lf 7449600015) (lf 7449600015)) (node (lf 100344827939109294114897932) (lf 9298059833138968330294) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 13154844740) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 107213926793256) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 864777994169024542) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085556881) (lf 950367282910494732) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 9002803834970951778346) (lf 2023543) (lf 2023543))) (node (node (lf 221203) (lf 1008913531129298998) (lf 221203) (lf 221203)) (node (lf 1024065) (lf 837768490630152232) (lf 1024065) (lf 1024065)) (node (lf 761931) (lf 6494001586253917896712) (lf 761931) (lf 761931)) (lf 3391755))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 954842291477217296) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 7084369478396991160372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 127553281785876) (lf 16443613413) (lf 16443613413))) (node (node (lf 113809185431691) (lf 864780748316999696) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 6862963498122637312024) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 7527172404258653405242) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 113260637044776) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 6715425577628246376478) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 14161412144) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389615675) (lf 1098979476094484530) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777399822) (lf 954870335869190202) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405495) (lf 864793387331960872) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 90169349013516) (lf 1728667) (lf 1728667)) (lf 3490073))))) (node (node (node (node (node (lf 1138821) (lf 3473693) (lf 1138821) (lf 1138821)) (node (lf 104464276209814) (lf 1135009369000796218) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953575583) (lf 1008908577555300392) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 104463000387596) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3359063) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251149) (lf 7084324422609508073488) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1098979474081218580) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955783) (lf 1135014318145765392) (lf 113810124955783) (lf 113810124955783)) (node (lf 12886352044) (lf 9297933715856727310360) (lf 12886352044) (lf 12886352044)) (node (lf 100949364644900102929432590) (lf 7600977394952135344186) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407344877774) (lf 130857722298476) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954846693886673028) (lf 123158389325864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 7600869293167915466782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 14161526846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980599019) (lf 1062977067757174888) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 1008911876090232867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 1008922871206674472) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 6567806579146423091212) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 9297978747454954586128) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 7600959377255090946100) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860201) (lf 104464745218086) (lf 860201) (lf 860201))) (node (node (lf 44533509398541) (lf 918841536568459288) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 9297978751853001097240) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 7822338327135587500096) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 1044936279626416164) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546515) (lf 878304193998700596) (lf 10671546515) (lf 10671546515)) (node (lf 4228341803) (lf 8264979101420431556638) (lf 4228341803) (lf 4228341803)) (node (lf 2023641) (lf 1098994319367241776) (lf 2023641) (lf 2023641)) (lf 16980484317))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 8707800028486463782924) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449600049) (lf 7600977371862391160848) (lf 7449600049) (lf 7449600049)) (node (lf 59928820162635) (lf 7822257256844736544822) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 104465416306736) (lf 16040943819) (lf 16040943819))) (node (node (lf 792713258540826760) (lf 864780749256523806) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716973740181) (lf 7600977376260437671960) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 9298113888429124780108) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 936849888703545382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 878304194132918326) (lf 101715094462601) (lf 101715094462601)) (node (lf 532539) (lf 9298167906335885885470) (lf 532539) (lf 532539)) (node (lf 6510288921) (lf 93467615510536) (lf 6510288921) (lf 6510288921)) (lf 3195139))) (node (node (node (lf 22541129293831) (lf 3375437) (lf 22541129293831) (lf 22541129293831)) (node (lf 7181000715) (lf 7822131135164449013776) (lf 7181000715) (lf 7181000715)) (node (lf 15503843527) (lf 7822320301741961707564) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 8560226076996030562318) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 878285499884830736) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477613) (lf 819738698689347608) (lf 4362477613) (lf 4362477613)) (node (lf 130306960662733) (lf 8265069186607118663734) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 16376070260) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3556941843) (lf 107214597963816) (lf 3556941843) (lf 3556941843)) (node (lf 11437260579116744491030) (lf 1008893184392364062) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008921229322158224) (lf 14161133582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880247) (lf 8560226092389193351210) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 864793387331960867) (lf 10671579275) (lf 10671579275)) (node (lf 11658900736126495391788) (lf 954862082686615592) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 679963) (lf 828759097586614280) (lf 679963) (lf 679963)) (lf 3408145)))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 900825483422752832) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 927847081589604392) (lf 12819292319) (lf 12819292319)) (node (lf 794717) (lf 129751768203276) (lf 794717) (lf 794717))) (node (node (lf 900799099506311300) (lf 3490135) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288702989) (lf 6862999522521609830416) (lf 3288702989) (lf 3288702989)) (node (lf 114912455598217) (lf 7527109350565335220276) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 93469494558756) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394321764490) (lf 810731500307120152) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105564995944592) (lf 7379508360984463310872) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967695) (lf 7822347331036307374138) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449944145) (lf 8560036937906308562980) (lf 7449944145) (lf 7449944145))) (node (node (lf 1237015) (lf 878304193461829676) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 6863008537417445982238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 15839420524) (lf 729159) (lf 729159)) (node (lf 2056379) (lf 8707908152260916215888) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049378) (lf 1135012670153392192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 6862999537914772619308) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 7010555458514021908492) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 7600896307069098344464) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167996939) (lf 7822338320538517733428) (lf 5167996939) (lf 5167996939)) (node (lf 15638249700) (lf 96768432144426) (lf 15638249700) (lf 15638249700))) (node (node (lf 10035389090457605750792) (lf 1135014318682636312) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 7600896311467144855576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 8265069192104676802624) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 8707800041680603316260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 878307492533633076) (lf 12282159239) (lf 12282159239)) (node (lf 8254873651) (lf 7600923336363444011038) (lf 8254873651) (lf 8254873651)) (node (lf 1728663) (lf 950373883335802942) (lf 1728663) (lf 1728663)) (lf 2056431))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 6641512492847125954576) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 7527109346167288709164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 93468018163726) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449436199) (lf 711652306692849688) (lf 7449436199) (lf 7449436199)) (node (lf 44535388872717) (lf 7527136373262611120182) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 130853695766576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248256136) (lf 954849988058570782) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573461) (lf 8265096191712208519192) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573325) (lf 950350789967396872) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104664330421) (lf 8560226090190170095654) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972861642219094152) (lf 878307492667850806) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389091381) (lf 864785690750451752) (lf 8389091381) (lf 8389091381)) (node (lf 15101272277) (lf 114358336749576) (lf 15101272277) (lf 15101272277)) (lf 3326211))) (node (node (node (lf 40134925950981) (lf 3359055) (lf 40134925950981) (lf 40134925950981)) (node (lf 129204227498123) (lf 810727101253877776) (lf 129204227498123) (lf 129204227498123)) (node (lf 1646665) (lf 9298077842039919706156) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723147) (lf 810727102260609040) (lf 5301723147) (lf 5301723147)) (node (lf 3288670225) (lf 918817891967893528) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629901) (lf 9298167919530025418806) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 129755123646526) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704458261) (lf 105557411561507) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503480342) (lf 6862963501421172195358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1745107) (lf 14161182740) (lf 1745107) (lf 1745107)) (node (lf 1693418338862825560) (lf 1044936280431722544) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 837756402512576650) (lf 900822184887795747) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592311) (lf 864791188308672552) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 8560226073697495678984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522833)))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 927847081589604387) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 954873077803057192) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369933) (lf 828752500785184780) (lf 8389369933) (lf 8389369933))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 7315234853) (lf 7822230214356251344912) (lf 7315234853) (lf 7315234853)) (node (lf 128107668971721) (lf 9297996781644673400884) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 104464611000356) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 878301993096364056) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319406406334308386) (lf 9297969744653746339864) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532684431) (lf 9298113878533520130106) (lf 131405532684431) (lf 131405532684431)) (node (lf 7047094321) (lf 828755800930730020) (lf 7047094321) (lf 7047094321))) (node (node (lf 3691192343) (lf 1135001675037114412) (lf 3691192343) (lf 3691192343)) (node (lf 106115288703129) (lf 7600878300367170224158) (lf 106115288703129) (lf 106115288703129)) (node (lf 679959) (lf 950356289538883622) (lf 679959) (lf 679959)) (lf 8389615733))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 8781442889593360089100) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1140957189) (lf 3375473) (lf 1140957189) (lf 1140957189)) (node (lf 1062944631225090188) (lf 7379562399781945344016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893214411) (lf 9298086853637220974644) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 107763548586026) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 810734798842003486) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187621) (lf 7379562404179991855128) (lf 3557187621) (lf 3557187621)) (node (lf 5436465169) (lf 9298167925027583557696) (lf 5436465169) (lf 5436465169)) (node (lf 8389566565) (lf 8560054953404329705510) (lf 8389566565) (lf 8389566565))) (node (node (lf 1261021641035644936) (lf 954862082686738484) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 102816351084699) (lf 8265042151815214858270) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108004269683425430) (lf 76974940848136) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1958079))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 7526956208386795044880) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 7379562415175108132908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 114358739402766) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228177935) (lf 6862900447727854010392) (lf 4228177935) (lf 4228177935)) (node (lf 100344237589254090412032012) (lf 9298023804341949300790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501029) (lf 127555295051826) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 810734797835272222) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085573265) (lf 950350790235832332) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135041812513849524) (lf 828759099868315690) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878684850651272) (lf 954863182198366262) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 532533) (lf 1008900880973791272) (lf 532533) (lf 532533)) (node (lf 15101272217) (lf 828752500516749320) (lf 15101272217) (lf 15101272217)) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3490127) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 900799095143464976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 9298113870836938735660) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 12349243412) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301854223) (lf 878301992559493136) (lf 5301854223) (lf 5301854223)) (node (lf 401425) (lf 1134990677302902808) (lf 401425) (lf 401425)) (node (lf 8707854109071898132620) (lf 7822284280641524072506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 127556503011396) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190675) (lf 109964249595944) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 7822194193255813709854) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 14161313828) (lf 1744981) (lf 1744981)) (node (lf 206716105719896) (lf 8560172052492199690288) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 1302559) (lf 927843788759089210) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 954863182198259752) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 828740406157099020) (lf 1810587) (lf 1810587)) (lf 3408153)))) (node (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 954868679756480547) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 1008918473160097832) (lf 12953526449) (lf 12953526449)) (node (lf 15101305037) (lf 6494001588452941152268) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577771) (lf 7084369458605781860368) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 7822284277342989189172) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 864780748853870616) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602945179827) (lf 7527091320773662916632) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071971074416623758) (lf 7822320312737077985344) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1657385142991847472) (lf 8560081973902582349860) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10268893331) (lf 819754092724666420) (lf 10268893331) (lf 10268893331)) (node (lf 105565532897432) (lf 7084387480700872769566) (lf 105565532897432) (lf 105565532897432)) (node (lf 974871) (lf 950367285326413872) (lf 974871) (lf 974871)) (lf 16980599021))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 1008919579315667022) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 7084369473998944649260) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272273) (lf 8560145011103226118156) (lf 15101272273) (lf 15101272273))) (node (node (lf 5167489029) (lf 3506545) (lf 5167489029) (lf 5167489029)) (node (lf 4228259879) (lf 8265006115321614434320) (lf 4228259879) (lf 4228259879)) (node (lf 13893197963) (lf 7084387493895012302902) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 130853293113386) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 837756396002107422) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557072917) (lf 8265006119719660945432) (lf 3557072917) (lf 3557072917)) (node (lf 6510223437) (lf 8265096218100487585864) (lf 6510223437) (lf 6510223437)) (node (lf 7852433461) (lf 8781442903887011250214) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056275853262856) (lf 1135006073083625524) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1126004372998078618) (lf 9298077834343338311710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 729173) (lf 8559919828922833928200) (lf 729173) (lf 729173)) (lf 1843393))) (node (node (node (lf 13356032135) (lf 3408201) (lf 13356032135) (lf 13356032135)) (node (lf 10920940892388331929608) (lf 6641539514444890226704) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 98531217785703672605851654) (lf 8265006130714777223212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 8560027918612425900046) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 11142328842870677880846) (lf 8264852997332330070040) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130306155323595) (lf 7822338321638029361206) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 13960151120) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 98966985670696) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 900806791724859422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085524113) (lf 1044951121422778380) (lf 123709085524113) (lf 123709085524113)) (node (lf 974963) (lf 8707664936990316838954) (lf 974963) (lf 974963))) (node (node (lf 221195) (lf 1135007169977434147) (lf 221195) (lf 221195)) (node (lf 434221) (lf 864790088797028392) (lf 434221) (lf 434221)) (node (lf 1007709) (lf 828753600028393480) (lf 1007709) (lf 1007709)) (lf 3195149))) (node (node (node (lf 110510650499207) (lf 3424597) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288703019) (lf 1008885487810969616) (lf 3288703019) (lf 3288703019)) (node (lf 99135754527523827993837576) (lf 7379517383576880857140) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 129752305074196) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 878307490117713936) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477609) (lf 7084324427007554584600) (lf 4362477609) (lf 4362477609)) (node (lf 61028197556295) (lf 7600959380553625829434) (lf 61028197556295) (lf 61028197556295)) (node (lf 909415) (lf 134154378182736) (lf 909415) (lf 909415))) (node (node (lf 117108257235077) (lf 113262784528424) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 6862999530218191224862) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 14161428530) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255332411) (lf 8707718984583891894322) (lf 8255332411) (lf 8255332411))) (node (node (lf 10551960982613777367054) (lf 1008908582051905594) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405471) (lf 900822184887795752) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 91268860657676) (lf 2056395) (lf 2056395)) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p43082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2e5e590eb22162d52890c1db223718bc88d511182de06ea885d111179e442c88fc1db223b18bc2e2911b8c1e18dc44c88e510163e761fd8f9ca23302ec7075117872e075a7d4c7631f5144463178faf1016239444c9111222717143078636a1d743ac8899115979a1ef41ea8bd8a227101c4ad878f03d243c410490cf200340041e0511197ae1eec83550eb979e43ac887c3c7179943ae8759108a21b0efc188836aa1d706841cf90eaa2171efc5eb5109881a3eaa883c1810b1144162e491038d4a1dda880c5c30a8a18ca87fc1031f9143f60518020a1f7166c24050f98cf608ba87bc40321ea013c10550f58806428c83481e5004143ce2e185470c6943c62da90ef87fe3eaa876c60f212142ce420884911ca228c40588a1216607ea875cbcf060e0bd476250498ade4122874d091032622940fd8815909a2052873c61f0aba1902872c4091f55438e4678836a1c3183c2e3909121bf06ec86ec89d21b7233c3fc50d99082212447288a3101622840fd85e10c6d429631581e30c6a2264472819307f24292853d0a71015435e2878706a1ab1e343c58660a1a700e40c2801701b543462b9878b0e5d433e3c7840d0f714336081851aa19315bc86450cb88b216da864c6230b11431e2b78588a18b10ec2c250c38cea1bca860c4a909f142fe2b78584a17b228c45050bb82b60caa85cd0790fed42de7dd81ba812b06ac23285b68127024c0028094a16b18bc07281fea167164c31b50b1877607b47ff50af85ea105a856c62f07f207ea855c31b077542a618d83bea14f239444c50a5901607ea851c403214306b4103509f83ce03ec10250818b8215ac840509d9142228c424509b86360e2284cc11703e9425e0f48fab077e069c0d6832ea12b05d48425093881206b47d550918b8e18da847c4610949423646f88dca11702ec36d8e0ea113120c843c87d10bf237c42f50858c2a15ac2dd857f21073f747d050818afe06ec83fc87d11be1fda83ec87d11be203283dc1a503a1204e4518812a0f3237c40150778ee641d645088a311a541ce40588e5108141c60d2876b071141be0d08faaa0db1894835c3dd17b141a60f38206844b00bc11250678c4610ec2c350658b9a06fa831c4bf1f891a6634d86990b6d411e10c839906fa16dc34d9046a0c3195c32d815f0661417e469905d91461ff282dc0a101a5416634185830eb5415e33a86aea0ab19dc35750538d860284152827681bb02ac30240d981b2001c06e50518d8609ca825c21d2095413e3418754a09b042402b85b6916b20641f3883d916a20f2825c15b069e400a824c61d0b11411e02f8244a08b029c13a5043843a0d24394832e90af225c42b50418cea22ba81fc83b07cd138606d84e109de181281ecbdf078e2f7281dc6b90dc1106620c830ca073119401050378ca219243575035884615e421b503382b6062a111c20f0ce20d0411150318ba216da363c0410d8d40be35e86f2a05b07b40f580208fbf23643ef502b91ca23223e2c7c5000540a60f583be8f8f1f1c00150278d021bca458c8c71161115e21384ed08ad4096211866f0af210e2416c5d10b111ffe46b882c8fab1f543ff5023884e115a810c05f0b6d231645a88c4a03f0164122501d8482090c007864f04f1207e321881f11b222a240ec8d71039406e10b80430d0e08ca457c68d0d5d1f4632187d1115d4066214805b0a2e1a5423650178de2405635f86c10c09404e3308021047e1984010876d035e0e32808c7290ea913ee10b90110462191432384faa023001400382450c9e09d2807c6930d5d40363618274a017109c021868708a5402621380430d0e1152803c6c30de913ee122800f04e913d627d85f309e940164638852a0071ca419848ab842e010c3438230902f231c40b47cb8f9622ac3215001814e3ffe36482748df718742e786408def1bdc32386fa9ffb1f947fdc8e51015044630084f2821f043c0078110958b1ca41a6875895872b142a4853b15852b167fd8ac30a522b127fdc5430a6e34e2563c53b0d4a3e3a561cac70a5e2b0a7fcc0ad0c093fde05386c304f13fd620b8ff3919a233c4224ff18d4a1a9c5af4fef91a23fb645e88628d6717542af86408d631acc32286b09fd715bc2e785b69bb309441248dd89fd3153c248c4b70a35121e24884870b6d3f9e36487069fcb1b2c13a47938f261e443304fe39f720834253c1e70041128625385a509411b1e21385830d06115a362c6c70d8a18127f0c5d903a53f7e2ec81d49fbb226c7edc8df10f93f660f380ae9faf18542be8fd583ea21fe43f88cf10093f4e30781f50c6a3f4640188df11353f3e36d8cee9f9b12ac26b4fcb897e148243bc5b70f5a18123e9c7d310ed3f2623084b70a9a146a7e3c4610a3d3f1623085530a353f0e3c487aa9f831b2413c4fbf8ca2195c39687070f713ef60df8fbb901623943fa43bd8d9a18120ebc1d70b5207321ddc3bd0c060eea7dcc1a703ca08327dbc6770d593ed637186e90cc13ece1e383db18a53ec61818543017604b27d7c62f03b63e8a7d6c6e50dd619827d5c1e9040d3ea6189836a9f4f108c2a2853f08693e962e687729f470fc47ce4fa18c5616ec30486369f3f081c0f281849f3b06740fd4f9b8c56152c2e3863a9f33182c31585411f2f171c31940a3813e028c3024f9582b60cba7c9c03901a9) (q (ReplayFast.packedGroup 6 0x64c0dd45898ade18942c4518982da06ea8c1c1ed097618128b2c849100607341f99164a30301c40df517f85e21c7a401cc5f0b8a183c424862f039a200c54386371142227445188cf11a61fe48c08aff061e0c042a586a71afa3b2c76486b10916125c8bf8776a2f715ac0b1857e9007317c2e2860f109218bc0e686371132226c450889d11ca237c45188cf1016200c43e88d30ff2460c8c08aff23121a9c04485d903b618bc3bc87770e62167c3b181f9187e037c0d28fdf039e0e4c0b18c3103ea45ec0588c5d029215bc2c2848522fd46260e6884918be1714307862f0c6e227446787f923022bfc8c188611142228c469889b11be21f462b86b10a8a1aac8c3cd8d0ef21ddc77087310b361d8c23d8c3f085a0e4c618917b18ba174c2c25185807e08c28c1c8490b8a183c31786371142228c469889b11be21f444c88e51016076c0e685f70c4a31748bd8c310d4e1ddc317859f0ec607ec61f83e9215146060c99154a2ff1d743b185b7034a30fa8bec1d7039e06941cc4f9d8c5e3e728bdc56b02ea1cfc2bf51798bb202240a8814f013a036c01e8039093e45de2d981cea2eb12047f687fa90931eec424515da2ba2342441c8a311051fbe42687ee9bc7016c0864ddb9be6376c1268de2a2e71fd48b8c8e510dd42a63c490a8a01b00c406941c1843640320dbc1c10b2606da8b7c5350c1e18ac25591690fca1fac47288bd10de227c281858f0c6945b62c9859106dd45ae2b585bf02ea1cfc30a857ea18b15bc8625169817614ac09650678ade419a8b3c6ab0b9201d422d8531090145961769128a2bb1c7c45dc8bd117521263c481cd10922dc45bc862b0c1e459456885c722ba1dac20587b90dfa424445086a705fe228c46988bf0ef21c7c38d87310a7e1b448a38b74a2bb07345b8916515a2171c315915d16d945968b08b6d08160f5c5b59163863645128b0c62b0b8a457688991578ec6228445188d322b144a6315912890931e2420681e9077e087480091571092454c1cf81cd22ba311a8afc4410b0921268ab8789081a07a41df821d200221241e0515d85da0fbc1838f6aa2b7112c0224849843a07348ad839f0c56444c45088a311a621240e685c505da105c1f78afb060e1a9c3bb875d0b3e433c87086c903e609d40508e2ca2b708740f4840d03420834053862b2226228445188d30b8a09d436490cf0eba45663538776a2af317c3c481e9081a0efc10e9001187e18ac0e685c522a62bfc0cb91550ff2233c44e90eca2ab06ec0df816302da05bc03b8c3118ba315c416c56f0c4a1d3c41650018ed640048675153881a41ba8a8c2391e7544462e09110a29f152c38f51078ade1894883514d84720dba894d1292225452e1768416905722f44155149832e0db412981bea28f189c3d55145872641c246ec56f220d0e1e1c388dca0031e3c20581e9200244525ebc5cd17ad450e2e6861b0ad605bc39c857f227f44dc3b94bcf8ad605bc5e7513b830605ec0105115835a443e0f4820ca1cb16cc2d88388a0ef18943d55073817607d2836c4b70c0941ae30084f89dbb05e40104bd98b8a3e8439f907697af06ec82f8772870f237c4654385870a16d41c34bcd8c2a05bc0c9908092b743ec3b741cd839a256c88a4bcb834a2f262e981d092b707345e5895b179a2f641f18bc907220c6c1fe876b0f1e1ee41c483870d2e06bc1224bd58bea17dc1df4bd38ad62f3e39c857e979b1ef40e64b5583f62b8e8398416839b2f3c0e6906a94db1b6c78041cd8f7607324aec50f021d07365e78bd70c56444c44c88e510160734571895d16aa076c0c983f303f525765e581ad20d907365eb8bcf12ba2f2c0d290e516aa076c76e913b14da2f4c5ea81cd07ae2f245e5895b078e2f3489f831b006a0d625eacbcb07260f5c5e44bd38c56444c44d88df10fa200c30785c51796256c0b183c703ea2f341eb80bb0f122f245e9839302fa060418d8bd50ad6443c2bf513b979e44ec8a1513f86360d7489f8358a2872f2c0d2895b078e0f5c5e68bc907260c6c0e6835d06b2020c89fc74d046144ee3158bcf2226226c46f887d0c1e17144ae8bcb12b6058c1e38bcd07ae1e245e4839302fa060418d8bd50ad644fc2bf8bd3221f1cc43d5835b0dd208c2872cbcf17960694836d0e5221d25765e7895d0c4241aa4aecbcf17ae18ac2e29113113a233c3fc906d12ba2f5c3158bcf2226226c46f88031796069489d8b5503b63b7453686071796189c5e980bb03ea0f1c1eb87a502c62f345e4831b07260d724aecbd70c562f3c889889d119e1fe42e2895d20db2b8c8a181bb02de41b45ea50a18bee42828a1c18f032644ec5aa495d97ae2f3c4ae8edca283102c84d4edda0d62f3a5e8c76b0f7125765e581a50c0e2574313862517a62f5489f816302ea2f241c981d103ae17640418bd108a210bc76e513f8ad62f2c0d2862b2226226c46f887d0b8a15f41eb842f17922f441c9913d81123f7a89dc5f722622f2a89cc7090f3544de7ed88caa26b020c03e8020958f1b6c5635133835a17dc898c40f040d20d64728834a25f232c3b9502b8ee640ac41a512d88b6221e47288870b4144ae3b287690cc144a684e84168b13174c2c451278d621a94770484b909a212a43ac8bd10e944960b787392101448e03981bea2170fbc315911321d722844518849215d) (ReplayFast.packedGroup 6 0x47a62e386358c5618d28f3c017066143162e886232189478e0d08206a3c31d8c7d24fa38c5e3e8a62bc62518ad461e2ec9186a177087485d5025805a4092822c21b2089407e10c901e9fef086c7fb4ac58d0a2b12801c21d2005476634b8fe69fcb086c7f24fc184363f0211ac217046908ce10b8232889f109c2274455884e1152397c5730e5d05862ba8160845f085c1174231842e08c2116c2170459091e10c824684e3086c138424584320912121c2190485090610c82408b1b15bc2c645878ade161a2c5c56f0b15130e21584c288a3109c22851b3813e3e4a229c42708a511b6214846c84f3086c13c4273843609ca13bc21b04ed09d610d8274866308741984333843a0cca197c21d065d0cae10e832a865b08741964f95843a3e5261fc5d5187d44562049114a1a31d9486850538436414a27dc29b09f546a60cf81ce8a7b14f48d9519588c616da8afc1f90bd6140a876c4610aaa1292848c1971f2f171c31581bf21ba3e5a843c4b709ed3d1e84f802098c300c40454c5f8cee1d4c32886ae98bb065c1b74c578ade1d2c8af4b7184723d1a57fc17123511616355858494db11842db48e383a207540bc9134916315e46d348a186021c7a429c8b110a5218638f919510c1220e44188e290bf217c434487d8dfa1c623fed08708f50c3e3198c610c3607345368aff061e1ff462e85cf0ba2317c62b87f98c564244450889d1146233c46987f918951ff65e7887d11be226c3fe8c570baa317c543c62b21d91ff603b86ab23c50c3e5368aff039a18cc63091e10d4e1ff48ec8c5d0c3a18cc0e686fb0d661564543830f06022dc28ecc5cd0e722f3c431d1370ef11ff60e686a70c6631848f08a6d15fe315c03b91e318ba18742c2c56f00ee17348ec859f0b3606fc3fd87fd117a228c43188d308fe1de421687310b09479645e859b10c612028f1c5cd02de2f3c8f1887d0b3e237c3fb81bca3c7173439c8bcf237b44dc3ba4c5981f603fc0104bcf8b9a186c5e74c4b8b9a01dc35591bc94db18cc53685d70f8529b63198c6114da0f546254c3f8c3e15643204c318942127c33b86910d5d2dc65438c6118b21bdc06c86db017638d2536c1cd0d4e47843198c6116e2187437d8a6d150e0c3c1808ecb0d62156462c86f70db63b32536c1cd0d4e318487386b318b21bdc3588a6c96e3454c5b881db039a1a9c3198c6118ba16fc1f18c3122c630fc79f88c9101723944058f9ca3c318cc3e146378c5618da8efc1db1f39477602084a0a3b71d8c3b951d98ade173435591d70eee167446888d3117a228c43187fd08fe06dc21681630b0d475e2e680770d5647560df91d3a0be1dda8e8c61f0a9e13c25e5c39303022f2a8e7c62f032607ea87cc5450e3d200e10b90f88c6718cc1e38802989f1a9c8d24803900618cc62787bb18a5313e0e683c70c561e0c2e2911305fe1a9c450912911460fa446988bf0eee1de43ae8731189e473637e87b8a397058c86351c98b2646928e3c7870f0a1982627c71f0e3614fc3689147189d47162a884f0a38717dc30187aaa38308e479c51bf919e2182426d0dd036d20264268808a37b468c0df5187834202240e7515587de105a417c8c7105d316e83a8776932302ec7054633839a18cc62d8990a1630bc47b74c5b95fe18ac2e686a721da228444e88a3119e234c3fc87770b3e4552319c9910c662dc431781cd0c1e171431b88a11146234c3538f3f187e06943b58c5b150e0c3c2a583011d923b2c6be86b1091617642db4c5b8c662dc430781cd0b8a18bc31b88a111461a9c45f90b118b614cc380917ea1831c6428086d1218142c63198b710c1e07342e2862f0c6e228445188d30d4e3cfc61f876b034a42c42ec808908c2155425285b7093e19e42fc86af0e0a1462858c63316e2183c0e685c50c5e18dc45088a311a61a9c44e88cf10c2226c46f887d18ae1ac42a291bb2162461a8ddc6a7237311ec8dbc59b0eed18ce31989918f76317a319c783039a18ac30785c50d4e18cc543854b060218dc45088a311a622fc79f871f187e1bf4437c40f17a118ce0e686a70b8a18ac0d089910c0246dc62b90cd18b614cc319889911422394451886f11a63cfc3bb8c3f0eba166c20787b904161bf406f8506a19b11842aa90cca36f1a9c2e2862b2202151445088a311a622fc79f8c3f081e1dac3dc91b58dfa45fa79fc7630eed26464c881cd040e081420787b701fe040c61f83070482316c178870104723cfa8d9c6ab00ea10bc24151918ba646428d8c0cd004115f62b5857ca35f1a9c8d6c2ff07e646928d5c16d0c2a46a639f9080a34f18540b7908096ab18bc5aa51a58c5e105c420884511ca233c40588cd03f6468e2cf8776a3431bf47e3519f916e1c7a41bc80f119e20dc8a6519d88b612028cdd1710fc9200e3dd8802a0e7186483951998e42465e4669195919e22e28c2c21706b545963d184f4a20f10bc23d50b18c4e189462c842f18b9264e2fb87aa90930d6c8c2835c900721240e6880322ca0fcc0ed89930f120f5c61c9107188e1dac205831b0f7242c485451078ec618bc7d1819d1016203c47288cf108223243fa8837082e0dbc128824f0eee1dc483285b90b7e1cc4582910718e91f3600188970f99458e2059162a327183c0ed90e98c5e43a28c8c74f220d463e1dd918d83da3ffe10d8ffea317))) (q (ReplayFast.packedGroup 6 0x4c8e8538fa0a6430bdc072812ea63f16d4106531d80e61a9492e50b587f642d298dc6a7060201c412f53198d9a02b413a509b8b52169c1fe909aa62f078c98ac3f903f94c4e0f490a8a62300ec11a47dd8fba000a987c6bd0cc14c3683a91e0a6170c6c984c78f077d4c1e03892cd11a641740df529381ce4a4c282530581ce07e2981c1e307f2473a848c0712121206e42c881aa6031c143818660a5ff19fc22952fd83ce041410252fb83b607ea97cc47b1fde1dba97bc46d0b6d236e46d879aa5eb46f42bd52f38efa17ba978c8890eed4bbe027810c8fe71fcc46952ed9ff645c494cd29903f14bae8b4870d09b54ba607281fca5cf15e424152e58cee3edc971c6510ea94b8625d84f8a5bb183c2e292dca5bf205446a4fd19fa218da96ec8d3217a18da96dc1a3011d4b6604e80d2a5af1e3c3dc52d59dce0d0474a52d38f061eaa968c4610a314b3e0d281d4a59b1a9c3bc52cb8c4643242c38731085a47a2964c5e909b54b1e44491bf23d1494e36d925309a94b1625585eea587169c2da81cea58300f422852bf8b6a074295ec60109ed4aee3418454a573116c88952b78c1216ec29c842f24514ad60808020a45b48b42bf52b388aa19fc27b52b18d563cfa957d27d0f554ab620587b892b701d4355895aa5571b4439052a9a14e18d2953c3270e5d490e8df888924851d6e22d875aa54b1a1c81152a38ec62f62950cef91d52093474d529f8b6a075294ec875113d4a6e0d081d4a533167428152978a4e444a431c8630afd4a561fb81e323d54a4e2f581f8a52311842b251cd87d24732947c42d251b1cc485f528ba0f207d2935c0bb24d54a260318128a50f065c8885285885a135a844c42f0c2242242be513fa27e15fa941c03d08a5220e441879aa503116c073928111bd47de8fb857ea50346fc240527f89b6494e2f4879a88fb172c398858d085a494c23e527d8bfe13e293dc011030949e643a8810a4ef471c30252758e6245ea939c2f70e3d49c60dd926f8b3e1dca936c037006213d2935c61920f220fc0fa85eb09ad49a601c80d2a4cf12e43305265a2d61cfc89f52638ece0c7c39752618886127a92fc56b094a128422c842d0fe23f6c2bd525da48e417c79f525b8cee3edc92cc6510ea548660d49218a4af029c7ff48df901e21cc46f5255a48e417c8f052538b3a06fa928c6d10e39472e39891caa49f1b1428a84c2a49b118428d524b89a61c72924c4bb09e5491e0cb81be8d3b1a7486a5245806e1142921c73924831a944ad523f8b361dba91ec2f7025d48ee33e86f291cb06bc472506381fa418a8b2d0c50876459291cc19303b607e291bcffb113218da91ac6090e723e84919cfdd0af548c6307863703b622647fd81f8a45f15f4916cfdb113618da915c42f0afa13544368880a413182439f9208a45315f47ed889b0c691ff6308842f0ffa15f2913c701244b140438c87d38fa622fa42fc47b10be1352911c1590409487690e87b8a443069c010521f8db61c7290ec6fd0a0d238e38088e2a4371d3c2c65219863a058290bc68308a5485689b857aa42712dc28c521188b6141a3adc7010a0d1d5e3ad86490ead44be2e087390c2615fc8408fdb0b3e44ba907c4ab0a0548362f58502a417182439c92098c6a3f742bf5207834e0582902c6c50e0d45d68ba81bea40716348058360a4030ebc2f750d98c3205bc888842f21b147fe3e6888ca3fb19e422951fb8e1214028fcd0db111217348d19110a3ef41fc0dc51f5a1ca127a8f4d1e90edd47ce36d8718a3e31a94241515f9112457c8dc842d0e6216328f7c0430d0e08d28f6d0750c7547a62cd847aa3731a943bc515fa37e222435291b8a22712ac28050f78c1e47a287ac31b070943ce85f90e18082114a860d0c10185436683f857c889f19e422750c18f921f823e3c7c70fb142ce230849ca14b1cc43cd5051806600dc2c3501d835e3f5e02a85b69fa703f40104fbf8e62058c2c54dd9807e162a472c1a90041238e31690c091bf18b48af48d98ba6238a46bc1ad21e9233e0d690f6919b18ac87048c78c56436245ec62b216522b62b58fd6915318ac7e948a78e563efa29ec5bd0a79228e2e390a4912f18ac87942258ce6089244ac62b2225224e10d901c9123086c828488f849e37620fec62f03f918ee315863a862f085418b4319842a0c62134c21304d110d62118434886f108c21b4439884610e2113c20f044d140e31685028aff15ac2bf457b8ad615ea31cc62b0c710806317820083f318bc0fc41ff8c5e07fa284c62d0a11141e31685068a0318b428045058c5a14123f9c8a30fe51fb645187ec90cb228c43247c9918e1f22445c8d911151f1e46c87c690a32364428486d917a21b23f5c8bd0fd5208e45e882290b7233c42d4821919e2082444c8cf119921a646f88888f9f237c3e7409b91be026a41fc8df10d117be47285ee82ab23940aa482791ca209a3eec83f0fb9216641f885888bf225c22f47db912e1f6a321c8d70c851f1646b87c48fc7235c3f14643914e190a446c8ad0c85222e45486428bdf224c2f74889912a17ba2d0c88d0b41217644885a090b7222c2d047f3911e16823f8c8890b41117e42d845e8fbb217422f41558fe205523e7c7f302a9026e3ee809a80071f3c00147c98f92000a11ec211047944063159100a3d706740fdc62f03f5) (q (ReplayFast.packedGroup 6 0x170c2968634a8ef05640528020a8eb170c31d5473966e431459c547180b24d8aa37c58f0b3a18d485381faa8db06b4201820aa8d7172435292c6a8d3174c041817f039d519e139827901420ae224ac0370cf2125422954658d4e1a9460c4f079e0e3b3c38a8f02a8c70a8401d80daa8c327744c386a704723d22a2fc279055d37ae7938deb04963d229f9c5c527e618eaa2ec8bb113d4fce9f9889e9e13189431390229bbb309c8338c169bab1a945f04dd39baa095c128825b1ba537566ea8259049a37726eacf091ba9516e34283530eb13d6e7ad827f051a3c627adcf1f050a3d6a70dd45b1c660a3470d545b852a0a3c78f54598d4e0732a2bc03301213c6e1b0815b066538ae7158287052a3c6a715ce2b050a3872a2acf7f074e3d7aa29c007002e061aa28c0050022061aa27c5c50a7e4ddaa26c9c5138e44aaa25c01b001a036a714ce291eca0a1c7204e2985120a6471454498d4a28d2a23c69f002a0034213808b09461a944bb544583de1812a21c013002a44aaa20c681046150fe51a852f147d50f63f788a4a6ab16ec9aa53758b8a4dd43ba543b8d4e2f6aa1cc0bb026150de307942ea86b1a141175433807608b2954d2a903f150c636482729e13094c784542f8b8a1a9c62dcc5b0c6d50b61fa82391d4d50ae11c8ea4a853005c0c55427a17e062aa12c1030e0d508e39f93a0a8431a04117541f8072062aa0ec73b1669295e2a5853f14ad506e2e28636a83314142ee8634a82f182c31a5415880e2232a09c60b0a7e18d2a08c107020a0082a07c03d281b027406a540b995a50261ea8c8ca80f028406a54058b8e151c039863b21ba491aa01c03f0b1950063b18b7ca7ff00fc0218586a7fb194c32c8706a7f7316c31a53f98d1a1ab49fbc6470e0d4fd639893c0a6c7091c3b486970f7147b607687c4a397222486d91caa0cf17142a291ed220508562e890c520ce1cc40b193628423084410a836ca7e722ec38e530d8b8a18343cc930ca7e34fc436e86db18694fc665986df18754fbe9c1889aa7db07b413a53eb8bca14029f4c21d04360eec4d253e7902221d4407862f01ce116c42d85e50a054a2e945880ca7cb17340dd531d8b9a4c728e5c5cd239647829f1c8892209472e8e581baa7bf173c30e93dd0e523e549ef53638ec64d8a9f0c67d0ea94f6e85f93db218d4f7e3aa86830b0d4f7686390bf02b64f6e0208184a7b317d42fb83c0a7af1a6412353d58ace4f442b253d3897e00829e8c5d120cd38c606a8543017638c29e7cffb106a07fc160836e9c5f07cc717538985823ab29c0c64f0d594dee01c803d0b0d31662e6937a911b4ef462c84a7a77a082c10481ab094d12b601d938088bf151c9c4404b8bca12ac2568887111a012c22f534189b613742569341086d4f362e38636a7971e6426d53c983b6202c7d053c787fe07a41df53c583d208229e1c5a90b66128a991d32323d54f068f09075150d4efe0c991f6a73311a4080851a9d272e142938b868d171a2c3ee4e759cea0ce49cc4e759cea0cfc74953bd83ca069c10347418e824212916c6092459481e40d843490730794903481387ee06747d481e31072204c10053bb834e43ba9dcc19326a14d3e05b934ea76f079430253b58a1e15929d9c19711994ec601880d4a75f149c9d6c4ab0a094eae19783bea7531cc45eb52658b7e499285bc1db0b9a05b41fd90b6a74f039417b812ca74b07ac197522b8e5a0cba910c1ab244147ee29d84ab23f648aa99dc45b07f64cea3f9c7f30eed4e8e2ea855f09494e862df91bda37a15fa9cfc1db239d21f6368887ca73b173403992469f5306747d4539b8d1647fa99dc0f7267608029ccc3371cd93ea61fb8fa8a16f067485b91eaa72f1d8c9b253958f1a1ee27fbc2af1fee0ae29c9c73b0e7232e278acf15051a0a1414a8e249e2b4e4c70a82871e294e4e13f828f1c254e460ab81b0a71f00fc11ac68504691a462e28690a71b064c85b91cea7170104811538980e63e5a348c5bf0b9a2d3a24bc497091616da347c6910d1e16da9c3c6090afd4e1629d9088a70720fc26d4ed99db24db619d936ca7031a041568234a1bf437c7cc536f832e06ea76cd36f1db14dfe39f8611227d4df6217857ca6f71a9479f53798e7e2a6a9bbc77326eb41d431a53738b9a222486d87770b3e06ea7f2c3bf1fca0eea9b8c00704e94dbe19b8ea0a6db0d04749536b854a07029b4c03905714d9e1368660a6cb16fc39c8613227d4d8e0cb8bd6a6c31cfc39d8b50a6bf16a4103535d8e7232226facdf51b82048c728535b8a9618e2986d30d0c6d4cce999849ca6b30ff418d8bd4a16b067485a53579fba45aa9aad0a72649063603881b6831306340048188a6a7150405d88a8a3ef05bc4665099a53a141a442c7390ee520260c981db0b8205bc30a91f70afe21ec4428ffb101242640fc535182da23329a7c0bb016610d442c8002a69b00ec069534b814e00829a4c7d100ca000a9a3c6d323fd4d160b7912ea6873e8444d8fdb179d4d06321884e9017202c44c533f83e6136a8c6c31b0f1e4c2c3b583bb231a1ee2813c6c3204d4cf60ed8f9d1ff62264543533ba4f2141a99cd0db03714cde0508274a66b12dc9808518a66700dc811533188561812997c6850ea54cb607b81f8a65701d40975329885a13ca993c8a50fde04ba992c6090c69) (ReplayFast.packedGroup 6 0x564e32486570de156462028420a05718bc815558f8b7e172469f558daa6a44d2ac5c73b2ae156262939416ab0f1d8c0ce8bd6a56b04040a740d78142035a07ec0fd2569561613583c0ab07406c25055818d0a08caabfc6d1057155f67fd90b4aaf719f43a955798ec6222487191e106d61cc4188835c88f306fc23c8edeaaef118481855758b8a182c39f9232aae733740398aa685d30394174812ca1bf065c86f55718b8a18dc44e888921b649c2ab7c10304114a462519291094155b606f8520807b00f4250556b88c2536a264d08d1fb6185c2df87390af61324a9652338a7210bc9198634aad31a143aa55678a3a14842308568aacb19f4ab1d47f272a1bc27fcc78f1ff20f02901d203218d1326264879aa40717449015561842e0d62aafc73f0afd557634f84a4aab7462c86e93ccaab31b4439887aaa113018c0b19088aaaf41440e755558e724bcaaa9c73f25e5547e380954f0fa61c7257fd51f0b3e2bfaaa8c5430e02553c3e9921eaa9f1c049d6554d800a001c084554b8baa154c84752c981ca0fcc57181fea393078c1f691c925910bee17f82fb039946668cc877685cf0bfc17352c983c60fb45aa45df8bbe4b22aa4c331071d2bfe3088afe91171b6436a888aa3ab17348ea4f7f9db60e9c75943878ede0e1c3cd4f659eca1cec39c8c9e9ecb328c39f8d349ebf3d7c7b283ab1efd3d7e1d383a51ebd551e21485710b6d55163059100aa8715bc31287830145550606280cb004146a62e98179235148562df9214aa7f415c33a86f4aa7b0c84a9dc19f02c154e62d185af03a14afe2d392beaa6f068c0305535843a08641c551778b4a45daa99c46500c153d6044950129e954c6252849f0cf2408aa97c04f0062023a6b4cd690b6d54b62b5861110d1527e0d2949e8ee31dc42c88778a11314ec3529088a5e718442df86a5085e485690a8778a057078c9794fa98ec640ac7d4544f8b7e513aa95c36106b21ca41995529927624f4010552792ae25640105525834602040e7524d8aaa4932a91c6db0d4a14ec255845b244954862ea85530c81547e2e6817126fd547610582090b5217dc320551b8b4a1902a8cd0c729b21cc421687791fde11eaa8bc5570c8216942d4851b0c020812a8ac61126f9544e35386a515d9528e10c94a2a89b1daca2655118ec650ba8c4c1972311543e2e69180a70b16f49c252558b9a4952a86c5cd2599440e2e19102a4bb173492e52098b8a4822844c5bd21111ff62de87fca373170c8dc4d3b8a6634ea985c677115d069e0d38204a46b16ec91a524788164c2a3e7c5cd1e7d1a0e2e692468adb15b43e741558ada055222ac68308a94e460289390a8c70284a315313806a08b2898c0a704e1426e1c8909a881306b4898422588124c4a107c20f044948a62dd86092451542e0d090eea9b3173ca6c538f86ae4e3a62bc5d118ad434619190d0a24b186c8925509872a0694a4153d38a3e147423493d2aa0f44042a2889f11761c82818c56f20615416296845b0a01493e30280a9249d45063b5914080ab0154244846ca9d7150426e94eb2649540e0f487890c4e181291ec073247953fe0d081d5213e44d26f9c4270852194c32585d11be5270ea7f89b90e72270aa80c6530c961abaa7fc73f0e762912a7ec397084153ee0738e6aa3a3109c21591d0a9f3173c30e90bea9ef109c215861f0aba13c2788c4270852194c32585d50abe37ce357849c9bb737cc6ed825304b23c42a74c55b29d15396213865d0c96174c2c390bf03021d52a27c73911053c3e0318146924b1a944924df39be63d541258f329bc31d8c6e9c60b289d223e6e994e5111e3c3c12a8de0a9eb109c21485d9094553ce9e18fdea9e3087c14b8e2aa9df519c15854ed8ae210a4a71c76b29c553ae436889ea9d3109c21494e78112176424f54e59ba637a478f824b1e79538e0d285b6a6ab4d540fd54e1835a0e32a6fc40520e1537650a842f1449536e07e84bf0a3547ee22d86190b9610bc0b7857d0ffa21ec8b891fa9107184c441857ea43f150c90f54d98c3a161a22ac58308a9482e2e2920aa9af18e485381fca9ab17343b181971e7e232441a836c88af0d8433e83590e521d4a01ec03d0cfe115aa69c007022553461a583bea99f09c413980072985533610e821b07854dae050936aa997193c13a54c9918e105a173c2e70399531e3428230a98b19ec118544180765102a61c647046153060508270a97f19eca5ec03b046152ee349824286331c9418c54b98cf652de01a82308deb193c37a54b5976210bc5d554b385461eaa8eac19323a952c634b8242a95f05dc90c54ad80b20902a55c033011d52a60298244a94f014c12054a580a61a4c122520181d203945b143ad875a4802a51c245002a1982a50c053047b1a5c1224049809208f2a4fc39303a952763738660a93701641c65499814e3f02a4bc1db0c1e07d2a4ac5c50c754c962dd9324a92730541ea8bfca9230e5c0e850b18d2e407a1b4c6a721610d9e1b4859f06cd4e460e19390a91f0d6c2c18358a91b017c02c851aa9171b0c14f9044a1af1af434b90d6a913123c80554878bae439aa42c7010a661412a41c5d703a15206394832ea81b00c4099940c9a7314fc69c4d3b8a5214bc69d4d398a66151469c547f8d7a1bc2a3ec44709e149de3139276a8f715fc43f9072a8f3)))) (q (q (ReplayFast.packedGroup 6 0x47246448473197a1714b4d87310ec6105465990c520ce32b2239c3d707ba4724644819d0ec6105465984130c5e30fc30f8cad0b925a2c37d86411976175c2b58b1707361a9492e8edf08e61fcab45c5230aba153c54d968b196d47268e48e80ad1f033c0a851c987ae0f74b478c97082a32cc61f8cad0d4a0bd48e4568f87ae0f7420a8cb3187e32b430f876b0f1e102c96b86fd0d4a5a5432085a30bae2c5c0c996a52d1e32dab52ccad2c631a942979630ad2b148c2ae854f15365a5465b551b8c3e153ca8d9212a9930bd4a6456a38a9e1902b50c55f0df55a7e2eb8640ad3b111ca7c569ba3b623244698ffb217a3e8c2f08636ad33183431b56978c1a4dde2e29376ad2b0c0c22d969381ce5a4638f87d30a0d5a3e25b860503b25a361f982f516a95a2e07385c90ec60fc40ce93e703fd5a2638392d6a4df164c93756878ed6069496b850b0b6d4576b2c82ff0d4e457220ac3d7082a5a161ee95fca09f161c82790c6ad031a94913441587ba1052b3fc3f303f94bb69718fb7ab461c1a227d0190b6d1056b3f844f07ae32f437d85230c3a173c9768cad1f6e10546444fb79f5e59e44074415995a102c3b592d70dfa1a9437d85230c3a173c26296791f6e22e482490bf2c12010420a91fd1dd94bb629181db0d66154c54d8cb701760c0c25580e7025a4bb43f256798d4a1724444928f0b364412b3bc3f31dd93ede352873125c61dc47db88d11dda22ec20a9608abfb0f1c64b51af83b643661f981fa889f59fc2274e8188261f0a227c3dd089e5a02587c6b11e09113e8d78757089e062486c87391d020f8c0b792f3161d43662df83d7195a2c5c0c990d8889f0f748d784c503b60f5c65e8cad0bae10bc29d86a52cee113cb42935d2cf20fc40ce95fcad0b1a9429d842f0b7e13140d287fd02c6073c35892451ded02d605a91fea35f46bc1ee9680a35f46bc0c483dd08260f5c58b968382de0e8473b51af87ba46bcb40c3d7197546be1ee85bf0eae5a0439f81db235e2faab40d68108260e6477356819b2617640d283d717d61dac53686a7196e3c1429484971dfd59fe209967d8c621f0a907c527241d230639087ef118159ee35386a5181559d62179674acf31ce439f85bf0ad618bc9ae8a9b0ec606742af8557195a32dc352845b0fe556c60b195b0acef184421786a523d1592e255964aaceb16fc308857aace7068c26e5671acae1812b32c7391a314e4eb329393197946563b6919481af0a8406b556d895255b2b37c76b08164b5ab36c1a50ed60e4c81884891fc147a62e491e8ac93037cb24566b81ee140ab34c06303ad599e23085552a61599619a93930e7e352ab31c74d0e8e198297ac5bf25e959863988770acbf19fc3d5565d8a76441ab2dc16306c14df6805937d08a547a62bd88811fb63fb446591e8acb31a9c3b84ff59fea1dcab2bc78f1ff20f04b2ac6cd0985594e2958fccaca30bcc09652c985e60674964564f88b6217ab26c6fd25ad592e2958502ac930b940a3564786ea16dab22c5cf2091590e2ea84610aa6127ab20c1932c1d40e62149038a6fb19fc158527f907e423493f47fd8c221a949be87fd1fb6166c4659104ab8b173c9bd95c4ac7f0c2c76653338aa611842ea93332a9558f633f8675093958ee2e6888921b61ddc0df869f00c6552ab1cc6a5193158de68f8d2d0d4a12ac91256359ff64c0a3efc7df0fb158ce4399606a51f22248df8779251e11eab18c6b11df158be4228416ab533becad48ef8ac5b10b401b92150d3e552a05ec543017a58ae36f84daac533ff4096444f9dea113c77c562781be04b28f2d1d523ca1feab12c8cb107e1352b11c5572731588625480df1f89587e21684d4ac3b155c37d561b87f233daafec30316a90fb61f695fcac330d1c1e156178e625432b0ac7690f71584e0d784dcac231d2c863560f85e64b22b06c74b0dd61eaab05c5551f8d5826352853b0e3d581e294960581ee553ab01c6c70f55580629480f7040249e4aa752258e32489445c859b25e1465e3b891970e3157fe25591710bde165488955fd87e23322afdc64d0cbe1d52afcc1510a1e051aafbc3f307f233e2afac03b2b014b8e32292e2abe70cfc79555f18c9619743aa55a78c8a569aaf7c64b0ca61ab2af6c64d0caa1aba89fc5bf227d57ae04e95e6abd318bc0f1877d0991579e0278108abcb0e341c287670661578e3588ef6a54b010c95255e1ab763322aefc23929a95776323864f0d5d576e1a895d9807e08caaebc6df0e41575624c86b09e373c6c1ad55d3813a0422ae8c6a71dc1573e0ad8330ab9b1db43b38facab9714ec8cc55c98d1e415aae3c6b11dc10176120824300ba1a628fed1fd25ca53e2ae2c5cf2092485ca6c55c3848a01741c455c1891e414422955bf815a09e226ec4652061136626c85dd09b9480e3a79202ab7b107476d55bb80e21a9c92e55b9880210826eac6a71ba947f624691fcab6f056c1a3832eab6b056c1df55b38b7e2f4aad8c77d289d56be3408232ab5b1b0c37855ab8cee4b8c35755a98cea1ab4ad3c64f0de156963618278ab47191c32b8754ab43039c281559fab264f82acec04f0115566e32386570ea5566634294bd854e52f26f6cf871e5209646f6557b8562191ca334381ab2655ea1bfc38106fe16da46dc77d2056236aacbc7292ad1565633e867f0b19) (q (ReplayFast.packedGroup 6 0x236e8b591372cb1220e8b1907b2b6233c23f8c7c3009a175c3ee84151a3e0224a4f838787c6327a026c7c30fba044420a8921123a2cf439c86db25e62cdc35985f10be617d42fb97090fe22c6c3b1804d1652220c59d8529070e1a9c57543878b7e1ce430b876f070e232c41f8fdb0bbe07cc5e948838abe17540fb84611f8a146408087b70f6629b40d8815d077d1fc63e187dd082a044459e873925e62cdc35985f70db615ac48f89230c2e1fc459d84ab11b6491c59447f18ed61acc2f8855f0baa11848318a6d11ca0214b16849e8fbb1f0c08884150fba2ce43f883e319351fc637d855f1a36155c692845b0b921a94291861d0b9e0604a8c47dd8f861bec2ab855f0a46044420a86170fba1fc444185c90db657a437d855f0aae347425585230302302ca6c86a70ee210b4b124883882a04443e187f10df6148c2af85570fba4854b4095e90db61a94824817f23fa220a824c5cf20924b9444156818df6155c2af852303025364216968128d621ac4709252ad03185c6668d1d0db612acb1291daa42b1bec2af852317961dacaf486db0d4a4854b27c40b25ae1bf48cb52158df6157caf486a50aae48541ea8cf49107220c78255e987c63262441d59f1e011fc637d85230abe155c59b968116751f7630b85cf0e621cec82494f9085a1fc40c08c990fba32723f8c617166e2cec3eec6db0b921a94255964e809b1d8c0ce873925e61b6c2df856b0c36076c317877d2bd20fdc46d8883070e20343f88201095e12ac0b481730d4201343ee570da5ea2324216888708b2127a8a6c19d07f64532b85c3e318f95c261f18b0cae0f19fc33e90beae0b3264b81cbdf256231f2b7ec73b23b520de0ce83fb106e3e72b53c52f23ab116c43cc0f72d65044620a91d52cfa34dc43c8c3f1a461a9487385cf0aba187cb538d3502de18540ed85cd032644448d391f90fee1f547b288051fb623540fa857d0f9e02c42168cd70222491ab53d0e70b9e33ec69a816f2c77076c2e683f9271958ce01c818690f3475420a967d1a6e34ac43c8d3502de076c2e6819322221ff43fa8d231ff645c435981f90be6037c7e296071a6121e620a91d52cfa34dc69581db03261bec2ab8d312c0e03dc40ac879102a07e2b18d6792c65475620a819303b61f0c8ea90e70b9e16942ae8c3f07c6449468f8c9f0d4a58c4696951b1fd21edc38280df03f25c04b58880f19a622243e7563787f23bb2b18d6311a3d47560c9912523a956a6205969aa42b1b6c37d85232df947560ed87c3032610541f1921523aa349c64f86db2b521acc2fb924719a61d8c7ce83fb101e5804b1d8d2cab53349c2e68d1f0d4a14ecad485571a5a1c04b1b51d58f86105437d85570abe148c30e85cf0c36076c2e681932d4e5c0c3529679101e22e40fc81fb0e321c8406f83e90dfa0b9496b875d0eee4754469806320ba051c0dd81632b895c0e2e68d1b1a3a5c140b1918b2e061fd2b82c4ab29b210b426a88672e0745c4b0356a783261b6c68d96a71a49485690a970187aa33da90ac3d50df6155c2af85230c3a173c0c98cf12d4e33d28c7c40b248e0c6c8c792d6a0571b4436e84f5019e0c3a3bcc77d0e72184c2b592150ef210b446488cb20564234254879b0da213c2b7fc67f0de55bf6255845b244d1fce2e687630fe55bee9e88355218912462a88490adf30fe45fe56f78a4e03dc9d656f58e62162ab1ad63511314a162559284ade72cdc9df8d1eade31d8c83356ef9f3a2c6ab76cf9d19995bae59c87f918195ba632786f2adcf15142998cfeadcb50ec3b856e1adc2234aac6c393034a075c95f958cadc71d8c9bb56e1a17a5a52b6fd01b09f15b7622484f29f7b064c7de81f8adb7156c21d84f2a1d3183487456d987225642b6bc3050841556e306955a8ffb14ec3fe56d5809e0082442c5bf1109572e2e495caa4a7185c92952b18b924ac2b69c5bf0e72476ab68c0bb1c095b3e0c9819d164d54f60f5953cad9b1a9c5fd52b3a56613ca20ac3c708295b260be81d6882b3a0420a81db07ba5b242eb82f5234a0fcc20b8b55108221142cf8ffb111207f406f80e501ee2a9c67485570c8244142f98fc519b93bde3588f051cfa07cc2bc8e0d1dee139496056c983b60f7417a91a5164e064c1f98b54a34b0fc40ce8b54882b5b2420a8bcb03b60f748b18d170b7e0fcc17a91a52d971a9c60456c987e6076c1ee82f516aa164c0c996c7a34a1a9c57b56c58066061ab61c55d0df5530ea618274ad83031c0a450d9831e4362b14d62903f95afe2a38130ad7b1d44223858cad7712dc2a884f68cd719ac11356b982c64dcaa64c5c507e20674a64561982ee05f4a9885b3207207541359618ad6f10b490a507b872641eab5ac26b07855ace3809690ad57439c2d485a70b4a168c2ae861f096e546c382962329b61edc3d7860503de0c74b55564d8eba593292dceff24b63be2b58c5a90b4e0c6c80f838ead5f1bf4b3756ad80b20422b55c245071d5aa69bd80d4ad4f116cb3c80f711bd5a96221905126f64ffc02252b98a4a4ae2b4dc31b248e0eec10d902cad0312ac22d86db2d015a562e29698ad17058cad9c6132b654f3e3558770a39314bc38f48c7819e13d2239c43b0ba240e403f849e882b0f5c1ee91c919121d8c1f8819d08e632f42e288c7082e105465d8fa1279e226220ac3d707ba) (ReplayFast.packedGroup 6 0x3284b90882cae73064c5439193113a2224b9597352e6f058c46657358ba2189441690c72c2e2f7ab99c19303b6473c8c9880f1a66436c8885731a18e16342e8900aae5f0bac8ea572d88921632b95c3f919e15ca630481710e7e55c28e6c75d23995c9e2a2853f1a355c9633f9022ae4733348838cd2ad1f2bac58d968f1679575e17c95d6ae43058cafb938cae3f00fc0c5571d8c4e3f0a956c76b255911560208454ae171d8c88256778ed6463a8d6c5450c750fb6831970b07da11bc35891ad009a1eec352967717f25c6e3b18faf25bf4b7c882570ba35a013483187bb2e155c6637e90f98d4a43e2b8bc587242e431ab8ac45b28ea22648b89296ae27226444e8ffb1112468c0fd51ad87da1aac2e491acae23189c06786ef2d755c3622d852f2d2146b60ed91aca24f0e84893570b878e301ab84cfb50f5559de2059676ad6f158469c8ef8ab1f0e3c34b94a2aa7b151477c43ed809a1eec1f650d9804240b4051860501520522655c1772a792d0e7fd884111c50fb60ed90d9168632ac2ec8089009a0fb43c497092d6e5c2c17a91a52e1a0694205913d039e41240c5803f2b1d5c3e0a381510aaa044ab5bc04d18ae0c9cb5b970aae1b0f5c643570b87ae2fa2b84c1db22c60fcc17a91a516aa2fe42c98c4eac93058c45450d9968632ac44a88991ff6226c83c81db011243640b1949701620fcc894964903f943660ed85d921b2073ab80c5d902fe5a92b5bc56f0bb202241cc8dcb03ae05fc1198e9504960174752558f87e637346c38e97208e092c75350498ed615d40ac815b14da4122193c1a508161dacb3592d70bb253b43c4856f18ae189481884dd28d229b4231902d0d8a41241938660995701341f68b4320c632acb5b8cda9957076c0ce876307e23ebc8d283d7101e32ac44490e323220dbcac7877704a23062b5bd16307ae32aab55c1a50ed6102cb3592d70f1215bc31285d329da16dc816869508da1444302568f8c125442b40c325031559ae10e8219071d593e205876b25ae15bc0d285d30b6e40640e7816329da51a431287892c9e05240a780b12a86036c155829d0f560f041dd81d92cd61d143a5821d260234e2b35c5c51151593e2e9856f08165a1c2b05625828e054406f85230a050fb65a1962520c60f1c026964f03b633241f6819d0ec63ebc8d283d7101e325444490e323220dbc68a85bf0eee0944603564f8bb20224a4f964387ae3252b18c6a70e3d58b6255966a9f5316fc39f8fa8ac4b0f1c8318d02ac33517438f52f38f7601325a1c04d0f762d0a92fc7312c892d0e5a1906325e644dc92f95cb87ae2c5292fc04d03b60fcc17a88e3234a21045928ffb24bd56c60ed816d27195466820930b1f854bce83192f327db0f1c59952f3a0c657dc0c982f525e54a9e3a292a6a5e7076c5aa525f8636102c854876b0776076430092d703f607f40c780df071e49348ec525b878e0f5c585522781ee2bc290ac6a705fe1c7a901d3010f7147f610e821b077547a62ad968ea0ef1d3c83b51af8c4a480a5a1d063168644de0c9908983b65a32831c8952057229442588e387e642ba46dc31b248e102c9f683ba88e3064c8d7411186360d7a026c415009a305420a804d0222335c3b184711a6a220e2df88638d4e220a3f8c7630fe24ac2088c04d082a11c469a811116821f0ca4385d71a5618444318d2325e63d94a4f908920f5218e0d28d350b7e02242ec949f039e30547b281630efb1a9c4314471882a01340888b410f86521c69586fb0aae34c42af8d230a4618742e99630809b013447184708ef3018c0b181d68c2702242ec949f1826236c6504471822210542388b1b0ef25c22238c111082a01343e18c3f166e1a942ae877d0b7e1ce430985770ad618bc0ce87630ede4bd4464888708e2496a3bcc111082a01343e18c3f166e1a9487385a70aba187c3be87390c2607dc8318b3b0a5e47a4216902b0ef2593c59447798d4a16fc3bc5063a1ce1694a8d8fe92d561edc38296b08efb01343be88e3a90e1f0a405c73b1112476a3eec5c510165a623bec04d0222105459e96c30f850e0622d847b085a238a026c111082a18bc3e187dd009a2ce469385d70ad61ce42df83811a361a943be8ccf033a1d8c3b788c91ff6221c22c845b1a4a155c32085f307f6146c06f81fe8efb1ce4606877d193645ac89b93ce8efb458c1c3c3d519e50e0639c86130bae02248fe8ccf293e303446d8c9a809b1f743e18415009a0e1c83187390efa4bcc1c0477d8e72175c30b86b30abe02242fa85f723fa1b6c3be91772aba48523bec9cb02c6513c3be8cbf2e160f94b0c830ea42b45dcb5b849ea3fb02242af85bf0ad6175c317819d0ec6497c3b9869f2e190e0683187dd082a1b6c39c86b118161a9c78283811e01418e1c387dd082a334c8318d1f18221a9436d876305e2572a831c7c30d6617cc02680890abe10543ee838719a630443538bd30b1e418c69692d12a96590c38286790d5d418e36d85290956489a5e9c6a70ec6220e79f87f1919220d48a643878fe2555402687dd082a0e1c8b197008fe31f0c02687dd082a1fc42df87390bae069430b876b11061acc2af80890be217d42fb949f039e29b40b18bd31fb6232c3b8869f094201040c5815b07aa41243538bfca0931dac20592d7071e47641e248838e72302c36d88831932))) (q (ReplayFast.packedGroup 6 0x1aac8db9722a6ab4d543fa55198af239f29aac4390726220e352846f2b8d1fd61f687f526aa220c60954b39a5e0fecb00488387da10e404485d9293e33543b1804d2322220c699535583b61714307863711323fec7ce843901121764a4f83ed199e2fbc1f6843901121764a4f85c50c6e227c45d889922e23fec02687830d4e50bc29f875d0b3e166c0fd81f907d2037c3dc86fd252e1c7c66882e50aaa053a979d6011a5d47761e8830ea39f1a9c79f51ab8ec645328b2c19f02ee073a856d42f17dd1fd60ed8439009a46441f68d211a3e3e8444c8ffb0fea0fb46908d1b009a10e40ed91911a3e3e8429f889d11121714b9593550b3e302c353876f0e6214fc68f8fa1113e22ec44d8fdb20f2186460586b11df23bdc17881630e42525c269857c8feb458cb7646bb8e62374a21cc04d0f7601343fa83ed215a2ca43c48439161a1aec0ed8b3f0b8a183c31b88991136227444f8ffb1fb6222445d916b167a459435285450eee167c3b181fb03f22c6c59492ad231f1bf48c75165898a51cc398965915d542b63fa83ed08720f345864439809a1eec1f687f508722cf430a85bf0d76076c0268b3f0c6e226444f8ffb117642b45949165166e1a942a296ef0f064ab437e917f15d54596b77855b0f06247c491862708164ab485481ed03d62baca8c86a71df214cc59d8fc902021c1423080212d6210fc24e50ad87da1fd421c8b3d0b7e185459f8637113a222402687830d76189c8b28b370d4a42b42cf876f0e620f443d586ef061d45963fa83ed0d7610e459e85bf0c2a2cfc31b88991ff6076c1fc81fd01be3f2407b8b3aa15b16fc30a8b3f0c6e22647fd81db215910e63fa86bb07da0134b6184c50e9e51cc35287830b922474490891f1246189c59f860f0c6e227c45d854508720fa41fc8b291f861b4437186e922ca1c6221cc5c90c1e18dc44e91bf1112226c83c88991ff615dc0ed81fb03fa51bc2cf819b0332120423d876f085a009c337858d0872058c427949701321f123fac04d0f761fd257fc16f0afd236e0c991aa8feb236c3fa846f0d621a9457f47f58fea236c02686bb0c4e0fb48e751d787a233e28e7c76b08de176c3c1973307d21ee437e86b10d4a36348e78c131a6601dc0b78dd11cfa4074a2b51cf8d4a17343078a870ff2151444d889f18223f6c45d816f0afe556438c518f858a1c7a3fac04d07da1aec3fa88daa2cb1bf489587b8a24f0fe465f47f588de449c23786270e9e1ac43528aff0ed61fd47e186ef231d2bfe1cf8ee08feb17340c981db2df2304c03b81bf0fea3fecafb91ce91b70fb446d819315fe45940c483a123ae05bc73b4aff832646849df8c1319aa1d8c57f51a19a6630448b08cd2a2cb0fb4026878311b65ccc1f491a10d7645942ad862721524ab40f5951925e605bc9df8c130d4e39f40c3808523b94bce026878323424ab41f688db2e660fa418d83bb0d921aec3139519215207b40c98d3318221a9c466827503e6033c70651d79a664d4464f51d387f2464a8d0c3ed11b65ccc0c991a123ee57da8d0d61b2e654596b798d2091b7064c35d83ed009a236c2ad93d1218a058c3a79165119a033c650917587be0c3a46dc1930c4e076c6908a8723264d4444c8c991ff61d3cb958fc30dde1b8c46d96ec8d774bcc35d4aff8b9a1a9c8e991108d770fb435d8b3f0b8a2ce430c8637113e22ec0268aff23421e0c575853f2d1e1a9c8ba51a18d760fb459f8b3915fe2cf457583ed0b8a186431b8b29113a46fc0ed91a1166e14e4355842f236b11ec1fc946ea3430fb42e286190c6e22647fd8b29113e22ec0ed853f0d4e0fe40fe80df01ee0bc459d871f0aaa468257fc3ed0d762cfc2e28b390c3218dc44f88bb113245c47fd81db009a2bfc8eb8b372dde14e43128783255a1bf435291b50e321d2c36887aaa3af076c62b853f2dde46d63c1891f12461dac95692a72602581459d4aff8b8a186431b889d111222647fd81db16522bfc59b83f903f6167c8825175a36a4ab257fd29516361dac2b785d107f207ec0fe818f01ee29b459d48d58146036a3fbc16310591f2e0f984d88907151424146bb83260fb402686bb0fee183c3e587f92dd630440b792b68fef1a942e691748f9718942e68a870a8a5cdc8af889c8d77475c1d185cd0326076c1f6804d0f2a18bcb4d973307d252cc5138a2b182634a469986a70c322bfc0b791a723f2444439a873d100a22e43fb87d503ea3f6c46a80c107ce15f43bb883b0996133c26987610f9654b435d8718a967064c9a88a87113e22ec44e88890c1e1e0c8fb88cd1a4e304464f81630a7e1a9ca88950d2bae334c398830f248e0c6c08885f729660eeab4dc7830b9a064c0ed96b7182634843538c572d360e846508ee102da1abc9c687690d1a0fa43dc569b945a17340ed882d0306058c8c5938d0faa0fa446a8f3f0eee33543ae96132d355ade3078a87113a2224b9b93510c4a1e0cb9a8c0b1422283464c86b10d4e54443a796b7199a43447e192ad2b2a4c028ebc3ed2e4217340c986a52df245d66098d2923ae01dc29d859b22e95be630791930ff25be2b90c3ed2e7201342e6819303b618bcb9097332e76304c6948cf91a661a9c30c816f23f2444440287f703ea3f6c1d4857d2e7b132ca96573b832647dcb0d573983264d441e68cf8ae4317340ed97391a42) (q (ReplayFast.packedGroup 6 0x33543b188631825283e0ed843901e602242ec949f0402156c1f685c50c1e18dc44c889b1ff641e45078163292e02c40a480df03f2167c0ce90ac941f02242ec91650ab653a4a9281cf22ee063c252849f03f257b421f80df2d820082079c3ed01e6333421c8201290e34843fa93c91a3d03ce1f687f51a3e10e410094871a4203cc76b4a0b8a663472079c3ed0fea347c21c8201290e34840268627072646ec0b1816902e6075c60586b101061a9c079907b0b4a4a8a079ca0f1416131408a8551027605140a08d1d1cb23b2c706809901e60be486052a39df214cc68e84b7256604cc28d51bb9a423e8444d8fdb0c1217142bf87310c4e1e0c8b187ab19e21bbc8ee518f8bb202241cc917d227a16cc0cf849f087e062a79bd49f20f6020c03e8177004212ec06392b29daf4a3c64c47f5887208042e987f50112156c79b47f58fea10e4100948707da348488f8ccc8feb10e42e981a5009a46442b782010c4e521c1f687830ed616dc3fa85230ab615446908c9918161ac42e286a703b6183c31a8ee1113a227cb89888911760fa496687b90e620cec37e8695217e3b5c38f901b00aa0dcc172888e8feb10e42e982010fea022479bd0c5087630c23fac56f0872174c0d2876b0b6e0134a348201290e0fb46908c0b0d62171435381db0c1e18dc77c97130a66347423496ab2e5508061f6804d231e46ec02687bb04010c9ea4f907b00c6058c9c24201864e08048c783ed0fea3284aa98d32858316bc0d190fc8403463c1f6804d237601343dd918f064e3cdc02683ed0872174c3128cd503b614ecb3c880f11721d8c2e486a50eee232441a819d07f608041b782c105b6582279bc04d07da463c79b91bb8f7634a28dbc4670b6d3cde0268625087206942e9832708de1724a3483ed231e46442b787830f761daca768a29182616dc35281db08b21ac429d967910e622e4b0395d71a5e0c3c23484672d563cdc4688fed090211ec031842d235242fc01087450e9612fc7d68661260209bc3674f378a76304c2e996791172575c187880f14521724237856f279e4a34398859f217e431c80d845302f219fc0109541097e181405582b305ca5824afb824504020b6c16a8f36864f01343dd8326a31f0fb48db918f23764bcc66792a31a4d4bce8dd918f236e18c419383ed0a72182caba8cd30b8a4ab631a88991ff6477a8ddd18f0c620c9c3fa85c507da326c63e85390c161d8c31a93e31139463e8db8631064e1fd41f691bb231e349c947d3571f41463e3188327009a076c2e2860b0a7218d444f88bb113a222444c8ffb0f061dac35287770b3e07ec0fc83e9231e1ee2946c6ab0eed46ee2e28c9b193e14e4305842f0c6a227444491bf23762f7a8dbc631064e0fb48db928d2de2333a946c5c50c1618c419385390c6a10e40268625113a174cb3c524b8ec6440a62dc60f18b546de02684390c620c9c31285d3034a15bc2e2876b0b6e1164352860f0c6e22742a290d98ba64a3a6e9c68f0d5d12f62d995310082127a193c7f507da0c9c6948d211942374c66a8763097a34cc2df817526fd12f61f6804d08721fd46948dd319aa06740ed8089194228a451686252352315cb8084bd00424364aa18cf907ee204c06f81490aaa4bca25ec19d07f658046978101249a068c26e84bd28854366312856f033a28a4516878321b21554a594dd388720fb43fa8ca11a52374c309cd330e7e184a6e9c3ed0872304c35380890bb206943b58a29145a01342b7862523525c0481884dd14da008422c8d2f2a8614a4b0388731112374cb2c84852519374e044815105ca21e2193c04d0f061fd421c83ed064e022468d860b236e374caac51b787da10e419380891a36182c3fa807d01060134aac96ab236d0c9e3fa83ed2496346c1f684390bb2326c0268c0d22fa058c3be8d27064e4584667477d8b8a182439f877c864f0c9c1e68cf29ba7174c3128ccd0ec6374c39890bf218e0104b2f8452a4971fd430585c5009a1e0c21c83ed24960e640eb929f255a556489e818f033e076c0c586370072010444c889f278614fc7fd88bb0d3e07ec0fc83e901be1ee40a386fd05ca1c7a956c4390fea492c1cc81d702c64a7c30585c5009a1e0c1f686250ba607540c792ad03b618dc44c889b113e3fec83c88bb03f607e4a4b83e901be02c43dc814702921bf417285230e3e1c7434f86d12c064f0a956cc0b2a223332925c7f50c161714026878308720fb40fb81a52a5a55642ec917d02c6578c82492ad03161bf40028007007218dc44d889f20f23f6c45d94972e1e0b9429f9605249615f2b02d6311821578e21c87f50bb245f40b1860b0b8a0fb4317853f0c6a226444d90791fb6076ca4b95e30ad648242be8bdf1916132c35385ef07525c4aaf1cc9f079a33daaacc5c51932302c68f97270e7e18d483a9658aa5b10e4026952d064e593aa96c439034a174c3fa876b0ade16dc22c860b0b8a0fb48db8a6d0c6e22648b8853f2c5a4d5664e83cd19e946de2e28c0b0d4e5c9c0ed86352e565c4a3fac3ed087201348db87f526aa1fc4609529f8b4e4a7a9aacd29232234cc217846f19aa0e4c9aa81d71826020c35584512bc54d5669491911a6617240b187fca36f1fd42e481db0c1e18dc44c8ffb1f3a183c3fa85c90c6e22748df888908de10e4026919107da4d54667853917de) (ReplayFast.packedGroup 6 0x1b362ec9524834f07940d345e38d9a56fa025c5e300954b2e2e492caa8c35404a30547b8c2a51eaa23c429288d4c1e2e6930692b717244ad52438b7a490a938c5cd24e14f9e29893e6a58f17249635097a3fa425a8fdc52923f55806b7f84f2ab4312e4367557581623f4a2f0c0e70a6a55d431d85e10bba163c0fe92792b4157de05396acabc7164c40a558d8bc218e240ac0e7102a1412706c0e70a6a55d431c83e911321ee47fd91710dfa3832abec54728e955d629a8639241a2262a83c6a92a0d558615a95af055d557e85a955ba14e18e2aacc42b084e13e2aa9c4670a3554f607b8c0e94171514505552d8b8e556a906d1711ff6039c0ff81fd0b3a48328b2c5c522c9546655e8c11060258125eccc8117b2337aa63c0e52ca152ce2aa956aa3e310bc8f840d78076035aa4dc5d92786074aa0cc5c5231548de91b806aa7930bbc097538587e2105a9bfc74b0f554d5e25d80aea68301ac54d53358bb229b2998c5d90acd4cbe2b89330a62b4cbc1ac52f38a9618ea966c4b724994a8e2a2854b156d4a663528718a52713e427a84b70acd4946192953aa4830874ab0521981023f828f6c551237712dc28e51a38dde1eaa8c7c73f23b54596304955ea2bf064c9f251398c1215ea2f6c53501ce17a68b88ffb0bda17a494c50d98892161a865d3d1218a058c9d450c18b8a1a948d68545113a5ae48af50ad8dfa1c72706ce0d0a6a4a4a79bc0e71e6d409636d84d908464d027f7c07324813f4e25b854d110613dc37e92509fa303943808f37a52638362ce85069bdf039491e4a0fa2721dba0f1c7390edd01ae0f1806a910712dc2a692d090f342d458c482b80e604ba1c0d57d11310b860fe82e110562042100c5350c1618d444c8ffb22e2059e25580e7253103ce4088ffb10ea2264a0c406b81ca4c52026c04d07da10e4100948701e611bc26f806b00c60e046508c130d56059c0e495c682cf521c60986ab02ce34cc427c73f109d059ea438c130d5628a451686270ba643242c387310e8a1d2c216816708b2116c697847f8aa24cd21c0c87908fe01ac03184df01e61724237804d04020fb435886a50a8a220c307928f220254f444c889d113e15448b891bf11760e02441cc9f1f4254f444e8551237e467464e487980d605046f7447f887201ac23f81c9110603ca23fc04d08720804079806b0ba6018c2e486272192161c398842d0d4a1dc44688fed0905059e2e487711fde11fa035c3ed08720804a4384df00d632840b38d330e7e03cc352884fa2d63f6c465877082cf10e42e984df22fa05fc1f6806b0402521c60980f308de1ac45148a2d23521a946508167109e34bc2a884b702924e647e9484f87da080421c948700d603cc3528c1308b614bc43c4167819e0c3c116822105f20c1c78f406facf22272035c4df01e611bc35886a500d60e64770406b87da03cc352846f0d62137c2e4804d0402189c21c84c5034a37bc291855103b6183c31a8dd11b1a226444e889f0ed63fec8b88889237e22ec79b8a0f00d601bc7e88e5902ce058c30980b107024a3c70641678b9239f43b887770b3611ec2118579204a287c64f8d2d109e059c8f64fd181be468c0fc4f378b92174c86590d89e5b41d49e74a0f9822283c5ef4e0d9fa232726f7c0f30d4a11bc358953c941f1cfc992907523711fc66f78f2d04963d3a26fc4df08720804a4383ed141e335460987f101e5283e26f8439009a464407985c90402521c1f6860f0c6e226c44e9079111246fc5078163292e183c2e4863711363f6c3138783234215fc39887ab0da21bbc431828f061d283e2e4846f0d621a943bb87710b361d8c66985452a3211ea26fc04d087208048c880f308de189ca4383ed09be283c5148c130d561ac479b8e0d0a4615446978fd188b621e279bd487182628a4516846f019e031c0a0813f02660c3c89a8f3705f205dc90c85a51ef21804297851b1a5d283e21c84df0106018c1c981a5009a464407985c908de080431383ed0c1e18dc44e91bf0d621dac8b19535141e38342918551028a1a948ce8ecb05e2303a706c083256610ac30084bb1c19283e0678a0f061e0f444f64e0d9e6e44d40e59218941f0e4c05880cf018e184c0b1958d063a0d64a63835c89bf10e402680f30402521c1f684df0d4a283c29185511a5e03cc22d84390402521c1f686a5182621e61788878941f521c1c981d702fa46442378627141e054495982e5096e5a9c6974a0fa90e0e4c0eb8177293e168c06780c7061e189c0fb878322c607bc30284b71a5e1fd6297972e89bf076c21c839303ae05f40bb8163293e168c94f81a5009a08048c880f30b9211bc31383ed03ee183c30986370162226444d889d113e3fec8b88fdb237e22ec3fa85230aa20e042bf873109bd218e352950689bf189c3c191630f561bbc37484df061e08c43028287052a07bc0558e8e870317243138d2d0d4a0e023fad53502924acc06f842b097607f401083e92935184e3078fd1292d03ce3098863040203cc2ad84390fea463a309c86301e61fd421c8201290e0fb450786131941283e21c80f3011217640d281cf02c6218c100855b0fea0fb42e281db0c1e18dc44c889b1ff641e4a4b80b10292037c0fc859f285e30449478bde90c7080407984390fea521c1f68a0f1a6616fc1f684390402521c04485d9293e))))) (q (q (q (ReplayFast.packedGroup 6 0x5642ba86491f2a058c31886d10dd656bc33e97530c5218143bd8ed917d6513c5f3515796d2513c5b2403d82b20c149dd820522ae5c8c09b803ca2af056400b830527760814b918279026e560c158448ba27a0e5c04485d9039e1ea4323830523d21b1cb3394f51bca062c00880170986455c2458113829e505408951578bb2073c0ac87bd0aea18c431488768f5344f41cb80890bb2073c363830523d24e2c3d4846309461a3c2ba818a9f9f02c4b874f41872e0e5474947a9a27a0e5c044830523d217640e786c72716062c00b857502b2056c3d496670162022418291e90bb2073c363938b02c644f41ca83970d5e12842918137040a1ef4749c60f2ebe455a3d4c23301120c148f485d90d8e599ca7a8de50572558435786c30946130c33086f10b621e1439787a90c0937963638089060a47a42ec864d0caa002c00e902312f20e5c4be818b039d25f604486af278525e604486af29e5257e0ed87878ec620da363c089060a1e1cb5086c7042e086432a864d130a1abc44746c78f0e085c10c86550c9a0874044830523d217643638397072a1abc876888f12fa257c4b189790a521d8c305936d26ed1b1e10b82190caa193410e8fdf03ae060435793c3111e1b1c76c895e8f0f53d43c34cb1a7de25623c3c089235215bc18291e90bb256ac06580c52a8240e436681a3030244f41ca975d1962315c31297510d8e1e1c02e81a3011215bc2ec9533026e5724252478785621eac7e1878704f132c604495ab016246a4aa086cd02c63794749975f0d9a0604b508089060a47a47a08cb107c635227a0c1db01120c1495a81a3227a0e54366816301625a8430c81f51002201c7fd886d1f3a339c2558fcf09b53c4e39d87632d2d3a4e04491a92b5655042ec80cb018a40e40d18523094a127c220856f1ba537960448305235256acaa092b50bb21b340c080cb018a40e40d1913d2eba0e5405896a10ade47a4bab93750a46053c24f80590d8e3a4c5cd8b8b178e2d9c11c873b1e823c4c12a8de49d273a4c1f18bc10a4e2efa9bac089256a4dd29f7c5c50c1a18d444e88890eee1dc439d9400a56b155495a5375a6ea2e2c1f18bc6a6eb183c8abd157170a2d845ca9375177d455e8ab93ef09562e5c5c38b6326eb1d8c39d86a726e9455e2e28b9d22ae2da2bafc60f292e41e444d8638aeaf03fc02e9536ab5702248d4830523d217640a387bd2eae0e5cad59561014e40e4bae82b90d861bc422095a720ae128abaed01b046619ec2515157a2ae505a8cbc6a7232d56ae04485d9088651a40bf858b2b564f0a954c1db0b8a183c954575781120c140a381d703025d5abadc73b2d2d5d662e29230aeaf56e4b91575596fa0f8c5ce53fb8b8a4feaa6bc1db29ad5d4eae4888eaea302242ec849f094604dc35786932a6d5d3e0449116a7df1b6c9f78638ae9b5a6cba5d43d02593a867508e94ae9356bc15a822cae8f0bc479d57458a664ddaba1c5c50d4a4404ba0d0750edd502ea0584070342081c3df86010f7a0f5465e8c890c1e1714ba0889d1112473c5f557418c6a44042a58533195a2a6c8668cb6a6631ee42879330ae7707540e8804f006651dab9cc0352e6f19ec11957358aea15bc0c5540ba1460794a8581a1072a100c0f3820b2bca016410c97352e6e0084b9c803303aa175cb9d950b214606841ca840303ce079410595e500b20864b9a973700425ce4019929f008200e40b188cf0c0618042fb87bd21ae5cfca0592b719760f54649573f99660f5464750d789e613e486b87b8ae7732543de83d519795ce685181e50342100c105950b072a579495f83890662194480f57378cba0034198818b257e0e22b9ac1a10806082c85181e52a160e54af280590bfa174cb99c6990489555e2e9817f2aad5cbe3db8eceabb303340a8435786ae5762b95c0470046045c03c57239fee00fcad78233056a191cb90c0a704f1387689d96449c2b387470a5713881a5bfe0f496f98f1e59c2b79c5930b3a1202b78c1e90f1e433c92b83c0a6c74d8ca3881ab041923762e988dcad4b1744b524f7daa421ac2365c6cb04ed3cae7be83371e55497e0b1925eaddf08e417146bf8d861afc1e056ed8a3214742348108add71a5c18296c19ffe003c1224f2186a65602061c099018538d678e8f2704a23c2a70ec28d052e0a5471a4e159c3a0a4414c8e149c3b3c841478e1c9d433b1412b8ee09d333a8473685791d315ade34c92f6ad631b2c13956a783423f7a859c54d21655a6e30585410c71140645b88bf22e242f431c863b0bba163c280519b8c5a182c9624505895614ac074850522d3466c8b455e382b2061291ec549247920ae2a3882aaa2f104c02650af87de42ba27fc59509fe21a228dc1032a2e17cc2fb851b0b660812ac6c39522794bae29a960311325634af14815895614ac07386190176076c0fc8815101a204441f87eb25d55a3e0d0820aacbf11dc21a5651822a4a8c2a48d209d073a1c1a08e82ac9f1b0c822563182de4e3298ad31506b958b6a5481d4919f06941ca8fdf010e233ab0dc60f0c6d570e1c286510ece570ab02c1af0711580e8b88ffb1e6d03ce40880f310ea163c28355e38c7218ec2ee95e2ab7f183431c45e1a41a22642f0554f80260064084552f8a52553a9c3c5bb270d49460f59250a27316ec89c55158b7a5452a92c1332a5d) (q (ReplayFast.packedGroup 6 0x188c21d84f085c70bc438082e2909b213431b570f86360ff487a83bb06b613ee27d842091431a9c45056e9822e06e2b59c565218a159a8d2c1db2349570625d810cab575704ad556a7843a086c1e256a38ae60cc2b16c4d50e1211eab12c1a5071a07540e8960380a652aaaf9c1a10409572607496b285f30c0455c42e785ce0c3c17c82fd14e956aead58b8cab831cec39f8bc4ab5f380c08b8dc8a4070fcc1f783eb171d435686a9202ab571ce45c455858ed616daac1c1a31fad53fe32296e8a6f34de42ca42c1833e0b029bcc73926f153ce715830ea9bf121c35854d3820651b2911c1a103aa53fc09c9222a837079c102504781b2189c0514e839d060d0caf94f2386823c8a19dc33b1e552b2e0ad8f9507fa0cc2564c081010e2af6010902d2b092ac629b96029547189c3778fc2952f411c02e4a7d834a0e22533c61f2d4516562ca8abd0f7a2b2c564861b14ce2a8ca888a7c94cf2ac454b8a6707c62b2a62dc5c518b54eee1c4876d2c592ac65588595157a0ff41c890f527761a5cb3753bb8ed62ac418d8595157a0e441fe8389035e091487a4ac9959216543df8abc95632ac42ca8abd0f7a0f5456550eb872a537a533c5950f7a2af22caca6715461654a278ac90b8a4eec31b4a67a8362ac4875909307e6299aa0dc3eb21d743ac2ca944f28362b222cad44f0c1e2b22284c80d102221a443a85950a11522e92787b8a7df4fbcb474de38bae06b43b5840f081244ccb4790690bfa19042db850d1bc5513e1ee87bb1595505e02f8244a7df5cec10353bb914a212c8575397834602047ef531fa63e1ee29c5d0512e2d032606480d10041466e2939417233622629c4cbd10ed642c41c7536da6da3b1413f8291051e4e229b6d36d1d2a0a5c142829527133b8c759936b1c094db69c48e05050e0a647598ee32916394c9b695bca71300ec11886470d023b8c14482991d664cdc7025375878e47729b6c2d105ae3acc27d8ea4a6cb56542c690c709da1744941533f89821b3c30180aea5b739dc1a18ee6a08f0dec82352b584f60c1a91fc14306191ae61d283ab1d6909a635c8268a37b19ec807515783b620da891d0bb1d9e4e2472d50bba1760b2416d8ea2a17739441618e4ca067034c04f82049f9f003c003808e9cdb3f3c7398e6d049239ba7e7cfcf03e637f27e7c1f31c0609246ff4fa9801e001c0454e2b878e0f7462a4e139c560a641448e129e83503ca06849e9bcb06b45e8860304192ef62e5912296c7176481c80210102127a4bec1ad0ed621bc1c68705203d059e8b88ffb03b6059a28dc5570a3521de0d180ff0409204e04485d90c4610ec9e8855b2e02127c0bc9039018e49223e0c1d125b6075a363c1d72b821bea2cbc34f1f29119600880170219044e232859710ee53d41cb8de50d8e0c1420d83bb04d609b43088113019640b49844611800a00440c586cc88cb21dca7a8395072e37943638089060a47a42ec861108ca1b340e7819f065e1924328865712fa406c81182af000e044a232c089060a1b1c6f28877072e53d430881510aaa051c2cb950b072a47a42ec815b1f2a192432886af2716128c23294d30315184606590330c21165e43b94f5007a37943638b630c22058c2cb8395072e1efc6438cb90ec64d943de8cbc8b2f379443b94f516c618440b18305011247a4363803d01963d041ca841b0b2e22345de87c10abe053c06f8813079a330a409c8131a1a4e5c684481390261d8c5dd9365177d2ef66708bbd1a163ea46a246118112176436681cf033e55022cbc397072a1efc3de8fcf2726184435385969f9f352c1e78d149e830e5c3df8e9397d20f34603415d865642ec0ae81ce96c71ef4044830502a2157c0a380df10ee53d41ca8397007a37948f485d91d26461c3669177039e067c5b18f412eba001cb874f419e8209044474f41891a25e4022934b05652d8e5b18b669d270224182814710ee0e5cb914be7ab4a0ae25ecc15903dd2d8e5fc8be91026301a4bcd5a720ad21de18280891fbe067c6f281a329ea55040a396a703ae1b1c8f4970f000e029c0c582af056a08acb9289790f7a569a2cbc5bf237a1d8c6778c87079e3322245d1712a5d00f6044830523d21b1c6f294f5007a068c0cf95410c1e05442aa81a50342063c3de85c5060a05442918635113a22242cb848b0f532e74344d1cf16d1122e0a885230b8a18d444e8889113245c434491cf0d4e2e5c5cc848b17291a262e28635113620fc5b28b6116c646a490584ab267d165e182814701be5d62245c4ab0e7248fcb12403d81120c142ec81cf007a032c01f82b9011217640e7803d000a00fc18280cb000e0abc361811381125c3ca858278807b0224363913d0bb2073c1cb87a90c8e122c0c5803d060a47a4b3380170c8a0e54008824702c6044c447901b0f7a12842918fcf1d25044e044830523d21b1c89e87a909161764b338647072e073c0c58017098600f40ac857502c60e54318811320361ef425086290a4618147a0877b0162051c06f85972352455a2cbc60f0c56076c31c889911363fec0fc85970b3e06744348bd909562fd2089c089060a47a4363913d0f52122c2ec96670c8e0e5c0e7818b002e130c6f294f517ce00440ac85750c621ef431487570d12044c2428876a3532da436d8b6097cf19141ca83970bb2073c0c58011048e) (ReplayFast.packedGroup 6 0xfe47c05119960231e46388c690b86586c44e888925620732638c815061e17640448c711e870e549674c7198920734580916118f1057640a830f1336265ca858c55080e50540418c7118d217648c388cf02fa5e5c0ae8f43039931c60d08815061e101c105810318e62c0463c860f1336265ca0a946918ee037c8f186030a5a116ca3c8899113645c47ed850722d61bf461d87b9072e05f495f4b01a2322a2c3df830f160231c4637517983b6531a580cb0116f62a2c3df830f0c3e175c06c86410a46153c352830323aa31ca580c7bf16020c3a88cc815079131ae18d93bb21e9318e2e287d3833a2a2226fcb0716f631e463187d3187631e426f919318ce0fec6244c6788024632632d0b51891318e5bd8b0718c60c3c0c9960f1515318e5458b7b0f7e31e45838b738b9a064c544c0e524611f4e9dc8b068a4b116c29282f50e0258243e99112902b38ac8a9951716f512f605d94c687931efc187431981764e9a06cc7bf07920c6406c88150d6618841878b01097903663dd83c906320c3c06c83dd1515036661f88151512036461f86f7061e02ec70786db16f62c068a98e2a95130c3c1ee8c6e902b5d5c187450381ce0c0c40a859d0a0512f63598621289e2dea1f6d6a1187e175c2af91790112107c0ea84bd03ad0f263df830f0f760f74634431998d62c0418c8b7303261efc18783ed2c1e2a2218ccc6b07923194380831887931efc63583c918c6187c2a7951b0c821edc3dd85a91f5653ca18ccc6b0f7e0c3c1e48c6307da2a2418184fd18ce313418583eb0631319e30f81e922121e3c20685af03561814ae0820887db31ac1f687bb18d10fb663583c918c65b0c633934516010f2663587bf061e1eec63486db2c7e0fb45b9851b18ca0bd488c83c9189a5c3e20693c487db58fc3df83ed061d58fe63587bb18d21b6c26286f70f7e0c3c54483032c7d31c606c8c7098d71efc1878c6b0f760f7458351198a52037ca8f4c6b987e1efc63586b30f764464a27c3dd061d446606c830f18de2a2c638c0bb06060c2c7014c6b987e1efc3108c6b18de18f4638804d16f6146c8998c730a520e7c76f4c7198de03645458543132131ae1878c3f0c421bdc30e8c7101b231ac36d9119268a513a635c61d18d531c630e8c3f18e231ae9a28c6a98e318f41878c3f0c421bdc30e86db1df614a4638851b2e1d31c69a28c70ae1f10549a28b76a7cf0e44b87485b832620522f3d3e710b6179c982576183b65d8483957af87e658c2bd6d3ff04694a062e5807325015ade3528b72a0434084b5b57a583b60394bd253b78aea4eda1dec3bd0789165e39485969bcf379c6ef82491bad5eae328876d06620e22bd4c09d1f254ab630792acaf4f039454250b9a1724442334c0270cd15e9617b80bb2c5106c600a801f0362551abd1c40507195e867a482571e715e7e2c986349e87312461d82391e855e7627192feac63076c2e09630af37171c8c451818b8e065c8c0579985e23b2abcbc243295a09043298005094d3d0e18983f51e855e2e00d801f03de4cbaa11c175284545960b891649f3f174485f90c708863e7aa11c61528455cbe1eb8c3aa06b03a42814ec184060294b76810e9d6f062c0c288558ba642fa392c2531d490c66b978ec6805b0a2418c86d104f63a3c42a846f1d823adc7598e0100760a44757802d045a0d44738402d805a1c92760c3191d1e231613d88aa90ab0c6474786d104f6215475d94bf1c01215618c8e8f04f6215401f822d06a23aca42ad78b1b8e0c64747827b11563adc23b80272f2e1b447388e010e4b22ac75b866d007656641168ec1066a15e481a8855118a1e643a187251d660d14758578baf165e5e1488eaeaf170c64747827b006a1b44700813f2f155e5602881c701155e2e7e780d286331b44bc8415382a60c62700d78b1c020a2470757939d1e0a2474f5791852e0a1475e578f806e4bfabc6c287052a3a3abc5c299050e3af28f2c27f1c010a4e13d86f6851709ec06c428185020a4c1458eae85033af41408ecc8507380c70782831c012ef60c985cd0d4a152403991e517792d0e5a192e8af130fcc9c6578783b64ba28e5c8ab0b15206e0cb91ca886f19cc21b881b041d4d267518e9104963722266c06d2691131e26384cd02595e16ac194aaa807010ca0157838812180c4375781a44216da0ffc549264203943f287e91ff646fcb7981feaeff0e543b5838caefb116c2988506aef7005400d810ca4c71e646d347858f0a498abbcc3ef2eef0bcc894577582de15f2023c047032a06e2bb9c7392459522e884840d0f1e16d4a458208ab17186c0b6958a95ff185457f577183065a92bb7c00f01a95db6216926aaed7187c2a784f2aca718540b781f488fb186405d9652836f11f40b181b6aed31894302576782c641cabb2d74b0c715d8e3ca87c2a98f4ba47fe94c6aec3059c40057578f761052974c3f325d15d4e04a8020ad7f01ccb5f56db81be04a2b17d0db2c5d11ceba886010bee156c9e896db10260564af180c708e644eaba8c6010bee156c21f80cd09e54abe31386ef255d503e272940ea0231a141dd834d2021374e33d8dd286af1a141ab565f843a08641c246698cd2597a786c1e90f1e10341e047f1aea23c3412987f0aea3087c12c87f0a2d3076c0738fbc8a0712ac8b48502ac2b090ca589614ae47))) (q (ReplayFast.packedGroup 6 0x4f2250ec07300e225da4fcc5bb2465274e35c8ed4936753c4709497f9e463caa494ca33143a27e43dd8928929b1e247244929947e25fc49486590ca625347d187831366065c86f89d293f30f74520494d947e28cc50e894d082a25fc4948193136725fc494842723ee4d444668a3d1366058c312921a92ff25fc51f8a33143a0f743dd8a4092ff28cc50e897f078e27e287dc7830cb2194c86fc70710dd25fe4bf8fa3948228cc1ee8a1c92ff28cc50e889511323fec3c4897f1c9225340ed8fa313a6437c8b189b2a1bf28cc1eb8a1c9fe7174c2c34e4983d24cba4bfc895114a212c44d8fdb11323fec2fb8625147a45ac4d9897f22a625324bfca33143a076c7d189d321520fa48a5897e946728cc7244e2ba7fa59ba519d0fb113a436c44484271fe628f486f87310e7626cc6db89291c5617445198c4b12fd38ae2138db7125238ac2c590bf02c64d649f2819713a543ee3df8895147d437e3df8a3f0b8a38ac32c86530ee61d8c4e987072cdd3fce3df8a3f0b8a1e54715865d0aee437c7f9817502de26cc4948397262a586c44e8889063622143b189d2a1bf1efc51f85c502c65dca7f9c7bf147e3e662e297729e5b1874a724e2b9c5639263de8a409c570f544fc4db78ba63cb26c2c653002a09126b6d7912f25354e0d6954698f317149564c77819a02140a84c7381763922638d74b0c6920aea1e882a98df189485f4c6983264a02632c60f285e167c4664c55ab2653ba0f1c5bd0d4a078a624c1191b6d30ee0f085cb085e02ec0b788ac97930e5c5bdc181179121268c28848960f195c1974b01914e0cba4ccc7630d4e2662545c78f0789266629993fa932f1ef403249958c4e41b246bc2050c024332443c18f221d21762a197a48f0b1d8c18191051fe64e12345c7bb00c9151e80e90510115137eb3c887282bb1d1c3c2406580ca31244cb84df02ba2dec8008e2a82bb0574583913709bf137c1e48c7889bf0574583854716f6464c26f83f918a9137e0ae85470c62137a2a3c0651892151c8498c548bcb0b94210454780ca3124207876b079a30ec0d683c7061e0e4429ec38d095f51b4858978285f701c4353825e81b30e84858838c80cb0574583806518f2036417d8b7a80cb03645bd806507ef1efc02642fb89be31541fb919281b30574257854718f20d8c2f2839b160e17343b1819701b214f46c28d8105f6146c464912d18e517962a387bf18f1151e0ae8b07095e30ec0cb9350895f01944cd8997095e22342a3830f078e103462a44af8bca01940c1868b18f212bc30e96c32d4257146b681f31aa51a2e0ae8b070d160c3c54388a510960fbc20b82ed03991a2e2f287bf18f2060c0ae8b070c1e1a2c63485d108864fd42c5468b82ba2c1c3fc81cc8bcb0574583819718ee15ac25791f718f1151e4cd8997282912be032851b01b231cc22d862d0a8d01960ae8b070a7a31e42e3862b1516065c4cc89950ec65014634885d18ee08542e88c6f0c163e642a090df1132226c9fd8f9726ee058c41f806d00ca1cc42c5842d017611f40b284d70bca12bc345888690bb0574583853d18f220560cb91f68fab2114857454782ba2c1c2e68763032e217444387d5119244449f291e124be31da29ec15d160e2a2c98e80d885f7057462c8b0682bb151c5bd8815061e14f462481a1160231e417d85bb02ba2a2c4cd89971f42227444f88891176101c8f1820b0c06463c61d83972e76169c2ec87b918d2152c37e88978d4a49ca40ac15d15160bcc17d8b0118f23e84452884b0a7a4554624453d85f62c0463c8fa111363f6c2a38b7b22d630ec1c981a1228214f440a830e8a7b151c5bd81a1160231e417d860902ba2a2c4cd8997119e0e5420190a30416428463486010c065cec44b85a7113622741c68fdb237e01648b588d7187605f40eb81cd2a4a00dc29e90d718dd151e17d8b0118f205745458fa111323fec638854718920bec5808c7922c64a3c61d454785f62c0463c815d15160e047d042fb82ba2a2c5808c7905f62dec87d8c6f0a825a6c44c854702ce31ca2a3c15d15160bec5bd8b0118f243ec637969b11323fec63b85d30a8e31a4230856f29c6319287dcc770a8e31a49e88181187643ec1e68c54a1f70bec5bd8c770a8e31a40ed8b0118f2183c9e8817902fe058c311843b02ba2a2c4cd899721f618e4baf889901623fec88c854d18e64bac98286fd033a59bc62450fb82ba2a2c580854b18f10bee63b854718d2174c0d082fb2a1631548c68c6f21f64f428c6c1e1160231e40ae8a8b2d36226c83c9073079a058ca488c3a85f70c3c17d8e2aa23349245b142fb861e2c0463c815d151631dc30781a10a8e31a488c818105f64f448948c6f07d2150405d910f01be5d9288cd72f061d151e0ae8a8b160231e4abe8547039943ee0c0918c902b0f1c62a4547960231e40ae8a8b113a46fc44485470b8601d440a4f2d8302162a638c06b18a9205635590fb251905765808c7918e231a42e1815d0e620734796961a8903166c2a2848082bb2c0463c91d518ee3e848ea8c77102a0c3c88c8c4902ba4f9c61d8c7118d2227444481cd0e7e4f3a8eac815061e4464624815d07fa0e545808c7918e231a42e98f43084205142a28edea31b0f3461d415d98aa20541879119189210146388c690d4a2054187911918920e540ae8b7b0d62) (q (ReplayFast.packedGroup 6 0x542c01e87631e46271a06ac03d1252035431d89f31e46271c3b187bd0a5a282430686a527f5240e1a5834d0b19239e70a81cc8c770ffc878847d8cb2194cb4440d5947203541ff93c521de16a4a80813b884e10a424e813b0945035623e863b0e6228e42e28929084e266c06a894d0ba243142c590bf02c6181c47386351136227441f888921b6240c4d889e513a212ac05d93ca920717149b788f691cf14d4293890281ab24a42998a39133611f431d8a87113a436c06a8595250e23da06aca87113a436c307899b0c6203542b289d92122260a2b2c739250e279206ac99b085615c4a8191d5001a006c06a8565132111f631d8a390b8a18c4494800d085615c400f801b11ce14d47f2892b0e724c94497889b2a0620fc49380d5030e11f405d857914653f9629a8731129a431449789270c1a12acac480bb11361e649c1463b947218ec4a685d1243617441ff81e9084e196400f801b21264f14bbd931f1fca161c9ec8bd504ea410cb6b4fe5869e0d54b6b8fe4a63f109c32c801b0b1642fc9ec8bd504ea0d1cb6b521b884e003400f81852be2162a31dca39243618ea916c16d2ae1486e8498fa521f74f044ec4fa58b8a3efa31dca3907fe109c214865321f643bc9e285a90c76239c2ad849f093a04cc82b84f48c77171449485351f4a18ea87dc5c51252249cac48fa5913a22242e2909323b6245a51cc5c5007a246c51c8fa49f7f05bc9164a39807a28e401e89fd0e721ef45044a398e62246c2e284270ba242fc2fb8a87113a222486d89b12146271a4bdc9090b8a00f44948427085225ec51c891b1f7e486c031860f0c6e227498f873121f627f42e884a30b161a7cb5c50fb92f600f448d89291f7e4c7c2e2860f0c6e227486d873914124a1c87d89c6a63f171401e8fa58c1e18dc44e88890852476c7d2926f138e1d740d69031234e27f290dc5c5084e183c44a884d113a058c0b7888921b627f483285d12dea49ba7dfc9ed123627cc352852d28ea2274444842723f21dc49b989fd0e62058c2c6862519630f745044a39921225ec01e8895113a22240d085c514721dcc3b8875d2a8e176435289f2947325ec01e8895113a22240d085c514721ddc3ae87632a8e271c2e9840f13fa1ce4504878327fa1ee251cc6a712d92536312894c936347847df936e92f759f43c78e490b8a10ac2b895030c4a32c451c8895113622747ed888922d626c411289d1239e25ea658c78f081a07a432c865319621c1c98f4cb192521714ac4889922e2149c06f93ad0dfa255686789538b6a44224a5c31b07224c52484c9292436255429986590b8a00f44a286530c1e18d444e888921b64d643e1840112a624243838427001a007c214801b002a59bc96b95290b4e1d743e78683220a1a7c03184a31295254e90d93590f8600f44a284011252255429985c50c1e18d444e888927fa59bc96b875d270a25642e2842719621dbc39887391b6e254a9c2c6a712614d663de89491252486c4aa85330b8a183c31a88a5109600f44a2800d003e006c00a93fd215e59bca94521ba4361eec4ac521b8f7e0f744a44fa3a9ee486c7d14a1d943a23aa997c1db03f94cb60168ecca51b1efc50a509d8b8e42bc84e9412a4bf149c30585910b3618d494e9112a46702247f050df8b86437a2f0c3f30bc146761f492faa2831aa48ce4fa3884e10ac2ae861f09e537ee7fd8a3694771c1c8a04a378326076c9964a338aca37ea4cdc01b002a043488a403d94661ef401e925f146e0f544978a4502de31944cd4a379252497c01e83d5125e183c2e285330c6a22744448427146e174451d81630b161cc4a86898c947731944c64a37946e1fe44c6403da466497c30789290b8a14cc31a889d111215c4214803d0bb2538c51d91cf133528ee1ea89e493370f544c6403d925228cc92f8533246600f44cd86312bde159c77c86a507aa28da4cdc65d0c96384c3a994e92bde240478289c3072e3b8201ed233125228cc92f928d265e0f544cd8a3b148a00f47d1532fa51a48cc92f89290c62159494083d5147629147d1cfa3146d4a36919925f0c1e24a451985c50a6618d444c8ffb147a53942fb897707aa279494a8958a503176421384292a02127292fd25f0f7e28ca92fd23307aa291a924c739148548ce3de8a32a437033c37951d593a24a1c51c499b87aa0f444cd518f8176594a788c5d10c4a109c006801f1e22161a8c6ce4d1c9e0b3c72d4977880e478a480c6a50d4e25da23bc0e708ee24028b3c92b0e7224ba8aac5332dc545063808e5aa25b068489e51198bb2538a788cf11217d437ea09929d25713e8e2999325113a46fc44d883f0c12170c22d84ab085e58b4b8a4a33878e28ca3f9c1970fe53cae213800d003e5364a7c8f118e9e061250eca1d1215384e31194e4947b15c421485d329c528ce51e8a2d0b8a24a470988ff0a6a25d43078635114a1fbc7888a3312453c4670988ff12ea24a451e8a2d0b8a14d43078635113a46fc8b38a11111215c421485d929c6473c4e74e139e5628b4709897512521eec7888f230d4e28444e785c908b614bc95888d11fda467423d80771246521c79694dc9e5717144ba89290a66384c3078635113a22248e789cf1e47196432987072f05384e02689489bcb1ce45124a41a9b24e3ca7c4a3f881e379251ec7bb07aa28c2519c07101d2) (ReplayFast.packedGroup 6 0x21729a0c7832796328c3df87832796328c3c78c97197a225444c8ffb26821e0c3c78c97112a22647fd929519124f3c9818b16a79f0694ac641ff80ea07fa9e5c3d70f060f743c795fca7931e0c3e153bb8ba6413a9c7c05927ad4e16b0086f6a7071ec410353598aea5a8a9a7c39303a536c62b9856f1b614d262b9856f0ea536d624792449b631e8c3a94d739ae636d42bc8db0a67707cc6b9531f8bf215bc2f892a52012123427b530f8d2e5b02984c911039919c635e867d0f461bca113c671044d353e0f98d6e85770aec6a752eb86e20f0296cc3d100c94a9e01b9724a3ab1a348ea52498cf2127a8f8c739186d47562b985710cea4c3a8e8c6bd0e0d46b60208186a2cf00e4b9a50fb806215c42ba809d2da90c2e13d830aa1b308ac1ad4ec18a323b048484109802a006c08450a7a14e01aa848c5ab0a261812824c88921b6312a821cd23085e34d24bfc011002e042219dc33b12fd409e0ad8186a04b191c32285ff096e1c1c5e8501383d24c2247dc2fd11f5166617a82f711fd13fe2cc84fe99631034b784a358a7632c2339c2f7146900be01786729ff317349b74c778ab631da21bc02f086d3fbe0d2977e9fcb1704bba49f98c1627e219ec2a3204d054e19e81529fa31af48614fbf826e503a57fc1332bd5270e2e08afe8f231e444e144158f2a10527d1c0351e413dbe15394be9e470ab4a204f0b815a5952783d1d100793bd680f864f2089109630b9024809710940254e5d8b923fba23cc5cb08f138d60cb95789c57597c8094dfb82ae41226f3c5f32cad3616211934e996316fc8f84bcd8a6e3f42521c40b2d0d1ff62df87fc947718b4aff4a398a52547a51ac0e92aa128ce30594ea941f0604b3649d983da3fe24e8c5c32359270e3b392a693771874ae249b98e3e517499249a18a825d324cdc543097925ee0d094691119252e01892d88ce719cc903820e925f00fc1a8822c925b3c9c1298f0a92574d24752824f1bcd24a6221843f0c51249e31190d89223249c4888e34924f5e847854911849209347b749079df6134c77a49059e0e241438687111e01241676687091d9524062ec8087039d23c60d695e48c772f0c39c8bc68bdb2ed439c8bb08bc3183ca6b456587fe040c9e2447d8aba547223bc53319c908060c58021034623620d8d3bd06563b52046c615016e05cc0fa403d8c7600f4b3e808c81ab03dcb3f408d81aa18ec01e81db011a06c41008a31125e11dcbd78a4488ef24bc2e6842729b2058cbc4420181aa18ec01e808d0362109c482892304025364a7c81630e6225ecac389ce8403248c5128739179906c620a8a2c811b18ec01e808d145a0f74523408d9252035431d803d03ee197400d864b002a3cb43a9804d021602345188a2511fe1ce44cd408d809a02341ee8906811b0f742eb857108520c0c8d294e313c900f6046803d0cb2194c325840103623614a7a86af12021c1c7818eab05b23bb20d8c1b1112a227444488991ff6183c2e2803d0f1e023406a81db0c7607dc494801b002a042c100847d251e11dc48385952dfa28f447b4477912a22647fd860f03b6039c706930508ee1dac0ce89e488fb23c470693050ed606744d04201912a2274444889b211a22647fd860f0b8a1e3c0ed916308fa4bac1008e0d260a17b43ae819d13ca27445078e130e72276223ec8f72a2223aa0d8c63b0f7e02340d8803c88ef0cd439d95f11cb906c652381b107c626ea0d8c653002a0e5c8b18926811b1efc06a863b007a003432e801f011a061c23b894b0362459c23e9249148d11f63078895113a436c2b289d92a22260a0d8c65d001a007c0c384771296192c3a981b10c96194c357890b0d4e3c120d8cbcd036111de34889c308ee11f452283e3137111f67df88db137511de496892b251e24420d8d0fb148502363df81b1011a54042e88427001a10a400a808b0945023606a81f7002a006c0858929084e003404695ef0ace11f46e78ef91cae11dc77a447d925214cca1f41b1aa0228cc06a81f7084e10a4329801508fa17446f9813b09460514b6c824703621ecc891447d807a28cc20085e108fa169c98f492582ca1f222f0c92901aa00f43df85e108021cc401e847d0eba1dac49285c52e822252492c0d503b624a44968a35287e27740c9870126751786a2485e1124928ce01e84010c76486c2d3847c91cf223c47349f38cb2192c7d149a78e721dc24cdc0e71cb9241631d841501a918ee01e87bd0f760354494804d0c7628b447f85c525d6039c91886fd033a59bc4e7463b8f7a1eec06a81f70cb2013400a801b021624a4329863b01ce28ea31dc0d5125218ec482498fa2c628f44d7916b144925ee715803c91f702e409645e1832603dcbac403d807a24a406a85e10f7e1ef447d891b140214cc2e28a090c1a18d46fd889891f7280429985c51412183431a88991ff625ec47d81db14120f8c1f289a7131e0e5c18284212db20fa48f589c692f714cc2e2860d0c6a22648b88ffb1fa1178606a804d007a27b406a892911f625ec50085350bc125eebab89ec8c7714cc30780f707e6535a06ac63b01a9249e1239460921353641aa94f88c77242431d85b50cb2194c20696888c77442448440d581aa00f450087bf13da1eec65840d5921225ec01e80d52a1618ec4bb860f0bee24a43de8a0929ca27f439c97448c77)))) (q (q (ReplayFast.packedGroup 6 0x37549fd4a7994f21b6c5404807877648ac1e043b7866e107c1db93bd21263adc14d83bb2902201a75bc337076e424c9de841f25aa520480943b7883e0edc1828eb7053a381477280bb0f7a0f8c5404ee587c61ef46104eb7883e3b6c75982d305963b9475290b105a2394a19fce95067e39da403d2db25aa056c14d901b007e4f6475b43b7866e107c1db92d5054e0aa414d901b204a4f6493e83c08b2f189c8d143b7866e41643948597076e1ef4ab4906b083e165c2fb90590e521ef4ab4860103b20c1405882ab0f7e1d5c3aa844709e2148c403860f0c3630aa403d479100e41e43f5889b0c7229fc9d38b66a8f307d419f8e94a04b18042fb82a72dbd165e82c8729066e0c14a3c83c1053e0a743de87bf0eae1d542b78623088e181483684f5204a165c9ea54798f1e0cda835d3e1056d416619b83bb053e0a6c14e8e751db251e45ea87bd0f1e416483583bea8f30cdc1dd829b1db239d40b1841f1db60c143c783bf03b21ef43df92e311e20e14a9489d318f251e4aa84c7996c231e45f95479ad36226c83c907293a7152c29f8a7891e3090c122876b2c090cde20f88f1066e0a6c4e9957125b6400c0049478aae300fcae78eb18c9208ca4e9c6b90f7a0f8c60446b993a61ae41d38eb091e33b6c5ee83f507f22f6c4788b56866f0c1420f956f2af229ccab888f116b61ef40728c090e763a547738e53066e25fc8018ed2aaf355e447887bd07f20f3c5b455798f7a0fd41e78bfaaae32fb43b187bd0f7e3024603873b0a965a5aab7c41f1db523c69de81ad041623c4bd5901eaaa329741fd8a70aa532d9c1fd8bf8aa4b30ac57b8a8117f6171c3e9551f872e024aa8ec1f31c95546e04181d6a433068c90c52938dde189c949484986360d6c34083bb0546212299cc193150e48c4309889d022e4ce25ebc76317ad53d61a191da90171f74a7a880b03420e5c5bd861b080e082c4bb83d517da25b44b58c050ec65cec39c85d92e862ffaa7ac3d5180d202ea7a880b17b953d61e7940a8fbb1f74a7a54f782ea15faa7ac3d516b51f76a7a83d5180e076c3ee54f587aa2fb2a79cfdb1385202e2e29699079e22744058beca5c3188c97054f18bb243b2a77c6010bee03342a8810309e600dc0a451cd912a227c45d860f05fe50bc90a91cd2251471625b91c4a9d73f0415851f38a7e47ca3cdc5790f3553a63f287eb1ff6227cbcf81f8946b1de451a4e35a1b638d40b18ff8a8eb1a942a4871e90a70f1c68846e18cda51d442986e0a9bb545c5e1428384ea4c6413981ed0c090a061408282a40716d42d3814503a9449e901912707ea0fec5cf5127a24e2e42a6bc27313b209d2a63c54b183214c4611521d8c4a58422cdc75d0b364872a5fc73f2109524689d93d0a8fb53e48709644a6df4dbc86d87d4a02710348095479869a5602a3ac66d005610d2053c0a70219513e15488aa8deb191437a54418c4e13daa07c62320d9241e4838e0aa797101cab752e78ba211843c588830a9a4c04b1e92e6a7071d4486352e78bfe17d4a3e5249a4921ac293dc00524f5413e0ba816d16793d1e810838e899321dc7a341b183620f54264477b8b4e206a264c1b127961e3c26483e3191513260d8861b0f1e180c2ff877b0bea4b9c3df8c950c561714827897716fe076cb0d889b114a3f6c84687ef07ca30bc9c18c930e724e1c2bd84c90f3607cc2168c8f0da213c427c8523019e4e9c54753838f1e180c4bb8b7f03b61714b0d889b07ca30bc83c878b0f0617fc2fa93bb02c6184c0589383191a4eec0b18113151e41cc64790c508761d5433e84f8a7071714b0d85d3113a17d49afc5452cf14d067ce8c7aa09f1e3c97381b10f7e32543018b0b150e226c44e8fdb179e324c8278b7f080e4d7c3c786030bea206c2048c7aa09f1e3c97381b10f7e32545858a8711363f6c5e78c93113a436c3c587830bea1ebc9a0904f02c650629a0c1932eb2037c54388991ff61e3c2ff85a50a4228dc64852e787c606c2196c5c50e765b848ed417182e21cfc74341b183620cb40d0860327050cb63c1940f27960cb49739340a87b41c454b838ea5cf1e0c3c787bf25cd503e19687830f1e503ca1e50bf8cf219dc85f540f83620cb43c587830f1e17d4a0787b128821dac0d283950712573c9dd85c52c36226c7ed83cd22d6345aa20c7830f1e0f3466583fb0f061e3ca2054498b861514956544183b60f3466585c523d650fe7fd88992c35503e3c193cb065a4d063c794048363503c0d89341065a1e0c3c7816d119a064ca1ec3cd1751503e0d8832d268205b43c1878f281e1efc68c963b178d503e0d8832d268205b49e587830f1e33ecb1d8bb483630cb49e587830f1e06c4a02c3cd19f506c61969341280a1e0c3c784070f7e06c468c54058f061e3c30183cd150e227486d979b0812332a9a0c32d0f061e3c1e68b34a5cf0f3468c41b18f061e3c301840919de0c4c1fa81b09cfb152c553482b905655f2196c7830f62180c73e8b8d0f1e325c3c5878d08120824644832d2e420fd44e94e7d8f064f2c6519341195a39f458b87830f1e501464b4e7d8f064d0465687b12796328c3c78c970f1617d43d687bf197a15142e286a50c1e440444c889d1ff646fc94a8c89034a0e541c495cf2776075c65d87570d62018c78292e71cf950163df8cbd0a8a183c45153fd87f2) (q (ReplayFast.packedGroup 6 0x21267f8914e8253547409447d397f61f4c5b4423f926247f46559397047e2b240c7884903ad24c64c3896718c624c2424d1fd1956058c0be8849130e2af2424c5c50ef63e645448b688ef72fdc3e98b64847f17648fe8fdf03a22b240b1898713063e644c641cb8f7a1efc20e823f1fde069422b877b0bb23f7c83d94a1039620ae2fd8bd08ef71dec6028c09180e2d6c5ff86090e72152c07297430f5b167c954477b8d3a1d960358ffb11320f5444a8c2a8d3b0f545b44457af0642c4105423f901630ac4c6898b181217145fd854b07ea4ab47758b6923c60684301820b2e76169c99840af8f7a1efc19b830514fe2a04b4a88991ff60f54539916322a629c48ef8a5c80a71ef43df841d066e107c18282e50da20aa414f8053015e0d840b1823f253e060422b8a7f15023e642ca44578302058c7bf84571856301c61391631e1a1ce4a948ef288af115c604854b25ae159e37e93f288af5a547cc889f180a22ec96b854b215908fe20f8337055202bc1b08053053e1ef43df841d060a0b944518f7f047d0b6e37e9782847f058c368823f05b6115c6048c0715d21bf4380854b1f363e64601889b180a220c2e8897918025db494842db9e1a4f9c16d856715ea2b3c6318ae68acf159c2c0d5291db5159e2e69695113a436c7fc933916b108fe6e586d10ace08fc37e80731832306c5ff8f9b1f32212496b93d9113a305c3bd8bf08acf2bdc57a8aed0c1a218a11fc69d14f62bd2057c053053e1b443de87bf083a0cdc20f830505ca19f405786fd28fe08fc4518567043a1ca41a7875327a23dfc22b8f0d063652c42c08a1d2602480408793d5298e395a34ec07314f630622c0cdcd1b8e0b2c6e2456787761ae422bca7b180d08fe0eb834f07761ae48a2880b181102be33e80530f7a107419b841f0e4e1d4c05781178302075a057c41f066e10743de87bf00a619f46d880af047e1cc414f82ab05520c144518117069e0eec35c8c0717da4f045744117847e19f439387530e62490422b878f1e1a4b5c9ec83c10b4e16d42d8876903b2161c82b8427085a198437382db022e5a94252902d0a46018406f85670b022d645b393c1159d16060fc8193033a2b9a2b3c80d1ff620fc84688992b7e494c60f411788a615a4403954d022d115ea9593bd0fba0b6ea928b68847f19f439387532cbe1dac1c28bd1071a55941a785f50b5216cc9e885870d62109c34e40af8cfa1c9c3a9829f05560aa419b841f060a08fc5e580af114508feb0a805d04821e3c2c080112a5502be10c867d0e4e1d4c172876b2f062f44b3795650bfe180c3c694a30ca608fc34d82db015e037c08792e71efe301c574882b17fd0b6e10c96ad292214842b394c7022f373c70581171cad014e3de841d066e0c1422b87650cfa1c9c3a982db0432529ca5480531796194cad380931f52524216dc7bd0eca19f420e84570e4e1d4c14f82a9066e107c18282db0f5a3fbc0c08b7b257e067c96b952a8f5b3ea4ace95e7001200cc78697832a551e2e027810f021a079c8f18fa885b7396c16d8ea705ba393216dce5b05b64632393c78b0e4e1ee23b2c457053e0aac15487bf083a0cdc20f830506c20d6c0ad8033043a25f42d385ad0b621eb43b5876500ba3c6c78693d90782276430095e70a4200f472d8e4f03022b242b392b315863bac16c8ea89c9f0cdc14f82a90ed6107c15585ad0b4e01741ad8361060a228c81396b31c9e37fc726811b1d51393e16d8e550596393a72dcebf1d5a0b3472d497d86c24b5c3dc85fb0f163c6c82c81cb9fde06940e586992951115e14f82a9083a0cdc20f83050f661ebca50897d1fde115c1b081cb03863f64ac185b72956118c53691d09fb315cc2fe83c11e35115e19b82ab060a107c154829f12fa1074a508fef0d7a1ebc3d986fd0da21ef43df82e52aca19f46d8906f1fb241ac7e4845703965e1222bc4570ba6188c8d1506b8e0e41ac32887530ba6188c0c091a3a0a21f027ecc0170032006c25d8fcf1fb22b243ee8c2b14f62a02837c41d29420c1420f833705520a7c4be8fef0f5e1ecc83780170032006c0528fcf159225dc2ec952b272229b4087506f809e1074a508fef0f66579c08693bd1e1a068428b952b039616da4bec6bd0f5e1ecc3de841d01263ea482c95650cfa41ac7e495e72b3a4ef4786897d006654aa835c03d0e0e194432a84630ea652440289030a0b33ea4049836106b6056c019821d2072022c028903128a1409620f95bc9dcb0b5c7294a7b8a964fca474c7010a09228e1828a4b060a228c3df8a7e9147171c18288eb11d20cdc30788a313a614cc2a28a7b14ee3f2406f86371132226c7fd8fdb247229740838105292216543de8bcf1501228e30785c7060a23ac4748337083e18d444c8ffb1dca297445192ad146e4e7c5398a7114f60fa418d90f52b8623c4b37864526013b96182841f0f7a2a0477283d514e53b962038eb7a78a43bc4aa8f0d0356029c2878ede97c31a9460d48078a96152460c4337883a0cda1dbc1051f950cde18282e5066e0edc5378eb716ae4ef483781e9278a424c8778ae501be201c2d481ab014e1efc5f4854b1f3622943f7812f247a018c5f0878f12aa425c2879037211d3ade1db830514de107c75b87bd17d53ade0ed80e50c361efc5f4854b29d25d64990818f0b3e064c0318ae51fbe) (ReplayFast.packedGroup 6 0x32be54388991ff6477c5d84b038c622c8c5988b3d0c1e1a4431b889d1112476c1ed873115462c0a60ec3d716252eee68b8b312b16324a5a4cd45195e2d245dd8dbb1a4e307468484011b9a337c703d66f1bbf0e4418d81ca9b9b2d245dd8dbb1a4e30746848d4787f600ba6a2cb49177636ec69387bd07c6351a60ecc1d16922eec6dd87bd1a4d2d265a48d091a8a0f1c6934db98d4a15149fd4d45969234243de8c1d87aa351a5a4cc1d22a62d2260ec1e91b7235146e687bd1a8e562c657924719be36e46a285c72c36227444491cf183937366dc8d451a4e442c8498cde9b8f1a8c35091ff099a06548324db99b721efc6934dc5811253c26ddcdb91a8a2254452884b07e6452c60e4db98f760f746a34db19ffa48e26c3c6b128b23b82126c24d1bbd31e615c82af2e0e56b2635d4c11c29318e201888c983f18742e792e5217e51f22e5c5cb00ee450260bc5cf2b3e5c1ca3e4c038e02548a0b8c39d0eae05c20e7c5d70342073a5ebc61f20d92b0e5618a0507ba27a2561c3d5078e28ba4b3d68512cd2a2678a82af039929ee39d91f0943b0f7458b497d911e09f40e6496799160f54651484d8b8e21321b3c23906cd25962e981c9271523562e9856f26f623524b1d4ad294e051a123c24701b7001400780da92c31e241e1494b92960a141468eae92973a4413f8e8e8a3310a421585190079228ea9488a292630c848144907814209da478d371046122d67fd919c9147309c5b3963115e921262e695b0907b20f47ab828d1e2d20f6142827f1e3920be2ed9020903f076c0c990b92ca5206640c8251049e36fa40ccdb904b6388a3aacdbb1c3e094c71947278ade5da233ec6510eda55220c5c011000a062a335c03d111911d62e9847484fb00b4331827d1d99198e0168ebc84fb09f474f44eb8062252c81944e784e244c4270c0ab040911d631291ef2f5a31ba21bc00902be138219cc00728510b3e8f3827684931a14988420f8c8a4962091c7632e8500be200802f1dde0ce47638437103e10040918e9706723b1c124802f1dde104c1d182230cf219dc7748ef3041e0d043cc88b48493092412b8255059d0ce6200956e859f3bb475394a51b99048e200956f08023b6c2008ec7005e3bbc40f87bd08260e8c19c82cf02463bcc1a9943486730cd419c8ef3068639e401f9737086f1c547764339866a0d5cacb8e7906723b52091c4011d8e00bc777881f0f7a104c1d182cf1de60d4c7d186850eaa4b8c80895a31b9a088c393870705423bb4afc8e0704b6048c53742cf8f320f9c41d882f059e0d441a28e7902a63b52167c2f117d500be20082cf005e3a5c34082a9055a108470395db03e639e2017c401005e3bb433a822388021abc457876925ad00be200881f0f7a3b6c20f8ec704ae088c33e86a50e223bc4a3f84c5005e11d477442238d4a207c20984011de60d041d18edb083e3b1c12b8223103220f41f387bd0e221ce477884370d7a3ba433f86f108eb138c38b8eea859f207c2008d870f7a1e3c03286f7098a212474b82cf0d864dac14186f3218648ec70384e709d6198c7768ef300521cec7758ee90cd611d490342cf8802212474b87bd103e1bdc2628eb5059e1af47e886f31dda191433f87071dd2228c753824d005e11d477582cd0a1e3952451c4010f1e585476d837307750b3e200878f059d212620087bd0f1e1a0419e86f31d6a1af4167d66f1de20b3cb0a8ea6903f1ef4200881f1dde212419e88490802207c7778eb51e460a1c703484988023a5c42482851d6921262008e97103e3bbc9b582951c0d207e200881f052e3a5a40fc401005a09ec14c8e0700760284a6140af8d2652a4057480b880a3fba403cea51dc2093474a469d83a2067ca9542cb9ce20b2c73745818a964c9c7cd43818a965d2c7cd4337a136069463540af834a3f7c3584053883a107c3df87bd00a602bc451838102520cdc57b8af515ce152c3b18ee30f325a5a19bc305083e1ef402980af083a0e0409488a3066e16044b18bfb12c22594bcb854b0eca1a723e9d0c5069e4f4234ed695113a436c44485cd24de3b8c7529697037e1b4c36b87610ebe207c02445818f7a107476d8ee307ea4c34604854b1d6d0cde20f83370f7e1ef402980af083a0e0409488a3130a261c6158bf92f2e1d8c0cb931d1d4a306476d8ee306ca0b2c1fa86db0f323b4c7598c07183e49545eb8ee706460a6c14e826b21de432c03181630ea6488421e8044870302bc45180530f7a1efc20e841f0d3a16043e98af7159e2b9c1c096948fa7152ca4a88991ff61f4c5fd90b516d11f4ea4a889d11121d948f08b7316b11dee0c997588ecb1e64771469d883a107c19b87bd047e1a7405788a30f7a1efc3bd8765180d1dee07285c525e622647fd806b24722ba234ec69d16b5072e0e58384847f43d4b37831b03971a5c47841298ed606b422b838c815f10743de87bf066e107c0578129179606045bd81d7248206840cf893103964094a9485c50fa6202c3c78ac883970cdc20f812916f606840c081d70ba62f2c05780530f7e0c143e08031006e249c8128569100e54a44838c78825302bc20e87bd0f7e0cdc20f830505ca072c8b1878f22a608fc35881292a5251947764129a2a617143bd8fa1114a227c3f788bb0fa63e640b181d7257e018c7e792d72bce1bf442480e50251))) (q (q (ReplayFast.packedGroup 6 0x183c693d5111821337e2a285331a3e43fc6964c37a39e3042522c60f26b520be05b853d096a02dc29e9375169202dc29e83c71762225444c8ffb00d64c5c2ca80f72e2234b229ec097016e20bc0d08407186e1dac1ca853c93fb1ef446149fb8c1e27f4676482f905e165405b889511323fec3de83d500d62f12417c0b70f7a20bc461c3d1117b0f54032482f812e02dc4178405072a5b5a417c7bd0c87225444c8ffb07aa190a3add0a711290ace80482b28c8733b494a8bc4812f2d2405b80970c621f0c3ad8a87078e227444487830c851ad62ca854b2a31190e31393750dde1eacb0b8c10812f025c05b8b490f7a27ec54388991ff64c0c32186b507aa1dac20281ad07225e8c11b966b150e227441087bd0c62291441785950e870bdc17d8c288d6b1ef418a464387aa2f1225ac3d5078e34d218ac3d504cb0f3465d4097816e30dc10888bd066a1d6c54381971132227441a888921b60f1c50f8a2307ea4f043b187cf0d063fe41b5836f0d461a840128165062a08ec04b83d50e85025e0f0860f074618ac46186430f8a1ad41328781012e12d413c8d790bdd30de61b87bd07aa33b261bc60f0f7a0f544fed511185127ee3de83d516a1233e3de8b50917b0f341e38c9e8eb70f1c59e4211878e334a05bc0b7042218c45a4875b174a233c67b88bd0f861e0c8e68c04919f1d6c5d289fd13f6183c2e288bd0c6a226444e889f22e2222445d8cdf198e233c68086a52f06349c61b4cdf8b8a473c6024c378dfa49cc2ca48bd8a96151429985951a0243fc687475b8c1e076c3ad8cf707e622f46dd475ba23e331c0d283950f7a345c3b597a30b8a5a5444c889d113e45c444488bb0eb6165407282f70a965d642cf8af30d4e30123adc395279e3404352854501aa343c2a880af1df1035607b875a816f084405b80d5186e458c6549093183932a68498bb0986f30dc8859153173130de8a98bb081ab02dc1088b49195259f466f9163112a22647fd81db25d203541eb8595196a5c441ed8c3699bf18c48b187c3193e225444e888922ea2a8c3989659182132a665481db0c1e0fcc45e94c922962fda654d11f19a527561eb83e31a6902de10889d5016e1ef48b1950b136f2f141f18b88816f27541ca83fd066e27543de8c850b2a275c05b49b585ee02e4bb240b787fa183c4db89b5112a59bc7f780e50a960bdc44c86fd046e5d64bb293f3104e06640cd80b7017202cc16f87c9104a09a2642c39507fa4f3c4eb8ca9112a59bc3528545113e1bf445d85e50e3d275e3ab839507fa4b5496d9071007e5a024eac6d72a16337c5cc46d7a23e133644a889f117622943f7889d11121ef467685c5080227544eb860f03661b5c266859505ee03942a59231025e5d942cf81990336008c05987c50fae2bcc35286a700f52bce39087990edd13361cb8421060a133236bcced07c63212108cb490dae2bcc1088cf71b9a37761ee8d169b9b33dc3138895113a22243c183db18a21bbc3d587312a1a30126ddd14b1809349e20781ad13fa27ec20497830416223437e80df02065d446878d012dce4842108caf3042259f25bbc31b0f1e4e22108c21121262bcc36b8b49150e226444e8ffb1112312c23883db16ee2a8c398950d16c9312e2e38bb1032648c402680e50b2931162388c1d87ae2e22579c6d7042218c45a487bd15e627ec4fe8c1d188a06b43b597a3105e312c2ca4ce5aa1e33662cf942e98970bdca3680df0b0201c4602482f8ed606b4a0a94d308125d442fe882e988b2bcc36b8b49174a2a1c44f88bb11323fec0c985c72462037c8c98a3705ba0b146878fc921f2340260ec39117752bce108909315e52c4e17b82de95e708441fe8e070dae2d2410887bd15e524960b5892495e72a1c44c8ffb13062e2491c80df2326227c45d966f0dfa28dc1628cb51f9243e46544983950e260c0b6889d21b650624c1c3e317891b8e0ec90a28daf084459886d70dc62d448498b3d082a2b72371cb3d0dc626061128c1c8dc72b740ed8b3d0c621a44b0d804d113216547fd92e88daf08443de8b310da72d441fe966f07c6377c589421196921b8c108967c88ef031c8d8421195e60844663933d174a2a1c44e90db080e331c0cb89fd13f6171c6029181047206fc2ca8077282a3404bcb8c77083e3a92108caf30422171c6769699113e22ec44e90db111222647fd860d08ed13361f28c4488ef2fdc6258cd9099a2e640f4942f0d4e0bc43ae859f219e543c37e85950e3e4f2c23b44cd8b8e064c9188a3701be3f24672443f8dae4d1a108caf31a4e2a1c44e90db1112226441a85c71b762a1c44e88890b8e473c543889d21b61a0c03188890f9e1a7c0cb93e502ca226441a876304224f0439b873307fe47f4318898113063774350901306220db41b582d705b20afc2668595111a156c21f84a0899b2a1c44f88bb0a960e0438e80b30da613326ddd01306221d8c3e79149185135169b680649a4f2bcc54388991ff634268ef8cdf8c1e32bea888b649607477c5e24af38c1e2c8ca888af28dc72d243de86e28dd30dac18890128dc72c0c543889d11121b8c6698cc707b6311455187312a1a2fda2cdc0e90b351b8e31386e319ee0f6c62886ef0f064fd43d546e3950e229442590af0c4e28845128caf081a3c349e087311f862a8c37486e3225632c4a6b85af221d) (ReplayFast.packedGroup 6 0x2d2404b87db106633ac3b182f507de3fd41ed8731154631d2419c7db0476025c5a78831a12644dc5e147db8476025c3e8c3c71a291f363dd809a8477026c3dd823a89670bdc474423b84ca468404d87bb0476099459e8d332126312a11dc265013633dc3dd809b04ca34cc04b8b3d07a20c3c1e68c9f0c1e08ec0d6840f0966165417b80bb0416037c1c044b38f0621bc37e840f035a05745128a210dd234b492f84b28dd31e0c081863d8e0a1c0c1068fad2cc6264a259d42f182108ee1328b3d1a662a1c44c8ffb26062ec2108cca92211026e04d821107ba2d42108c09b190a0844676823b078e345c3b18197215e0fbc133c841106a1ba211dc19721122f12108c3dd0135054e1088cc6813709943e18265190a334c59e8d351b62026c0a985952b7630420a9c40d03d21e3c2e68a251442146c9e2910912aa223469685a90b5e16cc37e90e7249e352c5a4863d1a3e1b6c2558529010a5574912409b84ca32146d883a319a61d8c59e81970b9a34d45118a1f1762076c1fd91df106e4e34406880f02d6059444490db21c644148f087cf0d060dbc1b58d1f0e6e1ccc34f86a100c608ec0a9954b106220cc69687db0f9a1f4407b8079096602cc133809a9b63099425a4d4b8c5a1d8c352852f220a116c46487f322e24faa25ac4b519ed3216132967d190932be8498bc4990b321466f909307ba2d4489b8bc4995316a48734c8599be099459e8d33195216546428b490176150c4ea8c9f0636404c5c48bb0990b16543b58265144232145d881ad0c7e07a48009247195e06243ab8c9f1eca413c7454c8584ca2cf46428594995301346544d0fac0e342693c8a3699bf099466f8ddd19ed3406352970c99bf099425a4caf8c3e289451085490a6e347c69685d508c2220c7e48a6d020a041c2ba857300424c04068963d210d18fe20781ad0ed615642049783041617f480c863f0b6d321661f8bbd1a3d27ee13294dd1a650b2643182c9253126de12d8f3e85d30ba407294e88daf1d9c1c442658f7a0992321c0bb0a825a6c45287ef274d13362ec83158112599a132c64304ca0c54a858cdf16921b5c2ca80bb0a825a6c45287ef099a4e9c4db44cd93f60c541328cdf1692190ca858619099a32bc5cc44cd8c860c5466f8b490dae16544fd82652d3622647fd90b5099927ee18a916304c91b5e321831504ca542c66f8b4913f626dc6428265062a1b5c3214c85862a337c5a482650c8632144fdd50b0c320cdc4fd8b990a7e1d8c5b286a727f527ee19b86d68c871ef432149d7a80e0ac2417c6df00c9190e13283150c86542c3df8e1f1785190e18a82650f7e458c4eb431599be2d2418a864304ca1efc68a853f03421864203820b0b8a037ca09889922e220bc2ca80bb05ee5d92417c0df020654bc68743158f7a099432187bf105e0f54203831513f60e5c09449a181060e5cb6449838b8a504a321c7bd1342337c5a4861904ca190c2ca80bb13062e942a1885d01ca4e9c1fd87e729d2331c83c8d152ece54224c1cb4907aa260a321c643174a345c68087bf1a29340666f8b490db61864132853f223e18e4663889f279e22ec680929910c60b1c16485e08c871efc6848643105d34261e883d500ca0f3418296d919750fb608983ec98a30014bb74bbb8a8602ec5c4c0e51b624e9a581c3fb10b909963df82649343076c0f08ba493074ff45e246d381762682132c7bd19be099431486d307fe07a49e282070b5e1e3c92789548da72eec4c18add03b61b4c591869122351b4e4c186d304c90efe2ff8601077d260e1328bbb13062e2454388991ff62c0c6764b8984ca337c5dd8983150e22647fd8b491a122a1c44f88bb0b8e31445cc498393062a1c44f88bb0b8e337c5a488cf19762e24628d1930326185c9184bbb97862eec67581db0ec637325ddc2651a960f8c65c88cf87220ff411f46178a7e1b6c72d42658c2e09943de8d168e870304b1542658c2e1d0c3de82648e87185c4678bbb0c2e1d0a614c0df04151d0e543889d11121a443a187bd19da473c6144743950e0f4444e88210f7a0e443b5806523a62f140d680b72f46165411b87429777185c7034403860a100a30bce4d177639341ea8cdf1692185c6288e4f2a223012628c3d51c9a2cc454383e518a2227441083910ed639c45d281ad2f4608dc05b859526363012738ccdf16922cc45438e6f8db614fc44f88bb11323fec8c992391cb70b1416e871c97771e5418a8bba9c9f0f546634e4d87aa34526efd0212f45337e3df87bd098a025c66f8d151bbe393465c83e31a95275e4eb8cb89c9b542c5e183371c3f351c6754337872e0ff419b4ddf99be131404b8d151bbe424c6758b4f20260c4461386a72bbd377e26280971bbe32e41f18e078f7a352a6efccdf098a025c68a8bc3080200bc1fd8e0719d5373641b8c268807100c1c884209b7714bc94c4d798d4a116c17b95c899bf1efc3de84c5012e20be1ea8d4a8d6b38d4407453d8a96557a05bc3052db1025e05b8b49012e14f44178d79078e1ad2159c6ef0f0621bc20781a10ed659ac31380cf213e5564204820b1f82223430082b28d6b59f48ee878310de1bf444a8899113e45c445d86b50f0621bc37e840f144a28840d0971119be2234204820b1a5a5d4406f850708b6347a159d44109f25d4409e82b29af302dc29e83c70422)) (q (ReplayFast.packedGroup 6 0x41960f4878f222a493cb3750598c3a173c3eac81b0fa9137e294861d0b9e137c95c44418ea21104a7c4feb8c3a15bcb384e498c3a15bc0f4878f0c0a12e425d840d2d4e39242e7892724420084887805b1fd6510c3a8969ca0671c0495c502583d2522a80fd0bf0d59249e0c18926a02f05e49284f37901a21c479b50018636102c3b58dc7071d3ff62ae861d0ade12dc5eb962303d611dcb6e902c9fdf1c046ed4fd98eda46da7b5c6610e96111c42a451f81fa147a51fc56f0ba6538ca76876b034a321420786952cd628fc3e186251ed63c6c383851708d23ee47f1900302fe431a7b5c1a5287928fe3b5840f0ba60e4c51f4e859f5a41da717c78f081a07a42b786250e9e3f0c30290131e1a4c6414f82a51ed638bc1a38e849fa3040cb054fcf8d9e56842f990f3218d3ed60bf89269f4740b4010826b15153dfe1dd93a507813d5e81686c49e831c048e44f1d8a7e556a2a3c56f0a8d11962328fb89e3741843624ef381d245ba773c5271dce4eba778c4430b153bae17986d29dd315bcb8390169dcf4a7431c4ed59a224ae46814ebf8a5234426ecd1ef1bb13af6220858a9d6f1b6c3e846e78dce517a75ad0150de507c60ec81f12db60832756c1a1213e146c01e8eac9d6718b49624eada26a00840be81ce9d4f17c499a4ea383e631c26eecddd06b53a5e3a690d89d1f345c5b445398a72441a738cdc70719393e2fe820c9c9b371c1c54e1f878e590a0eac1a300fa0752092c1b9024a594a693cd2709ea13dc21e92669c0f4e5c01044678a9e12dca46824508ce1a5c9094ddda4ea0d626e6c54f2425371e2db8699282d36c6b179286910f06e406f8886918f15744634d53835e239481696b48897189c7da844b09e134fe0d28393081e115c6494d278dda5272345c3db07ba1a2a68bc3ef229533b63a390d099d706b4207876b19260d1c1c74cc7881e331a06ac52f01a9334e30f854f210d331e0d68b77222932e61f98ec68cd7040c3354cb5807a354c86685da995f1854888907f1fc932a609c93c499271dac20794e0990b1dac2078c4a988b31148674c758d1a4fdc4574c4ba7921ee2622c40d0b6a443a61bc40d03d20f12129cea31d96094c6e444e19f8252642704c1d8022067c97b4c05856257d415a4bf7878e0f5c5bf49fb8ca227ea5e2c3c707ba2ea251fc1a1147e0e325e1d301021d28fe5e1886f147e17ec34c901e9787103c0d0869721620914106805f0bfa538a5d2c3c707ba346217fc30305fe29fa5ccc41307ae259a5b2c5fd04092d460a284f4969f1f746154b438fba2da23a0c1750e812c8e1e383dd15692b765288faf1491288e1e38b1885c30fcc07282e0943f03a4a424a1dadce340cb73852f1a2127ee32b870693ab040c8f640f981f20b7a248c1030921264e2e0816f26dd2646354871e8b9714bc2e549818c52493a4a8c3c715ad253e1e383dd166923a6380950491c70f5c1ee8b8c90630f5c1ee8cbc8fb70bd429f871e8fa314fc38e47cd87ae287231ed2fd020e00820dac5a317ad026e2eb840f21421024bc1968f0d6617f480c94e2812f06d404d87cd04ca025c3e887bb0fb6454c31e47db87ba2f123e8c04d0b2a0c0c8d283dd0f7633b23e6c097036a09943e687bb07ba32bc31e47cd809a076c5a185948c7b0f1c6ee41538c3e18fc3204097836a026c13280970c7a054c44a88a5109642bc8a988e31731054e44a88a5109642bc0a9463d836a025c67582f5234a2f0c04d91530fa112f611c916d239d025e04b81b5013612f431e909322c6307231ec895114a212c1e383d7174a3014649914b07260fa409444bd9786424c3e844b5881e082a11dc0ff00c1025e0da809b03b608ec2ca84b5012e14fc25e44b5878e0f5c68a9163197108ee132804c836b06d43dd81b50136099469980970a7e1714a0988a50fde08ec25a859505ee02ec09680df01d234b431e970f19ed18f60d0860f144a28841e8830f079a327c31e8d2719a518f63c1840f10de057431e44b58342025c2e29413113a222444c91710f06099425a8c3719a512d6207886f04161bf406f8103275e34b211dc5c5282622943f7853f176208ec18c8594847701345d841b5813609940da8bb122a612d20dac265036a334c8ef880f21c646ac60841b584ca026c25a916313aa327a04dc7cd047606d404d910b169d026e0da823b0fb6026c2ca8303263a150c8d288312ef216542628d3f178607a44aa9109081a0824419c5a90b664ed47a0899090631654bbc87d0813706d411d87db213a026c11d87db036a20c43c48763032e27ec0f490af07de21042068835221920c684e87d0836b08ec3ed809b106606d45918b4f0a7e20c42ca80bb212645e456e48319302545c56e41b5847620cc3ed8691013620c454388a50fde23a42ca97771f620fa406f93c5036a44dc5cc41b5950e165444c8ffb188a2a1c44f88bb0a7e0c0cb3786fd0e3a1b54368871f2eee0fa430c88a50fde50e40368fb1113a436c18d90a917aa07647e193530e6205940da93770ebe5a34070894f12a2371a474c23b10621f6c29f809b10661e244748993239a2fda4c9c225222a037c08196af150e22648b893af07ae32d2474c8310fb614fc419809b047609940268789239a2d92418c23b106620c4675483384761f6c04d87830fa214fc8e683c718091f6e348823b0136) (ReplayFast.packedGroup 6 0x212c17a83d704c2105a4a7c1f12b951a2e9748adc8d13060c311972c89a33a040f8c7bb03e10fc630a8dee85f720d444484bc84c30fbc58441f184c2104c02681f084c309840f88bc505f609841ee83d707e21acc8c385f710ee0f1c5028c97091705dc75643f18a360beca43826107ba0fc217dcde704c20bec1f99631129d0bee17d81f104c20f745e2851b035a103cbc1913304161bf435980df05ea0f1c6898d011a090bee13083dd05f60f1c66542fb9bce264c130894e83e309840f88b2284c30bec209804d03e20f7413082fb03b60f5c54d9163154e1d8c41b8a8085f70f5c1ee826105f6424c8b18b8c85f709841ee9153173a0fbc8578841108a20d444484bd16d1098613081db07ba379cbd785bf07e60bd4b63426187ba379c1eb82612cde102c37e909315c22e3418d82f5248e2f541df81d916d21a9c8fc88051172594c90a871b0162148c36884d109ee2efa130c3dd03e2379c13082fb09162e7428d840d042233a488493c519c6063c06f911122e654ba245c9931bcd0bee5708b270a36103410890af169a4f145a5884101be122a130ca5b05ea37d455341f185e607c40ed83f315c64ba2104c549248507c66f383dd04122f1417985bf03e2026c1e38ccb07de105c4228889239e30220f8c689035a103c345894f02de0f1c08a841318120c34353818d00e247e43fd8845100a1fa445c8823229607c417d82612ca60b6410f80b12afe1c6a344c3c7129e37d4665420985e60f5c6fd8b8d0b7e08248b18b9d07de105c42288890d1108266fd83d7171a0454104841315c205bc6fa8b9d248e07ac5b4830d00e239ccb628dc89bf70bd48499153082637ea6bcc5371af137ee08a839f061a3b126fac3ef1b6137be0b78dee841f39ac734820f2b361c1a6f7d0810b3e44fa6f3c209012d378e94294d89aa7471c7424c69a6ce0f02624c875222508263dd8208986f12dc7ec9276959314acbb045038c02140a28cc51927a5026e04d8de28253103c09441678a56059a4d8c78f186d266e33b934892bb18547f249098ba63ed2471c5771ded216e2e689b0908747f456447f18a9239723e6c27b26d9158e2a48dee8a4b1e3c6fd45038bf2379a26fc2192f2d105603187f0877b14c46344209877a0f7437d85572d425b0c10483f1878e344c68685251a090ef610483bd1645082620a820907e22f2c8498413009a238a20ac20907e22f2c1de907f04120fc484983bd0df6148c30e84150a0659bc37e915d14b90fc610490930df6104c1f896c32d42155c026966f0dfa0f745df8bb909be2f021f8c20921260ef41ee8a6b226e296a104c41307ba08242b183f12d865a84b0e804d17722f042928bbe87e30ef430e907f154e29ac46e8763234a0fc47d7819d0e62203c44490e30ee20dbc1288a808ac70f7410484130ac601345ce905915c1158e1de8aa714d6266c52d45038e621cec46e8a5e8413454c30e856f204a1bec2e78a670aba392410443bd877a158c5e5850317311e163538be08ac7140c1ee83030ac60f1c5e291a51995158e1de85031e5a04544848b988a070ef408a86fb0c3a173c2b785030f0a069480b8a430ed6538c20595572cd6158c4ec90388f0b0ef48a983dd0606210c1eb88e3234a3222281c3bd22a60f7437d85230b9e15bc61f8a6707ae140c8b194e32cde238c6568cb708b21bf418186a52d25140e1eb83bd22a60f744218c8911c61e1465643bd877a0f7408a86fb0a4618742e7856f10b61f344ae876b078e343418180bb1aa63414a908d130a0631245e24d5380e659e43f48130989306b42078095041641a4086495d8f9a0ef41ee861d0b9e0f1c837485b877a0f742e78c3f0f9a216c0a983c7178a2ef4682485b87ba0f1c682931d19951f364a783bd90b61f342e7856f077a2574800818f2c1d25761ee86fb0a4618744ae899b19c6140c5de8ce92a4233724aed2c9164d0ef620981150f9a40d41ee8ae120b20ef45ce485b822a1f3481a83dd0b9e15bc61f8a67124e00f4345885b0b9a41644ae8c492b5206bc8004c49822a55cc8b48ce892bb1e3c2e7856f12ae2e7418d8d532001216e1ee87cd0b9e299c61f8115206a1bec291861d168a2d34570885b01ce5c6c439977d2d5e2c9a42dd67916891f361ee861d0ade312481283d711c61f344ae8cb32a42216c65b4c498b9e0f7408a8c3f14ce08244ae4a8b9bea56bc08e8c4892bb0f5c47187cd177a32b2104c78f03d2424c884840d04124f7c0d580a7078924260c094d90df618742e7856f0342073caab848f011e004cac1804f0f6a129a1dec31b081615bc2e79001035e06a48fe83bd0df60454b37895d0ed61e3c30e823f061a151c4848427151654842218fea95173fc43588e591ba2047476543bd8f1e18742e7856f14ce249c01e902d1f462a2c1de8282a06b18742b78e4920493fd681c84a49f63028cb54499b8c3a173c40d880f1f5d211e0d2934e90870c0c0c0884303b6469442393d11336338a423c18129b210b430e88dd0e6233743528549258e203c974484386060604a6c842d0c3a23743988b9d0ec642245dc93d1177e18642a180bb07de42bc7fa8843108e163c41f87eb206a135c7d89621178142263b183030e6217241f78ff4a0ff0f5c54d4feba05a3faa837c7d5199541ae98090ce9c9310340f4878f0c3a15bc724906d08c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13443c1841707ba0574112874f0b2e0f1c5008d0b0a0a1ba474288b70d2a45c48188ed48a0b1e0c83b86d10e9e165c37e8a011a161c743748ebe882f099c26883dd02ba08940f881ad048a104c17a876b0f06321420784092cd61bf41e38a011566105c04b83f10e62165c8e18d0b0dd614149808852882f07c450086fd09a21e0c133815d0e9e41dc2cb86eb1a164c042828d1087bb099c0f8840f0826321412281b30ed606b406c820a84cf0f1c13342fb848a0bb6398874f1f4a025a133c4d104ce09140f8841305f6225417688a510960bd420b83e907ba159c04b816f18ca2fb22b3c7830e9e41dc2cb86d10dd61b94661944d0acd0f7617682f5048a2254452884b082e0fa43ea81f108260f7404b91f702de063c632910916b11b5629f82f5048a2254452884b082e227c45d85cd26a63bac0ef8e5b0daa47fa1eed1fd0f061d3c83b8aa30da21bac37283dd127a2e5489585678a7e159c62543dd929a211217dc4d104ce09140f882fb13ba276c66482f50faa2e6c422809702de0fc43988aa319c21ff466d83dd0be620cc8668ce715ba14a438081f1048a44443fd88bb242a2fe2419c1f119c21034552970f1f5625542a1883287bb2a8c786826d202633b47e186eb053e44ac1ee8d9d068e35c2422cced0f0615bc3a7862520ee3a1455186eb0ed20f723ead13704890bee12281f107de0bec17a90af1b62211404b88890c4a31643ea85d11a050bee12282fb1326025a17dc2f505f50f76835971285f718941f7824503e238bc8d28417108a1f5444485d118b22eda133c4d10f060f5c133910b112a2274307824517b650ec3fc8c65239a47e463f81630a7e025c9e88c8084cf0f5c12281f11c3e321c3b1819707de0bd48d2841704ce2e2a176c3ef048a225444e81b308260e7c71a42618e621ce446e8096848b091483182ec848b0f1c17d82ed112a227c45d88a51096091413081f108260f7417a90af171e06941c9876b160a0fa4625838d0dfa43e45d085d90d2e1bf45ad8dc729521a9c90a85ab15b636b2582c24507ba0bb444a88a51096452c5ad43dd85f609848b182ed112a2294425824508260f741ed8b050c660bd489483ef0f1e0bb444a889d111209145ac9659239a1cc429f8aa317292e9639c8ed0960b3a3c5ce42fb85da418c17d824517ed0bee58282fb2a2e104c17a830d081632e2582c3d7048a134417d966f0dfa0bb444a889f11762274444841316ae0f6c35396590c661f6c398883195462e1217dc2ed112a40ac1eb82ed112a22944258245215e2df2176c2fb03b60f1c13081f1189e20c4176919122c60fcc6038b051a290bb60ed83d703e20bb41f98bc50b262d52418c1f1174a458c4184c4f85f6076c1eb83dd04c207c46548d01232207c41f981db05ea025c2df8c4f234a2fe2680cc870f0e2fa2654cc2b0f0e33ba17dc3d7078e091413081f1174e2e2c8b181f105f52f1617a8be907e6313a176c2ed17d12c8e7ab8706960b0bb42df8c4e95630f1c5d34841956214dc8cf42fb97362d9c1f78d1710820bec4224ae38452011251fc17d120120e60bb831d1071253e39885968a2b42c40438fe2848b0f6c12242b3a5fe0ae2122c94f0a2a09841e3824515c6225444d8fdb113245c40f8841309a228fc04b916b1a7e103c0d08a8f185e0acc1058c8f01be040ca978c9095c72b8c3c18895113a2224209863322162fb4b2c91cd0e6214fc2cb8cc295c72254452884b07ba332c68b8c08848b0f1c5718b05081e451418f839303421dac1c6966b022a07c420984d10f06321434b830d0c6642c4122820d001e00542fb8fc11f5a1eac1a682b0960b5de426887830a9647345f64ae3878e06c41eb854b239a2f7256dc523249222ba52bc62311b9288e06f86d2929f09840f8894f212634fc70f4951a17e1aba4a7c51503e2253c28a81f1078e0fbc8578841108a20d444484bd180d253e1e38cc88d171524b3c4515a2a60982170d0c92015098634582e10826013413083db15a10b861ed8515112a22647fd868b04c20b84526468b87b61a2c13083c715f91a2e130970f221216d4658451583e209841ed8b0485c30984bc38ad084c3098417085150d16545c4a8468b912a22647fd83c715ae5e1c529451583e214542098c85081e1dac0d6966b05c213443c18261129e0f1c92d891b02ba1ba459785330d15253e17084d10f0609841e38a530a961a2e8e68ae88a2b09841708895114a212c8578a2285c309840f893ec84c313440f885152a2e076c130840b2cde1bf434590ab05ea098c1708895113222947fd884b03b60fcc974914b14950b861708a588d171454a8b894f112a22647fd81db07ae4ba452742618a2a076c130951714ae225444c8ffb0d15295e0f88b252592296228ac1f104c22b7c44a889d114a227c444884b11761454b3786fd159e1a9cb2c87db0e622a8c56d4515a15e2b52130d0931e1a1e3c0f4840d08264d8c1308ae3112a2274452889f1112212c45d8515215e295c654829b073e2b9c6e58ea504963a5252bc2f503d21e3c2069363082e0bd4209839f15ce3ce4353965905b21f6c3988aa3163d1456786826b20265c3c17a8955221216bc0d5810d0a1e1454a818a571d920a7476f8e0b068e07cc73d4ae3a0260c440f88b250ec642bc1f78841106a0dac56ec18f221109864a78895114a) (q (ReplayFast.packedGroup 6 0x3ce60008bb293732ce44dc8b369e5b06845bd4ef787ca2ea2778c2f110453bae10e821b136227a276ac21b26963f8a11fc40b047d26e6522863514aa14cc87f8b3a84bf1bf412f48238a661c044dc46aba0d2008212fc6dd05d61c6a03ad2b10d5601d4468882304bd3afe0c08e1094af1cc439c8a569d7b08e41b494bb1e71295e52b82649d5b5d0c55546898e621ce434482649d1f060c740c5d11de139aea7f90569cd33e7458c4e5d820612442d9820a9c934c0c6864e2f8c4643045d04e1f8ba23af2708c6232d7937ee2a48073111246fc86d8dfa9c1343045554dfb836e1fc26fcc76324c937d663e8ff91619179e07b85e682e306cc2bb8170877b348c56083bd1681021e1c981a502fa021c0e94a358aee00040b78a3491bf173c69a45e788b61724317819d0ec6179c46f4def800234c25dac0011769379e06a9279262d0ef669883bd1769376654f91cf14e9284e0008a12976300045d84db180022aa26d6c00114c935260008baa9a87000455b459b8bae18740c093830b3534f62a185491a3534ee23b84f49a7301345ae4d17809a2b6268ac0d122b521862eb92ce877b1a941de45cb8d5221842e54d1183b62e7a685c5d725352e2605c8b889a03191c9c04ce79b923b2c12c8e9099c31a2c6914cdba4ae4f12109d4b3042532e63808d4a99531574aec4c7fa5c61c1a62ec76318b91c966e587251dc131b629f8ab886fb189c141437b86f60df2634c6c305461a044784c4f82f620b25fbd5950de522468e3872f1f59207669c881c846700d411942838d860a0c4484bc5800234ba141c78905052ede25085da96ab09ec13a4b0581420a849a648318d1a20c2028c0511fad2b7613d80d295b754ec89a4ab1a0361d3c952422f845e08b43239370946b413c58649dd8bee4af24edc1a10419264ebc0904c9287090c1208645000a08c249fc2410486003ca654937801e001c04849358c4642fa499d22104191cb61dc872d066501e6011807891171ce413248538ba24a4214ec29d266d21460e4945686fb0df42db484b8d020aa4a5b467f8cfe4a0a422c2f714c920ce66a8239182520c62878fe6905f0bd41788c12806300c4ace481d9a7634f429d8d428ffb295459b807515d51fee3fd80e501ee2aea3fdca6501d22eba06ec6c30bc6037413c47e385ca1f8a3ecc7d91a6d1f8e39086a700a50be617c8c0c8fb72eb436d8bb48fa31f444178d488fb31b6c69447d18dba1b6c63647299bf238242bc8e108dd3192432b86f28dab01345cf46c7809a2ed2360d4b51759199667b873919f5166ea6c85cf0c3a1b1a2b3c00114ca02ec5d64505830a578cada44d1a62608b401f81d688e350d46ec822c87e309ec1f844178d824b42209c15b283d0fce36e86df1a55030600080b901822ae21f8ce151e2a5c1c80343dd946a54521edc395060a0f1a1ebc56f1f610f1e1fe842085ff013454f42fb8b9e299a179c2f314ea01dc55b42f380e601c46054267896e5c8a122c16f04c907c63c98c6882e306240b8415782ae4f6a0cac2f12ddd06462e981a52776431c3b38729071104462e994e52e75012605d8c0c80030f6c00084130c661342013cc570ba246546a9400183e2225444c8ffb048a11c40f88895113e22ec44d8fdb0092134417d860f0002099c12287830ed6165c08882f522520bcc1f483c70da21ee44a1893f174641dc37e90f90a7e1b643ed8097239a1a848fb816f07e21cd44ae888b0322065442680270fb21b5403c42f389a201240f882fb0f06165c133876b112a227c45d800122520fa41e387b917461bf43e8411184ce1dac02484d103e20bec0ae8245063659bc923840b0776470c13686eb054604440b188cd031e563a0f8c2f307e60bcc20981f1048a01340c981db05fe2d52179c00103e20bd455881f1000201242688783048a099cb379247081617dc85583d7012e0fc439882f31f850f5e83b82f3a0820a7c5b380f98d4e3b2a024c2450366104c000804907ae03e402683c716fe0bd4179809703125a0a179c413000201342688267112a227c45d966f0dfa43e45c1893512721e0c3c88c5726022e1c29991cd16ad03e6024889511323fec122847101f1084e472957681f30f5c0248895113e22ec44d8fdb113245c4307800109a2099c1228a5f126624dc1e382f316fe59bc37e90f90a962e0c9f9871f0da2199435080f9012e47dc0b783f10e6a25740c88195109a1cc401386d5106103e62a5840b2cde24d449c87830c4a1e4462b8fc326021cc45c3859b26ed01260f88245082600041eb8b8b2c82013454c400185ea099c0f88413190a1bf426883dd082e0bec3c18597112a227c45d889b1fb622648b88827113a183c0fb8363048a0f1c282811521f2159c04b91f702de0fc439a873d23f225742ce8195109a31943508423004e01e43eb87d9103a1f8c42880491f4e19a49f991131116084c00080f88acf1bf411290770da21c6c38e86a70a7e3002282c417112a07c413384d1078e104c64286fd07ba0bec3c18597113e22ec11291330f561b4438e853f0a962ab220bc2f504ce07c42098c85035a103c3b5966b09a21e0c20b83dd02ba089412285cd0a0a025c1f887310b2e0f1c5008d0b0dd2344429484ab0ace1f568e184088acf089437e86d1244a1a9c603450584ce07c42098c850dfa06b4207876b2cd6) (ReplayFast.packedGroup 6 0x41ac0cb918105ee3fe43e78763250e38d40b18be106da025c16b93d10da6308212ec54b022a183c3188391043e171c87b889911362274452883f1112436c3f7906b032e46040df81bb2222117c4c689891316058c04b8c1b0f9e1d8c9e085d127a21a8c35087311036216c6108e1f0be610b405d84d709b23f340258715098e309439180df2602559a11fc06d00ae152c3de860f0252087c87b889d21b641ac8c0825f1811087e82c8b2680db08fc1c8825d00ae152cadf88a50fde227486d821f080e01b419082f700a6101c02b854b2b7e227486d88a50fde097411f839100da0c848098347043e3c34135889f1176222444d8fdb179e025c25780df070207cc739432180e20c04201406d8a9656fc44d8fdb06422f3c04b854b2b7e226c7ed8bcf113a436c444883f07aa25a45f68683263a3fe49e087cf00da2ffc0f987370e661a8410a842518010c862a595bf113a436c3078ce4847f097402b821f080e0c84786826b05ee152cadf889b1fb62f3c04b860f113a436c672823f2026227c45d88a50fde22242018073095e037c369838103e63fe45f987d317e112be0f491fd022a443c62285a90dfa487c38e871f0f32511c8f08933124e2fca201c5c70a9604c42c081f3110d0c861ea825d00ae152cadf889d21b6087c307832119ca014a190c54b2b7e227c45d889d21b6183c1908ce517da0bdc7fc93c11c6a07cc1c087991cb50c862a595bf113a436c44d8fdb022a183c3b581ad192633945e7809705ee15bc6e385d10d62024c5ff86a500e637a212ec057043e100c2e283910a9656fc45287ef113a2224203860f05ee0f547e791fd1e1a404c135825d06460d245738763110a440c3bb809715da1a7c19090c501762bba201c05705ee171430783d500ae152c10f95bf114a1fbc44f88bb02523f3c80983231e1a09ac20391fd113a222412e8ae70ec62bcc34f9513064202ec0f98aef1f321f4c04b4321921607a4bb2813101be03a4031820d1266311457893c3088a4c0212ec5c520260c843c7854b2b7e227c45d889d1112101c353951111421c8448b86fd0e021b6c3dc8c4516422c7c2da875d020e3b54344876e843f015c522889d21b627f410f825d080e1ef43078ce519b6302212ec60f148a227486d8ce51509087e20387bd19b6413202bc40304ba015c543889d21b6222420387bd0c1e12bc10f906323fa3c34809826d04d60c844109511250e3fe49e08c5911d6025c0b1873114ee15bc70f8e810ba244acba94821950e2274444889b1fb6183c53888f7154e50bc63290492a1a2f3c3ae816315421cc404b85d11d0215bc04a92211da9087e543889d104222246638391192629cc11b821e895f100c12e80570f7a183c257896b2a220f54540496b87aa2a9a02bca87113a436c44484070f7a183c18284af2dae4ef483789e12a224a1c7fc93c118b2025c0b1873100ae25ac4b68f1b17fd27865438407060a12bcb6b906f277a226c7ed87bd13c22f3c04b8057200e2fb202bd1fd1e1a404c2b2895522124f14878826b068a00f47f385a900ae488432289272a82558c15c506f950e227486d88890f7a183c1ea89e12a224a1c7fc93c118b2262c4c6809702c61cc478d8c1a93c32a1c44e88890f7a2fecb6689e113ca3194824950d23f250540b18cdd0e623a0404b5063a0c62a7212fc3f51c6909762018a87113e22ec3de860f20de0974840825f15022a161f281cc84bf50bc35395110eba2a1454e8aa704be433a840c60f211254448405089950a0f4c553425d880641bc3de8c670722324c11b908904ba29ca844c25d21032a041e981cc84bb2a1c44e88211112087e63286a72a1a058c3988361043e0bc412e506f880e1ef42578cdb13fa401c0e683e51811401e543889d1112183c6329511209254340b1816f138a271c6608731012e3c6e740941494971cc4b2d44039e36100c837860f1f9e292c80983211e1a09ac1368407200e47f43de860f060a5b5c2b2895522124f141a28347007a1c1c02b92210c8a550415c8e6d0de22b9c57b8af10d124552837c40709be1ef4837907f87aa296a837c7bd20de0f5457b506f860a101c3de83d5164e0bc41fa915088073c6c3de8cc70806296c1ea8a529e37183c2578f1b080e336c7e7cb192a222ba278dc4af0c1e0f448274cdb92aa336c78644af872212bc64945bd8b7a59725d8c57726c1115e2078456826709945d84031826600c223ad19108e919fe276867e840308040c24ee78c8e3f3a225c6450895305e30e8c16886f005c21b469da0f61a72760cec10a39263e000898e983b15d460e40af815e52ea40cd3591e35182e3058ee68eab20643aa4b7788162dda370c4d30dc1115e0d68456a0d733945fd5063aa2229ca82cd51115ed413e0e6951115f5292e525951114a1413659a83e515f9009e2b7815d004d40d620f8ecaa0570bdc52d5007a95a09040d5910ea003152c2a28aaa98e3183c05c854b18e13fc61f28b269fd712dc2a8939920da079c0f294ef0041379e07b8de6810f17640434fe5913e22ec87c4fd788f615e4ba14fb19f6215146784fb5905a025a7d8c5330a7e33d487f8cf29373504c4dc4faf896e1544b5d939908ed3af618782eb16360c1c1cf8ebd15d53eae0b78ae09f4f06849f74a2d800228b27abc00119a92cc639c8b3089d70684275926903ad))) (q (ReplayFast.packedGroup 6 0x8321d9c5331932116c614850686cb025c7d2894f26e90cae1e7867d06561ef4257857b22110cae013867d080e0e741e793bd0f7a06c43188a87113222748b8888921b60cac0f48955221215949e296a70dfa16a40c785af007a037ca0a83650fa60ecc3e7885b088620742b0872308f2329a1d9cc810c16320a1b2d1f704c90cae013867d080e0f3c3de832b2796040c2fb8601041643342d48a87113a22241b28c8918b232b21b2ca8711363f6c44e8bcf04ca206c3e3432b8d2219f40138407277a0cac1e78a8711360e743de873706ca0e74307862b192e32cc0f084ab1da63b6c6c083b310d10d963de87370a66101c9de832b150e227486d889b1fb606c431887c71dbe15845e793c11ff2099439881631da63b6c2e890c706ca17dc9b18ea48d23101c72e8027079e2a1c44e88890cfa0e743de8691191232dc62c85331dbe156c6564691880e397434885331062156c76f4831950e227444487c718b250223e3c3d518f519f601384070f7a06c4318876b081244ccbc1909328da534c37e867d01be1f1c1e683e31a26182c68647c78e6e182cb9f47378d2232da391c60b0a0e116c652469187aa32421e7c7370d22009c20393bd0f7a06c43078631079e1c8c0f48955221215949e296a70b5216bc2d9803d0d7650544c087c7109a110c04293c3093e1a344188707160e26c2426c7632eb620866dc8b448e471ef43488737079e1c8c3e38821283a3782410c3cd0d211f1e1f18b26879f1cdc3488027080e4ef43de8e5d079e07a44aa91090b5216bc3e387d38c461b1463f93da879f101c72e803d0e6e1a4401393bd0f7a1f1c1e790c527a210ec2e8855b2bf60614019849f08e616cc10343cf8e6e1a443de87d30f7a1a4430783cf283a048c59543cf8d221ef430783cf22022274444970a879f0f3c5a247d3964e0f3c58c47c784ca06243ab839d02ea2ec474347378d22009c20387bd036218c40d6876b081244ccbc1909328da534c2fe867d0d761b5c39187370ba23e7c8ca8fb68e6f037c37e860f203216dc2dc8635113245c49d68b2f07aa2d32391cb2d079e2d2a36bc2650a6a3f7499246bb8a7e14cc5a3467da9a600f40d6966b18c651b407f86010bfa424c9de84772ea240642db85db089213e486b86bd0cfa5092348c0270b8a183c3488b090d56159458885330c6a227444491cf15c91aae01387bd08491a4601387bd2126109222fc45f199d15ee0c793508a6b183c31882650d222ec4a7b45038c4a206a263c6bb27b512be543889d21b6171c8c483cd2b16332a212cb0b070f0f5458b43818002524a112c001070e34aa02bc001197e0f5466b4027804e0e0421284c705da2a8c1128097102a015a112cced081a07a43c494cd129a140a02bc381084a009c26381e90f12533420682ed1546089467680570002273c25780970a071c9c74285030ed21c1486744af82de12ba226c4272442113498044c780ae00042e280270c1e0e0411285351635009e1c087830af62a1c44e90db004e109402b84c7012e1d3c2cb86ab1ff2058c1cf91ae8d5710941c08057004e15ec26380970e9e1e0c2cb839f095e058c8d744c7950e227486d84c68d130bdc369806d01c603843e3807a8b03152c9bb457b80ae00042e280271636183c29ac535113a22248e78aea886302c4b249364804f10c402b800107022ca42bd8a87113e22ec0138cf702de31945fe457b80021cc43a78fa519ed10c620781ad0ed659ac1c087830f7207840ae842500ae18c42188a8705da226c44f859720f23f6c45d8027012e15ec0b7895d085a44cc204820b20d21eac2fe93b50dd616047d693010d1a1a5408685b7009e2eda2c0c001142a41cc47f4027870210943c18597081e1dac3dc86fd035a59ac0ae8057000215bc312907701ba1b443758581004e3a149808a0b0d2e324c675838f068a4d9415782e50e3916060008f112e4e4a64508457b88622a1c44d8fdb20f20e04176840f035a1dacb3587830f7207840ae84250c1e18c404b816f2ca62574058842d0af616047d691c3040d160620781ad0ed659ac34b8695192633ac1c78345063a2134031804504761aaa2bdc42b196910c6207876b07021e0c3dc86fd00ae183c00085c50a6a227c45d843114aa152c4508aea8863000402b85c50c1e0e0429a889922e2248c20781ad0ed659ac3c187b902ba10942c087310e9a1e8c3d29301167610c43a78b3c8863000402b85c50c1e14d444e888911363f6c44c9171124224743dc86fd03c210942b5857f0af605cc0b4842d0d122ce4218952f24be466c94b80ef01ea1dbc3bf878127351a2606784f90c02081a2c0c40f0ed61e0c3dc86fd035a165c59c853f0b0208348e186d127e60bc4575458181be040c9d78b3a8567402c1594535a20226e222fd2b71999100e00083e508051096212838100ae117c3c4822503d22a1c44e90db1e1a4c643938097098f05bc94384af800231945f7445f87021094112805700023af2212c05707020004187860f084a0f445fe8c650ff2058c0b78fb519e11096000830f07a22ca2201c3d119f50e0602b967c863f0c7c36b43219156240a11fc68300c61f3c34f823f04a5097e07485350c1e26d212ec4df04a508fe4db868280db1504a1c40578f7a015c036825d047e404c66383110a96183c10f90f71132227441a888921b6) (q (ReplayFast.packedGroup 6 0x11261cb8448873706841058103007a542c1cd897b192e3244132853324161ce40b19743230e323222bc0270342101c1058103007a0ffc068950b138a33141cd897b0a6631ec132817524110ffe01383ff072e115a1ffc02708ae009c23281a1080e082c4bb860301a210841ff847300a651c4a164473880e0684105897703ce07943de950b09d644c435c83330dd2380445e43ff804e06845bd82651f42227c45d88a50fde101c21082e50416037c4bb86030f7a03441ff854b025e018c94f8fdf0f720f5437e90f919b9119601384070f7a112422bc3cd281511260d08b7b01b20e6a1ffc1a116f603644b5839b8342082c4d0866a84031ac42ec8dd280230014008820086cb223c34790572af61aba195d4ad16ca01720ecc357203600fca1340d9843a193410b865f0ea60d6a068c027072a04a2025c54b112d009e068802702da012c0ec8001098d009e013804b03b20e6c0d880d101b2000458d832d0ec62d040008a550c1e2254932889d167a2224312854b220a4ddc59b87310ba251cc862832a83b3009c0d880d101b2000402590930812076423985c702da2a1c1e6889d1552222486d958b24e24d4c1ef8cfb0e6233cc2cb830e86570f5cb6840d1804e012c00080d118fa2c34543889d0c620cac88485a906ca140c3e143cf8876128a1b2c001161a065c8fb8c9e8657009c025800101a231f45868a87113a436c44485c7191637d41e791da81a3009c02580010c6203648498c8b035a103c834820b226606c4437876b161a2a1c44e8a910f8603446fd8c9909ba55dc08640d180022a442a58b0d0c62062464f8365146a4ed473d404b8656012c01380d9036203440f484070f7a171c543889d21b646241ff844908ae4d44b94818f04ca404c348910f0d560bdc06f86d319c5115e025958b06551126ac58aa68097012c013832b150e227486d87bd0c1e33945f584490dfa0cac543889b1fb62f3c132804b004e0ffc1ce889f1176227486d80d103620364318854b08ae3fe40b184650656009c06c81b101a22a1c44f88bb07fe012c44d8fdb179e099422486fd08ae1d8c0cb860f113a436c6728899106a07a4355901306220dac1b68be305ee0b5c3694465a7aa3b7a22bc1e9080e404c34886ab05ee487c640444992aa0342025c02706562a1c1ff889d21b6222444d883f11321ef406c860f15362a348f0868326f2018c8f087330f9e199c34f8763032e23b42e3863118b21a8454982150ba22a5494886db0a7e012cb0f43ffa126034601387bd06560364543889b20f203440b684af079a0ffc224958b1a1a1b8c8394449ae520994543889d21b605b41e688890c46562c9388731218a37ec68243ffab160ffa068c32b150e227486d80270f7a0364307847901a233941ce86d700a610c6203842082b71f1c64440d1804e06c419587bd01b221bc33e86d708ca112406890a302b617dc0f395e3209646cc7e09403055d056e23287bd2146079480185f703ca4184b988c550661034601380d906561ef423c854b036221bc37e867d0dae1194224860f150e227c45d889d21b6188c218904b02b60614862940301a20ae4368857b0e3a1c641ea830117c110c601380d906561ef423c854b0cfa1b5c0138623036221bc224881908ca101c19580d908ae1c1c35581d903ca079c8018fc10861119620f812888af19443828465066111263b581ad080e115c1c744318c46163422485c72ac2406c21882b08daf1b5c03283d5185d1b5e1f283d1192d11e623c8a9a8cfb09940b7934318ca2faa2bdcce517b911e61ea8a8e87ff2ad41e68a9a86570cac0f48479004e06c41ff87bd01b218c42bd8a450a96226c44e88a511121fbc33e86d720261a4435585c507c640ac5938b4b0ec653d4833877724d601b45a2869f085a018c429472387fe336a355c56f281d1a462328b008cfb11e4013860f16125444572457b88f2009c3de80d914b6293c1968a5088f3424c195c6ab0f7a0cac1f18b34876710b4a35432b879a1aaa0aac15523fd03661d9832b0002036423c816d098f0f349a893b3031e442465f4479804e036419583b30c62000458d8df90ec62cf423c840d0af6040c8878fb90b5216cc24887c316721894263457b8656000459d847903d20ecc06c8b1b1bf22cf43b180270362183c6dc8533166e5d6c9bb85d116821cc4312872727ba431478589b081b30cac01381b1035a103c3b5886f0af6036488a457b804e06c443786fd0ed606b41d9832b000211e40b68a87079a226444d889d22e23f6c44490db2b164d448b2927119f6167467b87310ade18947d890c119e243142e88a6d19e6444c67a447987660cac239c001079a2ca21d9c02706560004586860f150e226c44e883f1112436c1d98c7d1bea4f0434187cf250e058c39880630d3e327cb1c84730ba243b464e4473ac7214cc86285d11936431c2c584ab0c4a10b426a86db19450ece849832b0002009c5868a87113a436c4448c8b076631f46fa93c1079f1f3c94381630e62327c00096390ba2431c1ea862519450ece1958001004e2c3430781ad081e0ecc64e8103041a18048668c990ff22f7a1d9c027065600046458027036221bc37e840f035a0cac00083b3193630a430543b38c620cac01381b10f8621bc37e876b081e06b40008b0d150e22648b889ab135e0d941d9847301b2) (ReplayFast.packedGroup 6 0x322c0368d3f19e232fc9588bfc820f1bb49368d14820b068426440e1a0d24bbc105406d811244b48c385d90342427c0be8177072619f2033c3cd0c1e1714000802701a20414083806d01c218d444e888905f2019c63e91cf17bd01b617c8107020a11bc03385c503c2034401381b30002025c1aa8a45079a226c44e88a5135a26a463e907911121fbc8e7808d073201b464d439980ce025c068810705f20d541e6800118fa06c400083cd07aa328c1e8830f148a1d8c44e88890b8a253c3b9435580022a446fc8a9e81c3152c2bd93d1121205e407042f980ce0344318800105f229142a583cd113e22ec64286fd11422f7a17cc10700ce034400083cd1521041e082806701a2009c89681070731079629f85331432204c6924107804e06840f2803d011244b48c3909f0bb21714068860f0002041c31a889b1fb60be404b856f28d205e48ca8a9707fe085c32d95ed12e228643838fee85f300048b58bdf193a1a9c7784107804e461c0b181a103ca0344000853f0a66327450c8d25181e204c3be8096820b019c2e280d1004e183c0008107254618d444e82f9020a025c2e98355095d0416083810505f2183c2e2800101a24a8c31a889d1112226c7ed806722d65c0a082c60f0b8a00040688107254618d403383cd1522326444f88bb0c620bdc08243558c4a59e217cc0d100ce00041aa410780ce041c17c4355879a326217cc0270342427c2e280d10c1e00041cc967b05f2025c2818635113a222428a88d9139625c49588a0c85f3000406882f90002226c44e8fdb111245acb824107804e18c406880670f8606841aa8163020e025c2e9840f0ed653b4b35897a820f03443078001020e440464c877d18150d5600080d12cf6009c2e281a10c1e0d5404b856f0ba651a42c48625243a1cc4b8b85870ee2109c46990bd0c6a44045058a0d186e180c7f543558002034408382f98a064c92083c0d10c62000444d889f1fb622ec8b58bdf19320bc4082d7191909019e013806702ee05f40b180d92322025c1aa845f08de1714068860f0002041c07081050c6a41d46ec41078f2a17140f0800107a229142a59353210a22a4914830f113e1cc4058842d11764abc60682f90d4e13aa082c02700ce05dc0be80d906aa117c2e283a301a2183c318800114ea1a9c0708635113e22ec31e40e191fa14cc2bd81051576041c7e44067804e03648c8809706aa117c23785c503c203440d9860f000219ac34183d1148a152c187889b114a41e43f7808d00ce1a9c5f7896f12e61d8c9bb87830e62165c606806da6a605a43444067948a226c83c808d113e22ec44e88890a96171406880010eee1dc43b187610ebe1cc439e8783139227345f7866711420c040368ccf0e42019c9a986d30d6e05a407091fe8d0729d4a888a9e825f0bdc074812e80db225445287ef113a22242e28001239e0c040368cce8cd7009c22f80d10c6200041c992410cd61a9c4ba84c68cd7000401380d108be0d5441c8087072648649208105112a227c45d80d9074618c431e41058a46152c299857b25022aec01081051f9113ae27588a08af7152c6364355804e117c06881a10002461c89681e5030205f40bb839306aa025c1ea866b0af519f619583fe8cd706840f2803d0112427c2ec866b0d3e1a9c4b890390042129425188770ab65c948e1466b8342079401e8089213e176419583ff12e23bc450c457b8c1e000460a8d311332335a22fc0270002183c068857b02c6060404b967b2cfa19ac9ba845f0e624e1c9d08fdb0ec6226c8808ccc88bf59ec3c185972e4e4fec3b1845e8cd734fc013457b8c1e171400080d10af64a8c31a889f1176227444480270c621ac4b3d87c323221e0c04b96610cce15a47448f910af207cc7c692c11c89199e31385970f560b9c955463d8342103c3b58c85072645141c690b1041a17dc0f386fd0f061c7c38c82e505ce1b443d5834d29d515ee2e280d1004e0684307863100021ac4b3d87c32322025c2bd8635113a3be4444966111c515ee2918a0b0206082c10287b70c02147228acf3f139d140e2918a0b2e4e040c25b851d0f6e3972263c5d90342103c3b58c8507260e3490c84c689d71c8435b86e0898f068428a81d2895f0e8c1e6896688e708748c2445793ae0ae21ffc021207208ea1cdd1010a8a1aa4b0c41e58206235a06cd67d01a30ffc3de80d1004e542c307839b01b2115c13281e511f22714502854b1e2507960d089770bee555c3de94e50ba6101c10581e703ca17f4a8586310c7a00843c5805b0b6e1d743b4895108ca5d6cb6593fa88cb148c2528a1c88af05d46fc92090a962a7206cc3ff004e1ef4a8581a108ae26941cb8b7b01b1115e1ff802701a2542c307845718f654445ee445787360ffc01381a1080e082c06f897703ca180c2fb87bd01a2542c1cb8b7b08420994172845708ca3e9c2d385d90f721bf42398ab51a0a3f9452244738ec60e5c21082e50c1e098475696951f3222940b181f30fde4a240eb44658cba28241998f9902c64c5222bc027080e0e5c21082e50b8a0e6c1ff81a10416037c4bb85f70f7a0344a858a9d1996271c522854b18e209847d3889d187a176444491bf00a6256c660439b87fe009c0d0840704161ef4a85860f020600f422b876308920e6c6fc826512f628144fb85332eb50e6ea8589a50735)))) (q (q (ReplayFast.packedGroup 6 0x3f6c2198cab1342233c200878f0f7a00bcb0a842105ca131c5fd89e52d9a208c67480fd08f23374358839b05ba3962263c30505ca09943078f9907ca058c0e6974f0d621a9c6208eab05b20e6a10fc60f098e1d8c44287bd043d131e3de8ae7164e1a9c4d3443f81c609942578fa111323fec0ed8f9d119e12bc3de8265277e10041328fa1113e22ec44e88890b76244c48a8ae7164e1a9c39c8f990ede05cc0b480eb8eba167c3b0875f25ae48c437e82f101e203ac21f871a896313ec6ee44af88ca32ac4d08397119e0994013860f095e12c43de876312ae2da44ac823908021e3c35382f12c2a4fec6dc88231e92148c5dc8bc1044619e4ab58b6289630e5c30795b9060a544454244af927624f45ac84af08021bf4380842125ae2e5c2d892030a3d11964678265096211943de83ce88cb009c30787391f4a1192258c02715aa2d640b78c64895f24f449d86a705e2208c1cd8b97172603f423ccfc909991196a888ace879f009c1e74433843a085c6ee43ffa04e0d821c3cb8d1bf22e7212fd193264629420a5c3cd1911038e3de843304ca097c0a5838701c63e8444c8ffb03b60ffc1f193408867099412f814b070e1ef43ab83ff07c62a3c9e783e3191a1ce43528b0e81c7009c5318b7f02ea37e49048b8f0a8a038a1c3c7bd070e0ffe9478c96870f0f8c9a18b0a83bf009c5bf87411751052e3de826504be052c0ef860f070e418c132825f02960e5c0ef8fa1113a0e1c55a8f9902c6075c83d80630bb22aac8009242870f09947d088991ff6076c1c383ff1f3a332a1ffcfa1113a0e5c013860f0c623e640b1974f03ae1f74031951119821514921438784ca3e8444f88bb113a0e5c20293cf2db20b9418286b10c1e0e1c6048d050f0a019487c95071dda0b7401691311cb10e1e1f28c4d1f3215143bc924283bf009c53187bd1342009c4a28941072e183c3188ba90e72077c5c787632e862e84044974f0bb24e5c89e816302ee00842d9920b274252cc34f846483bf2ea49e796d917420b9418288630dba2dba0a5c7bd070e099412f8fa111363f6c19a81df02962f3c529414b84ca0cd40a581df9f4222745018a07166a07760ef81dc8297076c1328fa1113e22ec44e90db11363f6c83c88991ff616ec1f283a9060a0ffc0b78fa52326064c91c965303721e6406f80b100c6052c2918e5a87ff3e8444f88bb113a222444c8ffb0b762cc40ed8ae90d4e1dbc2cf975903f6037c17882dd01ee43e475b8b2f16564b3459643a9979e2bf21c3c26504be009c56b816f1f321ef45d4425f8f7a099412f838707520f347d0889f117611e41ff8fa111323fec94a83cd07aa32221ffc1b10ed610149e783950f721bf41ea8cad0bca43e21d4c25f07fd0be601383d505f10e1e12f826507fe1ef41e683a9070d0ffe1ea87bd06ab009c17cc3cd1719097e3de835504ca3e8444c8ffb252a097c17c896b04be0d5417c83d5101610141cb8a810d4e02bcb1b42f984ca3e8444c8ffb252a22748df889b1fb60e5c0f082f907aa0f440328113060a337421086a50a8a0f741f48ce303fa4bec06780df1e1e5bca1aac7bd04be009c1aa83d514d50d56013860f05f20f545ce876325b2044c6dc8bb885f35b6418288c284bf09941aa825f0f7a0ea483f425f8f7a0d541328fa111323fec94a83a905f2097a1d4cfa1113a226c7ed907911323fec0f0856b0c1e18ac7d291932472594c4ae83a907a200ac33785ef0996030c3f0900503be10d217cc35504ca3e8444c83911ff64a5417c96d711850d563de8354879f3eac57093b317390d56132802707aa3eac570831798ca2da217cc3e9080a464c12fc3d5164d07767d0889d21b6226c7ed907911323fec0ed85bb02de3e940c992392ca625747fc8c6503b9077e35291f883bb1cd40dc804701325cac01587d70ffe1f1418b856c81c74f3c5d040d9970637e45c940d18d6202f6353979880cf037c92685550bc63dc415e8f62804f009c8a9806701a2009c31880010b8a0be4554854b148a226c44e8889017a15bc2e980e303ba33c423080d929c6322c65f96fd23b633ec398858918de43140b1842d24d633ca0eec06701a2000417c8aa905ee291444f88bb113a222431890f90dfa32149258cbe81c702f403380d100020be45548cf51af233c401385d300ce03440008a45113e22ec45287ef113245c42a582f70e0203a40978ef30a0e1c7c0318cf308b21a7c1e740d983020d5205ec06701a2000417c8aa9148a2274444889b1fb620fc2e289ed13d6279c77580270c1e18c467b916b191603643ca825f05ee0ffc678835502c605f40bb857d28223f24679935308661b4c2f581df03ba038c05e845f8f9240fa1ffc06701a2000417c8aa904be0bdc06c8783148a227c45d860f0c6243e443186fd0da221bc65f87632e861cc43d585f30c4e33cc511956684bf03643ca806701a2000417c8aa9148a226c7ed8cf722d6322c44e88890b8a009c307863119ea0ffc237835502c615f452288a50fde22648b8854b05ee287c38080e904be12c49f986e102590ffe03380d1000233d417c8aa9073335e4678435593da3bac263835485f3019c06880010b8a27b477580270c1e3ec431a889d11120be44bd840f06ab32fc8e78bfc85f3183c03380d1000217147d88635113a222444d8fdb004e27b47758cf722d6) (q (ReplayFast.packedGroup 6 0x14f499082f7274e48c464480b303360664b3787c50dfa1f5c45090f900f5000e0ef817301b209942dd860f0c6e226c83c81db011a0f9444f88bb114a1fbc44e88891132209c09780eb0a960e1c072853d26424e9c91880b30b3e066c0cc821f133e4d744ce923500061dbc42c8668843f0bdc2a583a32cde202c37e823716261c7438f8269104a4014334923483bf09942dd860f01b205cc0978637113e22ec44d883f01d6045401389390a960f9417b8b6b08021e3c7cc9235079e10b45c185d9043e11840ef8b851f9215344bf8843093d087e013860f170e03a4751412f84ca16ec06c821f0c1e18dc44c8ffb216a0364132821f03b616ec3078637113641e404688a50fde05cc0759163025e0e8c08a800113c6277c73e93a701ca4aa405c80b30336066422f425f8d4a3f5a10fc17301d6458c09780270c1e2e74a888b68825f087c13285bb0c1e036401381730c6e227c45d889d1112226c41f80eb22c610046558397025e108c2ec825f05ee0ea423081df0e7248d43b191cf085a1dbc34f90b316c10ea63c7840119560e5c2dd803d10863e6439c92350ec6058c21683a90edd097e2dd825e884709942dd860f004e18dc44e888907b616ec8e78b5e87b71d8c0f1412f87ca16ec3078637113e22ec45287ef113620fc3c78027127a2db47cc923505ee058c216812f172e0f3c5c985d908c2210c0ef849f0a9a2e521e7c89f1176227444481e32c9a43e2097c2f70a9635e409788231726018c1d4c69f29350e1e2a585bb0c1e18dc44d883f01761b6c2ef85bb0c1e18dc44d908d01761b6c519879b26a5097e3078637113a222401383e5039a473c5b641df8a96183c05d86db1d6e1b4c26d86fd2ad90636180932a82e7036413285bb004e183c31b88991ff605cc0c68c9700d62e320c6c1df031a05cc4d182650b76183c06c8637114a1fbc44e888901ca0e1c91841df84ca16ec30780d90c6e22647fd806b031b05cc13283d503bd05ce12f818d02e609942dd860f01b218dc07292310332066c5038a03113641e40ed808d114a1fbc000854b11f64e9c059845e831b06340b943878b3e066c0cc854b0e7248d40f1876f274e1a8c6c2425f82e6087e075826501b216ec3078637113622943f78fdb0a964c84031968b222d063613285bb0c1e48dc06c417382e609942dd860f0c6e009c44e88890c6206345ce91cf1685063607581a5072e009c13285bb0c1e036431b8173175210143b5880b0a96227c45d82f716d21a9c45088230dfa2f043dc85fb0bfe1e340578dc71dda16941d385212e423aea0b9c2650b76183c31b889d1112009c1ea873902e6476c5c7417384ca036401380eb0b76183c31b83d51f32058c39c8397114a1fbc44e888903e60bdc0d2854b0262018c7f091b9174104960b7880d101e41e486d812481d709942dd80d901d63e840b48173031a2c5c7cc81f3114a1fbc2a593a6831b183c13285bb01b23e8444d8fdb095e22744448169043e09920b9c0eb01b209942dd8fa102d2109413285bb01b203ac7d0816911323fec0b9806b166905ce13280d91f4205cc2dd816911323fec0c683d510f1063613285bb01b23e840b4889d11120e44202842100a6429c59886a701ca1dbc2cf923082e716ec0b4817311363f6c1f283d5075105ce96c8b3482d3227486d889b20f222647fd81db02de064c91c96e92ca503ae075802704ca119456995ab1f4903ae01380eb171a0f545bf40eb804e036413285bb0c1e18dc44e90db113605cc7ed95b3031a0f3c075816903bb014cb6c418d831a2b820b9c0271f5605bc1ea8ad682d3009c4618b6e81d7009c1e88ef681b31ef406c40e38c4e5c2206cc0d904be09949bc909504ca097c06c93790b762a6cb4a889d1112038c8ed8a8c81c70994071825f01b24de40ee8a9b07fa23bcb4a889d111223b444f88bb1f3205a40b985bb01d629ba0eec02714be1d0453540d984ca4a3c3de825f03ba099406c8fa1113a222444c8ffb03b63e749ae96e483bb1ef41328fa1113a46fc12f81dd279e0e541ed8175070d0f6e0ee839501c60f6c13280d904be16ec30990852b7259bc40596eb09a25e3453d8064870f1d5c2dd816303ae018c1c385790e7232b43c28482870f1ac46ea8f0483bb099406c8fa111363f6c0ee93bf0a69077613280d91f42227444d8fdb04be038c1d185bb0c1e0e1c842857d08461ce458b89bd03b90e1e12f80e307fa099406c8fa1113e22ec44e88890b7605cc0b4816f121e2c5c486873901d62b9206cc7bd04ca036412f843f004e0f8c1c340d984be10fc3de802728020994263860f2b560e1cba180d9022612c2263d28f004e2b4c40a8b7c887f1ef421f93cf01c60f6c12f82650b76009c30795ab098e05d42bf8fdb11360f8c264d1011771131e0138b8d09630f945b5443f8f7a097c13280272b563e94219cad307c62b8212fc265087e3e8444c8ffb01c6477c20080e30866099412f843f1f421ef444f88bb113a22242dd88f311ea2a9c39c8f9902e605a453880eb8d4e03ac3b7443f84ca038c219825f004e29848b08a5c84bf458c467843f03b63e8412f889b1fb60fec3de8a51179e2a9a257c31b07fa0e4487a84b1215510fe0138a4902de3e945438731113a4f9c86d8ff914c110ce071843f04ca12bc7d088991ff6076c7ce83970c1e09942dd8fa11136) (ReplayFast.packedGroup 6 0x473c5ee40478166030c01180d9008e22541f1889f117622647fd80eb161503661ea80d881bb039495440d98246036405985d303b6008c307815b2d2a226444d8ffb20f20f9406e90630a8202ec83986db211a20fc2ef90a5009503761cb80b30302174c307974f16f61a740c7900b25f636dc1f4873129fa0c1406e415b8246008c3078cc32a223002091c0d901fb2f2c05940f18302174c42381a50ade1dac405901d2e6503661ea80d9112a22647fd80f123be2c62078c89500460364737889511323fec8ef8cc281b30364202876b0166183c44a8899113e3fec8b883e5117603c457e853f0db6581c597812301ca294c18280fc824717143079231265e063cabb8b2b25320b1c43140fd9cb6019c1648b2a81e3225444f88bb01b222647fd80eba326185c91c40d980465a5444f88bb11323fec59685c7032648c406f919313ea0e44202965f0ed602cc16e8a37058a039468390f9155a33f492682130be65dc204cd1930c1e5b3c5a58f1d25f501e629f91f328ba56fa025c83f02c6162c21687ca808f0f8c647402380f203640238c970362026401180b30c1e22549dc889f166a22ec025853d1995012e311876b080a0e5487587b90322412c37e90c50096341206cc0790132011c01183e3036202cc311860f148a229444f87ef1176036429e8c7a81b3152c3b584051c1a2f4464886fd05ee4e9c87c80b11fa6323203cc0790133011c013809900de2ea204cc04705f101ee6fd889c80f31d6c0114047808e008c05986230132174c46e81810b0e1cc49e8842d00f201ec68240798c1e009c01180470166026431188dd0e6206049e885d30b0e10b403c81151796225444c889d1ff64a5473e946b19b901e65dc8079099102660238023004e026459a8b731751026602380230eb6009c05986230c1e2b8454383d1113a019486d8dfb19ca2ee402982152db22e72023c0230166188c02385d311ba06042c38e130e624f4421683d50132225444e80b30ade174c75f81810c4623743a493d101b2161c21687310c1e152ca35853d1981037661e8123189903661cb9241080a1daca71880b108e407434d90d508d902660138ba100f7225403cc54b0d4a4b1c44e404780460f54023807916e6183c7e7407987aa011c01196d916e6008c2a58a45209a2264452889f00a63fec8b887ef117622840728bcd0dfa063459788831655011e01380230c1e2b5c543889d21b601ea011c0b30c46171401185d3008e586c44e8079156a2814409935f1a0901e62e280792c36227402380230166026406c83e3151d03662e9862314ae06049e88587155640041d94099813203641f185c52c3622647fd81db2681036605980c38ba615bc09740998b8a586c44e888911323fec05989090ba63afc52b839703021a74937823125f60c141f494fc80f3011c011802714c62ea401380b31282204c5d085d30c1e44043528545113a22248df92cb030201be1f18b7e808f008c02385c52c3622647fd92950166174c1ea856f00de04bc0a5406f8b8a586c44e91bf111202cc311839711ba06045e581170e624f44b6680630ede120466e40478166008c013860f07aa29ac4ab88131772174c31184c90a8a01ba011c0b302e6225444e888903be008c55a8b35008e332c10a8c591a09011e0c99351192e22548c983e9113a436c2e280b30c460e4407590c11a09008e0ef8173112a227444480b301fa562c011804702b6026462c80d8808f06c444a88991ff648e406f919307d2227c45d8bd10dfa01e402380d880f343147e492ec804703f40b980230166188c04c90c100f1026605980270c624f440b18c650fb901e6013860f0c623304a8887dc8047077c07e8173112a22647fd80b30c46008c704923901be3f2451b8aae80470e448c983e90326225444e90db0b8a02cc03c80eb004501e68c9889511323fec91c889f11760b74023c2c521f1008e44a88991ff648e40c99193113a436c44d90790b8a02cc31184c50ade0264a4b8c650372011c1f2802300f21f7c061409981320f9462680cf060a48e451b82dd05a20b1467f8e371c4a5aec3d780dc813348e404c80b102d627c44f780df098a28dc0788cff124a12dc2a896bb23761f8435e938504f6030a07ec1df02e6294c07e83e3161503f60ed889511323fec73480b3080a0e4407e821f165503f61c884051232246c44a889f117622748df8889113245c405986230d4a151411b818302f603f406a8b2e81fb12dc2a88faf01fa21f428e42378d4a246448d8e11259616942d4831f01aa11fc59741df804e05cc56b80270166077c9e8816318ca2d6a0efc0271c5e02ca0b9c5c502e6586c44c8ffb2606077a075c5d127a210ec862855b02c603aa0efc3d502e6296c0ef83cd162d077e2e2961b11323fec94a8b27080a02cc1c881df043f17449e8843b218a156c3a8834f21ca0e14807849c83bf1714b0d889d237e078405986230c1e2d14352854507a2019406783f91bce51bc5a6847b096e15449944173804e0f5457080270166188c0b993d102c60c5a0b9c027016643045dc412f834a202c3b58dc681d706e41a7806323e9036664683e31a0902ce3de8002811b59a4990407b99ca2d6a001c265251e036413285bb0c1e05cc0978637113641e40138003171a076c046854b137a270444f88bb114a1fbc07581b301ca))) (q (ReplayFast.packedGroup 6 0x37605980c3016f008c3c7840101e202cc0a6802f2b72014c0ad816324f6141401f80330012037405b9615100e0fec81b82230cee2c24197833a81bb59bc11e880726164b540b9966f0ed602cc358822318ea1744abb84612492063c29180dc82e73194527415b80a61e3c20080ed02e65854403813b02b505ce3b5966f039605ec97195a302761c1c19f8807070655dc0b9417b8ade4b6c0ad88070706371c2e881739baa3b820add01b05364f642c6414d80461004b6b413b85364042075ccab0302174c46e8db706c20d742fa8427045203ac90c814a81e3013c1cb80b30302174c011813b01e205cc059806f0e62056c2cf96952eb222647fd814d25f505ce078878f08020e5c0c085d313425d3c358961500de1d4411888071509056e2e29695113a22243b786a7150901be1b0806f06b904ee02780230276014c059818101da10043c780f12c2a02cc1cb86a716f600bc755818f05ae5d6209dc04f00460e5cadc40ed8d62088c322815a809f019c0ed8023009e04ec874877b01da05361f2814c8277183c01783fb15ce2944a17854b01ca1eb2076c60f0246018c2e3813b0c62013c03381db004602cc30790e9279a1dec09183e9113a227c06f888921b622ec3c7893102e6014c07685d12df605ac94889d3084e110c0a58c51151629e472d417380ee01c420f878f2c2a08fc55086a705e205ac765413b809e019c011813b02e600bc0bd83fb1fe105ee1fd8afa82e71dec0ed90e90f9a05361fd97a68277009c0278067004610043c7802f2c2a03647d495e71dca3a9206cc4010842014c6e58ea50e4a092c111822b1d2902de0ed80b703b6008c874877b0f1e585416b8ea4816f0fa4874404f8046100406c80670046183c05b8063024605cc059813b01da1ac4182860f00c6048ca538027005e053457f804f10a2024401a8e6c829b05ec0a685230c72227c45d90bb0d4e45fa0bdc14102f60fec2a28b1c82f73be475482511d9104ee3c789310ba201fc042816b029610ac01e813b2499052e8fe8abc816f019c30780b702e6076c059860f21d24f343bd952d0246226444f81631ff622ec1f281cd02960fec03b93d1188102de011806701b247f4059860f060a02dc3c7893102f6585435880ed111e0d441a9834504520eec5ea82a1067a5cc486395590b4a16a42dc8fa300c2037c66c923082f715bc2e8805d0ba20c148f4816b21da05ec447835106a60d145ea973082f72bc49138aef0e02182a0b5c5d10446191485f815b068e2f5205bc02300ce03643bd80b701be1ac40768165860a051c3c79615019e223c1a29463077502de05980230c1e4f343bd952d1132058c7fd80b682b7088c82a8e1e816f037c2b785d100ba0c148fe81db029e051c3c7855501960314498803d004254cc2da92d718ea056c1a980b682b7076c8638bd5068a02de44780b681b3008c20080d882973e7416282dd1d6e310a06cc02300ce1e3cb0a80b302ca0c140b580d901da201c392893702b652da06cc3050f1e585430780d900c6052c0b940d98166174430790ed01b205ce1f2904e81b31c9406c416b805e0c14059869f0d62088c2e886470ea2387c85f8679126a19d40b193d904ea52cc63a92d70b6205ac03195d502961aec77d87991dfd05ae05985d10c1e127c1f285230c720fec44e937315f50596adc802282b7191c13a93d906420eea0a5c60f0247171c9e6889d21b6048a06cc1db0c1e171c0c993cd01b248c2076c1db0c1e03b42e3819321d24f349188899113e3fec45d82c51f3a0b7487c8bf08247064c0df40fd855e0ae413686f081db2bb4a248ae681d70d2c170858a81b322647fd80b781ee3e745fa40998e924342037c34b239501a6278936b09e5019e4678023804e011c03485c500ce008c5df9413113a22243d44069808e01a4033806f112a22647fd9295029501be011806f0132019c0348047112a22647fd929519c64ff45534099872e02cc0c085d313425d3c0e8869d031e402c6db875104620c1444a94fd116a2262037c067008e01a401183f90131019e034804700ce0d5405980f1004e011c03385c500462efca09889d21b601a43078ae107a201940378a6b19ca0772037c04700d20f4405b806480cf02cc2b780670ba604ba033c069008e008c033889511323fec037930327fa296a033c069008e183c44a88991ff645c406c83d100ca0c1420280eb0a7e0fe498b960725f62d342cf8067104103ae44a963500d1036644a88991ff6011c011806f9c922d2a034c0470b8a009c5d480231a1a14fc0378047004e2ea40348c9727722cd444a88a50fde008c686853f01b20c6455a40d9872a4f3c3c295c680d3011c2e280271752008c686853f00d201be9568cca80d303f402380271752225444c8ffb00d2477c6654069804e011c5d48b3503265d6403480e5156901a6023860f00d234143fc8c0880d3011c0118d0d016630240138ba9112a227c45d853f03265d6419a8a051412281c501860f000250bc63286a72bae3e5c3ae816b02ca01941f3806901d620ec68980ed0f91011e1ea804701b2009c03740d9804e011cb4a889d111203645c785c5004e473c5ad40ebaaee52cc10981af2276021422180cb15c5036601380472d2a227c45d802317460f945b7853f0db61f8cb6c404787aa03640239695113a22241f185c518f6) (q (ReplayFast.packedGroup 6 0x53f42e981af04c901d6004802303b20024011813b009e01d40e28407064507160118407174d01d60118075067e0f540e28239063d0cfe011832387aa2f1a03acab3140227fc5d38fa705de08e42ec80751a050c7e26f8f44827700240fb813b06031efc0bfc023169d04ee3df813a80bb017418f413b8012008c06cc95f03b1002606c856f0ba604bc00440eb94d60f8c52f400981b2013c200878f060258548fe842100a6002440380ed2a021ac40bc817f1c0d002609d80eb0011088e49a822281b3013c06c83372cde202c190d4a1047a062c0eb40d981b2542c02782e100a60994200878f0f7e5854164873900062e6c35382391e92317c7a540d9809e56e4029950b009e10043c787bf06025854001946106420c7c67786a707c603946438cab01b2210caf386b11cb10c86552831f84720fec7a243198d620da218bc78f205a0f02180c4010f1e02f217cc76323310b8602795b8859302cc5e342698d2a40c20fdc1932a1e3eec0fd425d85de01d20c6c1932a1e43747cd404f8f7e013a068d0e30979013e3de804f00460344182818d130a30ac4c38269282a001c0658e9304520972134c7dd07220f8c5f4418d809e008c068830504d20e44164840705c207140c68cee85c30f54068826905920e441cb804f00460c144ff8a0119922ccca0a87632286001400382290196099489d82af112639b2164c2690722013c01182c91a3233bc5e381e10f0d0b26027802304d20e441ea82b2858f0fd41fc8b9a856733244af8ba684d3013c0df425d97ce2a220c6c23905e20632068c7bf0f7a03440278023180e0f54615425b8b8a4b748ed40d18f7a1efc20f80d084ab3e6c0b5d0dd19c9034602780d100460e440b5420195660f5456641d999920f54677418d9e76224ca5894ad1eb23dcc16a8e6281a3013c06881d9031a106c178839d06923b1c76183a501f10636068839725c641540c641d9809e008a07ccb332bc22aca068c41b009e034401182f11da23b1c0e287991d9a25e407c41bf804605ae0b58d19079a32f20b5c3e307aa3252068c04f037e0e74068816b218a1ac4a8f82f104b9074611c807482d7099401382f102d5071668c83f519dd05ae26f8ba5020f3464a168cee81a3041c86280d0820f0994059816b0c761ce456681d1020d06fe0278397036258540e281bf23c64ef40d085fd04160634af686b12a02080430880c91fed06fe1328003272606fc34f818c837f213c0df8763190d07162b785d30c4643240bc81d9039207141b240fd99ce03f46e1825b1d39010602082b2847f0d44b9842378dde3014551421f8e223b22027c7bd009d077e8c58fbb2471074603881d083bb076c03880e50b9a3ef20e8c2ef01ca37240e88e50809f1efc02741d19f52579a0c1c1db106e477c2c8943e82e72d4c1f18b1482cb2a641f18acc829700cc282410783062c9a05ec01b017900262e9800902e502f60078007002e052a027c0bd2026424ca85839d068a0d1c20081e90f1e4d8c20f804f23fa43bc9e289550b5e260437e81d1020e1594067803d282a31dc7368af517f230646a58c22820f074405e81e921de16bc4aa804f0f1e10049e28981035616cc2d490f12026424ca85839d068a0d1c9b1841f1e1a029c836850f020e0594847888f15ea2fe453f931d1831074601380bc832308e41b641658b6616a4a8f979512521272083cf0d04d610048fe95010446041cbc040fd99ce095c12a8dd0817b013c05e8397072203f4200878f2c2a099420f818d0d3e02cc0b28cef268a2c920b2c5bf0ec63cfc469905d250e05940c841bf8b7e1dd4464883528462e2c8a68c86835f2fa46fc8bf8817b013c05e841f0eae02cc9c9816b85e23b4207ec0b3114502f605981ae809f10048fe878f009e542c8098f0d04d6424c1ce893106460d241a38345017a100487793c512aa16a40d5858b089a029a05ecf0d04da10048fe83050aca43bc4aa803d0e0e16a40d586452192550407e404f809e0e441ca966f083e06fc05e818d16d22d5c567958b16cd02f60278391072a59bc20f81bf017a05aa091c071024505ae0c681af02d629bc5b98ae4817b013c1c883952cde107c0df818d017906fe3c7840101da088c33d904126d2141205ed66f072a0e4401781af017a40d416282bf1cb242c475541af97d20f8c61540bd8b8a586c30788991ff602f42e8816b15ca048c03190ed146e2f920b5d3b907c62bda05ecdd52772544a027c04f0ba605ac1cb80bd2eaa0e5c0c68b6916ae0cb45b340bd809e174c0b583971a8e063405e416b880240dc07682232b6e2f5485f40bd97b60f8c5fd404f817a0e740b5804f035e29845ac83010d4e40d20d7c763032206bc5b395bb14d1013e1ce8d47009e063635382f12069013e5fc804f17f505960c180f1031a2bd205ec39d080205ac3c79615060a05940df80bd16b106fe3b1816b032206bc5b386a704723aaa0d7c76320ce183c9d993c1112a5444398889b16be43142e891a916c2012e29f804a83232b7ca1b8ace82cb351c1ce816b060a059405e8bf882d710040b586b082cb0e740c881930802183c02788cd2eb2048c5fd816301be018c076816483232c940278b26831b0fec11c974683072d4c307905882f74f7481493da8013406c1ab95810b0e0024a408bd482e7174c80d88550b162f540bf8eb11f29) (ReplayFast.packedGroup 6 0x61406785b725a61a542c192e102e5061609186450322464431281290eda195432981a50ba615bc22988550f3a06142db82b708d655020c8c6250f461bbc2298854824f0c1c0204121818e12eca204067828a45da020c76d0ca2193c09181a50ba646442b7804108ea019c34c838d0716465434785b7261211ac09083b5059d048632a86530ba618942b78f1504fa19fc42a85870f4205e487e4067834a174c2b78699072a010423a812100ce38543194067824601042b785d3034a4654347876d0b6e11ac033879d0242048c02083950ade174c0d2876d0b6e11ac23a86550ca6193c31280a30042405c13b827d0c65048609180410ade174c0d291950d1e1db42db846b0f46019e23a86450c4a15bc2c4885502f20724870888f039a019c27682831511019e32a86531c2a11dc0334041824615bc2e981a50eda16dc23580410caa194c327812105720ac40508021202e519a090d1910c4a04a208cc1270232048471c41279cca049c6fb40418dde048c0d285d30c4a15bc02082a50f4621548ca937c80831e8c37781a50ba618942b7858910aa465402041858ba615bc0d28fd91e161db432a8653232a16dc302971708d602ac76e41738c9e0adcb378278829710546e741238c4a0694aab40dd8f4615bc3b58dc7060e239a03cc079052e0a5470740799bfa0a6474f403380661ef40114053a65a09fc33140338066002431883fd01ba1ef4633966f0f1e01940918395083e05cc0a5819100f21ba49f0826500a606240d4414ba62608b4a1088030076061203cc41f0012064437b94ff20ae188c07e814b00f1048e01987bd024506a673a837506ee0dcc11081a91aee537c74c41a984423a4474e82511d19064620f818d831a0a3414b8ecc831b3a441488e9e830b0a040a38ef504a60a3c3aa41238012351206ed09301ba00cc3de800900ca319c0b9860f07be048a06ec0330f7a002403283950012319c3de80c306120372091ca9b162e048c5c64173804e2fac5b493b915ed05ae701828d1bf903b60d8832117a100ce0198795000503761fe87572cde06c400481a520e2202c192930f0d2e0f040f680dd28424d3414040dd84fa3c5482b941f201a3d6c7418fe11ba9019e70a905b04f900ce3ca806700650366a1896b117a10246635827c80f31af45fb403380120f940e680c30c1a00cc2e880d880671e5401183fd0066030c00483e523fa59bc37e841f039a11c40c6809102d61b6c7668e9f04ae01e2048c00908e206c43b583fd0ade188c11180fd0296407482893d1012103661f18af90ff230ca019c00907ca00cc2e88d8680671e5401180c300120f94b3786fd07fa597c0e680d92436063401982e501ba05ac1f1853f27e24fca06ec3fd2cde072c192800908e2597c2b78623044603747d78807070605ca019c00908e259bc75080ed0d62088c292818521a600cc0a390b11255063637b862324361ba4a7f93e12e0e4f749ed86610f2607ac36183c482e71dac6ef40d98f2a019c06c40dda18a4b8cad1867101ba1c1a0b5c3e3186903661f28009039a030c30680d907c6095457c40d9949a562c541404fac060e2a004c7bd0012013c06c84072dad0596178899082b73f6c83c96532e7a25720a6c1db25164e7a09dc6e7057104be2ba81a9063a393206cc13b00120c14b6c80d8822715546f940d982761efc0a6812f01b207640b28bc707aa2e9a06cc12f029a1efc00480d915be044c0ad40d9825e05343df80d9169d05960ed804f07f61ad47ce414d809e0534004413b8f7e04ea0adc009060a013c18c817e827706fc097c009060a0b82094c5d320364ffcac08854821318548b581751fa9041e62895d281f316fc39f817528f503ae2e6915881bb153413340098f7a0022068d54f02122f0a03ad67514964ada038c16d0b9a077a029c003197900fe1df8069077500c61638ba7058e0fec6644009809e01d400480532b21002600480750f7e1dac01f802301ba080402780711b9600c406840dd80461efc59983d516a500fe0278075080a1efc0048129078e233c01f80dd00e21e3c0278dcb029639dc0ad824481bb013c0b280eb2772037454d403f80ea233c00487bf02e6002403a8405009e04a4b3781cb064a233c1e380b302b649ec0c2823d007e201c219930b01ba4b5458b40d19ca657440498d830936575480e8edf18c2046c70240319b96567401880331c0a07cc73b40b79112034203ac7bf00ea014c02782e1086205fa03ac075001202dc203802301f2008c26f83d5020d02de0048075016e008c5cd8b25154a33240ed82c703f502de01182b312be0c8a03ac04f001210043c795b905ca01d478693c521de4f1c4aa802704c60a7c06f818f06221bf405b8cef164a2a943b29306816f08e416f882921c61d8c0c84075809e10043c79615001201d4a158b27173a33bc0c68aa680eb002403a812f016e2c940ee8b9a816f186c02780b7148a05ac56a412f809e298405b8aa480eb013c200878f2c2a50aa004c00900a601d4027959080131efc03a804f025201d42028009027601d4027876b004604bcb1285d307aa0b245668d410d4e0fe40ff412f90164e5c2ec823d105604ba09dc0750012008c027880b0d4e2e9c55980af01ca3bb472c95f721623aec1698f0280eb1efc09d800900ea2d0c0118053009e101c4c289871f4e))))) (q (q (q (ReplayFast.packedGroup 6 0xc3a023c06701ba00041878047188e009c0598b6d2322017e0788064808f0414023405d80464644059404780020c3c4cb80670246017c0238001061e542c2e9856f072e019c06e814b16f2100402e81cc829706042e98001061e0e5c037873104b5011e3ca8001061e011c629412380020c3c03385770166314c000830f0aee02cca858b790002351c18740dd80ce0004187803301ba314c082c001061e1ef445e40a9800202a206ec00118ce0c3a062c5c517a60732055c08708f102a63de830e811f0414101888c80cf00041e4405f84ca0004187405b8912124c2db40558dbe0582020c0190ed6069410e82172a6a0e4cafd8ed900cd00663b581a50f7a1e0c02095352322019c10d83df003218ca020c7bd00824644312856f0ba6538c3b581a500b655dc02f840b081e023c0548bd90b0e01548be40a9811e017c3db876b034a016cabb85d3147a01043dd87bd0ade550c05280ab01ba431405480c51b8e0c3489140a98ade174ca71805b0c4a28f4020808f0156017c3db80a52a86037442a84850ed6069424387bd01523bf477c830d043d02a62b785d329c6016c3128a3d0082023c055805f0f6e0294aa180dd10aa12143b581a52aee01540a4408f80be1edc205876b034a016cabb8c570ba628f40208783024618942b794e30e4e178c04790392a8602a426080dd0cc2215439780550295031606281610a522f120b0c0011a51031600081e4811f010431281a50ba605e40b0858706e201540e9405f8ed6016cb3981a52aee28f40208783024618942b78bd116461dac02d81a52aee1e0c5e880412322189438388190309016e2e98a3d0f761e0c3de8123232218942b794e3034a016c23496ab00be023c3db850b0a2218140c2817302be03120b9c56f0f061894302919102f22f64aa190032b9e2154324817321c106163de91910ed606942e9856f287905ce8c8862509ee111c0c88001061e0f7c9ba8c8a824333e41fc8bb2811f016c0d28a3d0ade174ca7181230f7a01043dd846900be04843c18625011e05e401085192a8612fc30280ab01ba2154bce8625147a010402d81a50ade174ca7181230f7a1eec234805f0242023c0bc80212a861e0c25f860501561eac06ec74b0e8a1e8c99f8660811f016c0d28a3d0ade174ca7181230f7a01043dd846900be0484312901f232216242c397170f4604a48dd855109ca023c18682b901b90486091856f0ba6538c23496ab0f0601043128a3d0a2e1434289909128ee0294b768589243a5c5c3a287a32e22198413886ce80bf321420790191fc5016e020856f0ba6538c0d2846d00b612d402f40c5a006162202fc76b0ba615bca71804108da40740d290210c4a407c3de9191018a59bc09087071fce017c35e8129060e25f2062c56f0ba6538c020846d001e1dac60e8a3d0f0618940f787270bc6481406284c31ed615bc2e994e3008211b400787830ed630740f78625240a1ee480e87450e5e052e1b892ce818b1e0c393876b0ba615bca71804108da40740d29021183a189480f8a3d0f7a048c8c88657097240541988ee707163c8406288d501b904863b581a50ba615bc2058e70818b464431281290082048c0d285d30ade006400e80c52ac20ac4ae686ef1f5a1e8c0c8889120ae16dc1eb832910aa022424280a31fe903161ca830d00320314091840f111903160208019003a017c8c8862502520e5409185d30ade04844a88a97030a3eb433082b702e604fc06280cf028604d40bc8bd91fea1b1428c81c5029640f400083cd0da906162e986250082254400e81230ece1d1439785890f560dc40e4819121da229a090c39506190076312960c803346443128129072a01040d285d300320ac400e82b6809f009c514401d843218943b5966b12a21edc20c813f0286049c0a5804f1bb5006600e801900be189409181a50ba615bc3b5966b29c6103ca2286ef0cb6006432684c308c20642033c0011355017e8c8862502520e540208123034a174c3c4879100be019cab082b1046e076437586e512a2551c1eb86610432049c447808912c9019e3c887890082189410d8a3d02423eb49bf405f8f221e24020862500be086c14f826d0f561d2c51e866080bf06942e981d92a8e06942b785d30f12019c0ec85b7030a189402089510f224644094839502463eb481682b700be016c23481a92ce606fc91f800118161a947b38f4f059a399a0dfc523039506a6091878900ce061481685d30f2201047d686010c4a1eac3a586610d9e464409482b712a206a400081be83b30de41bb83ba80bf017c1bd41cb838a033c18641c58df620720dfc395034a174c2b781bf09fa1bec3b585b72ce6407402f830d0296033c40e41bf872a1bec0d285d30ade1dac2db9673203a1c0c02f814b141634ba0d4c791008206147d68625232204a415b8395247d061620591fc824f00044b8412184364d9a033c3c106e22582020c0410ade174c0d29194809f1c3c3858f311ea6092c6f84041809e019c1868040809f019c3b68651024606942e99191072a049c0908f43009e1f02093c39500ce174c3b6962482432b2c3e040678f7a464431281290caa194c02085d30ade048c09385892e2e05cc3d194e308d6019c09094410042405c18385e3056d05ce09f917c824f05e48c8862502521db43228123034a174c2b781270322) (q (ReplayFast.packedGroup 6 0x3e0408b81a510c20cdc1c4834f0066107413280090f7a036475d8009008e0a141d396651e6901761a58a7d128500c602e86a70061017602e86b1279e577481b80150012200c00d8047083e10740eb913d1f2a16bc04889b3208a4c641398275029249340f68bd50ab65be2048c0090f7a430a02ed5dd002a002440181a9053a044a018c0150062006c00a8009008e107c268805d050a0a5c6f6936b1ec1017600a841f0012134474e40318012011c20f84d11c760a54793401b802a107c00a813f00360244353884b00620172048c0890d6100c64258e3b100e0024a5494ff0c4e00c202ec0090dee1bd43d390571c7600c60048047050e0a5478c8d950505006e3df8009008e005409f80790006005400494b70c8a52a434288ab262636dc09f8647003610740418217111a01f401894cf205a1ef4314878f29ae5344a9c40318012011c714880b0062000c18b403180ba00c200fc0dd052e0a6470c401b827e2d4200ac00900361ac40448015035254fc2ad8150802b002400a8091072e006c40180471c2a0284aee8274803700540488397001208bc04883970012011c0a7801b01fa022400f8185051a0a5c7bd41859e620a4478f414f802a02441cb8009008e386c0a7888f1dea051a0a7c089003f0f7c6ea401b80060054048839700820e5400490530142006c03e8083226a40b42ba8185077210da00dc009111e3bd40a784e90dea091a00ac0910012011c00a839500350056004804701220e5c00f8f1501a600540d4d0572a7e1ac423184ed09d2539a00ac091072e002400f8047111e0f7c00a4191800634ea048c009008e024426889a104621a040298091001213444d082310c8e108420082728123108400480470322034c70a80a104ea191c32786af1222090c1fe8090832300243de94ff1cd62444ac882428037529c00d41858006072456d4091801202440234183852e0a6470b41739ffe017a0b4ccd70db6333a0a5c0011759048e3e8800900021f62089c0091ada011a056c0030b5e181416080ad00bd04165058d210a5e34ba080d2a32ca22afa078cd9f116235c206ecf2f052a391a068c02d1df50106068800101ba26ac020891f004e4ee44a340418002034406e85c51356085c10e928f112a288444e88891db21cc48ed80411395037600080d1145203444d587bb07c628ba069c2b104fa011a068c009008e03443de821b043a034c1dd83e107962812069c7bd01a20024023865f0436085c10e841d04fa106c9f0833a81a31ef406893e90012011c32d821b0c9a08744df86f30dba3d7a068c009008e086c10b841d083620f2062caa3008d01ee32293f68097000c10d934a807b11a40809536803f5084116803b0151006e12089631286016406d827d09d2053a00ac089262637543588f5a801b004c03e800d03ad00460088001194500463df8cbd00220e546448beb0ec6009c8ab8b8c802300540088c88802b00cc3df8cbc8023000c00484d1008e26fc0088b8d2a16009c0d084e7197a520c41e85d7244500465f591ab030620d465e88c907da4ac4656400d8006003c0084003801a1ef400680030002252401387bb1459000e0268001001a000c312842701e2005442a8a3d0e62273c3b187bb145a183c2c04015800600343128f111e560414508804b1459003600f800d007a1964329864b0de2005400d86ad000228445188a150a761a9436d8f8f0aae1f0a00dc003022600f200ac64b003e1964378800d0006109c00d801529b23e4c07880011462422c50a401f800600f417d80158f86003600680150012011c32c864b0df2512c0a58003084e2904062400d8012000c01e8427001a196400d864b0c4601ec06880d2802b1714006801f00360054019806713ca009c890952680f7000c32c864b00f5034637991c480f7188c06e406780120f9402340038002000c09180670f7e28c2033c06711163794033c0030cba192c0918753007a1964214816913e60344783807b1b9a1efc379936b0f6e019c1558f0d1eea3d741d389ec82d305a4946800282d3192c2628003007a05cc0b49501266505ce3df800282d32894aaa8a108007048c3e18009008e048c001814b87ca291a068c03d0cba10a43258dcd01a23fa2091c7bd00021e0c5128123142a189c3dd8001145a009c4a4978b1f42226444d814b1ff63f6c4c791df139d048e0008a250c2a16fc3dd8a2d0a7e009c31a8949113622747ed91bf0296048c00080271292076c29f86150b7e15c42149119131e28444f6842f0d4a46d20a5c001145a009c4a485bf020a10e40b480f082474ab44e741058002248a078c00111fd03763799558818b196400d827500bd02a614082b5008d01ee01e842708565daa033c59900cb0024175804680bf0adc4d98046809701ecabe404781520194000830f008e012c1f187bf1871012e023802700962dac0548001061e00cc0138b6d065a0192025c001061e00cc02380c5185a02a41f18064808f02a4033804700960194000830f07aa1c8c629404b81ba019c0238c4716f2076c3b188370399011e0238027112a226c44e888901e20414032805f15a247849d987cf0e62058c000830f0166009cb5b93d10ba22dd436d804a820b225444e888900020c3c05980270c4a447c56887cf10361744b5b40f1804e000418780dd16da1ef402fc00100be) (ReplayFast.packedGroup 6 0xa5c77d4255850a35da04fc28b15ba13bc04f80a30f3e0952158c265193d0a362e1853883071e0c0c1421b8a62179a0e2d7490389002e324800a801b0034026421984320a32047c21b011d0abe5aa8008838b3c540e242ad88e60102089c52f0b9503768fe81128017002c06e41cd9c2a0732057c751015d0aae0008d1c855335ec13f82891b490a7e08a8001053d0a9e2e492f8854b000469142a38126043c3fd829f1b810a861f18c14853f0bcc3fe411b87c6348a08cc1191c5a398408d8f6c852b0e8418d839e82d70a54147816a852b05ac14a8e90853706a427a428d813a016400a408f8d1a023a131c40d04c50a0e1ef83d103210a060138cd484fb009c55f427789c615a2137c2f714a9090629d8d2084771dac1c7422d8a7e150c55f421f8c5a14220ecc00103b10416000810483b314fc2998d2483230004645413d80020f9a07fc00119f1030e061823b0029036e01380da81f70fbc1fa8cf881b7036c4fd80fb0c4e1ecc3db87bb027a1e0c3138217035206bc0c880ff03b209dc1058685042e16a406181f127fe1d620eccfc10bc6003c00381e70c0a16bc01040ffa93203fa0c8d013069a425a09ec13d1e1a08b488786c90b5e090209ec1d923ad03ee3db827d01f60a0410f826f01ff03fc10b817300de4ef402180a9027a0642140c2170502010c01a87c304da07ec65442818f6e01ba13ec7b708fa1f0a06dc551020612dc24893990b661ebc3db820d0bee079c06d426f8d0209ba13dc66d207509de06381e726ad09d600080271a6d036e9db8217002a036c02184f284e7420c89c41b5836a299a138c27b120d09be13d902e808f09eca19401d803a011a0a8c151008d04ee09d804684db231c023426b9fee011a064c0c9008d099e22b8046817b02f402340098012011a131c27b19b5096e13d900c84af09ec14141138226011a088c111008d03f607e804684ab09ec75a42539d2e011a0e0c27b0381094613d88f0849709ec823424984f60922123c27b26990916b88804684874a4c023424184f6535a11ec27b05cd08de13d892e846b09ecb27423184f652da117d2af008d08b613d8cb0845709ec365422984f608d2111c27b2ced024604880468107020c023422184f652e210fc27b1ffd087613d9312842709eca10420384f644c200fc01f008d0806372804683ff0ab402341fb8552011a0f8c229008d07ae150804683cb0a9c02341df8546011a0eec29b008d076613d8fb283af09bc02341d584f608c20e9c27b0611073615c804683971bac02341c98456011a0e2c2af008d032e0658046837f09ac02341af8b2e011a0d4c6ef008d068e43584d8833f0fc463c8046819f033c0234185891e073a0c1c86f081e068484993bd0416040c4fd8331271105fea0d801482f3380c1488e0e82e70334037408f8d92006a001c003011d05460018d268193000c06440e38006038a0a7c003282101b6001806c8293000c10941458006264a09ac0032f01045e00189328227000c0f8411180063a1207ec0031aa503b60018ffc81bb000c22540db800611da06cc0032cc5030e00192208167000c5b140af80063872056c0032b51024600195cc8107000caa0407d80062392037c0031119019e00184a680bb000c980403d8006471a01cc003227500c6001912a8047000c715402180063f8a00fc0031f59006e0018660802b000c010401180121f34023400d8f7a00341cb8009008e019c1ef8010801b1ef400a800d080e10042028300801b002400a80470f7e008c02e87bf0842002437b80470f1e47f40379615001a268401881a3272e075403e80db007a16942d381d70ac2207403092d7003e495c1a583ba801b01748fe842100121bdc268800d0036001c041951b253e00e4056405d8122100402e806f8186233c076880a80bb0244200806f23fa1e3c0049615015e268402e80310346075403e85a50b4e018496b813d026a495c4ee83c080bb0244200878f2c2a0024a7f805d03aa01f401e85a723a24b5a02ec0030012024405789a1080247f4a438015008e40b435f86f31d7e0172057c06f01221e3c200800909a2003405786e91efe070400b81ed275502be20091fd0012006c0038083019a4a7c056c17325ad02460379487002a0024023841d0047008c0198c2b07a6301a011c01502fe478c0d084490bee082c0118041022206bc613406fa90e0054adc84212b22101c0bf403180621efc00a8009008e017605983e5185500c6001801b002a002402387bf022e3cb45e585d303022f240448145027e05fc03785b3033e40b43a88021296e536c1ac801f00be1cb440e86230159006e001800909a2006c09f81d7006205e401080a1022500c609f81d70f7e058c00484d1002a09942098757067600447cc8be88037002402384d100f1005600d8015001200c44d08397022e075c0bb805d0d6257b405785d9227a4e5c2d785b301ba53140048047030603640488dbc81bb000c0a184772a61036600480470306024470b824b1c410246aee8009008e0a541438f291e2e54fc1be90c280bb1a9c01883971342006c00a8009008e01746f582310c8e1a047c38299051238ec14e8f6080bb005420e801b00620e5c0eb929f0012011c02e8091127e52b4a5880d9050a3d8206ccf191cbe0b547994091803600c41cb8009002a4a7c0eb841d00ba))) (q (ReplayFast.packedGroup 6 0x7a43559064810705ec65183e9081a2ed44248083168105ee6518cd70ec6173c30e81b101062d040bd816d032e4ea2041d1532c3a2b045da8cd70b9e187404190b5187e338440740f983b603e20a8c52b02a102a612480a883cb01f411d41dd8002304a0eac0012ca62cfa0dac00101720f7c0fa81db1701061e4e1887f2ca5059e7218e3f0e1239020afc00107e5029e6f7852f054900be053859504fa1eec560803322a64d1401740a784fa057c786840d03d21e3c30e856f204a44240da93c50356029a0afc7bb0065050601787c3157e09f453293b91522050444e90db22be05bc2ca862502c643044168d4282873ba471e4141912a2afa023c61d0ade050c64e80470d662a4429b8c3f193605445c087bb0282328a0a8c61901762b240b3816310ce378a023c7bb0286327464c845b0a5e328c30d81512d86326c25586db2c72307c2e4885f085a011a0a8ca911932050c6bc8c9c8287173c30e952114ce1eec64d8ca30db658e460b8c1f1e01011e26294d902c61bec2e794f90c3a15bc651959f0db6050c0238c9c828705045c0804d15922a420a0c4c5204a0f540c840478aae54840238a912c7231ca09bc789045504760138c1281e3050c1454033800200ca041c001176a335c6958b031581011e0d883d6806b000451740339b620f54560402f805e000452a87bf004e2962017c047006a296c01783d314a500be524800114aa00bc1fd8a510f7e00cc52c40358f7a00d2023c009006b000452a402d9b0600b40f28047068a00ec0ea8647006a3c8c2fd85f12b321eac11b856f004a40240418d7304ca100a041c02d03ca00ec0ea8647008e0d1401a8271051235ea01ac5fd0bf60a741e1402d806a15bc2ba80832e3e00b2041c5730ade0882016c56f004a402401a80830bfa17ec2b98575005a09449ac832f03ba4baa041c21303f500d62b78025201217f42fd8351068a0d4c01681fb18d235ec1e1821d000215bc14383d11aba35442bc826519ed00b62f885fd0ade009480485fb0bf213e43d58251001207746bd83c3005a09ec3cc821c805b15bc0129009000234ac67d9043075636aa012c0250ade4a944628009005a1e54078402d805a360c2b7857328b500b601280430ade4a9434385fd0bf6360c0af8035091a5cdc1a288c5035e020c09b8d7b078604740168d9a823b15bc01292a51b0600d446280432e6e0d442fd81af023a033c01280430d0e057c030411d804a231424681370ade4a9410b85730be24c7c0a891d50d26061c6a78d570586358a01ac025118a00942b792a50bf606bc01a8025091e047209bc56f254a17e42f8944f03ca13da08ecd8b1b1a1c5c3898d7d289e363a01ac02500861a1c0af856f254a16ac2d18035094903c661f87c2810707ac0ef931e80c30bd456082ef182900b600083ab19f50096016802506a2360a012c02d004a01841a981412b323672030c02d004a0d4c03080831af603c410b90fb0b5616b42d785a3057a35a2078c02d004a353c1a98d5a810701846a780250d0a0b340418d610462077a041c5730b56168c041849d011e1c346b1408389321c546af4061805a353c012835300c20b346ad4061805a00941a98d4f1ab600b46bd827f03e217ec2fe8025069a0f0c1a985a30b56127c251857500c2020c10c82bb04fe00246cc8da9049e0eac14b8a72810700b401285a30b56128c24f834d1af609fc0308d7b04fe00242fd85fd0786359c6a68d7f023a0eac6d84061842e15d42d585af010604dc8de8060804b00940788d92852f0c0c5fe4025828200942d585a31ede0794251813f051503c60a082cd056a03c414b8f2305510a5e00485fb0ade17c40ff87ab052e369215ac141059a35ec13f82b505910b360129462859305042fd85f103fe1eac004856f0002363c3cc8d34852f1e640008d3484f74cec6b042518bf617c43d5856f043a09ec132825084f735cc14c8d510af23572128c56f00020f9469a42218d0a1d6210ecd7503e635920c3cd7103e63562016c56f0aea5c7c01681419a9e355206bc009061900b62d585a322ce00b47b781e5043a128a016c02d008e0022016c03b0b56168cbae85ab0b465ce424e8141004a035c6bd821721f612b4afa802d095a57d42fd85f10f5608842b78186805b17ec2f887ab0ade35c46d2926301e200b2110c2bd1ad5061e0008f64805b369c1a18cba804b0094110855b0bf217c401684f903a61a040c38d7b0d860942016c22109d200942ad802c830f0a1c13f8d58806b15643e14025844215642fc85f1004a13e40d480090f85009610b856f0aea032401286cd272e0d44308402583d635ec0ff80090442156c262846f0ade15d42d585a32c6600d46c78d891ade3534251866d004a10d442b88b304f61e543cc899b1b2500d610b856f0aea00d40c38d6f052e0b2458281e521f635ec6be82bd1acd0b260f98d54852f095414b42218bf216ac2f885a309e213cc24f849d044207fa163c00116190a5e6aa828f061635f212ac255160a00b46bd868104fe52f46be4255852e09541634297852e00b6582802d1b1d0b1e9b58d7a82bf0754004415982be05641ae42c19af609fc6d042b983023fca028c07f0bb6014214bcd8f052e35da011c15d0045019e9de814f00cd0ade1a595ce8023107c00842b59b1235bc2bc8d928567014404542859d36) (q (ReplayFast.packedGroup 6 0x2cdc2e0923902de203c86d918a8347049c3dd800903b6348c1f18c9902870f546789163199a1e1c60541278012049c0a18ccd049e068c0ea801922c63b5c68f41d58012088c6a48127166e10e43bd80e5156d068e00481270446352444a889919e23fec035804d1a85050e00481270446447c6a4412780120004690411d80125d8a071c5fd042502b600482aa8093000400480ad15d601240ee860f023a2d74093814304e2225444c889b113a3fec7ed91bf034607541fc806b262e4bec53a80df2a7a16742cf83d5182a1e0c00c8c1122d62f7c0ae80ab181659ecba1828d0e62303407185510439068e004804903ba02b4575814304e2458c5ef928f182200643e141438012012408e8b5d03b644740ee40ad8012012408e8b5d03ba06cc21c877b01ca29d2024c00104fa02b40a186fb001209f40248001015a050c3dd861d0ade155c69c971304f5050e0048c0b02863032024c009000202b4605827d181a01240a1cc112aaa050a024c00904fa0004024827f0f76002430e8001015a302c13e8c0d182a068c13b8bde83471b6c29d82b904c210b4a3581a284ff00242e7861d000229d413e8049015a1ac4b3d829f012636fc1eb87830f1e0e02056c009000202b45ef87bb04ed02b60048001015a050e3dd8c14815b0024000827d181a09fc30e80ad05721acc5078a7517de0f545fe915316062d72056c00905120024000827d181a09fc36d861d2ee21e540a1876b2c2602b20a1c00900021e3c575861d0baa09f45f7839f1036203c8ef8b5d0d6607a402483d7028509fe0048001182209fc004828705130f540ea42878012000413e8c0d22a6458c5ae8d3917de2c0c53a427d987e09f213fd34515d509f6004827d04fe0c3213ec009000259ec3588c0b04fa29d413fc0090002521c57587bb182a302c09383810f1e08445ae827f181e342406a427f81da4d1404b427d8012152417b8d791ef2153c607427b80120e0213ac00904e9088e004822284ef002400082a08237002408d83d9054909c6004800117dd07ae004802702c1048600481eb0241099600480012e4d0416004810484b31c0c38280d884ab133c0f9857c84a31c1400f424b80121042123c0b1039908f600480d6826b118c09a4223804e34820fbc001004e34ba06bc0d7256a07da10ec4b72aa507de4a580d683ab00045fe41b98f0606ba06bc1a900be033c06b80d2836b00040138ca081f7000401380fb050105b608193f8823f01345d640c1818205b4185811f160a014a0b6c0c1051609543c784ef014605b2060c0c1036a0c2c11841b5836a0cf4185816a836b0c2c0bc40b9a2a602e2060c78f01820954125816d848e047e185821d1295030608f80c1047a0c2c701411f8c4e0c2c110811e82bf00642ca411f861608c412b81788173047c3dd816d023e00040af85cf012e06d405c83e5103e2d020afc1b502da07dc08f80b902be00045338c3f07ca0ef20dac00107ca2b020afc15f05160a4c707416d82da098c1f28bb482db1eec08fc2510f86098c08f81b51e71047e0008251023e2cfc2a58001023e2cfc30781db04a202e4174411f84a202e43e180010f1e09642e6811f02c605bc0b68d331942189483b874f0445047e12c82510f86047c5c48250823f076c05c8001023e07541ef90731a663284694874f218a594208fc193100220147fd90db2472047c0dc425996e60942111c82d0b1a4d9408082771c1506d630780b900022b6444a889b113a229483c90db0fde0bf4b5f8d49036a088c5c892871ff21fdc04b41b580022e040b681b484a300040a0424f80121f0a126c1d301ad09264b38b99013d0906000935484772ecc6908d2f1bce33e2008c011256908ae6f5822b049a375a115c259125906fe02e91d8813f0f8ca02406586660cbc0df81f1002900ee01d8681013d00260088065045608ec120936b1d9a02840049463048e0abc3648ecf120a1c2c680855b1d910906008822b04760874004423b802200244a58009002208ac791805284570044004822b046308c414782871d5d08c68f28e0284570024008822102f205ac19e80090f4e095a110cd55051e35f20bcc1791d9a0a3c7074179853205e210ed36b0319086e13c8fc1272908661658e7884271ecc22741f58f6e52c47a641eb87d603fa0cec0db17a1062e29f824082f7009c59f4171804e20ca0a8c1e11a21039e20780e6808b032c022410b9e7214fc0a540e7835a08ea024c04914e9020e65180830df634d43ab8f6502ea05ec6f783cd19f6039c56085371d16062419c818b22a62ed408594fa81cf328c1e68cfb01061bec69a80e71a56521c1088b4111b62ed2073cca3079a33ec04186fb1a6a05ec6f781751eca1d5c2948e8b0312454c363408382f606c46518def02a234d40738b4102e2020ca0240e7a2d621ec7fd8fdb0a46039c5da81db001a2b049068f37260a0fa437e8bd1033a335a073d1532809020e651808301ce37ba0a8c6fb19460f3467d80831bde05445a080e719ae4f7c80990b71769039e8498bb50d8e01c40738ac082a3173c30e856f22a62ed41fb8ac101ce054469585591a46086c3528cd729c659bc80c8695203e39620bdcca3280a020e65180831a6a45ac7ed88cb1eca596460a4083836215bc30e85cf010605ec5da86fb0aae154c5218ac11a462ef45a0417b8ade) (ReplayFast.packedGroup 6 0x68e0048b9e833f00245c0419d80122b620c7c009073d062e0048cfa809f002402741838012000467a41738ed606b453640a5ac3a155c2eb80a5062905b63c1888304b206ba0a6cc3f00d103ce0ed860f01e607e42c9859d213218d20a2d1330d66002a0a1c0090112529c024839f16e104e62aa846101661dac0a440b38ba2021493040a58baa1184042849f088a43b42f988af25a102762308fc90baa187c38287030f661ebc00d809d014a421c5eb963d0ae6017200dc145016615cc21e801a824f30fc005404d80120132071c54f00121ac41868f78819718742e780690d4a17243b18c592332234c172905d1ff2058ca6c89bb2016067a053c52f08b61a942e480d50fea1c044399171237e22dc23d8dbb085a1b4413640658f6e1ec4760400b8012032c03b8001022601a4352800b00ca2d042eb81a101c6335c053851b1bde0124358832b07ea1c0411c81f51ea9029e004800100ee044c06580651682038c66b8069005e0184039c1d10091019600480cb00ee0004089800b00d2029c695853b024e335c032802f187601cc69a861d1bf61fa4030943880cb002403b80010226032c034851b1bde01948fd88de824f002403480770002044c0538d2b0196316446488d322e241749ce802f0a3640cc6f740a78012032c03b8001022601a405385a9035a335c62c88d320ba4e74873802e814f002406580770002044c03486a500160e8c093851b2d86427c873855d1bde029c04b85a70c5a116c2b587f319ae103cbc1847d043605b47b383a71f11049e00481b3019601dc0008069005e01cc2a4931d19ae18fc0498dce82270f540054065881e06b403240e3881e06b42eb806580ca5e0a06bcc93068a039a065c0090f8601de00487bb000201dc00583a301f60a043b180690b921a9402481710d6204e41788f3f03ea00bc46488d111a620d47f688bb217a31741b3836f1e8205ec189859d02ca06d44ea919103d655142de8d3280ef00243dd8c850dfa000403480cb02f601dc0b2804905e2044a03bc00900021eec065817b190a1bf43b5840f035a01a4352878300160e8c02486b105e201dc071802f020608340f39049043622e4b0481eb033a035a071c11501263742065c0090f760004642840f035a01a4352811b005e040417b8d7902ca1ac41868f790a1e082a032c20b01c6081a005c0010012032c7758143005e049c00587bb00c9002e13a800922a605ec8098311081a01a4352814d0dfa05cc081800b222a443c0f58281031e062c3b18c5929aa2324468883511760dac15f871e82e70024034814d0dfa454c0bd81651a96424c140414d8012454c0bd8c85188a0a040818cb902c9050e06580690286454c0a64165801207da0a6d093029a00245a087bb02f5053600486a500e6009c0a687bb24ba3d5a0a6c0090d4a01cc92e8cd682870024093ccfb004e1eec07f40cb801201a409380cb028636c407f8001029a2ca498e8cbf05b604ea0a6c0090bae01a42e485490d4a053467a8a67013633cc17b8cbf0db60be20a6c0090731050e065811d000200244a99153028601a413790cf0dfa1a9401785490e3e22e4444814d012e0f8c1ed8b0d198e2c6a0a6c0690b9e18743454143801201a44a990cf0dfa00bc09dc0730a921a9417b871f117e22e482e8865111208243f880970c3a06da09cc009009205c412e40cb82761e5412780658012454c20691fd20263c340f4878f0a360844849826322124f144aa806f277a4d8c06581ab02da3f9c4fd80652b4e073409c8049073e08aa09dc009024e01a407f851b000227a467a845b0d4a14bc0a68143197e06b42079783213e082c37e80df2a465a4467982e505d6036c0b9813a829b002428d8cf5290e300c67941438012000428d8cf519722ca2093c0090c625d8a08dcd3f030502be380852d02ca0e6c45b85dd22e223a2005c009081a07a43c78995096e5c3c2d685750ae6312c0a7805d0a1e002a056c2f1009101a600080090236350c0938069166e1eec69181a3001a3522034c009024e06ec6918069015a2eac0578d1f0ade18741ea902519e102be004816f037644bc69140ad801201a468d81bb1a46046c6a18127141a343c05681431a3e18742e783d519e20f8c64c8099029a4e7c407881b199a0c6c923840b2cde0efc0f680ae829b002404c81270c3a15bc08d8d43141a0fa41fd89d9199a0c6cb3783bf015f0174b1180ae828700240c981bb224a348a034c0090376348c30d811b1a86049c30f855d028635240ee8d1f02de07541f1842d1932084c27980690162033c0a683d307d20fec67890ab1999084e0ed861b095212dc05680f7146e1c0410f880d0f2e53ca0eec009024e06ec69185cf07aa33c40ee89272bd1077600481431a9206ec691812707c6326408d8d430b9e15bc30f8a0d0f1e460c07680ad146e203c40d8ccd0ed60c6c03e840b1e8d075600481431a92064c65741438012046c6a181270376348c108814282370024093811b0f76348a08dc00902362eac0d18b3707c632641ea8cf1198e3334add8c0a834700248a9814387aa33c208dc0090346046c0dd8d2303b6050a08dc0090376046c64c41bb8f76049a0d1c00901ca2cdc91c88110fd621d440790db0346347c09386fb0a46064c2e793a70176346c53380ad0e02141c0f9858f0375068e00480e50346)))) (q (q (ReplayFast.packedGroup 6 0x44068804b00a50186af9817a80ab0184a5981a680970344078804b00220152025c0d101e2004406380a9031a033409b835300963b12066c0d10022014a054c0f10022033406880c70152050c09b40a981a2004401a80d301523f0c141414384520632068c0f101a203c47918011129503c60088179002200d4118822104ad038e008816a81a302840e040878b5e393a041c5330a520a3a01ac627006a188403080830c4e00d431085f3034e43340eb40838f4e189c14581d302f101e6000822c80c301a4132853b02c100d601a80b10f4e01e401a87a705323b8c11b81f31cfd00d63d38627006a01843d3862701e2014c0788055a8c6063201ac0350c42189431380550dbe2d2431286270c0e16ec04187a70f4a058c39492a500f1020e01393250c2622a444d814b0bd620fc3a14061850a518c06840358f4e383a019c4b30029000e127800100060054019800b05f500ce0018015006617548734033800600542af85d50002020c01a821d0066146c0a2806d2d420c3c1508211043e18b429487010ec6065c2e6856b028608f411f842d08b225749d18fdb0d3e232c3e740338002000c17d8014805f4aac669400380060c2c000802f0542076c3c38048805f00bc0198001096630fc10e4033805e000c185800101ca076c0418035061e154c0198211247230fc37d880d043a087c83c918e806711842a985d500020454043916329c6062c2ba85f927fa4b4404e821c805f000c1858001022a020c0348061177a1524352821122c6062c9fe8de7043a038c187400380160004017821d00060a842ea8152805f000404180030542331c0c5876b081e002c2ea854309660c3c0b985530bf200cc0178fc48007002c000836304ea454c093800302fd09d6000821104d756ec024423f8c5a31242d0423d8942127c34f84590fe508ae318824e844f38cc7bd84d31eed0896018805a81f3088c0b080f9036d08162e7861d07ad06ae00081aa840700040af41d980161ed424b41d7809a042a0e8c609245d030e0f390390185073e3dd81a783b20584294817d800208aa0bbd36b0479057e0bd819c829f1a9c02441378c4e04dc3d5414786a608fa095c05d0a4103860a38a8b0029012e1488ee2800709240be85d5006a0684001968f040a057c2fe87b50129000e1248049187e08940c08cdf0c2a15ac0be81770316078418a80350006053c00a97a9061e02ec0258d0b06a20934135404b802a14ac255862d05de037c0d085d500c60204070812b00960fa43f2883522e23acc1d6964b07620d9c71384591af60dfc150417f84ea068411282d3039e1b34480815f281a015c13a81a10092175405d8d5527ae08e46ff415f834e05fa0a0c00107aa0842097c341044d00ce6bd83a71b5d00be101821b03ae5c8200ac001025e09ec00a83e303a10056000802f0066491c2fb966f002a09dc12686a705e23b2c7be8c74805f0004146802f04fa076c3c38276806700543dd8032825f1eec00ac0010282000414382b504fe0c0c44a8899113a3fec18f876b02be00cc14480190b2a4a3c0e883f9262e4bec06f82e90b3e0c843db839306461764043939708c204bc7e5801486474f8c034432187263b6a0afc31f00020a1c8b181d1049e4a3c0af431f80020a1c13f889511323fec18181db1f3a0a3213fc001005d08b6116828f0a9609fa12ec00104b90c668b8852701ee5bdc90785e909fd07960d9830c837f012404c966f248e0c6c855824f0bee06fc2e7858503ca5dc403440db8ed6103c16a80db0812079c10d823d049d084e00c824e827f000410940b981a604fc02f4009801202e207dc00901f5047e004811e8477002411d40c180120302120c009048106d600481b482170024085409f8012027a0a8c00902a1020e004808282e300240b8417b801205ea163c009058d0186004806080670024019402f801200ba023c009008d05060048140806b002401a428180120a02151c00905450a5600482948507002414140ff801203fa0a5c00902950c5e0048f3884df002413740db8012036a116c0090459076600481d8832300240c843158012100a080c009020105a6004816882c300240b0405580120152189c0091ead0896004822480af002402b430f801237ba186c00908710c2e0048bb48613002451a43078012345a182c0091a790c0e0048dac8603002450942ff8012199217dc0090d8d0be6004884485eb00243ed42f38012159a175c009105d0ba600487fa85cf002436042e1801217b216fc00905fd0b6e0048c4a85ab002464242d380122b0a124c00904910b3e0049126859b00247b242cb8012286a164c009142d0b0e0048a18857f002460942bd801228aa15dc009144d0ad600488fc855f00244a342ab801228a2152c009123d0a860048cd6853f00244e5429d8012349214bc00919350a4e0048cce851f0024694428d80122a7a144c00915510a1e0048abe84ff002455c427d8012299213dc009158109de0048a7484e30024696426d80123272131c009167509760048bae84b30024668422b801234ba111c0091a65087e0048d34843b0024695421380122ce2108c0091681082e0048b3e8413002458d4207801232fa0fbc00919e507d60048b2883bb00244f441d580120e820e8c009152107360048ca08377002458641b780122eca0d5c0091721) (q (ReplayFast.packedGroup 6 0x16749d680df106a00943b1808106de0db41f480fb0622021c5ea96fe810300f4000817080f3234c82e800b0206582c030c7b70206493430080610aaa52cc23080270002013c08b80b3250e088a03bc03d001600943b1807700f2069c081924d0c02018403ec0eb00910186000806080ef053c01e802705d61c7a01ec025007a447c012803d03b600043c382be80df5554034405b8472065417186fd110605f202bc7310e72000c025c0110371010e17885510ab609740578068807b0c5c30780252a220122017c70121bd009601787bb009600bc00083130502183c0d5803704b211840218293130614fc44d889f107e22ec321801503ca155410485d90112371424f869f085a009401e80df2c16493437e84a90e3e1c6426b82e50da2091a01ec001050206ac18980430526190c00a81e50412260c44e88890a7e4aa42c9859f0079010e0008313050206ac01b8259009600bc00882451f92220c00a80df0dfa152c021404b805e00440008069009606ac0ed878300ae005407282f70a922ef4104805b0626183c36997650bc2010ca74829301620fa437e9321048606bc16d806308aa4b0a02dc7bb005d015e01787bb009606ac0ed8069005e00440008313006e170c4e881e504b2226444e889f041209147fd888911760a4c01e859f25f607e416282dd2c11012e03b802f800600bc0898001005e0a040258003053e0f5410380538a3610348098f0d2212255403788a70b6601ec04780852745012e0178001009608248a980568097005417b802f0366015c8098295049a3b12017c02f00b606ac000807d0412464c189804b0356000400a885d00a501f6017805b0356000414f822b0626053c16f800d00aa217412c82930aa6005e00d8883000e005c04e402f80d200bc025c1ab0002012a017c05b0356076c000801501ca0bdc115854910ba4cbcb1483130526204405888751176053c06a802f04b1016e0d581db00020fa4167878f049e053c03e8069009a00540608d7905ee152405e825900fe0a4c0b480bb00b501fe00a854905ee03942e4861f0a9e12dcb7686fd28ea22dc45f8ffb10ca1fb40fc93a70b3a02c4994847a80fb093c61f8001035601f41498bbb009a005203ec24f000206ac0a782cf0f1e0fa414f820905be003417b80c1017a015412c801b052605a405d854300b723049d3401b88c2154c2ea8fc911061eccaa6897f0e061c1400d405585ee1c044204053987e0a4a01dc69f0d4a00ec186404b822a0b7a021c0010c1e18e444e88892552167c2c9877b041200e401ec001006e09643bb869f0d4a00ee6e28068806f14cc38080368073586c44f88bb002a152c01ac8a1009100c68c880970c2a1eec3c1800101fe009c0d181511f4222647fd803500621ee41f4932f23d64bec06f82070b3e039407b8015030602ac6dc8068806300d48c880970f7603fc00080271f4222647fd81a30072057401840398f7603fc01c9191012e3e8444c889b000200443c181af03ee3f6c7fd802702a2068c0ee861523be0c641038183034a0e4c02e81c9039601d43d58ea700d100e637e8001004e068c0ee874d0e8e01740c18533006f03dc0794035a322025c3dd80ff0002009c7d088991ff6068c3b58031a3be081a014c011007a007c3d54025a54a464402186871e1204a2011c2e91ca9004e01b801300461a1c9528f09232204a2011c013006e008c90b87a300220092011c0130046464495380290be217ec3d540298026008c01891911b6a00a4310969e8063071c0e183608053004c01b8023232211440448493010236d424a805b009201e43b593d72541008e00980110082008c10081cb254e5e3c2b7858903860892012c08904ce02241264023802600dc00880230112114c92287830039008e0088037049a099a009c013092a01240ea95d08027004c01280370022008c2299245003a1e2401b84530c8e24dc04982790171008e01280370926122401185f10c4a3c24326874d0052063c018835f28a601f4ac24023806e004c01190230e9a4b4a018c3772c8d00a61ff835a8047004c3c190768027009424a80370022072c953978f1e12123c24480310046063c41685d10ade0dec00980490d6633ac0eb92a0802700442a3808b00260242011d2a72f1e17440188c4f0912123c2b780370022072c7848201004a1254a47802906fe008c76f80350d66015201ac64100f100a63a782ad105a00a403f804900721a9ca5981cf1f0500a63cf85d1189e0f5c01a833300521bec03c402987461d3c19a80110f2a3c947c28e39027a00a441d8817025d00d62e8856f0e560aca018d78f091200dc00881cb1e124a9c3d180110396174410080410ade00d401885b6806b055c8634025806e004434392a529123c2401a803b046600540ff81fb004900ee008803503be07fc0fd900b254a00dc3438f092912085c24a807f15620714b98803900921a9ca5986b3034e3be201ac0370d0e3c2455892d2804b051cace8118802300440688179006a0284012804b04b500d606880110552009402580350f06028c12d402580760094025805302ee0a2a029c0250022063201dc0e3004b00ec0088025046100ee012801102f20094008823501c10096025828b009600540088053015213a401d80250582152403440a98096005417e805300224cb2029cb050097) (ReplayFast.packedGroup 6 0x734147884700c245ea01ec03300060044380801309fa0024000966f00f627ec84981b703b603dc18691630032073404b87590c2a45ac062887b051e020c2f48a3a8067004c08e402583d6052a009c0250006004c0048033028a00f2019c0250006004c0198c0300d100ce0128003002600cc01ec673002900ce0128003002600cc36d80ad147100ce2af80090ed600940018013098a13f400080f70a520f540d1966f05ea102c03d95631f160b4416b8f6923b23d42012c0130a521c04310802500d2116c95c86a510e646fc2de80970b9e59e2012c0130d6600ca009c013004a521c00a8d790299009600987bb007a049c012403d87ca000a012c7bb00060004012803d07aa068a01ec013187e0024205878f017a13f4b37807b000200940ce82af00261eec001861f00d24fe4352852f1af200542ae80cf1c8a0f8c0f9819f1d120c6c49881bf235a00fa012c013187e01a46bc80a70029004e01e80130012005c00a81450296003409f8bcf20fa28da00bc7390012000400b814b07c620241ea8297027e008e8b181f6802f002400083d500ce331c0fb401389fa000404b856f0c3a004cb898052802713f404b8013002a052c0a7805480271e541808009000205140a5800d027e019c1ea81f72cde491c205807b03da06fa004c001002600240118097002e1eec0019345060e008c04b80130012005c3dd80030e720004006948705ea052caaa80690d66029412e87010a52465c02440178046025c0048013004a005400b803d00024d140ce83fb23be2174407813f111230fc1ed8068802f008c01280090026011c03480970ec6005c8ef880f11121eec4428002802f000400a80970c2a1eec00182e1002e052c17982f50a8649fc46596d2802f00041578559002e0004170801504ba043c17487010a6e083a023c01505ee01cc0124023804601a40128763008e004c00487bb00f24b7c8ef407980d200040ce8cb904ba01e498e801480f30004157800300d20f540d1878f01da052c17a853b0195011e009861d000201e4023802300d2004c0048081002a0fdcb0e814b04ba1c04a91803c8103008c023842d00d20024009802500020c1401e86a500b64b1c407886b11c2494c8ef814a808f008c0098009004a02043dd9487085a00540348003008e5914398854905ee1d8c3528d7928d60a9c40788b908b251d437e8dcd23be0972023c00103020f8c02340818026187400080798572011c03bc7bb00db0f8c0014023804630fc009406780020f8c14b405b8c3a0004130873b008d008e004802304961e3c01280130ec6016c30e80490d66455c03340238026016c30e8009004a008c16783fb0f1e1acc033c00105ea052c00185cf0c3a005417982050ce6150c12e85531c8e5c1ca3f84170de1008e009861d00120004a9086b3021e008a02dc7bb002500260098009007b1eec0014009807a0054004826b004900263ca803d0026000402d800b0baa025c2b7861d00ce0a9403684412ee201dc0fa81e9001210343c7809901ba02f43b4813480ef1e540a0406d80024f7c0dd9013013d019e02d8013012e002c3ca915304921874b4f8181030a0ae202dc00b004a37e401e801505ee004c033806d0342454c09383d500b606440c18a3f0aa64bf41268e3080db000403683d503e901b601e801505ee00940f4840d0f1e4d8c024818f049a4702033c03d002a004c339805b187e04fa02dc00122a6049c029c3d503ed00f600980250002002cb5086b30bee188400180971bf24d1401e9153230e0f5443b81dd0916064201ec6b30c42000c00082a507aa014c0fa403587aa060a009c025000200f402780270016004c01a806100b601b440981b51bf2088a030c0010e62015c862822280b7009c000820b032e1734005855b23c2232c4698fdb20ba270c11185d127a210ec8628163037a018c6184035802600f40058027004a000401a820b032e08541118057234d00d600a82f7002600f40058027000206842ec803501fe07a4206878f26c60afc0b8824d0d4e3cf46cb824f0d1e415c82a971c806b00f40058013002a00d4013802507ea012402d80b7105100d606f80e91f920592009c03d004e009400081eb002622dc45f88b9106a1fb44448035002a08b417b80bb00c203ec25e82be80c30054b13970e806b004c45f905d007a002c012806700c21bf445c8889116e45c40f5802702fa069c01a4067802622e444488b722e200f40f5800b004e00947e8817d034e1c0401ad1130b1e473c0244013807a002c01a86fd0e0205947e88001007a00d43808165004e013c01280150026019c135820a80cf002c12781a12aee1894b8087b500cd004e000803d002a0bdc1168035004e01dc009812280ef053c3904013807a002c013802500021c24009820b0f9e417c03c40138e121b44000803d004e088c0f5801501760bdc11686fd00161c040b28461076e1864012876303421764040807700264ec41268226810306840008027044616fc0058461010214847e385f90c0207644ed408181be1d8c09692f10fd101de38486d10f06118437e84a3211e10b497a87310f5617c42f985b70a421ed49c78fbf02ce0b647114035800201dc00a822d006901e600085cd1ff24a1c8c48163044620b40e6407780ee00f40128079034e01dc4649171007a07ac013817d2226))) (q (q (ReplayFast.packedGroup 6 0x3400c801b0012458c1ea80fe80470024006800100321dac00d81a5002e17242df80692aee088a00cc019003f003412740198022005c00f8015048a002400d8019012e225401d928f11323fec01183f925f6167c62d4023912a227c45d80090002008c29f8027032259bc37e80ad0e3d009e00491630061008e0118296803f00243b5800d022a03942e2889511323fec99783e905b61bf401c401b802e00340048001061a005400d889516e62264452889f1ff61fbc45d806b03ea59bc127826f0dfa190c2a59475027e4e9c03486272ae9006e006830d002a0394000820b00e2073412780e5247220443f5800d00020aac00b80110ac62eec034816d051d005e006824f000a000400b8263001a05f40058009003209c47d0889911363fec7ed801b03064c5c174800d000a05f40008009002e098c00c82711f4222647fd889b1fb6006c0c183f925f6066c0ed907904820e4c0cc859f0b3a227c45d889d237e16ec2b581a50c1e0b24165862f003e525c0e89085005619bc02b8735034e0a7426584d30bde1e0405a86a10dfe1c6200fc5bb02c648cc034810504bd006e002800100120064138916322d609b200bc005001a05f400580010ef60794174400d8f76000c1ea87bb0016000400b800d0036007c0d185570006002c0048001248e17dc37d802f023e1acc0378132803f013400b401b801a005c00280090002060c00d8263034a175ca438393053a44f42cd804900d209c435483268037001400082c300060024923840b2cde07b403d81bf268a09c2006c003000a0004013800d002e000c004801b07c6007c00181b10aae01040768139182e307c0338ac700d1007e163800300024d14158400d803e003400b401f80160004036819e802f000c00580010052005c019801507c600041638bbb177a053414b401b87c6064200bc029049200a400f8003006a000c00a82f701ca076c2eb8009034a010400580010ed6102c0d880c12cde02f437e801b006e01a42a9957714da025c3ab82cd002e150c6d9403783b617243529475116e22e47fd888903f2167c0f1876f00b6025a00dc01b00d21a9403f403580160004019c3e3033d00a600f80150006002c00480010066068c18d8029033a102cb378bd50dfa548409d80688067002401991630066005400f80030c360024000803503ee02ec2a186db274e1f9c93f805b05fd00d63b58393034a187c2a784b700ca119c1c64033803e0054000803303ea2eec5de814d03ed00ce005801501ca002418d802f006602ec00a8049049a0bbc72881071c0500ce004813f177a01a42058bd52a4100be53385a50b522ddc7f4401f802a000c0058005000209740c182e9021e18bc0ed801f04e20f8c136802904c648e40c988090b8220343cb812502b6395c14e8559054500a68b18008803f001400080030012007c1319163004f0f8c136401f802a002c002825d00020ba491c88110df61fac91e8bbb00d2156414e401383c20f54b298003016208ba005c0050016004c00f80090f76331c01a800280430f54001400b80121024009800b0bee548200fc0130012007c01081ad00021dac3dd800b2aee175404b82cd03121d5c0b983091ae90086000800504da01dc009401f8026026c0044013804e00240d68005000205f4027824f0ed6002cabb8223002606d48b5873f1fb6232cb2c804880271dac20782db0e0a1c0c008815d01b2007c3ea4005802600a4004876b0042005427e80011af201a4017810f035a424c20784092f0641a427085fd021a001404a805909ba17640738097204e082c0b78218805f008400a82f701d200ba014c0290f0600243b5802109fa000400a80e9004e183c706810f05f200be1268e508053004c127402189fa00043808021004e14cc01b803300f600f40a5860b0a0200a4a3f82f51cb61edc77740298042009c01b803d02961c040098983113a2224017806924be002401380010052000404485d90032527c04b9265033d00f601080370026093c0138001001200443c181a9019e451c398803d033a006404b8273085a0124021829a807b1cc4307802700020bb4916819e806700cc01080370a661c040138efd00860122019c021004e000400480370a661c04009814b005e497c4c18069113222748b88889222611646c89119005301f40af4021802600f407f803f00420f340da402189fa004c004803f05aa27ec00581ad0066000c3c1876b002200041558021012e09a408840218002004c01f80330006002408d817b0b9a0aac01e80db01060a3c207800b035a1dac07f82bd05761c042bb804701be03bc07a8087008a00a40288085004101160b784ab0c3207844ae88ad10f6220405f9171147621b488987810efe0ebc26a859d08ba1b640aa4029801200fc207876b007a06b402380df041a079c10d85f70aee15ac00080130556036c14784ab0c3213f416a89fb00f600cc001811b02f6002c07f81e1002218b421680450d2e474401487311386061c43d83ad0162134ca2a8ac500bd011620781ad041a3ee406180d719d60112023c001002600fc01980030012046c0bd803d01b60a3ca9788711fb6257407f81e120f2594c26982eb147100fe009803d01fe0784019800309fa002400081b7024203dc18681fd0476006440688110112176404b8fdb10ea18542df83cd2c0e) (ReplayFast.packedGroup 4 0x3e8444d8fdb00121dac2dd8393034a183c003800f00360064a4f401b80960d3c83d401980c6001c004800b0006000400681b70c1e06941c98017026616ec3b58fa111363f6c0078019114a1fbc012810b00ea01a4044801505f20bcc0984019801205748b182b720f5003e6ee838b237a012472682f10d4e00b46d140078012057400880030016005c099839300020abc00681b7000a09742d285d900d2001ca57831d0c020564129812b0e6225fc4fc80190049001e2ec80690b461e0c008800d0006002c00b8133000206dc7d0889b1fb600248b18393000a0974007800703e207bc03a89950049003e2d180030002002c004800504ba1e0c0068017026606dc8b18393001e07bc4ca801b0049003e2ec80030002002c004800504ba004400b813307260abc00681b7001e006c012804b0032032495d8242803717640348fa1113a46fc44d8fdb07b900660088244802f2f2c00440038012006c0068213001a000400c801703b6002c0048223009a00540728023039a06c41f181750006004407c8109096e189c0d481af079a02c407f84f709f259bc2a6850f08aa392a011c00d0016013400a80010032088c30a802300120aac00d80170726458c07f812100d620344088fdb0fd60f44013800310ba0a3c02b816d0afe04040b1808c804f)) (q (ReplayFast.packedGroup 3 0x7c0088019001e068c0a8801502662574b29842d0026009417382f302b6134c12a94b30aaa0ec477d95a51d71005600c801f0096002c000800f02a20064004801f02ba00440068003036e001c1018a87113641e4157800504ba009400d8c57105a3a3c07e81630eda41cc0a480148037003400180010016001c10181b70c1e01a43fc8048802f007400b4019803e0034000800b000606dc0038203150e226c7ed87310e9e270c099401780ba59ba007c009003e0574008800d0002002c00181b7000e080c157800504ba491cb3782ed04a2470a003c00b000200248b180030346008400680030016005c0998001036e) (ReplayFast.packedGroup 2 0x7c00080030016001c0cf8005079a068a002c00d00220004001800b055e001412e80090f121e4400b400d8006002c09980010006002c003819f02ea0034a5f81b6800f0004006800b000606dc307862b000a09740038203150e171c44d90791fb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43082 : (runProg 6 (evenMask 217) (s43082,get4 s43082 0) p43082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h120 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43082 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3451,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z750,Z4536,Z750,Z750⟩,⟨(R u127 Z1602 127),(R Z5365 u84 84),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2326 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3712,Z176,Z176⟩,⟨Z1098,(R Z4797 u84 84),Z1098,Z1098⟩,⟨Z1862,Z5590,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,⟨(R u56 Z1220 56),Z4957,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2017,Z5719,Z2017,Z2017⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7388 u16 16) u80 80),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z501,(R Z4291 u84 84),Z501,Z501⟩,⟨Z1399,Z5237,Z1399,Z1399⟩,⟨Z2197,(R (R (R Z6253 u16 16) u28 28) u80 80),Z2197,Z2197⟩,⟨(R u45 Z3125 45),(R Z7743 u28 28),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,Z4566,Z894,Z894⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5395 u84 84),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u109 Z2358 109),(R Z6949 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,Z4840,Z1127,Z1127⟩,⟨Z1886,Z5612,Z1886,Z1886⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7305 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z363,Z4083,Z363,Z363⟩,⟨Z1286,Z4995,Z1286,Z1286⟩,⟨(R Z2048 u111 111),Z5756,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7430,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4424,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5259,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2225 43),Z6470,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4668,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1771,Z5445,Z1771,Z1771⟩,⟨(R (R Z2483 u80 80) u111 111),Z7012,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u14 Z267 14),Z3832,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u23 Z1154 23),Z4866,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z1936 109),Z5654,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z4210,Z392,Z392⟩,⟨(R u30 Z1325 30),Z5019,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2064,Z5809,Z2064,Z2064⟩,⟨Z2965,Z7510,Z2965,Z2965⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4463,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1516 u94 94),Z5296,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2246 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z139,Z3654,Z139,Z139⟩,⟨(R Z1015 u28 28),Z4772,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u107 Z1815 107),Z5471,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z7108 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3876,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1172 23),Z4935,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1979,Z5682,Z1979,Z1979⟩,⟨Z2759,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z455,(R Z4265 u84 84),Z455,Z455⟩,⟨(R Z1359 u94 94),(R Z5200 u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2096 u120 120),Z6086,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7592 u28 28),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4506,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u30 Z1537 30),(R Z5343 u84 84),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2301 45),Z6801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4548,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1610,(R Z5371 u84 84),Z1610,Z1610⟩,⟨(R u45 Z2330 45),(R (R Z6925 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3718,Z185,Z185⟩,⟨(R u30 Z1104 30),Z4804,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1867,Z5596,Z1867,Z1867⟩,⟨Z2574,Z7278,Z2574,Z2574⟩⟩,⟨⟨(R Z347 u87 87),Z4056,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z4979,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2022,Z5726,Z2022,Z2022⟩,⟨(R u56 Z2841 56),Z7399,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4305 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1409,Z5241,Z1409,Z1409⟩,⟨Z2204,(R (R Z6266 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u109 Z3141 109),Z7803,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z4570,Z926,Z926⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5406 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2381 u78 78),Z6963,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,Z4849,Z1134,Z1134⟩,⟨Z1890,Z5619,Z1890,Z1890⟩,⟨(R u56 Z2647 56),(R (R Z7314 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4096,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1296,Z5002,Z1296,Z1296⟩,⟨(R u56 Z2052 56),Z5763,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2928 113),(R Z7449 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4429,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1470 30),Z5266,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2230 107),(R Z6494 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,Z4734,Z990,Z990⟩,⟨Z1775,Z5452,Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z7027,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3858,Z283,Z283⟩,⟨(R u23 Z1158 23),Z4889,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4216,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1337,Z5030,Z1337,Z1337⟩,⟨(R u56 Z2068 56),Z5830,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2982,(R Z7526 u28 28),Z2982,Z2982⟩⟩,⟨⟨Z605,Z4473,Z605,Z605⟩,⟨(R u30 Z1523 30),(R Z5314 u84 84),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6767 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3321⟩⟩,⟨⟨⟨Z149,Z3672,Z149,Z149⟩,⟨Z1067,Z4779,Z1067,Z1067⟩,⟨(R u107 Z1828 107),Z5479,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z7160,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z310 23),(R Z3986 u84 84),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1204 23),(R Z4941 u84 84),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1985,Z5691,Z1985,Z1985⟩,⟨Z2777,(R (R Z7370 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z466 14),(R Z4269 u84 84),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1382 u28 28),(R Z5206 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2101 u120 120),(R Z6130 u28 28),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7619,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4514,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,(R Z5347 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6824,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1619 u87 87),(R Z5376 u84 84),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2334 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3724,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1110 30),Z4828,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1877,Z5601,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4072,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,Z4984,Z1254,Z1254⟩,⟨Z2034,Z5733,Z2034,Z2034⟩,⟨(R u56 Z2847 56),Z7408,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4330,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1440,Z5248,Z1440,Z1440⟩,⟨(R u43 Z2213 43),(R (R Z6282 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3150 109),Z7835,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z932 u84 84),Z4584,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1748,Z5433,Z1748,Z1748⟩,⟨Z2435,Z6976,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨(R Z1143 u94 94),Z4853,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z1904 45),Z5627,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7321 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4192 u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1305,Z5006,Z1305,Z1305⟩,⟨Z2056,Z5772,Z2056,Z2056⟩,⟨Z2946,Z7479,Z2946,Z2946⟩⟩,⟨⟨Z559,Z4440,Z559,Z559⟩,⟨(R u30 Z1475 30),Z5271,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2238 107),Z6638,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z996,Z4739,Z996,Z996⟩,⟨Z1779,Z5458,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨(R u23 Z1162 23),Z4922,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1959,Z5665,Z1959,Z1959⟩,⟨Z2734,(R (R Z7341 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z405 u80 80),Z4231,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1347,Z5045,Z1347,Z1347⟩,⟨Z2079,Z6034,Z2079,Z2079⟩,⟨Z2992,Z7553,Z2992,Z2992⟩⟩,⟨⟨(R Z614 u80 80),Z4484,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u30 (R u14 Z1527 14) 30),(R Z5318 u84 84),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u107 Z2270 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3328⟩⟩,⟨⟨⟨Z158,Z3682,Z158,Z158⟩,⟨(R Z1089 u87 87),(R Z4787 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1838,Z5488,Z1838,Z1838⟩,⟨(R u49 Z2531 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u23 Z317 23),Z4000,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z4945 u84 84),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1990,Z5708,Z1990,Z1990⟩,⟨(R Z2781 u120 120),(R (R Z7374 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z475,(R Z4274 u84 84),Z475,Z475⟩,⟨Z1387,Z5212,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6186,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7661,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z4519,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1578,(R Z5354 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z6874,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4562,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1656,(R Z5385 u84 84),Z1656,Z1656⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6940,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1115 30),Z4833,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1882,Z5608,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z4078,Z356,Z356⟩,⟨Z1279,Z4991,Z1279,Z1279⟩,⟨(R Z2043 u111 111),Z5745,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7418,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4363,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5252,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2219 43),(R Z6362 u28 28),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z941 23),Z4628,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6995 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z3828,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1147 u94 94),Z4860,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1924 109),Z5638,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R Z7326 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,Z4204,Z385,Z385⟩,⟨(R u30 Z1313 30),Z5013,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2060,Z5789,Z2060,Z2060⟩,⟨(R u60 Z2958 60),(R Z7502 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4448,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1510,Z5283,Z1510,Z1510⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z4746,Z1005,Z1005⟩,⟨Z1784,Z5465,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1166 23),Z4927,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1966,Z5674,Z1966,Z1966⟩,⟨(R u56 Z2746 56),(R (R Z7351 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u94 94),(R Z5196 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2086,Z6054,Z2086,Z2086⟩,⟨(R Z2996 u124 124),Z7570,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨(R u30 Z1532 30),(R Z5325 u84 84),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u107 Z2277 107),Z6788,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3352⟩⟩,⟨⟨⟨Z164,Z3688,Z164,Z164⟩,⟨(R Z1094 u87 87),(R Z4791 u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1856,Z5501,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z322,Z4006,Z322,Z322⟩,⟨(R u56 Z1214 56),Z4953,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1994,Z5712,Z1994,Z1994⟩,⟨Z2785,(R (R Z7383 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z489,(R Z4282 u84 84),Z489,Z489⟩,⟨Z1393,Z5217,Z1393,Z1393⟩,⟨Z2175,(R (R Z6241 u16 16) u80 80),Z2175,Z2175⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7673,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4528,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1586 23),(R Z5358 u84 84),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),(R (R Z6901 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z764,Z4545,Z764,Z764⟩,⟨Z1604,(R Z5366 u84 84),Z1604,Z1604⟩,⟨(R u109 Z2327 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z178,Z3713,Z178,Z178⟩,⟨Z1099,Z4800,Z1099,Z1099⟩,⟨Z1863,Z5591,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z7192 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z335,Z4020,Z335,Z335⟩,⟨(R u56 Z1221 56),Z4960,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2018,Z5720,Z2018,Z2018⟩,⟨(R u127 Z2827 127),(R (R Z7389 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z505,(R Z4292 u84 84),Z505,Z505⟩,⟨Z1400,Z5238,Z1400,Z1400⟩,⟨Z2201,(R (R (R Z6254 u16 16) u28 28) u80 80),Z2201,Z2201⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7754 u28 28),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z905,Z4567,Z905,Z905⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5398 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z6954,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z4843,Z1128,Z1128⟩,⟨Z1887,Z5615,Z1887,Z1887⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7308 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z365,Z4084,Z365,Z365⟩,⟨Z1287,Z4996,Z1287,Z1287⟩,⟨Z2049,Z5759,Z2049,Z2049⟩,⟨Z2893,(R Z7434 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z547 107),Z4425,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,Z5260,Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z6474,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z4676,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1772,Z5446,Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z7013,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3842,Z270,Z270⟩,⟨(R u23 Z1155 23),Z4868,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1939,Z5655,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z395,Z4211,Z395,Z395⟩,⟨(R u30 Z1326 30),Z5024,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u56 Z2065 56),Z5818,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2971,Z7514,Z2971,Z2971⟩⟩,⟨⟨Z593,Z4464,Z593,Z593⟩,⟨(R Z1517 u94 94),Z5298,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z1042,Z4773,Z1042,Z1042⟩,⟨(R u107 Z1818 107),Z5473,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z7110,Z2522,Z2522⟩⟩,⟨⟨(R u23 Z306 23),Z3878,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1173 23),(R Z4937 u84 84),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1981,Z5685,Z1981,Z1981⟩,⟨Z2768,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z459,(R Z4266 u84 84),Z459,Z459⟩,⟨Z1360,(R Z5201 u84 84),Z1360,Z1360⟩,⟨(R Z2098 u120 120),Z6090,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7606,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4507,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 (R u14 Z1538 14) 30),(R Z5344 u84 84),(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u45 Z2303 45),Z6803,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z4553,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u127 Z1611 127),(R Z5373 u84 84),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2331 45),(R (R Z6926 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3719,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1105,Z4811,Z1105,Z1105⟩,⟨Z1869,Z5598,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z7281,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z348,(R Z4060 u84 84),Z348,Z348⟩,⟨(R (R Z1251 u87 87) u120 120),Z4980,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2028,Z5727,Z2028,Z2028⟩,⟨(R u56 Z2843 56),(R Z7401 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4306 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1410,Z5242,Z1410,Z1410⟩,⟨Z2205,(R (R Z6270 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7804,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4571,Z927,Z927⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6967,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1137,Z4850,Z1137,Z1137⟩,⟨(R u45 Z1892 45),Z5620,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),(R (R Z7315 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z376,Z4100,Z376,Z376⟩,⟨Z1301,Z5003,Z1301,Z1301⟩,⟨Z2053,Z5766,Z2053,Z2053⟩,⟨(R u113 Z2934 113),(R Z7451 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4430,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1471 30),Z5268,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2232 107),Z6506,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R Z4735 u84 84),Z992,Z992⟩,⟨Z1776,Z5454,Z1776,Z1776⟩,⟨(R u113 Z2509 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨(R u23 Z1159 23),Z4892,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1950,Z5661,Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z402,Z4220,Z402,Z402⟩,⟨Z1341,Z5034,Z1341,Z1341⟩,⟨(R u56 Z2069 56),Z5855,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2989,(R Z7529 u28 28),Z2989,Z2989⟩⟩,⟨⟨Z606,Z4474,Z606,Z606⟩,⟨(R u30 Z1524 30),(R Z5315 u84 84),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2251 43),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3322⟩⟩,⟨⟨⟨Z151,Z3674,Z151,Z151⟩,⟨Z1076,Z4782,Z1076,Z1076⟩,⟨(R u107 Z1830 107),Z5482,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z7161,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u23 Z314 23),(R Z3988 u84 84),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z4942 u84 84),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1986,Z5693,Z1986,Z1986⟩,⟨Z2778,(R (R Z7371 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z470 14),(R Z4270 u84 84),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1383 u28 28),Z5209,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6162,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7644 u28 28),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u109 Z663 109),Z4515,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1574 23),(R Z5350 u84 84),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2310 45),(R Z6843 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4558,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R Z5377 u84 84),Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z6933,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3733,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1111,Z4829,Z1111,Z1111⟩,⟨Z1878,Z5602,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4073,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1255,Z4985,Z1255,Z1255⟩,⟨Z2035,Z5736,Z2035,Z2035⟩,⟨(R u56 Z2852 56),Z7409,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4350,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1442,Z5249,Z1442,Z1442⟩,⟨(R u43 Z2214 43),(R (R Z6286 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z933 u84 84),Z4596,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,Z5434,Z1749,Z1749⟩,⟨(R Z2456 u64 64),Z6977,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z3816,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1144,Z4854,Z1144,Z1144⟩,⟨(R u45 Z1905 45),Z5630,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7322 u16 16) u28 28) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z380,Z4201,Z380,Z380⟩,⟨Z1306,Z5007,Z1306,Z1306⟩,⟨(R u56 Z2057 56),Z5774,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u60 Z2947 60),Z7480,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨Z1479,Z5272,Z1479,Z1479⟩,⟨(R u107 Z2239 107),Z6666,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z4740,Z999,Z999⟩,⟨Z1780,Z5459,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3863,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1163 23),Z4924,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1962,Z5666,Z1962,Z1962⟩,⟨(R u56 Z2736 56),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,Z5049,Z1348,Z1348⟩,⟨Z2080,(R (R Z6037 u16 16) u80 80),Z2080,Z2080⟩,⟨(R Z2993 u124 124),Z7557,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z615,Z4488,Z615,Z615⟩,⟨(R u30 Z1528 30),(R Z5319 u84 84),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u107 Z2272 107),Z6779,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3337⟩⟩,⟨⟨⟨Z159,Z3683,Z159,Z159⟩,⟨(R Z1090 u87 87),(R Z4788 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1844,Z5492,Z1844,Z1844⟩,⟨(R u49 Z2532 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z318,Z4001,Z318,Z318⟩,⟨(R u23 Z1209 23),(R Z4946 u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1991,Z5709,Z1991,Z1991⟩,⟨(R Z2782 u120 120),(R (R Z7375 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4275 u84 84),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1388,Z5213,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6218,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7664,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4520,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u23 Z1580 23),(R Z5355 u84 84),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2315 109),Z6875,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4563,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1658 128),(R Z5388 u84 84),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6941,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z218,Z3759,Z218,Z218⟩,⟨Z1122,Z4836,Z1122,Z1122⟩,⟨Z1883,Z5609,Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z357,Z4080,Z357,Z357⟩,⟨Z1281,Z4992,Z1281,Z1281⟩,⟨(R Z2044 u111 111),Z5753,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7419,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4364,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1462 u124 124),Z5253,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2222 43),Z6450,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z953 23),Z4644,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1768,Z5441,Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6996 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z3829,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1149 23),Z4861,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1925 109),Z5641,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2692 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z386,Z4206,Z386,Z386⟩,⟨(R u30 Z1314 30),Z5014,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u56 Z2061 56),Z5791,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 Z2959 60),Z7504,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4452,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1513 u94 94),Z5286,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),Z6719,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,Z4749,Z1008,Z1008⟩,⟨(R u43 Z1789 43),Z5466,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1167 23),Z4929,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1967,Z5675,Z1967,Z1967⟩,⟨(R u56 Z2748 56),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u94 94),(R Z5197 u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2088,(R Z6062 u28 28),Z2088,Z2088⟩,⟨(R Z2998 u124 124),Z7573,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4494,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u30 (R u14 Z1533 14) 30),(R Z5340 u84 84),(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R Z2294 u124 124),Z6790,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3357⟩⟩,⟨⟨⟨Z165,Z3707,Z165,Z165⟩,⟨Z1095,(R Z4792 u84 84),Z1095,Z1095⟩,⟨Z1858,Z5587,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z4008,Z328,Z328⟩,⟨Z1215,Z4954,Z1215,Z1215⟩,⟨Z1995,Z5715,Z1995,Z1995⟩,⟨(R Z2786 u120 120),(R (R Z7384 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z495,(R Z4284 u84 84),Z495,Z495⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨Z2176,(R (R Z6242 u16 16) u80 80),Z2176,Z2176⟩,⟨Z3105,Z7678,Z3105,Z3105⟩⟩,⟨⟨(R Z747 u16 16),Z4530,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1589 23),(R Z5361 u84 84),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2323 109),Z6911,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4546,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 Z1605 127),(R Z5367 u84 84),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (R Z6922 u16 16) u28 28) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z180,Z3715,Z180,Z180⟩,⟨(R u30 Z1100 30),Z4801,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1864,Z5592,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z7230,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,⟨Z1241,Z4961,Z1241,Z1241⟩,⟨Z2020,Z5723,Z2020,Z2020⟩,⟨(R u127 Z2830 127),(R (R Z7390 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4294 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1407,Z5239,Z1407,Z1407⟩,⟨Z2202,(R (R (R Z6255 u16 16) u28 28) u80 80),Z2202,Z2202⟩,⟨(R u109 Z3137 109),(R Z7757 u28 28),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z4568,Z906,Z906⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5401 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2361 109),Z6959,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3764,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1131,Z4844,Z1131,Z1131⟩,⟨Z1888,Z5617,Z1888,Z1888⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z366,Z4088,Z366,Z366⟩,⟨Z1292,Z4997,Z1292,Z1292⟩,⟨Z2050,Z5761,Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R Z7447 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4426,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1467 30),Z5262,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2228 107),Z6478,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨Z87,Z3616,Z87,Z87⟩,⟨(R (R Z985 u84 84) u87 87),Z4688,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1773,Z5448,Z1773,Z1773⟩,⟨(R u113 Z2506 113),Z7022,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,Z3847,Z276,Z276⟩,⟨(R u23 Z1156 23),Z4869,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1943,Z5656,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z398,Z4212,Z398,Z398⟩,⟨Z1335,Z5027,Z1335,Z1335⟩,⟨(R u56 Z2066 56),Z5823,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2978,(R Z7523 u28 28),Z2978,Z2978⟩⟩,⟨⟨Z594,Z4470,Z594,Z594⟩,⟨Z1518,Z5301,Z1518,Z1518⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6765 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3317⟩⟩,⟨⟨⟨Z146,Z3658,Z146,Z146⟩,⟨(R u23 Z1057 23),Z4774,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1819 107),Z5474,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z7131 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3881,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1201,(R Z4939 u84 84),Z1201,Z1201⟩,⟨Z1982,Z5687,Z1982,Z1982⟩,⟨Z2769,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z460 14),(R Z4267 u84 84),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1371,(R Z5202 u84 84),Z1371,Z1371⟩,⟨(R Z2099 u120 120),Z6094,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7608,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u109 Z657 109),Z4508,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u14 Z1539 14) 30),(R Z5345 u84 84),(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,⟨(R u45 Z2306 45),Z6804,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z776 u111 111),Z4554,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1614 127),(R Z5374 u84 84),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2332 45),(R (R Z6927 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z189,Z3721,Z189,Z189⟩,⟨(R u30 Z1106 30),Z4826,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1875,Z5599,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4069,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z4981,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2029,Z5730,Z2029,Z2029⟩,⟨(R u56 Z2844 56),Z7405,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4308 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1411,Z5245,Z1411,Z1411⟩,⟨Z2206,(R (R Z6274 u16 16) u80 80),Z2206,Z2206⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7818,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z930 u84 84),Z4572,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1731,Z5431,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6972 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,Z4851,Z1140,Z1140⟩,⟨(R u45 Z1898 45),Z5623,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7317 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4104,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1302,Z5004,Z1302,Z1302⟩,⟨Z2054,Z5768,Z2054,Z2054⟩,⟨(R u113 Z2937 113),Z7474,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4431,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1472 30),Z5269,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2233 107),(R Z6550 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z993,Z4736,Z993,Z993⟩,⟨Z1777,Z5455,Z1777,Z1777⟩,⟨(R u113 Z2510 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3860,Z286,Z286⟩,⟨(R u23 Z1160 23),Z4896,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1953,Z5663,Z1953,Z1953⟩,⟨(R u113 Z2726 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4228,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1342,Z5040,Z1342,Z1342⟩,⟨Z2076,(R (R Z5966 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2990,Z7541,Z2990,Z2990⟩⟩,⟨⟨(R Z612 u80 80),Z4475,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R Z5316 u84 84),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6771 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3325⟩⟩,⟨⟨⟨Z152,Z3675,Z152,Z152⟩,⟨Z1077,(R Z4784 u84 84),Z1077,Z1077⟩,⟨Z1833,Z5483,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z315,Z3997,Z315,Z315⟩,⟨(R u23 Z1206 23),(R Z4943 u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1988,Z5696,Z1988,Z1988⟩,⟨Z2779,(R (R Z7372 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z471 14),(R Z4272 u84 84),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1384 u28 28),Z5210,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6169 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3045 107),(R Z7646 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4516,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,(R Z5352 u84 84),Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z6844 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4560,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1627 30),(R Z5380 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6934,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3735,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 Z1112 30),Z4830,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1879,Z5603,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,⟨Z1267,Z4986,Z1267,Z1267⟩,⟨Z2038,Z5738,Z2038,Z2038⟩,⟨(R u56 Z2853 56),Z7411,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4361,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1445,Z5250,Z1445,Z1445⟩,⟨(R u43 Z2216 43),Z6330,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z4604,Z934,Z934⟩,⟨Z1754,Z5435,Z1754,Z1754⟩,⟨(R Z2457 u16 16),Z6978,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u14 Z256 14),Z3823,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1145 u94 94),Z4857,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1910 45),Z5632,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2681,(R (R Z7324 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z382,Z4202,Z382,Z382⟩,⟨Z1307,Z5010,Z1307,Z1307⟩,⟨Z2058,Z5777,Z2058,Z2058⟩,⟨(R u60 Z2949 60),Z7481,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z567,Z4445,Z567,Z567⟩,⟨Z1503,Z5275,Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z6694,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z4741,Z1001,Z1001⟩,⟨Z1781,Z5462,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3864,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1164 23),Z4925,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1964,Z5667,Z1964,Z1964⟩,⟨(R u56 Z2737 56),(R (R Z7345 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z429,Z4236,Z429,Z429⟩,⟨Z1349,(R Z5193 u84 84),Z1349,Z1349⟩,⟨Z2082,(R (R Z6038 u16 16) u80 80),Z2082,Z2082⟩,⟨(R Z2994 u124 124),Z7558,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4489,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u30 (R u14 Z1529 14) 30),(R Z5321 u84 84),(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,⟨(R u107 Z2273 107),Z6781,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3339⟩⟩,⟨⟨⟨Z160,Z3684,Z160,Z160⟩,⟨(R Z1091 u87 87),(R Z4789 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1849,Z5494,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u23 Z319 23),Z4003,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z4947 u84 84),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1992,Z5710,Z1992,Z1992⟩,⟨(R Z2783 u120 120),(R (R Z7377 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4276 u84 84),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1389,Z5214,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6226,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7665,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4524,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u23 Z1583 23),(R Z5356 u84 84),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2316 109),(R (R Z6885 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4564,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1660 128),(R Z5391 u84 84),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2356 109),Z6942,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,Z4838,Z1124,Z1124⟩,⟨Z1884,Z5610,Z1884,Z1884⟩,⟨Z2626,(R (R Z7302 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z359,Z4081,Z359,Z359⟩,⟨Z1283,Z4993,Z1283,Z1283⟩,⟨(R Z2046 u111 111),Z5754,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7424 u28 28),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4421,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5256,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2223 43),(R Z6454 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z4652,Z960,Z960⟩,⟨Z1769,Z5443,Z1769,Z1769⟩,⟨(R u128 Z2475 128),(R Z6997 u28 28),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨(R u23 Z1151 23),Z4862,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1930 109),Z5645,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,Z4208,Z389,Z389⟩,⟨Z1317,Z5015,Z1317,Z1317⟩,⟨Z2062,Z5797,Z2062,Z2062⟩,⟨(R u60 Z2960 60),Z7507,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z589 u28 28),Z4461,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1514 u94 94),Z5287,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6721 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1011 u28 28),(R Z4768 u84 84),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u43 Z1801 43),Z5467,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3874,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1168 23),Z4931,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨(R u56 Z2749 56),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1356 u94 94),(R Z5198 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2090,Z6074,Z2090,Z2090⟩,⟨Z2999,Z7576,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4496,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u30 (R u14 Z1535 14) 30),(R Z5341 u84 84),(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u45 Z2299 45),Z6794,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3363⟩⟩,⟨⟨⟨Z172,Z3708,Z172,Z172⟩,⟨Z1096,(R Z4793 u84 84),Z1096,Z1096⟩,⟨Z1859,Z5588,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z330,Z4010,Z330,Z330⟩,⟨(R u56 Z1217 56),Z4955,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1996,Z5717,Z1996,Z1996⟩,⟨Z2787,(R (R Z7385 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z499,(R Z4286 u84 84),Z499,Z499⟩,⟨Z1395,Z5235,Z1395,Z1395⟩,⟨Z2177,(R (R Z6246 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u45 Z3115 45),(R Z7695 u28 28),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4532,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1599,(R Z5363 u84 84),Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4547,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u127 Z1608 127),(R Z5368 u84 84),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2329,(R (R Z6924 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z182,Z3716,Z182,Z182⟩,⟨(R u30 Z1103 30),Z4803,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1866,Z5593,Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R Z7255 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z344,Z4044,Z344,Z344⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z4964,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2021,Z5725,Z2021,Z2021⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7392 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4296 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1408,Z5240,Z1408,Z1408⟩,⟨Z2203,(R (R Z6262 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u109 Z3139 109),(R Z7759 u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z4569,Z908,Z908⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5403 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),Z6960,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z4847,Z1133,Z1133⟩,⟨Z1889,Z5618,Z1889,Z1889⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7312 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z369,Z4092,Z369,Z369⟩,⟨Z1293,Z5000,Z1293,Z1293⟩,⟨Z2051,Z5762,Z2051,Z2051⟩,⟨(R u113 Z2921 113),(R Z7448 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4428,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1468 30),Z5263,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2229 107),Z6486,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z988 u87 87),Z4704,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1774,Z5449,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z7023,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R u23 Z1157 23),Z4876,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1946,Z5657,Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4214,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1336,Z5029,Z1336,Z1336⟩,⟨Z2067,Z5826,Z2067,Z2067⟩,⟨Z2979,(R Z7525 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z599,Z4472,Z599,Z599⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5305,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u43 Z2249 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3319⟩⟩,⟨⟨⟨Z147,Z3671,Z147,Z147⟩,⟨(R u23 Z1058 23),Z4778,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R u107 Z1827 107),Z5475,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z7158,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3976,Z309,Z309⟩,⟨(R u23 Z1203 23),(R Z4940 u84 84),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1983,Z5688,Z1983,Z1983⟩,⟨Z2770,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z465 14),(R Z4268 u84 84),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1381 u28 28),(R Z5203 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2100 u120 120),(R (R Z6106 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3041 107),Z7618,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4513,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1541 30),(R Z5346 u84 84),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2308 45),(R Z6819 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4555,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 Z1617 127),(R Z5375 u84 84),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6928 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3722,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1109 30),Z4827,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1876,Z5600,Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4071,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1253 u84 84) u120 120),Z4982,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2032,Z5732,Z2032,Z2032⟩,⟨(R u56 Z2846 56),Z7406,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z512,Z4328,Z512,Z512⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R (R Z6278 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7833,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z931 u84 84),Z4582,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1742,Z5432,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6974,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z244,Z3774,Z244,Z244⟩,⟨(R Z1142 u94 94),Z4852,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1899 45),Z5626,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7320 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4116,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1304,Z5005,Z1304,Z1304⟩,⟨(R u56 Z2055 56),Z5769,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,Z7475,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),Z4432,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1473 30),Z5270,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2234 107),Z6606,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,Z4738,Z995,Z995⟩,⟨Z1778,Z5456,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u23 Z1161 23),(R Z4921 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1956,Z5664,Z1956,Z1956⟩,⟨Z2731,(R (R Z7340 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z404 u80 80),Z4229,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1343,Z5042,Z1343,Z1343⟩,⟨Z2077,Z5974,Z2077,Z2077⟩,⟨Z2991,Z7552,Z2991,Z2991⟩⟩,⟨⟨(R Z613 u80 80),Z4476,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u30 Z1526 30),(R Z5317 u84 84),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2269 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3327⟩⟩,⟨⟨⟨Z157,Z3680,Z157,Z157⟩,⟨Z1078,(R Z4786 u84 84),Z1078,Z1078⟩,⟨Z1837,Z5486,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R (R Z7174 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u23 Z316 23),Z3999,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u23 Z1207 23),(R Z4944 u84 84),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1989,Z5700,Z1989,Z1989⟩,⟨Z2780,(R (R Z7373 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z472 14),(R Z4273 u84 84),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1385 u28 28),Z5211,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6170 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7647 u28 28),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4517,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1577 23),(R Z5353 u84 84),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2312 45),Z6869,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4561,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5384 u84 84),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2337 45),(R Z6936 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨(R u30 Z1113 30),Z4832,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1880,Z5606,Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z4076,Z354,Z354⟩,⟨Z1276,Z4989,Z1276,Z1276⟩,⟨Z2041,Z5741,Z2041,Z2041⟩,⟨(R u56 Z2859 56),(R Z7413 u28 28),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4362,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1451,Z5251,Z1451,Z1451⟩,⟨(R u43 Z2218 43),Z6354,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u30 Z3165 30)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z4616,Z936,Z936⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),Z6979,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3826,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1146 u94 94),Z4859,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1918 109),Z5636,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R (R Z7325 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z4203,Z383,Z383⟩,⟨(R u30 Z1312 30),Z5012,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u56 Z2059 56),Z5781,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u60 Z2957 60),Z7496,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4447,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1509,Z5280,Z1509,Z1509⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6715 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,Z4743,Z1002,Z1002⟩,⟨Z1782,Z5464,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨(R u23 Z1165 23),Z4926,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1965,Z5670,Z1965,Z1965⟩,⟨(R u56 Z2745 56),(R (R Z7348 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5195 u84 84),Z1353,Z1353⟩,⟨Z2084,Z6046,Z2084,Z2084⟩,⟨(R Z2995 u124 124),(R Z7568 u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4491,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u30 (R u14 Z1531 14) 30),(R Z5322 u84 84),(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u107 Z2275 107),(R Z6783 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3351⟩⟩,⟨⟨⟨Z161,Z3686,Z161,Z161⟩,⟨Z1093,(R Z4790 u84 84),Z1093,Z1093⟩,⟨Z1853,Z5497,Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4004,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z4950 u84 84),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1993,Z5711,Z1993,Z1993⟩,⟨(R Z2784 u120 120),(R (R Z7378 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z488,(R Z4280 u84 84),Z488,Z488⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨Z2155,(R (R Z6234 u16 16) u80 80),Z2155,Z2155⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7668,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z724,Z4526,Z724,Z724⟩,⟨Z1584,(R Z5357 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2317 109),(R Z6891 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4565,Z883,Z883⟩,⟨(R u128 Z1669 128),(R Z5392 u84 84),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 Z2357 109),Z6947,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1125,Z4839,Z1125,Z1125⟩,⟨Z1885,Z5611,Z1885,Z1885⟩,⟨Z2628,(R (R Z7303 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z360,Z4082,Z360,Z360⟩,⟨Z1284,Z4994,Z1284,Z1284⟩,⟨(R Z2047 u111 111),Z5755,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7429,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4423,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5258,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2224 43),Z6466,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,Z4656,Z982,Z982⟩,⟨Z1770,Z5444,Z1770,Z1770⟩,⟨(R u128 Z2478 128),Z7011,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u14 Z265 14),Z3831,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u23 Z1153 23),Z4863,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z1931 109),Z5653,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z391,Z4209,Z391,Z391⟩,⟨(R u30 Z1324 30),Z5016,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u56 Z2063 56),Z5802,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 Z2962 60),Z7509,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4462,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1515 u94 94),Z5290,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6726,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3653,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u28 28),Z4771,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1807,Z5468,Z1807,Z1807⟩,⟨(R u113 Z2519 113),Z7077,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R u23 Z1171 23),Z4932,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1972,Z5681,Z1972,Z1972⟩,⟨(R u56 Z2750 56),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4262 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1358 u94 94),(R Z5199 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2093,Z6082,Z2093,Z2093⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7584,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4505,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u30 (R u14 Z1536 14) 30),(R Z5342 u84 84),(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u45 Z2300 45),(R Z6796 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3373⟩⟩,⟨⟨⟨Z174,Z3710,Z174,Z174⟩,⟨(R u30 Z1097 30),(R Z4794 u84 84),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1861,Z5589,Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,⟨(R u56 Z1219 56),Z4956,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2008,Z5718,Z2008,Z2008⟩,⟨(R u56 (R u23 Z2794 23) 56),(R (R Z7386 u16 16) u80 80),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z500,(R Z4288 u84 84),Z500,Z500⟩,⟨Z1398,Z5236,Z1398,Z1398⟩,⟨Z2178,(R (R Z6250 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u45 Z3124 45),Z7708,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4534,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1601,(R Z5364 u84 84),Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43082 ok43082)
