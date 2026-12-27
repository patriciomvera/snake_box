import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 123155906297886) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 639585914816921608) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 1153029268692303922) (lf 7315693645) (lf 7315693645))) (node (node (lf 900812293645844612) (lf 774706001822973982) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 1153035862943596552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13651122103080490516530) (lf 1153055658179723332) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 31337759285257) (lf 954868685058244672) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656606) (lf 123159127523406) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827023) (lf 140751447654412) (lf 1827023) (lf 1827023)) (lf 141304358887615)) (node (node (lf 1368103) (lf 983064) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 1008918474770874444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 1044949473497514064) (lf 7449944167) (lf 7449944167)) (lf 3244331))) (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 900806794946347038) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843434569) (lf 747685508200841224) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574823) (lf 8781505964177399201848) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080497675) (lf 11544059948) (lf 2080497675) (lf 2080497675)) (node (lf 66524816023577) (lf 8855337969871575646252) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023635) (lf 91270202834956) (lf 2023635) (lf 2023635)) (node (lf 13724918087124272316500) (lf 1153052362329145452) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12684894363) (lf 113257751363619) (lf 12684894363) (lf 12684894363)) (node (lf 869299194305118368) (lf 9371810780636921724982) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214564843680) (lf 1153024868229808142) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1157564758318907584)) (node (node (lf 1384489) (lf 105561169854488) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 122606285029384) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1153012775078117412) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 130854635749518) (lf 105564391079976) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085573325) (lf 7674584199774221926408) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 9003083065844430651448) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435924489) (lf 12886237248) (lf 5435924489) (lf 5435924489)) (node (lf 1414164371881738266) (lf 1144008871808794668) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 5973286937) (lf 936838887815544844) (lf 5973286937) (lf 5973286937)) (lf 17114783975)) (node (node (lf 105014166282383) (lf 900806791724777496) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 855774099891798052) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 92919941079177) (lf 113257751363608) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 17181179987) (lf 5302214667) (lf 5302214667)) (node (lf 128108608430249) (lf 1153024869706203172) (lf 128108608430249) (lf 128108608430249)) (lf 3408201))) (node (node (node (lf 11208351879) (lf 94568939094040) (lf 11208351879) (lf 11208351879)) (node (lf 34638441930803) (lf 7527172394363048755240) (lf 34638441930803) (lf 34638441930803)) (node (lf 679955) (lf 8560117987306438590472) (lf 679955) (lf 679955)) (node (lf 13577312605488510992464) (lf 1153049060572987452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 12885884992) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 855787287454646284) (lf 1728667) (lf 1728667)) (lf 7852630077)) (node (node (lf 1368227) (lf 900814488306286616) (lf 1368227) (lf 1368227)) (node (lf 6912811079) (lf 1144019866925072448) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 936849888300892216) (lf 7315693637) (lf 7315693637)) (lf 3440927)) (node (node (lf 10994736873683535806474) (lf 94568603549726) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827885064449117683724) (lf 1098994318964588586) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 8707691958588081111082) (lf 16040960235) (lf 16040960235)) (lf 3391829)))) (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 7315234829) (lf 7084369466302363254814) (lf 7315234829) (lf 7315234829)) (node (lf 131405532684431) (lf 855758700151930888) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 1153051258925187122) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 878307491057238046) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 131952938975276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680007) (lf 1153051256106614792) (lf 680007) (lf 680007)) (node (lf 16846348531) (lf 1153049061915164752) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252196339615170568) (lf 107215269593152) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575929) (lf 123159530176596) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 140753461166092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099734106334)) (node (node (lf 88859811120682653817520134) (lf 918834384642424856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 954876378753957966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 140751448309840) (lf 7449927719) (lf 7449927719)) (lf 3211569))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040419495) (lf 927828392710619166) (lf 16040419495) (lf 16040419495)) (node (lf 7583965263) (lf 846764700003172360) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666995278) (lf 1153029269094957112) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892706443) (lf 1008900880973791267) (lf 13892706443) (lf 13892706443)) (node (lf 106115288719529) (lf 918828890037256236) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630359) (lf 104464342564876) (lf 1630359) (lf 1630359)) (lf 134706416615636)) (node (node (lf 103364831690900) (lf 1008922877850550356) (lf 103364831690900) (lf 103364831690900)) (node (lf 1153027620096901280) (lf 8855355989767643299894) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 876647) (lf 1153029266276384782) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 57727112241189) (lf 1008916274136809496) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 936823495659749384) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227529) (lf 7010528450110397169700) (lf 62129454227529) (lf 62129454227529)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 532521) (lf 116559507521576) (lf 532521) (lf 532521)) (node (lf 132506252353743) (lf 7674593206973476683784) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 1153025970828460092) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 113261912113206) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 828755793682972684) (lf 15101272265) (lf 15101272265)) (lf 66528440295481)) (node (node (lf 8191210140627843072142) (lf 1080950779503951896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713432342661) (lf 7600977398250670227520) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 140748629737510) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 128104447402121) (lf 116556286296088) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 1044957720103157796) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 1153035864822644772) (lf 132506789159081) (lf 132506789159081)) (lf 3539273))) (node (node (node (lf 7305658333200028598407) (lf 548888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638307680295) (lf 8265060171711282511912) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 1153022668803866632) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 1153052359107919932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691192343) (lf 1335416) (lf 3691192343) (lf 3691192343)) (node (lf 8523341855) (lf 116561655005256) (lf 8523341855) (lf 8523341855)) (node (lf 1126021966727823514) (lf 1062952873400696844) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 208914457788476)) (node (node (lf 10773096719422698307588) (lf 1008900880973791256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503794375) (lf 918844283200045128) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 855787294031331388) (lf 6778560549) (lf 6778560549)) (lf 3178789)) (node (node (lf 1417261) (lf 7600833264370896437278) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 140751649865788) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 1153024870108856362) (lf 16846282987) (lf 16846282987)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 9371765731446508404766) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 720654014831771656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307497500845) (lf 7674692312553558081592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 1008913529518686238) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 7600878308063751618604) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 828740400519954444) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 1153052360450097232) (lf 2007157) (lf 2007157))) (node (node (lf 2080595987) (lf 1008916280780783688) (lf 2080595987) (lf 2080595987)) (node (lf 141300197744829) (lf 131956428636256) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457315920) (lf 140748226936846) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9408965512754617893054)) (node (node (lf 100616656707719) (lf 100063611633688) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 9371954909019137376334) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1071986464424575084) (lf 16577798375) (lf 16577798375)) (lf 3227955))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 12819161231) (lf 1008893186003435550) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192781) (lf 1044923083607834632) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 9002947957855609290808) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927828394254614662) (lf 1144008871808172067) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416630952) (lf 927836089292013612) (lf 12416630952) (lf 12416630952)) (node (lf 6510288981) (lf 129753110380556) (lf 6510288981) (lf 6510288981)) (lf 8523817079)) (node (node (lf 1302559) (lf 123158389522528) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 9371873831031705026614) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 1153035863346249742) (lf 876611) (lf 876611)) (lf 3285391)) (node (node (lf 57727112241161) (lf 927853678659469336) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 17181597708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 8707664933691781955620) (lf 62129453998121) (lf 62129453998121)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 139649252048936) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 6936741458422261956616) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 8560226102284798001212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 13825761358) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 12214796342) (lf 4362575917) (lf 4362575917)) (node (lf 679963) (lf 1062942977795899404) (lf 679963) (lf 679963)) (lf 13872496543863466164280)) (node (node (lf 123708011454623) (lf 819747494782369816) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 9371864829330008408128) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 936842191719497770) (lf 1597603) (lf 1597603)) (lf 3375385)) (node (node (lf 128105521160329) (lf 1144037459110920216) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 950360687853895722) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 8560118003799113007142) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391821))) (node (node (node (lf 4899151881) (lf 109964249595928) (lf 4899151881) (lf 4899151881)) (node (lf 101717107957927) (lf 9371873823335123632168) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 1153024867827154952) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 1153035866567475262) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 139651399532616) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 1098982770468175884) (lf 6241820749) (lf 6241820749)) (lf 1720444884563640414)) (node (node (lf 10773348923200854310916) (lf 12214255640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777927) (lf 9371900862525073948744) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 882809991307231294) (lf 15638241445) (lf 15638241445)) (lf 3309861)) (node (node (lf 7315234859) (lf 774706005379743774) (lf 7315234859) (lf 7315234859)) (node (lf 114362968260804) (lf 140752455188542) (lf 114362968260804) (lf 114362968260804)) (node (lf 15772246187) (lf 1153035865225297962) (lf 15772246187) (lf 15772246187)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 7822284265248361283614) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 7674485120582419595272) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 1153024871048380472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 909820593553129611) (lf 878307491728326696) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 31339772715033) (lf 819749698234925100) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 140747017928716) (lf 1777863) (lf 1777863)) (node (lf 8121131109) (lf 1153051262549065832) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269907) (lf 1008918479804039244) (lf 1269907) (lf 1269907)) (node (lf 106115557171361) (lf 139654083887216) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 7010591488410552565774) (lf 141302345375905) (lf 141302345375905)) (lf 141303419248833)) (node (node (lf 15503646887) (lf 927847081589604376) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035269) (lf 1080987063925211232) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 140753864228980) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 104465014505614) (lf 1144001175227400222) (lf 104465014505614) (lf 104465014505614)) (node (lf 6510223433) (lf 140748226887688) (lf 6510223433) (lf 6510223433)) (node (lf 16175194343) (lf 1153049060304551992) (lf 16175194343) (lf 16175194343))) (node (node (lf 122889) (lf 12215148598) (lf 122889) (lf 122889)) (node (lf 4228358187) (lf 8855446056262632734764) (lf 4228358187) (lf 4228358187)) (node (lf 6510288969) (lf 765702099425329164) (lf 6510288969) (lf 6510288969)) (lf 8523800679)) (node (node (lf 10551960982613777367054) (lf 774706000279355416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 9371954895824997842998) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1153055654555844622) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 3825541129) (lf 1144026463994478616) (lf 3825541129) (lf 3825541129)) (node (lf 5302231115) (lf 950352989795991572) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 8707691955289546227748) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 133053122240674) (lf 7379562412976084877352) (lf 133053122240674) (lf 133053122240674)) (node (lf 1080987069898670284) (lf 6936804508817045258248) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584211025) (lf 1153035866433257532) (lf 7584211025) (lf 7584211025))) (node (node (lf 46730922074131) (lf 14227767363) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362592311) (lf 113262583201856) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 855785088431357964) (lf 2056415) (lf 2056415)) (lf 13872496542763149099064)) (node (node (lf 319523) (lf 1080956277062172696) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 927847084408291392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 855781796473192498) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 8560118005452542083208) (lf 92369580261406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388872717) (lf 950373881993625642) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8560226090190170095654) (lf 7449976939) (lf 7449976939)) (lf 3440975))) (node (node (node (lf 110512261111941) (lf 131954482479128) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015777091735) (lf 1008898683561574440) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 8560226073697495678984) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837136) (lf 1153055657777070142) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282159239) (lf 107214598504502) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 131955086458956) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 140750642249740) (lf 778319) (lf 778319)) (lf 141304358985975)) (node (node (lf 1026915284316102818) (lf 13825064984) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 40136939708425) (lf 1144024264971583560) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1071961175657136190) (lf 16443547845) (lf 16443547845)) (lf 3227943)) (node (node (lf 33538124898317) (lf 109961766567966) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 140751447679056) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 8707709977384637136946) (lf 7584194661) (lf 7584194661)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 7315234853) (lf 131951999451166) (lf 7315234853) (lf 7315234853)) (node (lf 131405666967755) (lf 87970057125896) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315497005) (lf 8560226096787239862322) (lf 7315497005) (lf 7315497005))) (node (node (lf 109962438189190) (lf 878296495940796446) (lf 109962438189190) (lf 109962438189190)) (node (lf 135802505322663) (lf 113261241024556) (lf 135802505322663) (lf 135802505322663)) (node (lf 729159) (lf 8707908112678497615880) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 8707908152260916215888) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428896601853558792) (lf 954870336271843392) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 131955220676686) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 140753058463756) (lf 2089183) (lf 2089183)) (lf 140204578889919)) (node (node (lf 10846928731713944436742) (lf 17046683672) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 9371954907919625748556) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 1062963872007028816) (lf 7047274567) (lf 7047274567)) (lf 3260715))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 129754989961380) (lf 9371846796239801221150) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436465225) (lf 765699906710355976) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 9002866893062316474424) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080497671) (lf 11543273516) (lf 2080497671) (lf 2080497671)) (node (lf 66524279021593) (lf 900814491527741484) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728663) (lf 93469226123276) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 1153055660864077932) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12684845205) (lf 113260637388878) (lf 12684845205) (lf 12684845205)) (node (lf 1153027620231151800) (lf 900819989085880374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397715736690848) (lf 7674701296663068655630) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 141303352131776)) (node (node (lf 2751782949) (lf 1144019866924613656) (lf 2751782949) (lf 2751782949)) (node (lf 128107668971721) (lf 950352988990685192) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642343) (lf 6567806592340562624548) (lf 66528037642343) (lf 66528037642343)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 368681) (lf 109962437656616) (lf 368681) (lf 368681)) (node (lf 132505178595533) (lf 8560027915313891016712) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718443) (lf 1153055657374416952) (lf 17114718443) (lf 17114718443))) (node (node (lf 663565) (lf 12885450816) (lf 663565) (lf 663565)) (node (lf 1414164371881672730) (lf 105565330604086) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 8120901657) (lf 1062939679260966924) (lf 8120901657) (lf 8120901657)) (lf 17114783927)) (node (node (lf 8191075032088930599054) (lf 927828389891653656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 8855337980866691924032) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 936838893184614436) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 128104447402149) (lf 1144027563506122776) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 1004393987374891044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 8707718976887310499876) (lf 132506789388489) (lf 132506789388489)) (lf 3424585))) (node (node (node (lf 13355835527) (lf 107213926793240) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 7600959370658021179432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 8707691939896383438856) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 8781713131959281877052) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 116558232961156) (lf 16107462768) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 139650862661696) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 882808885621522444) (lf 2056395) (lf 2056395)) (lf 208914994790492)) (node (node (lf 1400995) (lf 918828887084204056) (lf 1400995) (lf 1400995)) (node (lf 6912860231) (lf 7600977402648716738632) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 1062950677867495480) (lf 7315693605) (lf 7315693605)) (lf 3473695)) (node (node (lf 11611234443) (lf 6715389548831227346974) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 140751649783858) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 7010609518202224869418) (lf 16846266603) (lf 16846266603)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 7822239229252087496734) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 936823494652559368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823949) (lf 1153052358436831282) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885787659) (lf 900827138461597726) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 11543707692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974931) (lf 1153052355618258952) (lf 974931) (lf 974931)) (node (lf 16577880243) (lf 8781713142954398154832) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988168) (lf 1144021520621748288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047702584) (lf 131955623329876) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 140753863868428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099733975230)) (node (node (lf 12282306727) (lf 927841584031383576) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485861384) (lf 9371900865823608832078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798631) (lf 1062977066146562152) (lf 7986798631) (lf 7986798631)) (lf 3326257))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 12819193999) (lf 9371873817837565493278) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 855771899257929736) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573198) (lf 8560226100085774745656) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10671480967) (lf 1008900880973979692) (lf 10671480967) (lf 10671480967)) (node (lf 105565532897448) (lf 9371864818334892130348) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023575) (lf 107762877497356) (lf 2023575) (lf 2023575)) (lf 16443539668)) (node (node (lf 12617777306) (lf 1080980471888609364) (lf 12617777306) (lf 12617777306)) (node (lf 565315) (lf 918834387595395126) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8560226076996030562318) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 3825541159) (lf 1080973869248479256) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 1004417075240370184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 8707628904894762926116) (lf 66527500738633) (lf 66527500738633)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 925737) (lf 123156577386536) (lf 925737) (lf 925737)) (node (lf 123709085556937) (lf 8560036922513145774088) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 8707746011679214305340) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 13690830883) (lf 1812111379) (lf 1812111379)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 846770192460890124) (lf 761931) (lf 761931)) (lf 66528306077785)) (node (node (lf 8191210140077751713934) (lf 86869471903768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 801734202898137130) (lf 1925283) (lf 1925283)) (lf 3178773)) (node (node (lf 101716168319113) (lf 1144030862041055256) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 950352991003951142) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 1153049058962374692) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244363))) (node (node (node (lf 1122313) (lf 1597464) (lf 1122313) (lf 1122313)) (node (lf 93696104703966975552176150) (lf 8855355982071061905448) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 7674692286165279014920) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 1153055657642852412) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080563219) (lf 983107) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 123158724870216) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1098981670956531724) (lf 6510321749) (lf 6510321749)) (lf 1711431637323710524)) (node (node (lf 10773348923201055662114) (lf 1080958476085461016) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13490512007) (lf 8855365006862502707272) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 936852087324147772) (lf 15906709733) (lf 15906709733)) (lf 3195173)) (node (node (lf 3020251173) (lf 7822194193255813709854) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 140750105600060) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 8707718980185845383210) (lf 16040943819) (lf 16040943819)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 7379562407478526738462) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 6789041405042750504968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 8560136028093227171896) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624270987) (lf 1080971123556745246) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558569) (lf 7822239236948668891180) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 846754799297871884) (lf 581655) (lf 581655)) (node (lf 8121131123) (lf 1153055658985029712) (lf 8121131123) (lf 8121131123))) (node (node (lf 2080595979) (lf 1080973874818842696) (lf 2080595979) (lf 2080595979)) (node (lf 106115691389089) (lf 15033368672) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345441489) (lf 1153011674090078222) (lf 141302345441489) (lf 141302345441489)) (lf 141304358904033)) (node (node (lf 127005875314855) (lf 1144014369366392856) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 1080977168320561230) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1099008062188847212) (lf 15638257863) (lf 15638257863)) (lf 3277107))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 16040583335) (lf 9371954882630858309662) (lf 16040583335) (lf 16040583335)) (node (lf 6510223437) (lf 1062937482117349384) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090831) (lf 1153035866164822072) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1006739465) (lf 1144008874291871788) (lf 1006739465) (lf 1006739465)) (node (lf 105565532897448) (lf 8265096202707324796972) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973385289) (lf 130852622024716) (lf 5973385289) (lf 5973385289)) (lf 8121147495)) (node (node (lf 10551960965571011592206) (lf 131954482544752) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 8265096208204882935862) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8781695092272004923406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 3825541157) (lf 1008918473160097816) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769480) (lf 122606285078542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 7010591500505180471332) (lf 66527500509225) (lf 66527500509225)) (lf 3227973))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (node (lf 11289920813158002606098) (lf 7084369471799921393704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8855446076609906966728) (lf 7674611221371986198536) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 8707800054874742849596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 139650191573046) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 140748897206284) (lf 614427) (lf 614427)) (lf 13872496543863466033208)) (node (node (lf 15101075617) (lf 864783491727163416) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167502018) (lf 7822347334334842257472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1062942981286101034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408153)) (node (node (lf 828755251310133384) (lf 131949449314328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710789) (lf 950362886877184042) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110232232) (lf 8707709970787567370278) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490125))) (node (node (node (lf 4899282953) (lf 112163272884248) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957911) (lf 8265096200508301541416) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 7674701293364533772296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314385) (lf 1153049060707205182) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159251) (lf 878307492667850806) (lf 12282159251) (lf 12282159251)) (node (lf 12953575583) (lf 113263388508236) (lf 12953575583) (lf 12953575583)) (node (lf 761941) (lf 140750239547404) (lf 761941) (lf 761941)) (lf 1720444884563509310)) (node (node (lf 95119098552453) (lf 12885426200) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 936853186835775550) (lf 16443613413) (lf 16443613413)) (lf 3326245)) (node (node (lf 33538124898341) (lf 9371720695450234617886) (lf 33538124898341) (lf 33538124898341)) (node (lf 129756332400842) (lf 140750642372676) (lf 129756332400842) (lf 129756332400842)) (node (lf 1941613) (lf 9003074050948594499626) (lf 1941613) (lf 1941613)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 103365704237220) (lf 8855301933377975222302) (lf 103365704237220) (lf 103365704237220)) (node (lf 62127843434573) (lf 1152999579059339272) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994217999302828) (lf 7674701319752812838968) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5167751181) (lf 900827139132686376) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136281) (lf 7527172396562072010796) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 846758097832804364) (lf 2023641) (lf 2023641)) (node (lf 8121131093) (lf 9003083092232709718120) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269899) (lf 1080976073842098252) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 17046683768) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909264) (lf 7674674275065304383502) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304291786976)) (node (node (lf 15503515783) (lf 954868679756480536) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 1144037459111116896) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927)) (lf 3178809))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 130854635782310) (lf 94569274638376) (lf 130854635782310) (lf 130854635782310)) (node (lf 7583965257) (lf 6125057697579801018376) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 8781713129760258621496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435940873) (lf 12214362166) (lf 5435940873) (lf 5435940873)) (node (lf 4228358171) (lf 1008900882584829996) (lf 4228358171) (lf 4228358171)) (node (lf 8120967257) (lf 828752495148040204) (lf 8120967257) (lf 8120967257)) (lf 8523800631)) (node (node (lf 86441664369572064459407374) (lf 10603446296) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 42336097181701) (lf 1144014369366933558) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876163) (lf 8707709960891962720276) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 7046897705) (lf 954876376337989656) (lf 7046897705) (lf 7046897705)) (node (lf 7181279307) (lf 116009886548010) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 7674692301558441803812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177395601554) (lf 8265006128515753967656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670280) (lf 7010591485112017682440) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584194665) (lf 8707908141265799938108) (lf 7584194665) (lf 7584194665))) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362592287) (lf 116561118134336) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 936849882931986444) (lf 1826971) (lf 1826971)) (lf 17114816755)) (node (node (lf 352291) (lf 92367030124568) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 954868682172563520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 140749435043890) (lf 7047258181) (lf 7047258181)) (lf 3522841)) (node (node (lf 1044936279962468488) (lf 7084306415907579953182) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162573) (lf 1044951123436044330) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 1153035864956862502) (lf 7315742795) (lf 7315742795)) (lf 3457359))) (node (node (node (lf 92368171745412) (lf 13087211544) (lf 92368171745412) (lf 92368171745412)) (node (lf 135802505339063) (lf 100067101294636) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070630109380) (lf 8707800026287440527368) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153054011731804368) (lf 1153035866970128452) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 819742003734659206) (lf 1144021519950659638) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 13691191372) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 1044949469739221004) (lf 1040479) (lf 1040479)) (lf 141304358985967)) (node (node (lf 8412490009117514285188) (lf 14227767320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 8265069198701746569292) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1098982773421408318) (lf 16443547813) (lf 16443547813)) (lf 3326247)) (node (node (lf 59927477723179) (lf 112160789856286) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465414) (lf 140752455336016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 1153024870645727282) (lf 7584194637) (lf 7584194637)) (lf 3473761))))) (node (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (node (lf 4094009357) (lf 10604183582) (lf 4094009357) (lf 4094009357)) (node (lf 131405666967695) (lf 828737101985054728) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 1153035865762168882) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 109962438189188) (lf 10940039198) (lf 109962438189188) (lf 109962438189188)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 9003056017858387312648) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 8781695128555888640080) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573011789929414664) (lf 1008913531800387648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592317) (lf 13825409102) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 1099008059235991564) (lf 1826975) (lf 1826975)) (lf 140204578824383)) (node (node (lf 10847144912192706764834) (lf 864791188308672536) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754491495030974873608) (lf 9372026965513663807564) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 1071971071261786192) (lf 7047274535) (lf 7047274535)) (lf 3326251))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 12819194023) (lf 8265060166213724373022) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192783) (lf 801728703729385480) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324303) (lf 1153025970560024632) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5301854223) (lf 878301994438541356) (lf 5301854223) (lf 5301854223)) (node (lf 11511056563710617518104) (lf 7600977387255553949740) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023647) (lf 101165807632396) (lf 2023647) (lf 2023647)) (node (lf 16443654372) (lf 1153055660998295662) (lf 16443654372) (lf 16443654372))) (node (node (lf 12684894357) (lf 113257751363651) (lf 12684894357) (lf 12684894357)) (node (lf 1153027620231151776) (lf 9371846809433940754486) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 1153025967741452302) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 31338833174565) (lf 918844280247222296) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013001) (lf 936823494854443016) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500755017) (lf 6789167521225479897124) (lf 66527500755017) (lf 66527500755017)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 532525) (lf 112161460944936) (lf 532525) (lf 532525)) (node (lf 123709085573321) (lf 1153011673687425032) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 7674701321951836094524) (lf 16040943823) (lf 16040943823))) (node (node (lf 663561) (lf 13087801408) (lf 663561) (lf 663561)) (node (lf 1414163271698956314) (lf 109963377180726) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 15101272277) (lf 140748494503948) (lf 15101272277) (lf 15101272277)) (lf 16577781943)) (node (node (lf 8191210140627843104918) (lf 954849988058529816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 900825486644019264) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 140748495519780) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 101716168335497) (lf 1008922871206674456) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893214411) (lf 950352990869733412) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388457) (lf 1153029267752779812) (lf 132506789388457) (lf 132506789388457)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 286744) (lf 11208417415) (lf 11208417415)) (node (lf 34638441930791) (lf 8265042157312772997160) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 8781478916191355863048) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 9003074060844199149628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 112163608428616) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 936852081955274764) (lf 1663131) (lf 1663131)) (lf 208914994790460)) (node (node (lf 1466531) (lf 927836086473162776) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 8265060189303468556360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1098979474886524984) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 15772000427) (lf 7379472335485979164702) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 1044957721445335096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 7674692304856976687146) (lf 15906726091) (lf 15906726091)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 8264961087021922041886) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 1098953083653816328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823917) (lf 1153055656971763762) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 918841536971112478) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651826838) (lf 139649520484396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679959) (lf 1153055654153191432) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 9003074071839315427408) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560971784) (lf 918844288233209928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691421881) (lf 14228062292) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457348696) (lf 855771899660582926) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099197104318)) (node (node (lf 11342766215) (lf 954863182198259736) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614661) (lf 8855446074954330406990) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1071984265401319528) (lf 6912794663) (lf 6912794663)) (lf 3162419))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 16040583339) (lf 9371900839435329765406) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418185) (lf 882793497022201864) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541540430) (lf 8707800052675719594040) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13892706439) (lf 1080971124496269356) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897448) (lf 8265069181109560524844) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798002143725928598) (lf 114359947362316) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2023543)) (node (node (lf 12617728148) (lf 116561319755860) (lf 12617728148) (lf 12617728148)) (node (lf 581699) (lf 9371864823832450269238) (lf 581699) (lf 581699)) (node (lf 843843) (lf 8707800029585975410702) (lf 843843) (lf 843843)) (lf 3227907)) (node (node (lf 2751782921) (lf 109959216431128) (lf 2751782921) (lf 2751782921)) (node (lf 7969930299079227113608) (lf 116009885581324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 9002776810074652622884) (lf 66528037642313) (lf 66528037642313)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 925761) (lf 131952670539816) (lf 925761) (lf 925761)) (node (lf 132505178579145) (lf 1153012773199069192) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 9002893916859104002108) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 532541) (lf 123157516910646) (lf 532541) (lf 532541)) (node (lf 761883) (lf 855777391849848844) (lf 761883) (lf 761883)) (lf 66528306077753)) (node (node (lf 12953329823) (lf 1144001175226662936) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 8855355995265201438784) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 846770199171924010) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 128105521160357) (lf 1080987063388209176) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893197963) (lf 1044957720237375526) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 9003074047650059616292) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342667))) (node (node (node (lf 1677795335) (lf 107214597963800) (lf 1677795335) (lf 1677795335)) (node (lf 93696104730989123407757334) (lf 918826691014000680) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 8560136001704948105224) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 8560226103384309628990) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080563207) (lf 1597560) (lf 2080563207) (lf 2080563207)) (node (lf 12953575607) (lf 131954818023496) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 140750105313292) (lf 6510321741) (lf 6510321741)) (lf 1711431637323710524)) (node (node (lf 88255274378863047984037892) (lf 94566053412888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 927851482454802504) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 1062952876890751036) (lf 16443580645) (lf 16443580645)) (lf 3227941)) (node (node (lf 4094009387) (lf 8264916051025648255006) (lf 4094009387) (lf 4094009387)) (node (lf 130306155323589) (lf 140752455172156) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1153025969620500522) (lf 16040943787) (lf 16040943787)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 7527136360068471586846) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 6936615357632695353352) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 8707709980683172020280) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476885643) (lf 107212987891742) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558553) (lf 8264961094718503436332) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 855761998686830604) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 8781713156148537688168) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 253979) (lf 109964249989192) (lf 253979) (lf 253979)) (node (lf 141300197744825) (lf 139653010145376) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709622460577) (lf 1153012773601722382) (lf 123709622460577) (lf 123709622460577)) (lf 141304358904001)) (node (node (lf 127004935774343) (lf 900825483422728216) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614601) (lf 1144027563506466894) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 140753327358060) (lf 15638257831) (lf 15638257831)) (lf 3326259))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 16040386703) (lf 1080950780041494558) (lf 16040386703) (lf 16040386703)) (node (lf 7583965261) (lf 1071944681372106760) (lf 7583965261) (lf 7583965261)) (node (lf 16175194347) (lf 8707908139066776682552) (lf 16175194347) (lf 16175194347))) (node (node (lf 122893) (lf 1144021519279570988) (lf 122893) (lf 122893)) (node (lf 12886417576) (lf 954857687056285740) (lf 12886417576) (lf 12886417576)) (node (lf 8120901717) (lf 134151156957196) (lf 8120901717) (lf 8120901717)) (lf 8121147447)) (node (node (lf 10551960982613777399830) (lf 1144046259834699888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 9371900852629469298742) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 9003056021156922195982) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 2751766537) (lf 1080976068271767576) (lf 2751766537) (lf 2751766537)) (node (lf 8560262142083443753096) (lf 950352989393338382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 7674674287159932289060) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 133602945163411) (lf 7600878305864728363048) (lf 133602945163411) (lf 133602945163411)) (node (lf 1008921229322191048) (lf 7674647250169005228040) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584211053) (lf 8781587031169715273788) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013756563) (lf 14227767331) (lf 12013756563) (lf 12013756563)) (node (lf 12886450348) (lf 109964048269376) (lf 12886450348) (lf 12886450348)) (node (lf 12765570287955020955674) (lf 140749434142732) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 113643491687329514818043960)) (node (node (lf 123158188531870) (lf 900812289282998296) (lf 123158188531870) (lf 123158188531870)) (node (lf 7822338331541218279556) (lf 8265069192104676802624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 140748898172970) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 1044936279962468516) (lf 1144046255204073496) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 42336231399437) (lf 950363986388828202) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 9002857875967457067046) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359055))) (node (node (node (lf 40134926082057) (lf 116561319460888) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669491) (lf 9371900844932887904296) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 1153025967338799112) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 1153051259730493502) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546503) (lf 918834384642424867) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 116561923440716) (lf 17114341567) (lf 17114341567)) (node (lf 761933) (lf 936856480001851404) (lf 761933) (lf 761933)) (lf 1720444884026638398)) (node (node (lf 125905692598437) (lf 13422362648) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 9371954905720602493000) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1044939577892864062) (lf 15906676933) (lf 15906676933)) (lf 3162407)) (node (node (lf 24741897609229) (lf 100066161770526) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131049668) (lf 140751649931332) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584194667) (lf 1153055656434892842) (lf 7584194667) (lf 7584194667)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 129753983303844) (lf 864777997927317534) (lf 129753983303844) (lf 129753983303844)) (node (lf 5436465229) (lf 7674512142180183867400) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 8560145035292481929272) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 1080971124227833896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737953443865) (lf 7822320301741961707564) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 1062930883167813644) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 1153052362060709992) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671579275) (lf 112163273244748) (lf 10671579275) (lf 10671579275)) (node (lf 141300197728417) (lf 7527136373262611120182) (lf 141300197728417) (lf 141300197728417)) (node (lf 1013431976446263456) (lf 7674692289463813898254) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 141304291786944)) (node (node (lf 127005875298439) (lf 1008911876090232856) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 1144046255204139120) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 7674593222366639472676) (lf 15503777959) (lf 15503777959)) (lf 3211577))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 130853293572238) (lf 774711502937882664) (lf 130853293572238) (lf 130853293572238)) (node (lf 7584096337) (lf 6789140484234552836104) (lf 7584096337) (lf 7584096337)) (node (lf 17114734831) (lf 9003074058645175894072) (lf 17114734831) (lf 17114734831))) (node (node (lf 663567) (lf 13087719478) (lf 663567) (lf 663567)) (node (lf 4094058539) (lf 1080958476622889004) (lf 4094058539) (lf 4094058539)) (node (lf 6510288921) (lf 846766893925957644) (lf 6510288921) (lf 6510288921)) (lf 17114783987)) (node (node (lf 88521357582479) (lf 819741997224149016) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926090784102505085681668) (lf 7527172407557188288576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1153051256911921172) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 7046766601) (lf 1008919572671741976) (lf 7046766601) (lf 7046766601)) (node (lf 5167996939) (lf 122606956314666) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 8707709969688055742500) (lf 132506789404873) (lf 132506789404873)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 107212987154456) (lf 13355786375) (lf 13355786375)) (node (lf 133052920774802) (lf 864783495485456424) (lf 133052920774802) (lf 133052920774802)) (node (lf 1080987069898653896) (lf 7231952413996934955016) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584194641) (lf 8781695117560772362300) (lf 7584194641) (lf 7584194641))) (node (node (lf 1243039678052057092) (lf 15033172003) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523358271) (lf 123158187999296) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 1062950674377408524) (lf 1728715) (lf 1728715)) (lf 17114816747)) (node (node (lf 417827) (lf 11543085080) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1080969471739166784) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 846777895753318456) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 1044936279962452104) (lf 8264898036627138740254) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 1062965521945559082) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 8707664936990316838954) (lf 7315742763) (lf 7315742763)) (lf 3539279))) (node (node (node (lf 109960357789828) (lf 139651063988248) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 105564659515436) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 8781587002582412951560) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153054011597586640) (lf 1153049061109858372) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 31337759301653) (lf 900827140743299136) (lf 31337759301653) (lf 31337759301653)) (node (lf 140200551833759) (lf 139651667968076) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 1062963868517138444) (lf 778271) (lf 778271)) (lf 141304358985919)) (node (node (lf 1026913085091496068) (lf 15033171992) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 8855365009061525962828) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 140750240350270) (lf 15369543845) (lf 15369543845)) (lf 3162411)) (node (node (lf 59926403964941) (lf 113260301500446) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 140753326932051) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194605) (lf 8707718984583891894322) (lf 7584194605) (lf 7584194605)) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3228003) (lf 548871) (lf 548871)) (node (lf 7315365933) (lf 139648580960286) (lf 7315365933) (lf 7315365933)) (node (lf 113813078204559) (lf 846751500762972168) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 1153049059901898802) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 13087522846) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 1153049057083326472) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 9003056057440805912656) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 1080971125838446656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592313) (lf 139651802185806) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 140753326931980) (lf 1843297) (lf 1843297)) (lf 140204310388927)) (node (node (lf 10847144904496058220550) (lf 900819985864507416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527523827993837576) (lf 1144026463994839116) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927751) (lf 1098992669026058320) (lf 7449927751) (lf 7449927751)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 11476983951) (lf 918821193455861790) (lf 11476983951) (lf 11476983951)) (node (lf 6510223439) (lf 828750301493657608) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573222) (lf 8707746009480191049784) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671480971) (lf 918841537910636588) (lf 10671480971) (lf 10671480971)) (node (lf 11511308769138242404392) (lf 8855355984270085161004) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023623) (lf 103364830920716) (lf 2023623) (lf 2023623)) (lf 16443654356)) (node (node (lf 10738679956) (lf 113262784872526) (lf 10738679956) (lf 10738679956)) (node (lf 1153027620231119008) (lf 8265060179407863906358) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 7674728318260832927758) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 22542605918217) (lf 954873077803057176) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 950373879711924232) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 6936741473815424745508) (lf 66528037642341) (lf 66528037642341)) (lf 3440961))) (node (node (node (lf 882795696851320965) (lf 3391869) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 925741) (lf 113260972589096) (lf 925741) (lf 925741)) (node (lf 132505178595529) (lf 6789149491433807593480) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 8707718990081450033212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023080049508360) (lf 13423108168) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1414164371210584090) (lf 112162400469046) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 14564368585) (lf 140748628738060) (lf 14564368585) (lf 14564368585)) (lf 1144050111280365750)) (node (node (lf 8191210140627843104910) (lf 1008893184392282136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 9371846814931498893376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 936839992696242214) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 128105521160359) (lf 1080980466318344216) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772262603) (lf 1004403882979688484) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 8560226089090658467876) (lf 128108474212521) (lf 128108474212521)) (lf 3490121))) (node (node (node (lf 13356032135) (lf 1335320) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 900812292504485928) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990867) (lf 9002839845076273135624) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 1153051259596275772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080579607) (lf 983075) (lf 2080579607) (lf 2080579607)) (node (lf 8523341879) (lf 113263120072776) (lf 8523341879) (lf 8523341879)) (node (lf 2056347) (lf 1044938474622779404) (lf 2056347) (lf 2056347)) (lf 208914994659388)) (node (node (lf 1351717) (lf 954857684640038936) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 8855355999663247949896) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 140749837697080) (lf 7852564517) (lf 7852564517)) (lf 3522847)) (node (node (lf 1053936882281627786) (lf 7527046288075924013086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082885) (lf 140750105501756) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 8707709972986590625834) (lf 15906726059) (lf 15906726059)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 819742001653530654) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 140746615259144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057627309) (lf 7010609525898806263864) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403045515) (lf 954870333990141982) (lf 10403045515) (lf 10403045515)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778263) (lf 87970459795468) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 1153051260938453072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 139652204838996) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348688) (lf 936836692953399310) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881518900173848766)) (node (node (lf 15503532199) (lf 1008906378532012056) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 1008919574282502222) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 140753058922600) (lf 16040927463) (lf 16040927463)) (lf 3195187))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 16040419471) (lf 8855446048566051340318) (lf 16040419471) (lf 16040419471)) (node (lf 5436448841) (lf 936836692550746120) (lf 5436448841) (lf 5436448841)) (node (lf 13503584176538450182222) (lf 8781587028970692018232) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13892837519) (lf 107213927415852) (lf 13892837519) (lf 13892837519)) (node (lf 12886417590) (lf 8855364991469339918380) (lf 12886417590) (lf 12886417590)) (node (lf 1777753) (lf 127554087092236) (lf 1777753) (lf 1777753)) (lf 8121147507)) (node (node (lf 12617777300) (lf 1080987068958376032) (lf 12617777300) (lf 12617777300)) (node (lf 614467) (lf 927841586850152502) (lf 614467) (lf 614467)) (node (lf 942187) (lf 9002947934765865107470) (lf 942187) (lf 942187)) (lf 3252619)) (node (node (lf 7046766631) (lf 1144024264971190296) (lf 7046766631) (lf 7046766631)) (node (lf 8560226109437932765320) (lf 116011093688332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1153014974101405732) (lf 66528037642281) (lf 66528037642281)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 1369155863667114024) (lf 11275272232) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 132506252353741) (lf 6789167505832317108232) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 1153029269363392572) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 13825064995) (lf 10134659219) (lf 10134659219)) (node (lf 499757) (lf 131953610063926) (lf 499757) (lf 499757)) (node (lf 680011) (lf 936842186350477324) (lf 680011) (lf 680011)) (lf 13872496543863466164312)) (node (node (lf 15100813471) (lf 11274616856) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 918839885153534016) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 855777398426681386) (lf 1990819) (lf 1990819)) (lf 3326229)) (node (node (lf 128104447385737) (lf 123153356161048) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 950357389318963242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 7674674288259443916838) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375437))) (node (node (node (lf 2751668233) (lf 107215269134360) (lf 2751668233) (lf 2751668233)) (node (lf 105015777091763) (lf 927833890268758056) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 8707709954294892953608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 9002947961154144174142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691241495) (lf 17046986878) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372703) (lf 13422755912) (lf 106115691372703) (lf 106115691372703)) (node (lf 794717) (lf 936853181466918924) (lf 794717) (lf 794717)) (lf 2089087)) (node (node (lf 10773348921001831055364) (lf 1144008871808172056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 8265096218100487585864) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 140750106132540) (lf 15638241477) (lf 15638241477)) (lf 3260709)) (node (node (lf 3020251149) (lf 8855211861385427648542) (lf 3020251149) (lf 3020251149)) (node (lf 1062963875027697860) (lf 140751649882174) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846250155) (lf 1153029268155433002) (lf 16846250155) (lf 16846250155)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 130304812884139) (lf 7600923336363444011038) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523156041) (lf 7010402333927667777544) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218401956012) (lf 9002857885863061717048) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13624500363) (lf 1144021518340046878) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 8855256905078282829868) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038938879508502) (lf 936826793187459084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679253) (lf 9003074085033454960744) (lf 7852679253) (lf 7852679253))) (node (node (lf 1302683) (lf 1144024269602144328) (lf 1302683) (lf 1302683)) (node (lf 141300197744801) (lf 16107110512) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345441441) (lf 1153019370671587342) (lf 141302345441441) (lf 141302345441441)) (lf 141304358772929)) (node (node (lf 12282290311) (lf 918839882200645656) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147913) (lf 1008922872817385556) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1099009161700474990) (lf 16577847527) (lf 16577847527)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 16040583311) (lf 9372026940224896368670) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192777) (lf 1098966279136378888) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 9003056044246666379320) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435940877) (lf 12214255651) (lf 5435940877) (lf 5435940877)) (node (lf 4228358195) (lf 9371900847131911159852) (lf 4228358195) (lf 4228358195)) (node (lf 5973385241) (lf 17181179916) (lf 5973385241) (lf 5973385241)) (lf 8523800691)) (node (node (lf 10551960982613777399822) (lf 139651063988344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 1008906380142968886) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1153052356020912142) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 7046766629) (lf 112158239719448) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 140751649488910) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 8560118002699601379364) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 100067571941522) (lf 819747499211669544) (lf 100067571941522) (lf 100067571941522)) (node (lf 1080978823360118984) (lf 1153019370268934152) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7584211049) (lf 9002947960054632546364) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 846777889042399244) (lf 1827019) (lf 1827019)) (lf 13872496543862660726840)) (node (node (lf 303139) (lf 927833887449874456) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 8855365002464456196160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 846774597218435122) (lf 7315726437) (lf 7315726437)) (lf 3473689)) (node (node (lf 1044928033423917192) (lf 139646433427480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 950367284923760682) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1153024869840420902) (lf 1925227) (lf 1925227)) (lf 3408207))) (node (node (node (lf 110512261111943) (lf 123158389325848) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015777091751) (lf 8855446054063609479208) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 7674728314962298044424) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 1153052359242137662) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282224791) (lf 918834384642531382) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 123158993305676) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 1062957271447273484) (lf 794719) (lf 794719)) (lf 14093884494345342271550)) (node (node (lf 774711505958748292) (lf 13690830872) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729259987013) (lf 1080973869785677896) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1062953976402378814) (lf 15906676901) (lf 15906676901)) (lf 3211559)) (node (node (lf 59926403964965) (lf 105563719991326) (lf 59926403964965) (lf 59926403964965)) (node (lf 129756332400836) (lf 1098994321514725456) (lf 129756332400836) (lf 129756332400836)) (node (lf 7315742797) (lf 9002839868166017318962) (lf 7315742797) (lf 7315742797)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 129754989961386) (lf 9371810767442782191646) (lf 129754989961386) (lf 129754989961386)) (node (lf 53331750412361) (lf 738678308946083848) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 8707718987882426777656) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171471) (lf 107213658980392) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 8265042159511796252716) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728711) (lf 90170691190796) (lf 1728711) (lf 1728711)) (node (lf 7852564565) (lf 1153055660595642472) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797013) (lf 1144026468625399884) (lf 10805797013) (lf 10805797013)) (node (lf 141300197695649) (lf 864791192066850870) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564909216) (lf 8707709957593427836942) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141304291655872)) (node (node (lf 8486322021408760414342) (lf 1080969471201902616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 116009215262728) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 130854635782286) (lf 100066832859176) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858317001) (lf 6936714436824497684488) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 1153051259327840312) (lf 16175194319) (lf 16175194319))) (node (node (lf 106505) (lf 12885426211) (lf 106505) (lf 106505)) (node (lf 4228276267) (lf 9372026947921477763116) (lf 4228276267) (lf 4228276267)) (node (lf 8120901705) (lf 855774093314916364) (lf 8120901705) (lf 8120901705)) (lf 16577880247)) (node (node (lf 105014166282391) (lf 864777994168942616) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681079912863791333380) (lf 7600959383852160712768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 846766900637040676) (lf 1925351) (lf 1925351)) (lf 3383707)) (node (node (lf 101716168335525) (lf 1080977167783411736) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181295691) (lf 122608164274236) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404841) (lf 9002857874867945439268) (lf 132506789404841) (lf 132506789404841)) (lf 3375433))) (node (node (node (lf 10134610055) (lf 107213658325016) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 9371810772940340330536) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 7674674271766769500168) (lf 696403) (lf 696403)) (node (lf 7584161873) (lf 9003056046445689634876) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295408787) (lf 15033720928) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 131954281152576) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 1098979471933243404) (lf 2056403) (lf 2056403)) (lf 139654823035114)) (node (node (lf 1351843) (lf 819749693805658136) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 9372026958916594040896) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 855785095008075832) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 1400875) (lf 9371702681051725103134) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1071972721200316458) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 1153019372550635562) (lf 7449960491) (lf 7449960491)) (lf 3375445))) (node (node (node (lf 900812293645844612) (lf 774706000279396382) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802102669479) (lf 109962706092076) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070630109332) (lf 9002947931467330224136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1990771) (lf 1153052359644790852) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301641) (lf 918841539252813888) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325151) (lf 116562057658446) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1098992666072973324) (lf 1843423) (lf 1843423)) (lf 141304358953151)) (node (node (lf 1026915284114751620) (lf 16107044888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 8855446073854818779212) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 140750643003460) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 4094009381) (lf 116558836432926) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465358) (lf 140753863868499) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 1153025970157371442) (lf 62129722466349) (lf 62129722466349)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p32249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1774635821918f53e167c48f8518d605e4043801f1e723124629815b0342057c6058f0b030a097c12b4f0b9e72314c0ad8f490eee1cac3bf81e10572177c6398c7d046e3c2a7c4cf8518d63ce46248c530b1231f460580b5183208dc7c3c2b918e53e160bc8087003e3ce46248c5302b63d240d08ba9174a086463d85dd03c21df43bf87270e561e6c3bb8f8504be1e4c0c2818318be16242c6858b00a2014c63e8c19015208dc6398307054e0a942618c81185e125c18e87eb15b21cdc3ec84009f0b057c12b4f838bbe31f27bfcc2f063a32027becf83185d3d6e392800a9e733dfc79c85711e1a08bc1158c731eb6193c75985e70c293d6e0bc8f39038631247ad8c5f1e9206841838f7c9e733dfc7ad8c5f1e9205e463c81db044a062c6398a7b04c2315479c8c7f0d9a2a2a7c1c31719013e066058c7b066231dc1fb83dd11993dfe7ad8c5f042631ac18482151e9205e40d08f0d045e089c1158eb3189231cc7bec24f1e7e3d727b1cf5d00a231cc7b181869eb73df47ad47298e52002a7adc179039a31e463e86571e92057c7ad8a890cee15dc2f3817f001e079a7adc179039a31f4109821518d631ec33b8c0b1eb605e40e68c790cae0b340bc815f15be0aa437082590d0e31fa7bec22f1e193dee2bb86149ef305046174f7382b206140c3826900a231cc1158c189ec716247b94f5d82b209940c281830b12014463e822f18313d3632b85b69e933d7460581e902be07bc62985e71e92079a754c15f1d513d1e1f584e882f3057c7a681e902f23d1c7a64f5d98f608246054f4d9e9a31fc7ae8c6b0dc231ec2bb8f5d18d63d3463f86e118f6057c0bc821518a60ae46398f631eef0af462a478d90821e327b1cf631902317c18a826f05593dd6085873d8e7a1d6a7b9c22d18f93dc627183f29ed31e44419878082fb057c2b8817c9ec73d8c7a68c7f19023dcc63c866d174e3d3463f8f71008230740228c7708da3dcc63c8f630aee3dd40d58f6918913dd60208045090229227b9c1bb0d9a293a7b8cf631edf15dc7b6c15f02f93dae1188c189ed316542e64f6780c612b27b2c33106b5019e03384ac9ec73d746358f4d18fe3d863708c7a9ebf08cc6394f5d9e9a31fc7a78c770aca3d742b8857718f231ec32d8c0b07ee0f74540821318a63d662ee815b1eb13d767a68c7f1e9e31dc2b2832b02be05e40be8213043200ac0208c53181631ec60e815b011617741ee846d03c20d0c3be88410f5d3d360af857b1e9a3d74635821302f13d767a68c0b0af6057c0be80111e363d6e62a82b718e608ac7854f5582be05e27a6c57b02be05e46298f5b18f617742bd8f4d02b63d3c6058c7701160f742b08f549eb7314c2bd815f043231ac15e8c551e3600440be4f5981160f747aa4f1182be3c427abc0d11e353d5630288150e4e1df40f04f5398fa207611b8c188f27314c0d081bf039a312463c8585030a1e4c0f047358e6a20727a8c8410ee93d3e0af80450afa05f27a6cc7b0c9e196c7598c790b1e17327a5c8150c091de63978778901714cc39a880a9e9307a40af800f02fe3d1e6058577041231ea204c33300c610242cc83729e8b184c7a1c5e30bca13a27a0c24f1e7f1dd442087869e7b154c014819d0aa600a43628f3b81f20a3279cc15f0af61a1c0bf801104b53cde34386a48f271ddc421877e8e631cc43c94f3587ba2a02799c15f02fd1d0679487409e1f057c7874f31866201142be83569e5f1c043904f2d866201142be83589e5705640c24f2990821df2793cc7b0aee05fa792c00504a53c8e24e828c9e433b8409647458fe61d1278fc4c708fd3c763a187b390661eca78dc68704b905de0af81769e33057c022857d02f53c5e40c8f1590661db2789c5f1012e079a788c57b0d0e0974008817e900f1cbc40385329e1f095c12c80110a7205fa786cc0b1e1702d460c461b898a147230bc6170a6e186a784c15b00a2061a783c8510eb93c0e51a80a517252dae34386a896c73c0c5b18b67083a2daa5b1c43508522d8a4a8c29f052e0a844a84f0582ca046412e4f03887610bc2118b7c9e03260477fc07115dd3bf60268585030d28f651e85b115453bee0ed81d30ae2172a77cc11b012e13a277bc83910761e9a39dc4ff0a2e145438484e308151ce641e883f0e721cec3e287590712124c0844ef5905a1f122eac6730ba7175429a85d29de713fc23184c509593bc60d781a318853bbe27f8441078a10320a1c11702853bb62808ed69dd70e741c784ac9c6b197c32e8e349dd317ac32643b5895a13a434485530dba1b1a08ec11d00510ebe1da8499075d3b9e19884790af20d6a772c15f0afa05fa2f5c5eb0bd213a2771c3cb09d217a42094ee18232046c0144edf8fee3b7642487e09db721243fb41d982be05840ec47038a0612b438184e8891f125424786f29db314041b383c5087e103276bc36708213b561b384ff088a1032769c4ff0896146a768cc271842098c6124ecf8d1a0972766c10b1d971d7442887509d9313f408a81371d8f1bcc762c7650ffe2162761c09503cd3b062b685ca9d7f23b447485529d7b130c14d86d29d7713dc25884eb0a193ae608b81449d6f2604570829515a13ad607781349d6731f432a8c7a9d6313dc21e84bd0a213abe27684f708663ab625e85089d57152c29b8ea9808205fa753c15702d9) (ReplayFast.packedGroup 6 0x15fc2eb81e70c8a31ac10b8c7b01ba00ac6208567174e2eac235846d18ee0d641ad8eeb07a231e432d86048c8b3d840158c41006a2e9c5d580dd08d611b463b8f4706b5175e0158c4102ae1df43228c528aff00ac62081e903d6079c629452f805631043ba8c4902ae14a40c281870006014460c80d1183a034c06a801f02ca096429c868d0d1614bc63d802b188200d40ab852702de1db441987430ed6210c3c485d7175615fc62985df18fa08dc63982b905ca0b9c63582af06360c643858145140d15fe0158c41006a08ac0f38c7303d2085c6058c6b060a027412783d10c9e184a297c5dd0bb2314c1178c7c8a5b00ac620815704be09c462481a303090a9600c825682f3131c256405380863b9a015cf3918a600ac63582a51f0d00ae0bc80530056070c63c81bf18be3ce4629815b1e92068410c8c7b1816177432d808b03c21df43938787049e0c1c05a8f6b18e5014e0bc802b037e317c1528c73060e014c6358f491efe29f2152c02b04623c32004c1e1001214ca133c833102105fe2f0861480a73ce46298f7702f200ac0df8c5f06123ce4629857f1f0d00ae0298c6b02fe30bc1828c7302f206847a48f3918a6312401581cd18f21614133879102b6302c04581e10efe1cac3bb8821030e3c240248c1902820a9463e86570c520fe405842a5989205e401581cd18f216140d08f3918a6056c7a482671816022c0f0877f0e561ddc7848c1900a631ac0bf8305054905fe0298c6b02f206847a48f3918a6312401581cd18f2161413387370e4e1e1c127865718fa302c05a817f1039014e7a4802b0a5a014c2978a7c8a5b05e40d08f491e72314c624802b039a31e42c282670e6e1c9c40a880d043231ec605865b0aae3d642dc860518ee0dd41e88f3080a7014c015852d04de3c3a296c02b1e723d241338c5302b605e4639823b0e7e14b43c9473f85c22a3431e862f849a2a22133cf3918a6175c2ee85df18f631f42bb82671902162e33186148a5f0c6c64042679e72314c2ef8c7d0bba31ec62481790056073463c8585034208646358c0b011605fc639823718323c2c784417f9e720ae46294053989205e401581cd18f2161479c8c5302b6068462a817f0efe1cac3bb81851e1209a460c8c7300a63154624817903423ce4629815b0056073463c858502fe1dfc3958777030a09a46398f091832061c02488210f2208dc63e86570c520fe47bc80b082ff3ce4629815b1e920afc63986451e72314c2ef858a80a708dc7c1402b9e723124629815b02f2068462f81db0ae2014c0158c5504c606143bb872b0efe1e3c0bf8f3918a6056c7a48ea9183a0334129852f0c8905fe79c8c530a5a3e22015c05318be3ce46248c5302b63d240bc81a104ce31cc13281850eee1cac3bf802b057231ac10c8c0b18f6022c2ee81e0805705e40d08c5f1892099c6398265060e3ce4629815b00a606143ba87271e921e1c127864f0eee1cac3bf87af03b615c40af88a302fe08ec01580450082163c6058c77183a3bec045837503c2149c788834108da31fa2bfcf490c5e29f2133c26718be3d242bf8f7d14f91cde0ad87750efa061c397c00303c118be1768f0e8aff0c0c18482d518d5099e0298c5f1e723124629815b1e9205e40d0857f18fa177c3978185030e3c2412f82670006012460c81e10efe1cac410862f06060c246358c2f0432050475983010dde189a317cc191e72314c63e85df05ae1e446408c2f02820c5c05889f707f23b24317472f9e72314c63e85df02b63d243bb872b0efe191629681e080a7317c624805304ca31cc2c4858b98fa15fe11b8f0c80a73ce462980530a5b022c60542a5846e31ca029c1791892162463e85291e72314c0ad8f49034207843bf872b0eee060c0288c19046e31cc6248f3918a6056c0bc81a11e9214a40f0877f0e561ddc0c1805300a201243be87270f361e1c3978c550a5a05cc2c48c7d0b1616342bf81db0ae2168462f879102be2ea45d28307049e0a9c15284c3185e125c3f487eb0e7e1cdc41387d90802320433085f3043e3e0418e802915b22b0c12a86450aa514b6624858918fa15fc29685290a4a05e40ed857118be3ce4629815b1e920684793802b008a01046058f0d18ee307404582370e5e07846398c550efa0c1c39387870f5e093c3278efb06ea0d04235846d16d631fa40ec81d18e51e467c58f250f2231547c2801f001e3ce46248c5302b605e40d0815f039a31e40bf85850a72061412f825a9f173e140078f2782f2057c0ed857102fd3c967c28087001e3ce4629815b1e92057c79247919f0a021c0078f3918a6056c7a4815f0f223c963bb872b0efe07842ee8f268f23021c3978f391892314c0ad8f4902f206840c28f0904be098c1348c1918be31cc05381cd046e31e463e86570bbe07843be877f0e4e1cac3c388211f151cbe79c8c4918a6056c7a48179034214a4295858503c231e43bf8781039a1cac3978c5f0eee1e447924f85810e3ce46248c5302b605e40d08f8518aa3e243bf87810e561cbc3bb87911f1a14ac2c28c79039a317c792c2631e4a060a7c6cf39010e3e1462a8f890efe1cac41087770efa1c9c3c38c4918a6056c7a4817903420614784825f04c609a460c8c5f18e6029c0e6823718f231f432b85df1f17189c12786ef06060c027c4cf3918a6056c7a481e1057a)) (q (ReplayFast.packedGroup 6 0x16b41c44fc7878a13a27e2c2b505193f0e31e87229f3313dc2778f988fc313cc3f04fc1820e3efe2bf86d2850f212441b4285850a12ac14347e18d62117c25a869b0fc13ef607387b69f773e1c3674ec79d8e04d27dcc45f0d3611ca7dbc2cd06153ed635882dd17551f8623987e10fce21243ff883710a6213436786f11f6719443714fb19dba20da7d7c6b110311e4e27b84bb09de1e4a78fc4631e3d3eb617a83208f4321243d0479790a21e5a321c6430f491d7627b8835107220fc428883b0ffe1d743fc8759027214447d5c0bb02153ea617a8d7c9e73314c41a47e990a21fa424b47a58d7a1b042a942df85be1e9479c4fa78d221b4a7d2c4ff08a2132428d4fa38cae1b5a3d2c75d059a1e927d0c2d905fe357a3d5c7ad0f5531e63fe82cd18f13e7e42b87db905a1f6a7cec07102153ad627e82eb1d693e6e27b86b505ce3e663798c550a193e5e2d685fb1cb53e5625f8f938b5a1b5a7c5c4ff029e3e2a177c11705dd142625c84370a113e4621c8f8f80e205aa7c6cee102553e2e07b82f91d713e2605380289f0f12441c44f85889e146a7b9c07102093ad67b98eb49f0712e421c850a9f0330740738801026a1d9e3d687668f3320ec3cc4f7f820e3df63fc8f7990761d527bbc5fb1d453dce7628c409ed7038405380ab01be00a23bac775026931e663c830a9ec70b845d4cba918913d8631d840a9ebf140c17b814509ce1c2a7acc0e905ca3d627aec50305ee3ae263ecc7d0eb93d6625e84f7022a3c2c09a4f578dba1b6c2a94f5388ce1b6c347447f88c611fa7a4c34508f53ce607788269e4f15ac30a4f2581ae041a788c46308f53c3e3ff87fc9e1b034412b4f0b9d96041a784c0e7104d3bae28182ff0c7a1c3a042c36b0959020e041800d01093b9e32186490aa53b6e31e87089d670b343734ea98c6218dc2a9479b89f61e6a63ec8510fe90bbe28282ef01ee05123cdc50d0fea21443ae884f0f352e9e27d8ba68f6f12dc22f87b698f73aec18587fd18f31ffc3d4481190221f8263bcc4118ab1fd4629c851109d312627d86bb05c21bca620c4fb0d760bac3794c1d897a14325d5c6f31753213c3d2c8510f4a0c2a5d3c4ef0dce2064423848510921fdc2864ba586ce0eca5b5c78f0dcd228e4248846904f13f416d8115026920763f088490f811f8e41d87e2903313ec37386f3108e204642488528f6f11cc08387af8fc221243a9479b826a125437947938dce14343c7cedb108d1dfe34886e68ecb1ffc3b2477d8ffa1ffc41f477586161db63ae88510f49186e27f861a82db00e40b64737898e11f2397c34508f91cae15084c302151c9e2ce859b0959175e361870a8aff20fc297c7ff0eb109a62bc84790d5506162b585cc82d705ac004cc730012315415f8c530e4e05ac639800918aa0afc629802b1882055c6248269034614bc60c822f18fa16240c2877510821da4605802b1882068c10085d68a5f00ac6208c490346002462a816b18e609a40ab805103061dd442087690e6e175a293c1e90c290d6e2a086a48463151c352416f82ae05ba0b5c16b034200ac62081b30346317c624827719020c54156416b805631040ab816b18920894119823118a631f460c81eb0a4e1e04419876d0bad05ae1ad852f18a600ac62085d702d61da460c8841046e15fa1adc52f18a600ac1ad8c408a5f002462a802b188208b463e85891ee61dd442087690e56175a004c02b1882055c0048c5f03661cdc3c7876910821dd43bf8c490e5e31cc2978c5304563d8c60c452f8e5e31cc3bf8c490e6e1e3c3b488410012317c0158c41036614bc0b58f528e5f1dfc62487370f1e1da4420877d0eea002462f802b188206cc0ab82651eba06140c18c530a521cba3bfc7370f1e1da4420877d005631040ab8c0b016a306411a822718fa314c2ef877e8f1f002462f802b188206cc2eb477f8116078239fc1651ead149e2ef878e82d701440ab8527030e1494294816b0e7e1e3a293c1570eea1ddc42088430ed21dfc0b585270f1d1e4602f84ac8e77126424d873a8f1f02340f0473f9e521da2392c7f30f6d14c67a8876882e3055c0b8452d8ae61a921adc1f518150a9617489f6838f16442a940d586d600a2064c32b08da0d02004c02b188200240d18c49034209c4158400986b609c40b280c9054a0022064c35b04e205942a0825880130d6c1388165005631040ab8bab033e071c63c855d0e7e314c0f5852d18d6096412b867f0192035406980d1183a00d40b4876910821c943be8803001231f4119823518e6052c60c808d03c214c400586450146320418d89f68c8b0b6c16c89f48013177c2c080088a5b19143b488410efa14b40468c1904623e1a39fc35b0e4f089c786452d805631040ff815703c2177c15c8f5f18f90d6e0158c4102ae0d6c42087690e6e1c9c296816c8e4f00ac620856718fe1a1c393473780563104395c20118151c9e2aa86a48c8b00ac62081ff0baf00ac620815702d200ac620852d8062302a1adcc490a5a0d6a2bfcc7d0a5f16242ef87368a5b1df43ba802b1882055c12f852d030614a42c4800300a231f460c857f03c214ba2bfc02b188207ac297c22f18a50d6e0b2825702ca00ac6208157003e004401380c901aa034c0688c1d006a14bc12c85390a8e1a34345868718fe159c0b7876d0ede20cc41188190e9a) (ReplayFast.packedGroup 6 0x310479c8ebca0db41642bf8fe0a0d700ec03e473d8e7a216a834c5410d4520761c5881d08dd1f663b087d9105d419e82c857f1d79419624990638d9a042a830c4bd0b5a0e2c1c484930922041423686cea0bf1a447f74fe185363f8282ec3392085416e1e483f0a0b303a414d810aa0af1ac47cc505586be0ff2829c5b720a31f34407504f807e0d52826c69b1f7716b47dd504b8d361a9c74950498ae61852823c33708dd20ce07c8832a08b18fc207504389d61a6c75d8edf9dbe11ba820c7f51e0e04ca81fcc550a1940f62738710a077100c274503988e23b743fb850aa06f15b41ad8ec09f930d7c7e4503581e200a2819c6b10de540c625e8510a05f12740a1502d8af20d5a815c3c508151aae1af84008d4f1aac29c86a6a0530b9476343798d6a12dc22f869b09e63af441a88370fd23b741bc846ea04f0ee41fe502589a60ff2811c4eb0d3640862858edf08e5187e30f83650fd5407e361870aa03b15bc1ab4f3b831609020c8c1911e753e6e7cd86cea0371a4424050198316076a802c7ef0e953f8e34d8ebc9f9b3f340854ee5808a3b927e6cf791ec13e6e24883809f0716b436c4f618ff214427adc1331dfb3c1c778c7f50a213b8e3e187d10b5a0e0424886d69d930ee41fd485180860d5a424c18b0509211e1f484e890873cc40ee484186ce0eaa41dc03b007e11f241cc05d095920ce0798028905f13e4802482589de211a39cc4c10e71208e08a8fcc903f04547f1481789763e6a409c5011dc520261748ec8900b111c7b047ff89ee3e0a0b6c56902d906c60d68ef0830706c477e413789fa04da0acc1590305144627b851084a70574129418782b2061a0f0c15b03c10cfe195833e86830cac1a0433d86560cf21a1c32b06850ff627c83fc88e7117c239446f88be11ba287c4f70a1d1bce27d86f2827713f409d413389fa04ca09cc4fd02711bd627d86f48de313ec378440189f210021fdc4f907f50ffe27c83fe82d3055c0b444d58ffe13523e3c7ff0f8d1cb6419872c8f9b210c3e6472990861ca23d8c8430f611dae421876a9007210c40b44979076125a3e8c83b10711a0642486808f7b21243de47cb90921f423ddc8510f951e7e428879e8f471e8c3dd47f38f4620923f8c7a310251ee63d187b886cb1fcc1b2474d90461d32299c8410a651fbe4208f5a8fdb210440f4681905e1a02299c8030a651fae40485328f9b201429944d58fe213523e5c7ed09a91ef63f784d4892f1fac24b43c38f960f0a3ddc7cd07850d963de83648e671eec1b2400b8e66002a396c72d0015405e3588fcb822a3f2a80ac585031305640c4450989ee1422809c56d0d494046077813589fa04d2807c4bd0a1713dc2854f49898e3d2237bc4fb0ded3af635a8ebc9daf111c76b4f5d829a3d72786c1651e191cde2318736828714140a14f1b82ca3c6a767c1651d9d0d4e198835286b30cc41ac468f88ce1a3a761c1631d8505ee0af817a833f05840cf452189fe148228fc4ff0a3d147627f851c8a3713fc28d448188c6120223ec46308f90f3e19a83ce86ab0cc41aa435786620d5a206c5010819148e27f852286e70ccc1b941e782c6079a207c501081d102e280840a8823140420844138a02104a388c5030e211c2628187088e1b140c386425d82ca097212dc16504b5095e0b2825684b3059412c41498a0a052275cc5051d7105162828144828f14140a3470b8a061c2a387c5030e1d1f4e26487d285df05341774f538d7a3d4a789c1631e253b4e2648ed2a01b00fc1f8500b822e402607b82f9029714140a55007886217ec74750058266134c1fe500387720f7a800c01901c53f767ee83829d5b12f427b810b1efa3ab27ffc4bd1eea3aea7fdc3c507e53dd67ba88009f0b3ce43694c1d8a821732416c0e904d901d62d980748ffb1e843af47d389fe112c28e47c5909a1d663ff87d28eab1f5442645cf89fe3e1223dc5710b9d0e1e27b8c1d0ffa1fe43ff883b107e1d547ed407588c601d426182a31ff61254248810b0eae1d6441687ff0f8a20fc1c386d9066e1a4423d4fdb89860a8c03a85b31fb5143627b850c908f12ec4234ffd850e1b9a7e6c0e71f993fee23184c3054616cc7fd86d7092620f441f882d0ffe1f143ac838702060cdc06b847c9ff7130c15180750b66042c2bf86d69ff311041f74847908e1b9a7fbc8370d9d3fd627e80e702693fce20f8fd89fe33de40854fef81ae11fa3e1c83b0f853fb67be81029fd70aac70c47c98eaa20ec3d3830a8f5b12145d5475b8eb60e0c3d687c89fb73f6c0854ed78c7e3b5a7dac4fb1f693fa636b8835109f214427d884f0de53f7e281863d1fbd3b6e2818eda9fcf1df436b4fe589f60b9c35d86f28f371e6c24384851d8d3f8e25d82e90f353f8635a86d68baf141417e85d69fbf0bfc3864fdd821a1efa76bc505015e3b5a238c45f08e13f6e24a86d6954316bc2d98aa09fb30d7c1c44fd786720e027c0c4fd1f013f5607381069fa701bc0854f6186ce3d823f3cef50ead1f563ff87e68e931eb43a4410d90a21f52081c10d090e040a7e8cf790f4d3d262318f488e5f118c3974fcf8b6612fc039835f08460e22415c82d10553f363588fca8eeb13f43ba48478da60a1e14388468edb0b6c073830b0eda209a7e5c2e91d8f13ec7634fc189863f027d8cfb10da52eae27d8baa9f93))) (q (q (ReplayFast.packedGroup 6 0x40028bbc04122eb15ec7995173822e04aa8b8c00f003e038a7dec4eb1f7945be4bd8acb1eb227fa755ceab03cd45b617489f4874712ec1d1516b81ce3c2c7fa516980863d928b3c0711d59459607780e912950e8e25a84c313890e4e1d183930959458e2c9859109594586273812aa2bf038c08c812a8e7b1cf40844b97972e272425d84c3097e26a25cbc4b1096e12cc4d449c9939212f45cb515d8af61aa28adc43f07e1213e427850aa2b303a47bfcf7f1d5d455e0748106a2ab1ac47d84f859f0a1bca8a9cf0f0a154546369877d0a15453e26187d11ef21b5c24a8106a29b029455c514b81ce283a8a4c4490a41451e2668ec6a20326045688b1b161a03a47f284b72201451618d851e9f6312d434d84f31f61448e0748fe5220321547bc8106a1ff03a47e050fd961e12d434d84f31f6243ce35a8ad2a0c3113c2904fd38992147a7bdc51f061a12740a24c7d9d7a304679c8fe495771a6c5684ab9991e02fc6084ab386ce111c1d94aad869a038439b4aa38822126428d45838b060eaa54fc7350c09213e42787f4953b31f489a4a97854601bc0814a958ff23aea549c69b0da52a3e82c8ecb217127b6451875e92d3003c03e462185220c8a30fc4fb18a61fa437886230c42187a4b3c09100510f0e40383c2916302bc20948ab8bce3dea07eca7d02a603f2454c4490c7e19ea440c6c30eb921fe8418400900b18f438647b7888619e2340c2a31fa5176e221840e8b0700fc7b24377866a13a207ed0f320c2160c4ae8a8714fa053427b85db13d621fc440910121fa117c275869b20861ac475d87931f321fd43fb87f918a63b7445187d10de211cc37186d30d9e15842ec82a301fa16043f48377056e16e434090508bb72a14275845f01ce13dc75d87f50fee3b744518a8b0d36410c23980db01b2405c1958f071162176a2c1ca7d20c2160c53e86c305e21edc54447a385520c8a2edc11502661eec37180a1014a028c2ed83d30f451ede38a875d8c7a1c3a2c1c14d0b06259c4b4893912be449475d46d59e0e42e22c1c14d0b0627b44f59101227a43fa2c1d0f309fa039c2c1875d15662a5454f8abb08be13cc14d86b500e21a6c08587510ea614bc3f48edd107e11bc1bb86d48ebb160c07390f30eba2ad454e8a9309de10e4038829b1d591d76073912308722a8c3ae8a8e8b07039c27e850321e60dd454b88a911562ae45598a951576117c279829b0d6a1a6c3db80db01b2045485c875f0ec23b743de87d11ef2125c23783b70daa042c02788050ab6160c0378aad0b720f043f8800a952f2a5c549914389de44fe892850c952f44fc54b5141878a201289fc71501ce448c20a8427227e28ec2e4867b0c762ac4548875d85ca0a6c3ae8fe2a27f01bc7ff82a305322a62891d1350fea1fe478387d122463f8c53d4a97952e2af489ecfe322771df475d513988de44de19b83f0a26b13ac28551338c76102a898c63b0e1d445663e8ebaa0c329f40a98a8712ba44545428eb10ff23de43e187d114fe4184545512f85ea192c387512d8956052a830c43d20c144ae03885ad20d944a60cb8028a24f3d5c384512585ca04543fa8f072021448e8808a99022a0b947fa512190aa31023cdc11505d21e6a88fc6b10da544760c581d4a237035c0965119831a074a88ad1151509445e03782a31d5944564ae8a8714fa3aec3fa87f71e0e05344f091150d362a2a88ac0e709e60454099809f014a43645418ed91501444e32582408b8f171c1a383aaa223003c790510f80de4414151883f221b14bc085510b846a0a32884c6b10dc61b3c32886f0a20f3aec3fc87d10da612547ff5105854616bc36c50b1814a42c41ff51038266043c0965101829a27c287fc14d13c543f60a689f2a1f7029409950f985e23d5c38550a1822a428287bc3c707e143d61768322a1e743cc4b384bd156543ce25b84b112d143c62fd8a80a1df0cfc0b886478f721dca320c6470c82154a1b9c373095942260779088a1db211437150eb814a4152874c75910b132ae19c8caaa1cf0cdc1fa50bba17604ca872c36f015a3bba871c3c907e94386787850ca1bf1a1435250dd86ce102a86dc4ef0862142c3fb90d9914617ec37150d7909a3c3c28750d589ca0fca869c0a5026d43461af8ec8a19f0d642ba83f2a19b052c865c0a7015600a2864c09f218f110c1e29044905f0d7c4174f4b8a663d2a862c18d00d1430e05c8400a1831aec37947a38f46002a826c7c30fa2413285fc57d1ec942f63ed87faa177124c1fe50b985ca045480850b78c96102a85ac623216710041ff84932163134c09950af8c461bc42488400a15b016c0ea50ab866e1a4478850a9894e104a830c07120c1429e17e8144a14b0d1442050a3814a20227d8cfb108e542861748ff48eab1d5437143fb87f63e7c378509f9ef21f6284ec4510992147284dc117213303dc17c8144a12b0d7c05290950fb1425e3258f3aa12b1f0c1c450938f860e0a832c4c10d22120419b838b20ca0e0a848c4930215423e0c986c50b3d423601f807ca1171b0c17e87109f4f3e9c23f5089822a40a2843c05700f941fe358907ea10b039c417c0a5105d420e3ed8762810b017c0425081892a1b4a83fc6230de141f601f83f6a0f70f1c2a9507998a6310283bc4c50a3541d62a983cb0c66102a839c7db07fd41c635886f0a0df) (ReplayFast.packedGroup 6 0x11862f283ce87830384097411d81e205240a380f50239060e3d2870e80172a3c005913b16120aa45668b130d36060c1bcca011d7a1b5441a4183951e002c1bc913b16262c241548acd09e61a6c0a68ebd106e228c37382c92331002e89d82a9097a002c568818316361aec7cc82a905ce2b420c1d13b0552002c5688b0d06f2060c18f831b0e2a2c5c21e84eb097a142c3fa8f07233242e450243bf8c760f1433d840b0b7e171425391268307140c0058183087a10e42198427162e2bbc57d91411609060e89d800b161a0aa456880e9097a0de489a87f51e0e04340c1433d9eae09ae38586430e19060e17a81830e1e12ac85c8f5d1409060e30e81830c962c120c1d0b1140a0534065c117024d013e21c91668017002c27585f7227612f415482910d36468475d9043220e1fd43fb87f9066e01ac783810d18a6228c3e88f830da6442436c8ac509222b4c2d083af222a10547ae89f5210a2b2421f90d9158d002e89d84bd09de143489d82a9159603a435a88d911aa17dc25e84f705221fd43fb87f90f2e1f447bc8f931d7a3f8457486930d32168c085810706ca2bd406583b7099e1fa41ae804f0c3e2c3c0058aff087e42da005c04f005a03a446c88d5077e0f043e6880b00161ddc0c140cba27612f42fb88d511b20aa456586b501d21fd43fb82910ff21f447c98ebd0d261a647f085a31ef2042c0838365005a1e5c06585330f9a1d2c3bb80dd030703340c1826a81970de489d88a309de0aa456580e9097a13dc2fa86e90592032c2308af5005a03743a787b9067a10f43da87eb863e04ba3dacbf917fa0fb45f940cb859200b446c88d50fd21ef4027810f019603743a581290fde053408989fe86cb00b43e584ef09ee17ec218836507be0d043da874d01ba118406587bc86cb133c1dc83bb0fd21fac02783648bef44ec25e82a90bee2b2c8d787f90fa23af446b8fe0a35f13bc89d91ad897a143246bc5a10bee2c2c277913b05522b2c07486b511ae236c25e829103421a4c34c91ad15d246d457a844d0a1a46bc3fc8b0f1ef21c54085867d0cf6178430586370f4a3d5c3858313236146d65748b0b09de44ec1548acb01d212f414881a10a1a1fdc3fc87cb1ef2042c8d78b0f0e2a46c418c84332366111c57f83b9017e33b437083e2a36702fc68051b1817e32da8d7c4ef0a1a1fd46298ae91616236446a8c410de227fc2c085b91dae203457f86258c4a14ca8d6c5f709de44ec1548acb01d212f4148850d0ff246ae7bc8f9c8bef44ec25e82a9052206842758ebb0fee1fe476e88a30fa21a6c7f186d308de11cc36c88b71176125435786b301b617dc1bd837d1d5917de2ad85b9101a203c29987b1067e17dc37151a98e2a1c2a8d3c5b90fe21dca89dca8f05520a444c0897d12f625c41d186b50d3644ec36951a5882a1064215897912ea18ec2e4867aa22b127425483b0a023445480851a3840636a28d0d13b1d79467e4fd841913f9467635d8f988ffb1ff4160519b8c8e0cfa376c6d3050e1bb2078c0f11d71466608b8128a32f101422c51958832464e1dc83fe9f831a447e04a8f82a62a3a8c8c4e30e19463e07480e713e9452e074914aa06b03d481a518d8c2e3a8a8c5c4b5097e269a7afc7170a3e126c24e8f5ea3130bdc38551878c7a19d28c2cb190b5a2bc28c1c5fb0dd1148e26484510a454606261807120b145be0578146a05301ac1d64a8f86f240a454786a722ca0c6c09751658d363662880c7171b3137d608c83cf09d12a3e1bc8df513fe40a4547871712f62a564118b0e951f3f4c574851f095e40a454a897b00e22a3a814cb0d06f22a546fa8a05022a4594880871716361aec814510186f22a544c084b71bea0a447e990fd940a26048b28f011d9a42e27dec4e7024d21fe43f813a9ef70bd43874a9585522a545654df5822e04a418d8f7a952b0de4154812f06362aec7864379952a054c1bc4a959bea0aa454a89f505522a5456580d705222b344b88abb1f792a5654a8df50552035c14890fd22de2c2287ec6b505223ec226ac4d510993c363538d989e170bd419246eb822a0b942f4c0ef1e1640421bcd0fd05ea43f438b851f09361c2c38785e91e1a12bc7e98df5152a45c406b82a90c9618f419282c905a6079c11c81c506f24404279869b08e61f7c3f18f0710961bac2fe8a03229b42e4567510193fe453457f4f0da1fa1c5c28f849b0a4237d4800917105ea1c3c20280b086f32a0c4f08a8512ba29fc27c8a7b01de0b941bc8c749beb053408b9101152a035c15482911bea2a1473c8a7a9beb0aa487e8a95029a045c17b81471eba12ac07880e3008244048b8917f1e1a1a9c06b829122f60c6c6fa870e9cf31ad47d84df5a3022b2c34d8e0d1cf20afc6fa51818d6a3ec431e8247161545fe0f3822f1eb31b743884a9585522b4487e80d7052226045868f5901d212dc0a68f5d093a45cc18d81070a3e3de454a8b12a247180c3744f59a2ca26045868a05022a0b947ac8b1302a61c5c7e991230ec204d2891c981096e3de47808108a2030b4c09550fd81ae0aa4148910101ae0aa414890fd0d623ec489184c312f5448e14880d721fa1ac47d88acb224625ea8bec69b161145b68be916d15a545f617382e5140d45ee8bd81eb040207fc665517ba2f632e41028da6a2f707bc0f68cbca2f3033c07d5001801a)) (q (ReplayFast.packedGroup 6 0x44e08983be9e4b13bc25d8f250fee1fe445187d10da63e5434889751e9225dc2fd90518dd20b247b0501b861a2604463861f055225c435a84bb0522406c3fa87f918a61f4437886d720a2195c4bf5051861a0aa44b889810d6a231c30f901b0fea314c379836512760a4425d87f90fa21b5c2d082d70de218743fb88a309de19d42f986e905920534192501b861a231c30f84ef13023e0e25d850c9ec305348b94f25887a142a686c3ff0996142a63bcf111823126c77547ef8fde1c3438786c11ead1fbe31886370f4a3d5c8c4430d918e187c25e836500160aa41488f83061a2b444fa8c110a221fd43fc8c531ef23d8407287ee861b231c30f836500160aa41488c7701d2002c7c188c70c3e12f4148830d1a1a14443fc8f790fdf041c06b80ca861b002c7c187ef061a03a4463861f097a0a44842430d822e127423a8eb9061a04a23f7c8c70c3e0d9400582a905221fbc63bca0518ee27d23f7c00b118e187c7c182911e4a1fbc802c49d05e63ae2792c00b118e187c7c184bd05520a445688c110a221fd43fc8c531ef23d8424e80e51e4a11f27b0ceb91eba0b5c8198ad28fdf03a425e847d1e22035c34881070fde3de46868f609f1313b42854c11882a10f42198439084e2b3c5638ac518222b227c1c36505523e0c0a689f49f070d947c1814d14093e0e463861f06ca002c148814d18ef3ce463b89f89e7312f421c80710a223df482c4c7781d2131c82f8bf313f61fe47574bfd8cfa101433a4ab3a0a216e2397c04109011b56020804508f91896088898286cb231c30f8bfd0976450c1b243bfa34a25da089c86710d6044c21389788227110c1df411181de1ad425d82eb228e012e63b850c805b00b47fa813909a2044c088804b092e0374196900486cb3ce45fe8131118e187c00582a9052206844b8918f1f122b141b2872f158d0d9656284c70262463c45d88b7097611ac14884ed0a1a1fd43fb87f91e0e314c3e88f7911ae042c06b806b1f061b5456986b10da61b5c37886990d2616842c08365159e16e4559880d0c4a2b2236ac0d709da12ec28687f711462b1426388b9117a1b5456785fb0dc61a4423f4f89918e187c15489710262463c5fe84bb1f121fe47c9c4ef0a193e261548971118e187c25d829123553e0e16b830d06263fd408781289e73231c30f8bfd0976002c15482911f123e4c4b88f39158a3b8e21b85ad0a221fe43e88ee3229e3e0c19b80d720353ce615481311f2625c48c78f89118e187c5fe800b05221cbc8528ac68e5f131c45c88bd09761cbc06b88d71ef21fe479c84150a2142962638131231e12ec276850d0ff23de446b80d708fe1a4486d508589de14343fc8bf38fa23de45f9505f898e3d24397869101ae1fba7f7c5fd21e13e4e5fe8f89118e187c1488f929f4f091c4ae4f938d6a42e425d87611e0e1f443fa86d70cbe14427c4c8c70c3e2ff41548f8912e22b3c38a882315a53e2625d914297fb231c30f8981055204c48a58ad100160a446868bfd2172131c25e87611e0e3de43fa8107201e035c276872f15f52ff60988bfc9e732ab426383450e5e416c06f802900ee0dac1d64d0d882a10cc21e8439084e2bec58b8aef160a30462e484c72149231e0a988c697fb260457784c121f9133e3b187db0ec213f42674bf9898616b4038810b0fce0e2a267c0a506be125c26783fc91af130c08348c78016131415482910a3e1c5c38c8bf9118e25fc58b8b1901d2130c5fe8a031882235c83748c785220aa400584c50a3e1c5c38c8bf9118e2c6c4c18bfd140e0b942f448c785220aa400584c50a3e1c5c38c8bf90d76231c5fe908914092ff6262864322e5231e005861b0522131428f83150e2e1c641548bf917fa111422088c712ee2b94261912a918f17ec005861b0522131428f83150e2e1c641548bf917fa11142208c110d7613147ca88c712ea232475e86911e2211fc07083570aea1ed44fc82eb1aed2ff62628f3917fa1f4c68688550fa23de47c98f8912f13e4e2628d0d10aa3de43e88a8f12ee3e260748bf389862fcc75e4a8f89ea2a3a79cc6bb1f2a20d46298d0da0fe310446888d30f6a27f25fec6bb098a25d457380e90986188c83f874b11af21543488f7911ad2fe64b88ad1159e2b4c3588d0d159241fc5fe885509ea2fe2686c4c3098a186c20a8445158a01c42d68f950e7220f406b8ef508fa0cdc1c54bfd8d6241fc547885517f32b1c3e887d31f2a2b125f9d05f020d2a3e2fd84c50c3610541dc907f10a61f2c45183df21561b8a46cc3b90c460f8c87486f08fdf1ad487f46438632451230fc00b0552190c30f831b06322b3447088df0fde0b946be48d79fde041a30fc97d05522b340748b130986002c148861f029a280485c82e50ec23de4085807115d6131c2f4480b848e2a1a30fc64305522b3447088df0016187c17287ef94021ed607880cb1d72045c0a380e101ea3e223a7c6a50af211f230fc643064a190c58982a9159a1ad44be84c30016187c57580712256416458887510e2a314c3798b148c3f238446f8291098e2ab42f48a0101e2432c30f45e98d6a130c85c81150ec217a43e880d71f4d1d2e3698f390de11b5631e870f0e1a126c360847d08fe15e47ab464385522b3458986b505e60bd450090891629187e08e8d0d00f202e461545f7879a00a22f2c4c70e5d) (ReplayFast.packedGroup 6 0x49b642282e924c7314c819524b92fe039c931924aa4d701c4832526985920b4c27a92650dd1499e1e886170d4e498454486031b2549963018a88a4c70bc407384f5097614343fc8f790fea3c1c08a8133013e02943408b03212e2932930c69b1615410e27a84bb0a1a117c821869b24bf1fdc45187f509fa13d408a87bb24bb0f4c371514d89ea12ec28687f51e0e453292dc0e70d01496645184f50c061b8a92bcf31090140661549018a4ab139c096525381ce035c88152518986042c36b806b0b42076a927c97f05362b3a926cfd51efb3df48d6524ba02e2c62924d11b0209491e14386d0a48b0a844ba4fcb81ce3f2a921c2cd0ed92e962648445174949066b485191c8948fe6af85191c3548f61248245147548ee1dc80a50266420c1fe5237a46e1caa91cc2e3175548de05c8138a0f303a408390790ea148a69148d62a45b48b46b652358d860bec388823b048248d40f180ad246211fc23e857921bd48d636182fb0e2208ec12086db03c602c400c80f924670974147523181be0384014522f85c640ca916ce670a32394a915c2db01ce4704765872aa45338fc28c8e2ca44f130c15086d6a44b1b3c911c2870dc548862df85c51ead487e31e82fb0481487634d8adaa437062c41981e30471486616791829bfb08e411f818d031e3b847744df9823604aa6eecddd1bd637f415e8e469bbb37e46f382b71bb937e615f82b91bf1485e0f385371e6537d600f84691be9368e6d1820303d637ca90ac16502c20a2a901c2db240537c66f88e05057a3962909c45f09e21ef2368c6d1090a1b62908c63f21b91bde31186f71f3e464a907c1150f7511ce25a8472a4170b74166920aa41b1ac417188189ddb18fc776520b8d6213c434d8818a4131324222851ca40f17ec30189eea40b126428e49558b5e16b44aa520385b20b7450850ab866e47b278bc20f1e2d38d671a90aa8e971ac43a5518389ea460a8bfc09122fd1a062618680a0cf130c833505d89724172882c4c3220941b6261906ca1ff07bc87f512b807601ea810c4eb204141662f3912a93930e8c4e450438962410a7f0c4c31fc11cce2619058865b0cb4399518b80b245e2853c4c3231505b607b90a682af055c0b647e189f61f8281cc4b109d640e2900c4c508f93d7e0a88f5ea3ff0b7481945f78822103c1b785f6a3fb1c541914ea98d821af47ab8ea90e1905e62318178a3f73c1c27e8827022a12343dd51e38662153429d91e2a3f30ee487e51f7859a460a8fac69b11b5454e8a9884ca3e70b2409748ada3e617ec30188aca3e7246c2fe88a69d2f172c44e8e96a3e3214c8f7c8a30dc5236620d88d89ff30cc419a8ff8a3db131478851eb8d363a7a8f4c3390c0633da8f3c1f303e9479617a8326a3c71a9478851e18dbe13a28efc4b3097e24b2239c69b08e54776198833507e93a1674186551d093afe29d854d0a92150c75f51db8d62213a699c623014a34ca550c87b0b5a21c244ec89d125d06c655081b11b3e06d462551d985d21bcc24a8134a3af01bc756420d82ce07d410681f29bc307ac1018de0a3ab0bb419250d385d2434a54eca9d0269474e07b828ca3a323fc19c89028eab0a8446b447389e61d542394841888e2102811c4bb204517a6172829b0bd1473e62a8fe48c6b18e431a8552a39b062c14551cb8a0613fc39051c980b601ea8e3c16303ce152401451c1822a3fd28dac571039e00f40bd4bcd83922f320cfc1e503c647048da819ea38b19b40c251c3874e01fa8e0c543033600a28dfc05b00ae08f2894c1e322512ece0528bb2a37b0b9450f4bcd8b2a016c0cf4bc98bb218125e1cbc9178606dc5e64bc9835e068c5e450898d7642228ddc657049d114e1ba8452a37313bc3cd51b78a06141418051b5803a154a52fc2e914bd46be026914aa3570994795408d811a07828d3c04d031146962ef81e0a343021c89d51898cae16042dc516780a2452e2c48186a28f193c87851458c12154a8a1c051228316140c35135896244d289dc05701612f960188168978f44ec5f281b7178d44ee0d981bb179144ae2bb82150c313c5e2b191071e2e1812884c5810aba469c883c0311d4d43fe04581e09dfb02942138efd026d43f61af841f07f943c62f08612a1d30e842b7803f06b1436e25c841f0a15436625c8510a16f00fc2b783a106ad42ae716865b1c5536462d785ad14c936366c8865b1b19369e1ba85ca987729342d68a42954306dc0d781bd187528f651e8dc1040233b251ec1ff040a331244fca3b154228f455e41f781a2096a0fac1f5113e332c0fb8cbc913f07f46d341f599d236f40fa8de683e707cc0fc820b1b5507ce66881f31985227649885ad1221226e2d0801d002a0cc444e889f00f60ec42d6889aa14b006c00e87a4a10b0af46f650218962408254ec4b11539406e220851a9b7736ec1008ce49b4f083c6d34f2580160ac26d8c113056136b61728a049b4736b40f88dcc9aab0afc6aa4c779bda07bc67948c7897616bc7f3850c8fdf1fbc0f881eb1b611fbe6ee82031b45187e2bb8f54877f131428f43658b221b1a186c433087a26d2089c30d02260c541b2893b063e21ac43387b50015044e1b2830d1276406c4c182f7118e187c2778981055225c435a84bb10d6219c00582911e4a25fc3f785c50226142c3fc87d10da61a448c3857518ed)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c73a85fb07a20adc70487371e3e1174747842d15d51cde79b85790ada1cdc74c845d0cbe3a3a959c6c30e1d48d616b923505e21b8c4228f07238242e44c750eda08643b291ac11521da3c1c6298ff5206627428f8d1f1206534f63f5830302622e2c2fd920f07a23c6c1e88d3d1c7e25f421a81011d1e322422e839b0e6d3c6e95892b521e2184c35285e308fe126c3848e1fa4fa25f23f5d2a70fd6483c38d830302622e2c95683171016387c4be829b05462b3452586c303160a34142849d01e63c6c23f4e1f87a24acc2fd81311c3e238446f843504960b947168a4b159a117422c818b098e192c91a52b78d0e49c2959d2b50c261b7495952b58ae615d424052b3a5621a94878847f09361c42958c5390a8e184a957c24b0316292a956c12f254f0c0c0988b8b05a6202a947c29b1599483e18181310c9e18040a9909d0e320efc290841522921a9c8f2cd990d362bfc4bd8ae901ce0454945504389fa483a5b7c4b5097e2dba300d14d0c022e2c8218a00a2b30dac1d95043a08624ec25d80d70536456282ec71523c9410e49d904313ea1ac425d84ed01ae221444384331d5e408c42787f50fee1fe44ff82d718a6228c3e88f7901be1bc482e861d251e4ab415189d9031608ec14281e304ba4a9c91852ad8dae040c2d0806b00de40644ec528f85220aa4081806f13b1410e4fa8a070e2a0bc436184331d5e1c3c82187f50c3a18ec249810d1d9227f2821c4bb01ae410c503871505e218847bf504389760b4c27683d120ba281c426871505e23c3c3878f890c76467a5c5d04317164a3a955c4191f114a3e300928f20854a662bb8f32a51f25f406b829b09861baa821c601229a4a648218971229a18049479298a553488c369528fa08613b43cd888113054a3693f895ca25301ac5288071251e2bc2821c4bb01ae3abc3fc8f791faa0a443fb88a30fea3c1c07384ed2086405c56991c124fe1c5416b928d14f5410e07390170976035c75787f91ef23f5415187f5021a3c1c07390430e2a0bc4361870f0c3a18ec89487a3148e10cc858512985220494193504381ce12ec06b8eaf0ff23de4082806b1faa0a8c3fb88a30fea3c1c276904311de23c452880e101be04548e0927f02660b5c546809f05a644a480c86670f454a6694c897ca54f1afc0c852a58af63db294ec2a314954a6e38a82f50eba1b0c56646018c02280494d8601253a453292bcf1f24ad4a8e3b08f790d014a861b78412a53b4a744be529f862635ba94ed29d10460bd458a529d84be36c4172829b1c4a1c5493e529b8c022804300897d0c024a668a6927b15994a5e280836702f14a4e178871506494a2e1af923aa4fb208c58a474f8e9e11fa93dc82311022c5289fc091048143e605680288c03180487c893b227e3ce44fc513f81d20a6c757913d0ff249d44ff50f98c022e2e25d84ed227d20be8928eae8c0320bc49d882f229a18045c589f4a0bb49fc4f04b8b897613b44fc84331d5e01c41c3905d0fea1fe44ec89ff18a61f443e18f79055241943c982c9250e281c3588f990de21b3c16b861d0b42062c80c824103aa00f4843482fa29a20bc5c550ada15a07725c5c4ed12e2220440f8982905f45345c58601110210cc87c8eaf0ff23de43fa810d1e0e039c340882f2142039c5288b07022a470409982d7013e062c93d50f981ce405c5784b8b8c024a2c2198eaf0ff23de43e184ed158a0e1c0388a3f20ca044c75787f51e0e1fdc92c8a7b05a649cc8508ad28c032e2c49d8b8b13ea49f478f873706620d2c1ba86910d4a43e45038793059e180293ec88113fe49f450351a992f6260c08a82e92426214c8195043a0862c3a5c5c4ed23522e2c5568f1f0e6e0cc41a592930d4a43e494ac79b13054a4e75787f91ef21fdc45187f51e0e13b4352854f0d7e43e49498eaf0fea3c1c850529381ce04548e0927f0d0204cc16b8a8d14a2027c15492918316486c14650f98d7e153c2a0871521f12e2e5c592909ddb111c7765291a08625ea947c5c920312e2e8d48eaf0fea3c1c44090a11d5e1fe47bc87f51e0e410c5c551a9a51625c478f8737069646a2754cea90eb946a627684bb0a1a1fd478386a521be1a0c85091c115a60b5c8d4528d85a60c8a945d04315954a2634d8acaa50f0bc48fe46018d6212ec2768eaf0fea1fdc3fc8c5311461f4437886e30da61b3c2c08601054616e43f8878b049d181e30385529e47126c79150ada15a01f2942c2d706414a0e1749032a5030bb41905129848244a411f527f859e448a5c5c9cb01ce470408a868105ae04cc53a809f014a062c93d8b8aa4fb13b425d850d0fee228c3fa8c5309ee1a6c81986e705770aec909527b8c7e0902440c2f10e2a2202785c7151e1549e6301809b07c549ce17a91fca423111c908526985ea0c8a92ec433109d3ab62498eaca29b453456f925d162212ec0a6917324d249cc426525d9622497493b82ef249e035c25d915912fd497692e86911e3e498292ec4bb05de493c93b86b50da6497441f527785de2b3a93ac4c717e545368a68adea2d315d48b4525d9e1e4972939cf0f1f1210ac576525d88663e22909c8a31dba13d425a869b08de49749094edf88560ce476f850aa29b453450152718af61a928a6d14d162149be325924b8e22138c207841306ce11727acd0f11eb2184a8a6d24b2299) (ReplayFast.packedGroup 6 0x18042fd80d707a2044c0df8125023e11cc3758e3705e21b0c0c892310a06202c10f818b012e0a1476784e88dd7039c7ea8cdd0ea23c1c321c0b5026511ce089897d0986193c958825d0c8611cc71b464382261bac566847385e221220dfc0f31c3e1804405811312fa130c06b82d306420bc471b86eb1599014e0798053037e1a9c0a9910109ea035c30085fb2432190c239824b14e9255e0a98d988c870f4427a86010c9e17ec00586a70c86054c19483210e2e13d42fd82d723e2035c2fd84f50dc621343ea81f7161d190e06b82c905a61b948b88617109a34143ea81f7150a08040f78dcd1d5637ca0fbc4b51f7106fe02980f30c0217ec06b84f512ae03cc321812500a618042fd864f0606002c35381bf1d4638f46828e650e360c5c10280fd0446010471b80e30d86033c0688288837f03cc30080530c861a9c00581250bf6193c27a8a550e360c5c32783d10bf6035c0fb8e09037d07de1e8864f024a388c70b92b11c1207dc15b8df694ab002c52a464389ea03cc06b860100a6190c2fd895788e61b8c4e28a7310961f44882464380a603cc30085fb0c9e035c27a83d10c86255c95e864f0e36002c169832105e21c040df8e410cae488c36849578016255c194464380a61a9a0dfc1bf08e62cca1ecce3b0cb238b20dfc29b08e62712029c0f30c0217ec0298153098a0efc1ec8643062a06fc6fe8d9301c24a94111873f046217ec095811b03ce37726fec11307b106fe0a983bf062a1314321864f07a2185c39b91ed0aea43c430985e704363d3c0df823a87b3054c30085fb2076364c81d846301c213fc0a983bf0e2e186c20a83d91bfa18042fd92a5044613d490c8e86a077118c07084ff02a60efc38b861b082a0f646fe86010c9e0f4430b87371ede47b42ba8e278c26179c10d4dfd8c0217ec32783d105920b4c09186e50c2e21343ac8dfd03ba364a6fec5fb09ea13a41db83e32432389a1ecc3d902a60efc26291e30c36037c07086010bf6193c1e88dfd23da364c79bc5751bf2184c1ab854b07320e6c79b80289bfb105438b86010bf6193c27a83d10e6e37f416b91f120760bb44c1829b15a540ee3008e8d8bf648a2743c23122ee04ac08d81e723ce2a326fec15306410f660a983bf0e2e18042fd864f07a20b4c18886171b26193c1e88123098a478c27f80e108c608c40ee917709d23c4c6fe920907b1389e04d8a8c9bfb40dc8564d63854625721ecc3cf0042024c6fe40538c02014c0898f1a80a718042fd864f09ea0f4402983d91d46185c1698d6287b303cc30085fb00a613d41ec81251ac748d419143d987a2180432787370bf63654029c0f30c0217ec32783d10e36358c092811f062e014c71b8e750d8606441ec8e87098e478c788834b1eb2202c111821f02be078c91843d99c6e4afc73a40538a06118c2fd864f07a2014c71e83d9098e3c441a58f4487b3193c1e8845d2539014e231846b0bf6193c1e880530e6e11dc7138cdd23c60f64716845d08b20dd47468db904964ae2746c2310a06057c2bd87a521be40ec3884d638c02193c38d85fb07a2358c71b82f125820c8416992bc9d0f193c1e8845d15d616b42168e8d23ca3a1a960c0f31ac618043278e750e3638dc17892bf8e7e212295ec6171b254aee36d84e89ac73594300864f0bf6358a95cc0390ad20d04392877102dd4a7621a8e30a4cf179c3094d6387a21cdc6b151e58ad6172c342c53f0c25180634291e524c20c0c098860124ce054c6cc830302624a7430052b58082038a957c719065147963429267060604c430081530e3242748a48521082a4792956c6e11d31499e34286a6a4330ba48f851e78c06479a8e2c18d03ad08c629b8230a35302941fe4737a56214b2342c303026218040a983bf0e2e1c6493341dd8d0a1b7c29b90de81e70774079873723524712907c05700f52a5627e8a94987716bc61d51a9a41e054c0974a958d362a548d4520f82a6483c1e882d30c2e17ec90c926d8e2e365290cd2a70d362c3c542926d24314a9e2fd8d92a51f272c19c89aea38b1cdc07981dd238a054c90792a70252139c00582b1251e407e38b82f1203d4a9e00583d105a6190c18d92610c2e132475185d30c06227c74f51c581e607740a991c506524a7638b928fa41e499e4bf926590462c628e2c153241e0b4c933518d8a6e151c3514f37831a076a079c1dd060604c45c580f300163c6e1258a4a81e71cdc1818131171617ec0ee920f09ea0f44079895714ab0c8c8be923481e71cdc956830302622e2c0ee920f07a21c6c18e831714aa17ec1e8917d1c7a38dc3618435255e3a34142828d08b203cc3258ecf0e212956958871b14aa38dc7048e75a53a25f271bd28f12f9382695886c31a7b062c538c285051a03cc12e4a55a2fa385c71182b71bee096412e86c301e60a340cc818b238a38dc2d78a4a92af0b4c8be918c8e6f1a9c0eec73702a613140ee8643025d1fae07390fa83bb054c097920f05a607742fd926483bb0b4c262815308fe48042bc81270d4a1a0c2a783bf05920f44907846323c61fac19b86910c36105438b84f50dca21343ac83e507be0ee40ee803f017e30ca0eec4ff1dc20d5c799920906d60e6c1cc84ad03ba03e403281b114e2295483789568fd715e495886a48e6f0c0c0988b8b0bf61fac95383d1241e34f478d8e671b2a)) (q (ReplayFast.packedGroup 6 0x42ae19c90aa82bb13c419c85ad02b948361dc92a8a247139420550ab896a13c4237448d814a0ee424650a78b5e45327dcc57506a5057625f815c9f370ce472647e589ea0b4489140ed89ea3aca029c05301da3ee23e3c6b121451d6626484450a35123609c908325510cee36182fb2225057623787e51dba3bd441b8f9a81db4a4436c815d01da2fe419d92910db225ec4c184b509190cee94880ed0db20cec4bc875913062fe40ae4759814a0ee4171922f10ae21643ed87652552124c09c472d8be20f3a19dc0ed25221b6419d815d0d223c7c43384c923c64a7219dc0ed252213d408a82db1d66211478391fb076e49b409b40eda5221b64076833b12e9123634d84f50d62483491788550fa20c24369433b891a0cec34d83e113750cee85384f506763aca246c15d0e76123434d897a891b429c27a897b13060ce495c40eda5221b64076897487c302941dc84f509fa045416d813709121d7c24687bc81db1b64076815d849a25fa076c6d9085e12fc26284f507a203b40ae85f313061c4c1df833b1d661a448f6847f1e620494111928c867703b416d8115085e13d4422884d1e0e47ec3e38827026e0f4c24980b90705057616682db097e1ac48ff920d1756405c42a86910d9a124c3e190aa81db0b3416d8115085e13d43748845109a3c1c3cf91fb0eb204d409b815d05860cbc1dd83bd01d603b412280b503c20f843c0833b0e594ae61719033102211ba954c41d07f94a7606f80e1089218fc2fb80ad015248c2875c42f077243aa404c6b110114a4636c8972a51709cc256527f8d4e359291cc4c508fd48b62648367088a0eb206ac33301a942ae8558380a4530a6c56152258d6248e22c1c44506ce13242c18ba4a43f1b0c17d8710a43301c4052835f213e1caa909c6c305f61d728f8c2a109861ac41718f848db33a1c36c51138e261d7239dc7130c7611248a4873b0a353eae0c5921e891313f41dc80a5083a48ec09984890f7a1d7a53ac8330d8629d25fcc7131f491b667d580e709fa479c5fc921d0db20a8c14d8a4115b62b0c08a92130ebe3fd409982d7013e02940c5911315b11b6607384c309fa2b6c08a92130ebe20dc3a981330db2042c05285a100d601c456c8ba515a92fe68f380e7098a478c5fc829b1586045436191f115be17ec21a829b15860a8c520829109ea039c261921915aa2ab4912875f0ec21f2c4518f790dc61a447888f1f066e035c1f080bf0209489608a88c101ce3fd409982d7013e4a4290cc4c300e216b490c86911e2211fc19b80d707161f9c08252198dc6489442684910f8e0e228f8c71320ee3e9420a844924312fe691491f12452131427a80e715be045421a8bf915aa48b43488f111e3e0cdc06b88d70ea21d4c78387cb02660f7c04f80a5076e3b5456c522d822a13d407384c30dc64aa4916884509162b64783904302660edc936c09f1da92fe65fc857f246b0cdc34891eca45b13d4261922d09224aa2916c0a5077213d41fe91ef0fad15fe26180710b5a042c2bf86d0a453039c38990771f4a1054224811524332b549458ad8a3e317ec56f51e58b9219da7d5ca7d05aa130c1e88603059e479c8f88fab0d4e487473291e51cd547c653e82cf0c060b541e8829105460a6c5208ac3217e211478391c105ae3c6c30b8adf086a48b27d5c3d105aa29f430182cf23e2185c91680e7022a42fc422884d1e0e14bc7d58132a3e30b5438990771c32399c33282af0d860bec38751e781ce405c57151e58e26185a8f0c6b5052e1b4a882c56b0b951dd614b80ef0ee942fe27a927ea0771a6c3734fc389ca04b2379c70b1f861c42016c2a101ce130c27e86b105c61bcc931885510b220d43a887650da61cac083869b0059407608d84e89f7f1a4478f4fb980a63a3279bc53d0a9e1a9278dc6c30c7a062c38886db14e10d6e29a835a9d5720cc53a4e8d95ba25f4743c2a12485390629d854d0d491a1629a86849c7b15342a4833523c138ee29e85450b9538be29d85430b9538b68b185ca9c4f1a6c5874e238a7a15140b0815f0b960752206c4130cd6103270fc4fd022a484a70bc28d050a1afc12e4e09808a42fa6fec06f187137de0388c389be71ac41748fe8858f14dc29f85cc82bb056c0ae82c69bbb010494c4dcd8a6e14e436f4d9381a20972084c4c31f7e042261dc4c508fe40b49004b33873620ec1ab41098986039c0844a958caa38ba53ac36b02f1295678984e89017179c0f346eb82be058c10d43e585a6185a1f0c3e109960f92300c2e905ca2ce20dfc07d00ae0902079c5ad1d11014e02980f3037e054c30085fb1016180432783d10c2e0b4c0a986eb1e4a2a548b0901e8dd71a6c4bd86eb14920a8c0a98a950e2e359a375c6eb02a618042fd880ba4da2a52375c00b02a6180432783d10c2e0b4c1948717152906fe079917d00a503ce02980f3037e0f4407081530c361a448f68a73077e1c5c30085fb0dd629d46c585af1016482452a4a759e9e0f4432786170aea0b4c7134a5594a22a3c523480b8c9e30ea375c3d101c2054c30d869123da29cc26291e301be18042fd864f0226202c3758a5494e70e6480e4a5587a2180432780e101be054c30d84c523c6044c40584151d19202e30b82d31e6d1bae3668d8a837f18040df8f1a88e7065c14741bf81e6045470f897d0986237c47080df08c6) (ReplayFast.packedGroup 6 0x41ac03e801509174034096432f81063e3c531407989de12ec21e85110d861fd4783811501ce04cc052809f0ff23de434082f50ff620ac3e8879f148e044c0c58191050a090411c816504a218740ef82c505920cbc2d0901900d601e408280d711a63c82197cf07022a039c09980a1014a0f4433085f50bf21b84367848b20860cbc46783c389161acc35783c32085217e25d843d0a221fd478390b912e2217c32592f5078a045417a84bb087a14443fc87c30fea3c1c361870f063e43f4099809f082609041ae818b12a943f621e80e509261cac4aac955097625d41c48073129d217e283885f06ea116c4bc85ad097610f428887f90f861fd408680a506be43f41c083b7226d217e25d843d0a221fd478390b9022a1fe43e887f71146043442f898b130e02942778133092612542008fb30d221a6c7a4898c9f673ecc367485f822a12ec21e85110fea3c1c42f813325e702944bc485f92ea25e417a86c301ca4b4c2498115097610f428887f5021a1e7c09880a507fa10041db861d243e1c3c18f872b051a0a240cb819904a24bcc30e885ea5e702c400f8ece90bf08fc0ef82c5059e092c42f8a3b1eae0d1c30883f4937f1a6c367495992b210542138439137d4bc632592f4937f12ec08a89bf078a192c97a840f1356027c07392efa0823e4a4dfc4bb137e4bc47c94959897614443fa8f0721724bcc3fc8f790f862b3c32592f505ea04541e286c30e1e0c7c4ac80e70d0204cc04f8241031629324acc64b13564bbc099809f082609041ae818b12b14bbe07284930e5625669778958a5eb0f1421f90dca2ff45fc11d52f3897614444bf92f1822a1fd478380e70266029458147a385da1e8a977c0730b660e2296dc42709da142c3fa8f07021a4b6a976c64b25654bae36182f10e1d4b6e1dc90bb814a42ea898c6c305e244c2822c09f208942c609990b1099a04343fa900e9ef744cc2538f7a9a1b1d8c78387db0fea34327bdc63b1ef544ce1e2844322653f0e7e183f0a1b74b6c10e5093883e424c86d52e986da12b2890c29b17e64482973c18b03a538ee3d082c283b338ec0ec52e58aea3d92971c2e905ca2c82970c973054629027eacfd51acd4b7e14b82a1131d4b7602989629fab0c246b74f7da2d63f542668f7ca5b708bc33b52d98fe61dea816c47d205a11fa534c05314d14b5e7a78222a1c343843d44fe98d623fa296ac04102ed3b1e07386b105c63b1a14fc29f0542253a969c16502c20a3a968c05315ed269602989a4a59f06b48d743bd81f20ef2966d2311e3d4b2e02092a4a5933bd43fd52bd86be105c1c152918aea15cc78847dd8fba1d9c099524d93da1ba258ec29b00a62c7291ac05315ad48161728f80a27340cc40881f68dcb1b941048d0aa01b13948068ee0a1a313940954ecd81ce3b3409950cf859e1ba280bc34507e11e4603187909f0313bc7c04f69a0860edc1f94efd89de4932760d01716a12a4e25a8a9282bb1a6c0ae4287896a13cc34d91e1050e3aca418d0cf07e114ce29988309d1b14ec01446f38d860bec3794d7b8d3635926bbc44f0a390d4608a90d2808f0d4402343df87be48d437148dd869a011e41d86d5008d235620b90d091973b9c90f472b83161b0c17d828c81d71fd495e8ec6805b1cac075922f10b23c3c16f88dd005a25f216fc4bb1f2503ae075872a83ef13cc0fb40eba45e214c45182df01d60c0c4658d7711aa35e627988d78d363aca46ac8d5005a25ea465c8cb005a25da395c2df01d60c0c57e8d790e3e2c546bd84bb1f261fe47bc89830542039c39588d700e2035c2f28af09af30b7c0758afd06061f4c6bb8af10d4e389c6bd871d089e361c2118d79160d35ee3538e271b3135e631f8d709aef186c1df844f0e3935d63ea83b72271350624f84e894c30d142f2905b1d5520862798eb28d971b2c5b385b314d51b2e2d785ad14c11a96150876c85bf0b7c7438d7712e10b7e6a08e87059a0b6c08a80eb05be208418186c30dde0bec379863d1afa35a427186db1af24ae43528673088635ec6ba89791d1a1b2c77e4d4185b60b7c181872305f635f216fcd411ed21a9c760869b25124a4416f4ec19d8236627b4c3bf1d831c4c6bb824d159d35de14b82de9a8335046bb869b1d0e25ea6bbc2db1a821a9c17d8d7a9ae31104902902a9a8303ac16d861b077e131420a87131a821a4423f91ed01ae010c6b887d308820f9c1f684630a060bec6bb86e11ad2048c27486fb1af219547b48aec9ae329cc08a82fb1aea1b2c366916b12ed35061df87130c36105407582db10421f4c22082fb1af60d6c7604821a57e490c4bb46a58c9e1a9c352846b0aaa182c1a7857b0ada35dc6b88d411aea176401c85810c4e0d0c3d88820a58f110428e4ec19d8235d496385ad1ed14b1e1268aeca58b0d3c8f652c38696115a7b4cf6912fd4b060e88d809ed33da458152bf854225da849d0930ff13aae5568eab24614af6266850ca53b1a9c27190df069e4a7295cc2d52553183c1f9529d8ae60fba90cc4ef22a312ec8a850818c7a487a7b4c0e724310ef636184728777121c84042c18542260a075c4f500a612ec28687f50fee3c1c3cf88a3022a0b6c16691fb104e42e475990bf05820b0c1dd83bd01d61a4c1298f6903c10576216815ca5230a5c565528d852e0a844b8526d81ae04ba813c419204d))) (q (q (ReplayFast.packedGroup 6 0x1e427781310a0e05541818b971f261fdc451830f05920b4c07e879b202e2e72187c507172e3c1c931925309de1c6c09881550f36275c07387fb05da1882144c079208a434c87e882b05121fd47e691031d622dda144c07921a643f4415925308c6141c09881551e0e17d418c812502420c3c2d18dcd21be11fc24c849b093a0a2434686df102648a604f92288beb01e482290d321fa20ac78392630972141c38d813102aa17d407391c10ff60b5c310504580f2492c1e2844324be48442778507172e14343fa8f072089497e92580791056497c78387f5220646e45bc526396f242844d6525f80f2492c22183c5208b4114914c115026e04cc1749228a4a704549298f070fea440c5918eb516f1494e85c899121422cea925c07921fa434e2138fbb0fea3c1c052811521a604cc914c0e713ad43f68dc8b94899b029421390fd0a2213342658483026e420c8d451fd890e0ffa3eec4cd0a1d0ffe05287dd07fd44de1a790dea253183c1fa51038872436287ec4270a1e04e43fa50f98c1e11341f94cbd841232f22fac07913a610f44eb85070e363f343fa8f07021a314c2fa8c411382264441587a3135a256c2e9808300e616c464350cf81a24ad27f1c4791fc5432621e8b92992f02fc64b50b388d2119c12d5063a0b648c2824c751021540961e292a0a0432a2c1238b16853301bc14c48058e2a2012574c07115d1405e2fe86e89dfb12f477e500d9302012c5684fe3a0920fd27e6cfbb087a274a14cc29902151ace07387f91ef21fd478386b28273043478380a5027204dc24990249f8f039c09c4fc1897a3e4a7ddc4ef0a1d012e27784bd00953d6e06b8f1e9c7348a44b94e2989d62bd2075c0e709761ac493180ea9c4738a41be8e388b87170c7114ee3893a0a3a711c5bd0aa50d1e30883f307ea0d1c22d437788ca0dda70fc6c308fe0d3c24e92d31ead350629d854d0d512ffe27786e69717119c3544b299d7a25ca535c43d0a211d56073875494c713bc7c98a478f1e1ba24dac4eb08dd25661e28d41082525562fe90ce80f304c4283807902a923de0cc823a80f301e447ac6b109760ba47cc48cf8b920eaa372d1e3098e23222edc0df01c220cc70b432d878a176a03cc079065a260a2d1c5011f8d0cb619684bb1f261fd478390b912e101e6467807901ce168a03cc8cf0a0e0c0c09880790c9e2e2c57e88cf060612ec7c987f70ff2228c3e18f7911ea0b241698125063a1b942f28af1087249ac3c946e58d4e389c37280fc91eb233c03c84bb1f261fd478388f501ce12ec7c987f91ef21a04894810491eb035c07388f5022a2c1c864813291eb029488148cf80f21c5417a863d0e1a138c3ae84a7065a039c25d81151f263e043fa82e51e0e04cc04f80a508262b22463c11323f90cb64408079865a25fc196807924c920ae1e2843f202d1fee21c80711f990cb603c832d097610f428887f518a64a0c4c145f5814a42d22d3c54100d63bea196c079065a039c41185a389763e4c3fc87d115a63f8c79c829b161e49d4578432d80f2208c283871b065a13bc21e80e7222e294425d8f930fee228c283871b0bea2bf48c182c90f450cb6277843d01ce445c52882a909763e4c3fc87c30fa2389c3538b0f10be40847498bff1c862bc40808c8d074e3a7c2d185a70d9213bc25d8f930fee3b7423787f524be2bf43c982c9065917d60738eb10ff23de43e187d10fea3c1c21e84bb022a04cc04f80a5160e3b64578885f24d6035c2fa46af8bca3d2406b8fc08bf312ec77145f59d621fe47bc80e709761aba196cf0707a2039c27e845f09d6408423787e901b6494c19f80a501460cb2054c0a921f10cb63d8832c87c704b41e1c4e507e90c3605290b2826b0a8c463407980f2233c1e184bb061a14443fa8f0721720bd428385f90a0e12ec18685110fee1fd4783813501ca228c2fa90b9022a04dc16b83e312ee387c8c182c912e21b0c969886b12f6192c90f80a9015a48c492a4135a172045409a813305ae17e604f83e28beb0c0c0988b8b13690f8e4aa89708787039c08a88cf00f20c0c25d850702623e4c7c087f50ff20b5c1728f071ef204cc340809f07862e2c535909716510f0e08a80e709763e4c3fa8f070266028404f87f91ef213bc3fb88a30ff620ac3e887cb1f020b9416b88cf07f201e4283843d07c61b8c2fd85f50bf2255447a88f70786196c36749558d8649ba1f1c09f0d0225548c185fb0592256430e924b094e104c1db84e507c602cc92449598bf6198405c906292ab2b1c84b8a4491a30bc484b48cf80f20c0c25d8507026204544678b8b16fa26d421380a501ce3d6a467c4bb087a14443fa8f070ff23de43fb811509de233c25d897925b625da467c8a3217204540738681238204cc16b809f014a233c37185fb15e5233e348869b15e642fc57f8ac911a2291c4698a8305521cac90d849d01c211fa42fc0711f751ace929810480f30bd425d8959087a14443fc8f790fea3c1c08a885f01ce04cc04f8079078a192c20984a70e221c3c273831d025a035c357c0b902090cbe30882230afa0fd203cc4bb087a14443fa8f07022a217c0738133014a42e4564885f0d8612ec21e85110fea3c1c08a80e70266029404f87f91ef21a0417a879f0a0e01e422d832f0226062c0c88e23050a090411c82510c92077c1628efb0592) (ReplayFast.packedGroup 6 0x54c1df53098fda18a2064c25f04b500de01b80c89e0b07a47724d538be64c02651c1e9007a05da0fdc2db13b107e60fc8ca7194607ec65841fd9b263c1409341f983fa354c0fc8d6c83fb08440fe8d4ca60f36646c786cd1acd4c160f68ca2a6070dd403e5301a60208240f78d52a60332c40f88ca2832f065c1b95241a4823922243c4871f394bfe25a869b136a3bdc8f052fd8e3a46aa3cec0e90f3942be3b3885b0ec61f6c05290aea5f7214c3af848f104d191e3238156a5f341ac093472f808a1cba97bc16d09ce422a977d03509594b6e1af8423080149e61dc9278a2df13ac8b75191852e26d27c2c4b50d361ac47c242a7a3220a9a969c44107e1419621190548eb701c4211835f0eb6040a07fd06501ae040c08286cd01fd4ab608a8f80a543054c792528fa1a20fd2854c16502c20a12693c5890bbe42a2246c2e301ce123260ccc1906fa349a93ac07900a549be2b5861292b314044ac526b85fe02bc38884e309ce104c254814a9f5f13cc34d8faea2ff062c7d5863d22fd3fb67f6850ca4cb11647a4845aa3e7119c12e4fb1822e05b2376c4f1096a17ec34d8fb10dda035c8f9526395c22b5c930c05313ed497e449802d1265494e380823c910722bc0168882a4971bec11d51f5a3ea23b28e8d1d111f93c7678e809ca493023c08b80b0a43b487457052298d3627fa8fed261162d469e2f58403079d43be9568e9e9d9300e487740db8672036a319c63321b921fe1af8423014a21fa298c02f234e14c47534925821a314c4928ec8a3ef12f47cc45238e32148a8ecc2f30649418638c90609f130bcc0a683208f1f1e3c7c45057815e0f3a350c4bb20ad14ce29986a0a357053c28f50e185fa455a82fc4ef097a438482f517980f200b28b7c4bb207e47fa8abc0f7164540a617c9028a29303a414d81069ec70a547b1513f8d620a845d5512d819e038a887d12d0e2144161508fb4a12712e41af9092a1fb15bc1ac408d8bba0232879cd4f1ad20adc15f8d4c9a9f0adc15e8d4e9a23344405a8cb683eb005c007807a83e707d40f9821103f632e2869c65517910ea61d4808282df15740b750c9834a05ba861c77b0f0a42a60c3800303c12e2607b8b8920fb139c0a5505f852a26d2826c29522ad3e762608f9ca08b0b4c7b0503d8e324522818c2f322dd40a607b80af1afb045c0a546f788361bda6aacd7d1aaa356a750cc7106fa393a342c6570cb63a820c2c68503091dfe3bf92388efb1ac48794509897616b4284877d0d9d3a360af8e8d1ed9405e32c86571d113ffe1e28443255136f6219843915c91ec63d88776997b36f465e4487890e124c1c44ff5a27e079a07fc4c1092603fc1c448dd898e23727e6c1ab23553eee2f781e686ef141408b83769f6f3e3462a91fe9f1b12ec2884ec585c61bd47628ff49ef7130c15086d29e4b1c5c1df4f03807a05f2778c1b7220d3ac66db81af1b35373608b81469b7b080c0ff820119d132f66de8207197936f666182051b790dce39383729a1b0c0c9468eb697e7043478390ba972f13b4219850e93734a3c4dc4b8b88c62e2a5c9cdb1055d2e263618710924b124437847dd829e4272266c427124a1fd43ee84cc96df054c28f4b23829e3ae2533c215253126d616c8fb692ab0b6c08a84bb24563fd478380c51de11e4e34d8792924f035c0809064826f045416d8136924b0434783830c92471d8c68687db09061002266c50f0a22132c8fe4139884e04e43fa84cc9243028403c89809137017c8bc482b89de255240ecf25055d204e25889b4900b12ec5b7419f82c2067a3cec29b17e51ca621490c28d670ccc44d46218986443a2fac4b32099133e14d905e8783108c267434787823e3206dc4b31039028e27a91f6814312f407381150146028476c809f25dd028614480790142036c1a38813084e43221a3c0790512028406d8f070fea028c25e81310a0e055422684ef0a16109c493892305ea201431e875d0dba19e430587a481b704540738507026242e48e081330f3a0b5c0528f03124e248c59786c30e161c3c27186db0dba19242a98247068e2ac2050c0a3022a12f407382890262141c0aa830300f21c5418e85f50fea1fe47838f79217204cc0528f031242249405c810501ae17940508b8881470a24098850702aa01e435980a301b61ca431088139e0e1fd48184621878a045407391c102660b5c04f86208147045425e80e7102642e48e081330f3a0b5c04f80a516da1fec14880a290273c1c3fa881322062db2409cf070fea109c818479d822a42e409980a524262cba359c11501ce0a24098850702aa01e418b831f0e2a1ca47dd87f51e0e42e4099809f014a1acc0514729887a10e45bb46b3863a0c5c25e8fbb0ff23de4359864b212e487c273924900e201bc53346b3878a12f459180710c96041420980d7094e40f409640a38a0e116c5b690c9165e01c4361816b010606440c580a300fa09042c7910520f9188632582a7a1521c3a06dc7151ef5036633d83ed0ce903561a28aad0bca131c82d80d701be0354814810481470bb488e9019032200f403e40a1897a039c3fc8f791ffe041435980d901b6028405187290f3a092c15345f5897a3ac4288842717250c3e08a8c531e0e4762144c079208a13bc14487f5235a3f32144c0790512411486990fd1e0e0c3c9148ed8861f)) (q (ReplayFast.packedGroup 6 0x1acc4458e2f0b5a3a7c38b864d112e188c74d46b382a61f4c3d4400b910e0b2c177814d10e621ec17b91e30d66002c19082c923ea22f4470886b0d6a0a6c41246b38a76150c2e682cb10f6220c17b8f5d10e6009c2a682ef04b60c0c1988015003a01ec88a845b07de2d8c3598e6d1d06380c15b88ad05a63942359c6cb214e1aca441c5490a76411430a487b85960bbc43d82b10596150c43d853b0b9a21cc2a6814d0e36478c351930690f721ec43991e290f70b2c38d800b05e6053419348738596053480247a9911a224c2a4854d0a763fdc3518613111e1a6c95342cb8596239412688c4859721ec46988c505963afc3d4887301ee045c28284bb0666109c28887f7114621fc361817909de235c46d487f88ca38f243dc8c51d7e21cc8bc850702aa21cc4628ebf11a60b2c25d84270a221fdc451887f111a13b443d487f9b520914441487b91ae4484447487390e60b2a3d4c2cb0f5221ce40288e08f533afc46288d30f5222f2438c4c71e211ea68c887a91e1e109c7c648218d363b7a402c331002a0ccc00e84c9119e114489444019122014c48c42cb91da153429d8401118a0b2c39188710d4638bc402889d23d624a2402c8d3118a0b2c20088711042109440284ef0a161fdc45191f51d6520864898933125e24ac20f91350d3620843fb487191ca234c4388931122a109486c82cd09de1fdc45180a30dd222d448e487190d60a8447085f91191135627c83b909a9100627f846510e61004394c1171c79100643982cb118a234c2008893126624d48ff88590eca0d42200c873118a234c3948915126e22541af8421215e188c42b87db014a1002394c873118a234c438888b112e47fc311885510ae1f0c3ed872890e323142a482cb0a8621cc3268e2f11a621c425f887b0b5a234c011801d016234cc43e4871922e47fc42c8765214221c2439c8c9059623147178015003a01f4439814f21360bfc43f824d10f121fe0388c3118560b6456785ad11f121ce00a801d00fa38bc469854d004614ec0588ff723be1a8c439887b112a224c44780710b5a1a6c642487b81ce045416d842300e221fc91590950cae24ca439c54d0a761a8c717887b10ba21e443a80a515421a6c69a42cb918a234c011801d0596232443988a501621c4c2a6853b1fee1a8c457887b10ea217434d80a51a7122be2a6853b1fee1a8c8ef8015003a01f419888cd112a22bc211807101ce02942278c192129233600a801d00fa1c4c743888f00e21a6c64648a58e263042439c8d30a9215347fb86df06ee233446a8873059a229246ac91d07c22252439c54d0a921b7c1bb8873111a225c905888e90e7141c0298872919b0cc419a88cc914b1a9444b88a5111d233622783f0915f0d7c48e8895082e3562452c2dd1f5d0b2e46488e10596234c1e888c508aa12e495587f5021a235430e91f910021eac3fc87c30fee228c27683b9083e0d7c16686e90be6229433b85a10c5a01c443d48a5813e46a4452871f0cf122968c888bd1712221a165c8cd11a62314470841f097236a41658511048a1fe440088af0f861eac8c88fcf114a28ec8bbc2fb0d8645fa45ac5f323b90b2e6d4871f116a0b2c16a8549004636a40f38de903de33b245ac8af1f6e22d2894c07b0759448626391e2a1ff1a6c48150c7a40245dc8f650b585221caa5c4c2fd17113fde26291e29dbf1b9c4518ff68e5310a425f85ad06be1ca26d4c331066a44a2467c3310666132422888ce982330448d54d59822a039c91d4d4f85fa175c07b907c997f12c476f47eb9ad2353c6ac420d822a1faa0f9c20d03e518ae3158da903de32fa244c0e7091142be16e86230de9404608a901087df0cc419a83eea0e70a843588a929fe72a4c34d88371043228c4104f03839e3c0a666c4df09b212b2316c4b91fe518ae10081eb199914a631585290c590dce07383728c0f183430350519e863c9a7ecc1cb25493f462ee90fe937f02d469044b3896616b44df47298e523f62664c0b5180532ee65d81eb19913e7616992ae86ab0d540934c55a06631547c14ac1897a4672559cfd11f3920f605790c6890f01c42d6843b1f2a20f441f8ef50a5e121a453c053114d2aae06b8754954b039c8904a8f924a211226ac4d5230525b61668fb489a329fc4b684d1049a29f24f5c2a1151525b684e8a888d3b1a7434a8ab289a329fc3e984d115011bde83f83b90c46236442b80b520e5134626887dd24122a2427a82ef1ebe17ec4b68ac115322ac435d88d905ce02d437b496d9ebe2a3454185fb09ea41fc42988a320a1134626487d309a2279c84e8b6f09ea48244f889ef240e1c5c4f489f3151e41fc4f588530d3647ba268c4c90fa6134484e8b6f241214745548aa70e2e2a9420a90af155513463e9896d09a142be052907f215e215c3ed90b492db1324283909d16de014c904851d0e2e2b0455e8ab1082a42bc85044d18a0e258c029896c87830f0424b84d121f53dce2608f72a6370d7c24652b385fa4aca84fc0a508460d7c073909f1f394c6621190949b9f1b548ba4373898201c484a406780ce0dca6dad3191b9e068c6da5319836606ac6ce5317988e068c61e5315836e3742989c40902954c46270812aa2d704548b5530f8076038a1aac04306a90a6625e80e905314c360a682f30f6909fe2a085d0832f09f413f8196a617) (q (ReplayFast.packedGroup 6 0x3b9c0c14927886e249c2fc4bb59c4a0c746af4bada1e6355a538ce4914e237ea5d1c16102c608ea538c2bf1bd11e3e218878f230529b638a91868f1b0aa488e4785855234f23b7c11524091cae154872a8e9b4a4433a86cd8ade15b478846a9894e1c3a302c553033229c22bcc4c50e9d14ae23491f2894711047fd44658736413a132c6550bb20f743024263835e450a10cc5810ab206ec3668f4c834b159c0b841898b123caa064c5df234a195c2c087850fe6189a043c1bb237500160028bc5034a3c0c0028bc5034a00f426e846301922f5c5d6818917c2021c23281cb17723dbc2368bdd07ea0f7457a4087810e00145e2818917c22f6c5e886cd03762eb40648bd709ba15dc5ee83f504120f7453681751551021e0028bc5010e06940c48be117b62f443668bad01922f5c01e84dd1e6608645ee83f507ba2bea0c4c46708c6457206ec03d039601ea064c463000a2f1479681a50736382404384dd07e608647724087800a2f145d6825b0946118c234803d01c500e6020812c806b07340be400588c611a40d28005261e2ee2002c00504c62f82002c18903d200d401c8bdb0aba05c40028bd7010e2f2c01c8bdb034a00fc3b987f10312059c23180c906b20dd41cd80370cbe2f62064c5750439021e0d2803f010e2f440e291c8806f15740d485850b7100160c481e9006a00e45ed855d02e21dc4392876f0e9a1da47a881a5010e2f44233846908da00dc1ba8083034207145e580dd000a033480a80c9179d00e60d2818903d2021c5e8846303a243a45eb80390ad214ac5dc826517c205c43b887250a4a00da295c465034914961ba808288cb118c234930e84cb119c23186a884b71384096418988c606243538be0831306241008bac8313118c0b7ca8b0d362a12043cbbb010e2f4c0ff830902ce118c10d80fc810f06245e5816102ce119423184690a4a2ee401a82651746016c0d9825b17b605bc3b8874504c62f843668b0d08da2f5c01f8bad005208040438a8b013a08741e892e484b7118c0e490e914922f5c2368be11a66087465c825a84cb02fc5d642639a66098c2bc8b8a84c72f5c5d6816709ba2f741fa820f07ba0874540425b9a662f745d684dd171615e45eb83f51e6906962518bac831306241318bcf08ce097c234825a831309943b48f510312069479581590b1201445ef8237176914960928bba894702fc5d14265834a09920c4c1a503121ddc3b58265975a08045f2418997aa09940d2846309461e343b4852b202a06245ed8525219200e40178bd721d22e8a295c1a508c6000402690c902de2e8c2b48bdb21d22f5a251cbd504ca06947958bd504ca069429584a3179e094c00281588947128414884a303020a348594cc383da33a265cccb9040208240f78daa997332e466181eb19a132e60f8820319710dfe1bf91089a6715cc5c54cbf853a293a5b3c439087a2d9a65dc46309d12d9621a843d16c91c1e2538707081532163e88f791fb5312e5009275162530762178b428d5315b43544c1992ee24ec02989808a63162429841c78d7e071a608ccbb040207bc6d24bb38d3642aa3fdc4c10ff5233e01c88ce9653130c8a448a589ea2292550c1531f3924de1008ef0925313b465f48e18046238246dc56911b502360f8808c915708544554633879618ca1d4c1d1075100de2b28036877b0bec1de472d807a3f6204bc0970e59248e7fc800a922f0cc470f485f897e217a487d0a91e7923ee8f08b2891f30bec78d48f1897a3dfa472c4bd1ef923860109110853f0a7c97048db80720d0a46bc6f11f3e4b6a46ac053140d234e0cc828c919f15a48cd8156919b158c75348c99192068c0d78dc6919337640db8d9c835706ac46481bb0372312a464c1ab188e06f46e841ab835606b40d78c60917b22f40d181ab1d6122f645e81b3262922f66cd81bb1b3d22d60b180f1114e471c00e80ab023922be28284e909460512453c163001e008c048811c82ef3d540bb8537001e079a452c41d24f1225e6c686550cae362a44ac24f1e7e3caa448ca190d362872441c539183921f6325926a90f70bfc32580af054e49ac37c910e90eb13245b7487390aa41fa412c6b501d21fa23d4c69b121d133604d8cfc8997039c0528427124642c2005c00b1d7d109627a848885971a6c494400b8596002c21284cb099a054c7fb9061002a009c3d480e3025d1ea62a6853b0d4600542a4802305a6079c30c91f51e66368c45346cb82a6147c24d82f52225133647084cb801601e4212811509961334277881f10fa481447d44cd804e153412d82cb0a92008c38a8d5b099a0b5c15b8d551ade0b4c0f344cd9f520b2a265c00b084a0b2c469888109de0b7c40f87f510ea21f2212c8e511a621cc212800b00f212ec365811502620ccc011801d1f1a1fd43fb87f91e0e0c3c45187d10162209443d887d014a2ecc26690fb17e61b0c68780e5092a132c22d81790f523eca43dc4251f1a1fd443acf070419209685c882490e71b2c4704825841a21b23d4c69b10e91ca634d892a8d970b2c7fb815311a615242a18d4123ea366438b864d1b2e239431188f08017221c00582cb022e14142328e3d029a0bbc7ae82f70e2a127419391e310391ace0a691d880170b2c232800b09fe1acc7af87288d670b2c0058ff711a615242a685430a76224c44786a30d36) (ReplayFast.packedGroup 6 0x25ac7638abc87a72d344cf8b5f1686307427a84c11f96470408a830f00e212443af87bf07060f4c3de408d9c9201440468aa79436056651b8949227e28d2046c4c90a3610543ac8be7011a0564119cb8500a62e720acc5f302b2045466487a1058607c455383e1155d056608a8cc90f420b0c0ef821e811b2d345ab811509ea0ee427e40518602097c32a8e69046e08cc1168d211bae37a4028808d0f021de4125815893bf41a483a82dd13be01bc7c75075924a24fa834c2db124a0ba44d1504fa09e0ba416d8b5ea0c317ec82ac2e905b62d42827ca1b05ba28da820d041189541364f69182a083054c6b74de189ea0c3c6f05037a306289280ac1551add40161158e488e831d048d24c4b9ade312c57b4ffd9366251c02989ce9c77332408a8e3a9c1f47b41f6861a9b4317bc36f48218d62208227ec4fd0f7a1d7c3eb90ba9a7f080469f4825a3020d7c41287509abb06b46d048d38d8a234a20dcd5d08360c5494f4d5d9aba386418b8e0e9f1b17ec56b4de78c46379a52cc3b721cd2496038806f14b115fe24384950afd235e962907a8837249472443df88360f7a223c4471f1a4a5a439c5ad097e10ec35888d710e60d7c3e18ff981720e222e8c5d10ced18c691085c50c621c427f8c589030e4b643134fed8b662dca7ecc1ef194d0e4e1c985ca9c4b38941828e189c3f387c6bb4f7b831e337277bc30b1dee3dea7ebc4dd234d3f3e9148a048bef33442fb4d9b860632fa5ddc15f1b35295e2ab8bba85270c0c1494635866618d249bc3dd14ad23862ae89368c6f005c4704633888e18ca318c6370c6218ec005855281ff12fc07f45dba152176a42fc43b10bd209626188249ab310746ac4cc985d24bea1b9c42306e52ae655c80b919913f26150893a9f670a5c150893c9f531b147c64e1f8c1e387a7cfc0711f3b108c0b5419383260a127c7c2db12993e3625386bf20e9306e05a8c1a8d9b1b347164f7f9dca431a7bec6bd1db53dbe17f81829ebf3d1c8f6487d8d8621f27aac0b51a493d4e28086c525d1105e1dc84168c6b14ec2a6863484d728a41af8a208307060c1354f4b868a0fda20bc41720a93d0e18092031c913cfe21d8f8e9e7b04349064f359ea639b2287c4190a1e465278dc46325223d12287d0bd0a1d3c3e7a186149de318fc76f48b18456391a215c42b1fad18d631a83351162002a773cb151fca2b3276fc44120553b0e8e78eba9d7f1c4c2e74eb18c22451274dc2d9166d3a0e72483071c31052636182fd23a5047617f814901e2002c08e414985fe21f405784ab02911c3e391870e8e1b1c3c38684ab20f9013e074804e96d72dac7c94e6d8c96002c77345d78bae139c0b647c9852a1f248264e3d889e4aa270fc6770a3219d2709c42316a5380e3d384951fe1379e20d91928b8f4bd41b385c70c81378642286e88c8f191c73d4dd9887621cc3e18dd1898601c47e4440985fa03dc3618503089637440b692f70292138427384090bae144c2564dd185fa03dc361844b0a3214542eb92b309ce4c4c6664dcfa1d6420c1a846f78d6210d42fd84f50ded371e64c80bd1a01370e32d8d809b7310bc0b54db7892a445a46bc62311ad36ae361912e9b4b4494535428385ba0b341414da3822a0ba47c04d6989c60fc2624c0712125249618f8d68914b11348f241358d02125409a47e58c12079410f47c58d6a0a6c928455f897a312414a80e910aa21647bc8f0f021603142884533829e1482141d13f09de12f45d38f931f321fd43fb86b70d72314c45186f50dd2157c2ec8532850322943e287e480cf0a04141806684fb09f403347cf898a40dc366885087bf188c27a85fb077224943e7884507bd367e29e8f3710a1236e262873725222142323c64711b536760a990608b17152c29e858a9b37058c8bd821b114106ae45e81ab007a3dba6cbc4bd1fd9363614f8eb6997f0a7c4c08cbf15c11b1e34186c684ff14e413f4cd38932126c2cf4ccb999637a41028cd299bb18d411d4cd186660cd4205800a946728cc102820719b928ce66b82091c2918063008a0d05ce28ca40fc81f161918d631f800b0c69332e0f781ed19d9330e6658cd103de330a668cccb1bce08146684ccb840e08240f88cca9ab7153c35f8d5b0051362e12a828e9ab709543474d578a821b14919411da19604726aac04b14a1207e4ff8b0f103e2c226a5c4bb0a1535066e78f1083d707ac1008cd29a7b36b45684d359bc236940f88db88ffb045417487fd214134ce8b185d0992f33140f78dae97c32f846e181eb1bd52f860f891a297bf46cc64047b78c7e1eda5eec0c50172325a5edc53520d12f661df80e2975b01046c985391ed91fae3f590f3175a0ae46a54bd7887a454a5eac07118551c162718705082506e60dc81b51b6d2f4e38e852097a3157c7a54bcf89de028c21890d690271fe43e887f71dba12e4409837d0d9d2f2e75780e720812956358869b13933ff454949919c260c1470e49519d862952149c9c912a20a741498990979303dc17c90cc90a347b44289238978b13043e18f7921220e0a5ddc6511791295e2b08033067d294e61780bf195927264e4895312a2256a4e4c9c914a60a6c52e49c9852a254452b44b7880a115a13cc27909590cf6005833d0c9912be257874f074727241d184b1096e273a5dcd1ed258a4b0a0c1c6db0dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x370401882030ac601441e88bcd039228ec0d98e1904ee09c47248dfb02e21dcc39a82bf06c302d4869841a86573a0c1918a7c84cf0e6479840378cd211ea000c55d0b0a00dc406880f1ea21dac0c380011d4d03262198b6680a30144727836119da0fec1cd870c81131634676405186c233b41fd8089007a0f6c733889106c20fec1ba808919da0f6c7338895074e39842ad841500660cac02885070b6e37a40ad808b067e13b405a8d210e8e39a432b85df0b024694064878104ce1ecc40391890b6a0d0435b81bb0d2a45422dbc03d14cd0f6e1ba83db0ac224dc104872501860cfc05a881b1cb2022c69085b71bd1106e734841b1bd102261fd8ced06c20dd402885071b8215a40448e67018639641d38e6111c206dc3b987f1016a46246908e690e8f19948cb433f80663c7419f40899b8200cc1ba83db126e083c39287b910361d1c04e808b011237a469085b70e1b030c72c45b7874e08bc7308a571cd10d8667683fb06c2393c01f85b686c30fec676870d06c122460f492988e1b00f42dbc0b50a53421c69043618e1a193c1b08ced00a2141c6e08a3d0ad20e243b487730ed61fb43f8878901863964337866508aa398473483f9036e16042db85291f6e093a1c4cdc10ad200cc0b8436199da0fec4488e590e1a0d84028850708aa26fc01e805717fa073c03f43618e1a224467683fb00d601441118e6707ba082454d84b90c9e39642b0850708aa02d488183f91a421fe42028bfd0f8639a42d085d904ca0e2440a836126111c364488e5900a2141c22e447b8b1e073c23d46b383d2185a2c6c0c118e10f6e1ed83dd1cb212ae1cd8e4e883708bc69043fb98e202fc67643d39f922812149d24515dd01562c68055030d023696f89cf052a2cda028c051083601441e9829307f60be472486b3205203dc08b814b0156023416e8b14811b097c3278b4b16aa107472c8455095606840c585c91bae39842c2808c8957267452d806f18e20e9c03d8e61007a265a1fdc29300a21c341fd8e4909561f1e69080b519d91c366b7814d15b9190e0378984895705046b7429387a6484c028811707a63bac31e82ff1fbe21ec24d84ab094e3924386800b1eba029c56e82931d364b7c5d18e191ede488433a867b0c1a15d422a8fbb0762071411d45ab9d4239821e9c05107a6106e0a78d6e87a7106c1e9805087f70b743e343d387f6109456e90290b560f4c32147c785b22ce2321cb371ec62e6a1e9d2df07a516ae4e789d125be3ed2212c11710f5106e22c8e5908362dfc20e8b8c8837116472c843508350fee0a68d6e80a301448209015084a190c1fd85ab1f4a1f1c4d28995091a2bec78487630fb626c68758b04891b2de45b48b6d1f96124424649a580a60a849128afc8f8f3e944ca89a50f8e27044db8dcf13ad1f1e0298afd0f8e26c24d2c9a51359265622488959cb222460618cec8f77265403989528b573e9426a80e70f762d3c5a28a65085e112472c43fb9f4a0fec12f8fa5127620940388c710106062c6eb8245140a06841508e1903a2072c7308dc10b4a16ac79587770ed6441c67648259446441451043fb84be193c50f893f142a284c517842f0342062c72c8a1d1bae11243588a1707720d7c1fd8589011b023444a4643884a0cec80a4425884a3d0c44886428edb03a414a8ab30615109680a873b1f4a2094512811514d21a943b68295165610945974a6994d22a9e4e083e1136d29a616d811500a61dd44c44a2589aa289458e8a65969e2d144cf8b58945f020c4928c70944b286c0298b3d213e2d2250dcb45213e2d62412c73b17d62f9c7d2882514360abc70c82a1052a283a50dcbeb17ce3e9439d882512963ecc1e9429385263faa412c93f143a282450b8825142527b65348a7893672e0c0298b9a933f0d7c6ac4997836e37024c2c07114c9224618092e31c911eee0298ec08c87287c1808a0905ce392226ac99700a626821e9c2af1c31023604d8cec80a335bc1e9808d00a2054c4a38a2f144a40dc42587d1086a396422c8a31098649a4897864b05221ab47d18e6887a702340288d6f02a60c0c1e98b7f229a2e621e9cbe7022a0f4c02984f5230613544228f0721722e3c6d58b3687a726cc5c0841b1b560f4c593441b88b22dec2148e5887a70b9414d841a84671a6c9234159814627b4784408d80a235bc0468159049a280a0acc24d05b639244bf876d052a0bec567408da02a2f9c5f581591436023450a893f1cce13d421a91831cb2211428a8233021e13543dd8ced142e0f542228e4f142615d41ab8071007e31c2119ca1b011a399c5f48bed1e8a3c6c2b988911cd5056680a8ad700a62d740ac82d717ce08cc1e982e525da2c7a1e9cb6308ae3962119c75909ea045426a8b5882b339248c188451e0e470485c82fb130901468208c4b1ade0564827824d00a2399c0ac904f19da08cc82a84f50dd2211478382e913460454073864282b301441e9899f02b22a9c5c289d5238213d49264aa79bc22be24cfcb4d16be378450d43d380a2399c1e9824d0467285421a8e590a2a08ca1e9c24d07a62d444d1904d23810f4e6f083d28f7f13d437443d3932e208c5a74233a5622fb439b8e6b243a3c6c08f874e80a301448279061049a02362fd8a1480a33924028808d154e2f9c5f583d3046617cc08a8cc90f420b0c0ef81f1043e) (ReplayFast.packedGroup 6 0x205690e86a718ce38c40608cde8eff1dfc613480f85d22ed239cc43b0b5a01c439c8f948c2f1f4c30b477f848e1dfa401c2e714111f8e3ce87a723211ef635a882c8f171a6c57a477f80e213423b1ce8713f505b6126816c8e9b1a9c6138d651e021a6c574415995f605645024745927600b44c0416d8606019c38e82c9162e25fc0b6814f0d4a280a0b6c97f162e0a8426182c9005a280c08b816d159e0b6435a87c91dee035c2b0474195fa1f4c57845ff879202c22b0c691247247f213dc24d04f625fa266c1e905a909ee7b18f8b159d09e613d8278891b10d42ff84cc888f0d2c22342c185822d1a1dcc3c91c79049e3318cd080cf019c38c8ae100ce1c4c38c812715c50b065d987e3043b212c39a412780ce1c4c38c84ff05920ee40a787dd022e12344b982c110fe135430d8d9f0ce2053c08b812701c2037c2628f8b21960d840f1821d1e623c44561869118f913563a3921d05ae455c63e8ac2891b053c164844f0e82186c16b8745089e1d0416b814f1aee126430d87dd059240cc42988a30e6a2d04038844f1de2384c0b543b980ce1c6428383b909aa208c4fb43b980ce1c644fb82c11ffe1ac403387130e32479c851899885831c6416a428195aa3e7c56c426b80e22b52132c0c31819019e3898067163609ac08b874d213a019c4c082c1089e112433586710ce6002c40c8355050207a45778071185a30d46198c31049215842c08f4d101e200c1328c0285030a040388245185a2ad419c8aa8850313445b4828116d90b063a6909d00ce0b045778071185e10bc57d42c18e1a1d3430d8117213a019c1648f63102a09147c58a9884d71d3484e80670e261c64160861b082a113c2248671091a1d8c5138a2104d628a455c84c100e20ee404f8c33180641941ee8fdc8ec70b8c55c809f1f8e1d8c3ed8afb13622bba246caa712950b0684e8981140a0b042278449091a2bec98d8b048583281416081368e9b019c38c8519029e04943a6878b140a0b2457d84f50efe0c3c422478b940a04de57d813715de3c046dc4137961a2bec09b83e1076e4844582474d824a04843a685e52472118c94e8aef1e02168c0b5842316091d360a784fb940a0b0695c83b7161a04de27d845f09e6332408a87bc80cf019c3a68137213a1c4c38c878b089e11240058117058220666cf81271ed62ae2160c2c11c4e1a9c40d8d648f17186c3538e270f15019e3a68137213a1c6416488cd089e11243398513220a13fc46a846310320a4414f8d0d03b6019c8ab481992ee13d446a86b112ea0b7425f8fe9103216cc3488f8b129e3c44157884291ab25dc905897a919b186c3a082d7112b3ebc89f897a9073309c40dcf8b055d205630783f7024e010c79690fd21b5202616e8faf227e25123f6c8d515f91d363a681370e2600b450347b9986e02fc65a47b389ea2bd23a6c2c9026e00b43a6478b986e03146c34137829e1c4c1648137013e1e2c4c188090e9904de28c8713059204dc3c5c78b0d4a281a3d8c0bd018630023c5c2a105923ed209bc983026e1d367e48fb4826f48bc42c876517ba05ac05e81368e8f40cc42988a30e6a2b6a3a2c9a31f5e266a3a1ca1f00a62d4226ac4d5127d1d060a78b23093a147239ac4f320751c360a7902f0a391c1e16b8fae8d2b13cc52a4669874a3332313c49b0e990e66325800b02c60e622dad12d0959034e06982568ac7158c2da45dd807a3db22dbc1ef19c916d62da8c9288f715ac23d45b5817a33922c6c01712d1158e06180b51a39157664d8ce308da33aa2abc40b0e0e0db4893447b8f4a11ea294c68324e1132e2ec8ff089572c4c14d897c88f74884384441b86ea1172028c65500a10fee02c883887b710ec5b24399845a060a195cffb1e61072619581c8871314149774361a06a050a1a1c7b106850d5e4ad84cb14dd0cae06280bf19c90a2e419828a857f3b7c24c901a84ef01141fa427181220276058809d1ecd080e704839920ed072660380c3005506260c48c07016a30520c4c0b9017e324a0b8c8750105027602f80b080ff05040aa40519e824b3a01bc37508ad00c61ba8356800722541fd8003006200f4448803100060fec01e805119da0fb4727803307a205c473480371cc2156c0c48de90116027419f874306ea1de403f8dd704c614a20c4c1711cd209c467641718062000c2bb83fb007a014467683ed1c9e00cc1e881711bd208540bd81cb065608ac4df417181161d0404e40038062014467683ed1c9e28f400187431e2a0e22001c0031cd200c40288a3d19da0fb4727803307a202d404e8d21011605c2001c03100a228f46e08ced07da393c01983d107121da43b88f510e8a02d404e8d210006022c6f482271bae068c8a54031806222520b8c22f1bd100c673381c91cc2155c32d803107f601441e88ced0412080c0c48e6900fe375c0d7858502e237a4138c22f137d0626733805107f600c40e48ced04060824730865b07a217642c08a57102a1cd47a88f290fda1e2c03f8dd7035e098c69381890c4e093c6908de905c2401203fc03d00b6070403f420387f60f6c25541c980623c0c1fd4037874e00da0b8c5dd153e430a018ce671b8201441e88ced044600c46eb81711cc2196c0db8f170bb2177473482291bd100c601882030ac601441e881a3119a1da43b98f290e6a3f441b0417187f6)) (q (ReplayFast.packedGroup 6 0x17d43a381e1243a019c56f86a70e3a1b3427f82c909921f4c225812115b6039c31084c31182231452084b704d601dc2f98f7104f91d1e03386cd03c205b44fb47318bca04943e945f583c205b4033850707f2498c03383f90e2607840b682c90bea2b8c152cae1054a1d1a366c14f0fa60d82129c4ff04a51ade262883b07c1078612681e087c3185c03e41e183c20f84341ca03162e3a1c4bf43e1849a0f840a78fb103c205b456782af1a1a3e82314cafd140e014c58d43e187c2078638981e100ce0fe4503871303c22c6c314871303c2141c164805315fa17d435289ca8c53019c1fc871303c205b42838a07163600b428c84f308d60b5471384b500a62bf495c860f076e0fdc19b846f23f61f7a2fac44f00ce131430d8125247211f43a785e50d0642321fcc14f0fba0d821f0c16d0e390a06502827b95f60f8458241e182da1bbc0f0871c84a7112c53041e184f617d40b680670592193c16a81e91302033616e806b1ec60a0475b8d9b140a039c08a8fcb0ffa0c3c6648ec5090a1adc35c87510f42062c30e8105058603340ef85df04a608f43ca87310fe61e0c31481e107f24682341c6830c2d09ee03382c9029e0d8484e827a8beb17d435886ef02da019c164871d0d9a4274016877f1f92131441d861b175601f4843866b05ae016c12046cd8bea019c28382c90a2e04943bf883b24721d3c341861700fa179416e86cc8eff225417188088d9b44fc2e3461780b2017477945ff85c63eba2fac6ef029e05b40338361213a1c721b0c11706c2007497c4361822e4be42c6800d0036015c1b043e589860a846bc8ff3109a125488642818f5a0c2c7018baa84fb27dc56c8429014a2fdc69785ff09d105b613e87170e320b4c18d831d00ce0b2414083e509fe05b21f2c83505de493c3bf42818e322c5a13ec2d30e321c5c18d831d00ce13fc0b6828104fa0b4c38b831d00ce01ac164824709a210ec2688ab7043b17d410e428184fa1c5c58d416d898a3dfc3ea861702d909f616987190e2e0c6c18e831100ce0b243e7827d05021f4c90483e50faa2bd437b8afe850313fc14086cd13fe208c4bd47d589fe118c262861b1efe05b41ba839b09a247b411881dd12a232e2366c4c51efe05b2140c1171646016497c427d896a13cc39a8821108a314c32b907082db20ec231808300fa42b402c86cc80cf019c0a7827d02da141c14092628f7348d4570428180ce0494090814f0a2e146413e816d059225cc4fb87b908c611f491c85e5069e437c2d182808f732b842618adb08be13cc39a826b0be63da4422426b88be13cc34d873521da35d4426408584d62b8a033c27d02da019c56f808504fa05b40338f8d0faa203c26287b8901f1cdc45a87b88fab30cc05f8cb089130454244426b919a0a9437a88590eca09ac8508a1684d708344fb40858fa60f4413e808502da019c3ea871d01962b7c7d88973098627dc56a826b01ce10ec2d68c2f2632110456c47d584fa05b457045c79276014c4bb457f958e014c4fa427d85a61c5c18e8311010a019c2bf87d504fa493c8ab883484fb09f41238a8c84fb09f414d881522ae091c42582e913c109f613e850722ae091c96e89388aff0b4c38b831d0622021414880670fa6171c40d91570afe203c41a889715e2281c583918506e5225e41189f910e627f2407c3111036455c0338085063a1c5c16985c70fa61f3c5bb880f17a91f3e16987ce9037019c04283110e2e0b4c2e387d5249e0a6c40ac24714f51f5603382d320411f3e1238a8a8b8f09f48ab89811f4e20d22bfd2c71ae2126424d849d22163bba13ec9811f4e493a119c09d1571032e71c8eb6810b02140a780cb10363ec4157882c810b032c0b6806715be206c065816d0592021428c851702420494283926312e613fc570827d0bca205490e86a7056a130c1198903120212dc5a9842907fd12de2e383c508ce4aea1ffccff017e31fa119c4f304661cd213ec4ff04fa118c91c847d0e9e1a4494e86bd0afe32ec7a385a314260edc1e48b3f022a027421480a507fe34b213ed21d0afe2b52119c233109a16843ea9047075d021640d806702da032c41682af056a09f436184ff15721ee423184c5096e48240428271013a49240c58936896f186c55c88db0f9e12dc44b427d82da032c40d882d0fa60abc36184ff15721ee423184c5258e09f404e8271023624de04982fb249613a23dcd21d0d4e1ee2119c2330e6923860738fcb00de0c3c24290488e871d0c5b048cd8c462b6245ac4ff2472383c0918f1a909732a405f8c2a9087297c4ed482d984e02fc65240f581ea46f4590481b80ce032c38e480395aa2b6484f89728da30ba450c40f585d2200a065c06709fe0c4418e831b0e2e0b4c368882d022e2c8c43f80f510363dfc065923901c222d46088a88905b019c188831d06361c5c368882d106b2c644bf8823140520b60338311063a0c6c38b86d1101e2ed240dc6a723fa3592407cb9d05d228d23bfcb1716321a5458540cb9b9a045c79b81dd019648c404988ae8da31b44169877f05de206c3be80cb1efe035c07088b51822134439c895c8eff203c3bf8982901f1dfc407893a8da30b4c368481b96362b441738bb48da31a9c3688d7b0efe25ea368c77f13010ffe2148bf3106a0eec368865107fd09ae56b89730fa609aa40cd21d24fd) (ReplayFast.packedGroup 6 0xf1422185570c161eda143c4ef17ae20aa140c071087203fa13ec09f11a109ae52382de83c31c5431e82f50eba189c0c141dd8b8a29b20acc63b0d5244ca09bc43b00e21f443e18f79026d040649381011f0e142209bc0ff10bd033617f864b015e0a9a042c6031a09019e09b808502b2019c0a98521019a2dbc24d8875225e115a0acc137019a019c365414585022bea09bc13700ce033404284ff08c641dc1df84c5029e0484092874f08fa151c35e86db0e121c2c27484031fae37d400b800f205a0e3477982fb01f504de09b814503ba021458b8ae102b226020eec145026e141c042826b00a6280c12689f6828b019c066814f03c23f4c1b082af028a3adc7808c68828b053c06680671fa60d840f0814504f904de0338fa5019a1cec0428507026e0abc0ee82931a1a0a1c4c08aef160a427c5024287850e0a02149c9f70196200a143cd0d0d4e014c7e78e4285032b944fd8977023a2bca0eec067010a033409b82af1f4a053c1fc827d1a1a05143a68980828b07740a2427d855e032c40c41dda51a37dc4b892ff12f505161578ad5248a1d340a241379f4a1cec28381e104d609f409b828103ba27fc4bd811d15fd07762e3805303ba27da13ec9f915aa2bbc743897484d72bec56b876312ed07860a785d683bb01c41f2413792e627dc56a899f15b1042660d8c0e819b0334033930b0212033404282d315f62a2c586809b0c06054c0338875010a32c47dc8cab15dd04260ee8109019a019c28381371396054c43a80531c4e2dc43538a2d00e20d8464641dd821203340338507059204dc5b782d300a612740ee884518a640cc16b8b2313fd077627a86e90dce180c0b74137819a019c353869b12ad042604280cd00ce054c353916515e903360668ae1019a25cc06681e10db2019c13580cd03c21b6404280670a0e0b2409b81090e8646ac26482c0826f28648d5814f09920d846fb8b40821303340f086d9059213544fb40cd821226040848b1b0212021403384ff05920b540f48287052e033483b83bf0242049461d85792472003c2a381dd19760f3c224827c819b2bec1498a0526362c140ac8b17019a112409b4297829e0d8477f8c38850f3e9413ec24d162d0426084808500ce141c13e8afd00a625348d5814f022e13142648355137235fa13ec08500ce141c13e91ab0b8d09f626288d48213021403382c902120efc0a782a10a0e26947da8a0682131a9c28389a5220a389c0848d98843b47b491c833701ae087495e426b877e053c4fb41e1810a2b5a084c14f140d02160428d9d00ce054c1df82d304d6019c1df86a71b32091c0b74085810a04244b94145935a261c14389a6821309340a2808512fe0b2403381e102123b4c13e8297089e0f044e0811505b61dd419d898a852f26ac4d6811505b61dd419d898684fb019c769894b128225244a1844f084641dc825894483c314cc8d58409089e131456789d3138e1ad414b84fa828b0b240338085054a0514220907703c227544e985ff138d05160338145077e13141a7812508fa44dc91c4145810a0a9416481451382270c2ff89ba828b021415282c900ce051413e83c1089e27544e9904f1f5e271a1e0c42300ce3b4c8d983de854b0b240338145129625344a4844f20ee25141e98694828b14cc8d5814f022e113c24e84c5028a27544e3870713a509f60338ed3059226bc4d5844f135a41dc29989a70bfe2502042c5f5054a09f40338ed30ac201c421d86a5010a0f04353921d191a163489d86c99a7202d468546a580ce3b4c22083c520ee32041f8803f1061021613e82a50bea02122b0c0670ac117d603391ab098a1b3415285f500e21a9c90e8c8c8beb019c15285619da62b5227dc69b09e627221e0c067077e0d3c09286db0af10d3e03384ff20ee0efc2628121024a32ec1f3847c854b093413e410980ce042213ec06709fe0f0413e83bf098a0484092847d24720f9c1a790df197509f613e82a5078211040338ed30d4e47f46858aed00e232342c6913b016a34e21e0c2a500ce148409290770ac21a9c1e044f9816a030c69842a580ce0a9422785cf09364ae425bc4e31db50f7e0528423190234c42c6913a854b09f41528b1904fa0a941648adf209e44fc58b4293904a0a4c9128aee854b019c227907705920a945718a070d4a2c6a152c2c9054a0b243bf84fa87833a4c0618d0a81eb480c07a42bf99e6030c738427d80ce053c299844f23561314135d1fd1e1908763f3810283c3019c80d84991de105b60738f72823b0d7c21184f90986039c052909f06e61f6436483c08213192c15f406780ce07840b6897280cf07840b6850702121ee40f0816d043a09ac4fb84c500ce20ec0a783610c360e6c8f68f37023909ae10e81e102da09ac4fb816d00ce04240f0814f06c248245718ad707be2b62135c16d0bea078456f421d821217d40f0816d043a2b7c4fb814f1f62032c5708adb15ae2b0c35a86ec843b042409185f503c205b403382c913ee2b5c0a7836117a6482420a8adf0bf62b8c56c86e9119a2a3a091c4f30f6504262fa81e102da019c03584ff0e3a1d1c10e84c51076478c398807d210e006c02e86171dde1ab437c86c30d821af4065874f1436035c091810919761a4446b421d83c205b4570806700d605b40f085f515be0b241358adb15aa10ec10e426b82da))) (q (q (ReplayFast.packedGroup 6 0x42c14d84c302760c8441682d700d61cf4860413b85a6054c09780d7053639e435a87d306261c5c0858aa102762c3c26285e8827728dc39c8a2281df26040a280ef0a0e171a077c145063e26040a9810b05a604bc4c180d70256043c19082d7218244e442c876506f21314963893b01de4bcc09d43799d6a251218fc15305a61c5c189c10b0651042608480b9017e32620a2d04502890ac6158812c828b0514589814515a205144c0876f140905168228379028a0c4c59c8a0d1046263a189c14514020c4c0a2837924f90c4e1bc8145128e42244e84145828a27d40a2855709760de4169807906260c7a2abc37905a6042c49e899300f24a143504145828a155c2d7829b05a6042c03c832105ae239406b8129021e3e022abc93b0c4a0de61bc8acd06f22804169810b24e605141bc897d217217a45888761098e04dc575437986f2155c4fa4379828a0de42ab85af89763ce47c987f9069e27e22abc2d300f2042c7d6437985a6042c17a832100f224ea189c2d71f261fd478386a123822842158c60f21a905161898145029a0e8c1588b13074605140a68313056245f4566897d140241bc58a42b1856213bc28687f518a628145688c4116350c4e0a2814d05a6042c1bc927306250de6589917d159a0de44be431387460ac458b8a051b4a2b42158c079127627fc89e89f4828b0b4c0858f8905a61b3408583290e361bdc19082d7056216bc0a28a3085630e8c18986cb0a62155c15846cb8d962b4c4fa882312e11bde095860f1b5204bc375928f2002010c77046cb86261bdc08886ca8def281c8088b0e8d9b042c1698fac8d9712ec358884f086627ea352c7190f451a5606784ac8c7701dc8ac462d93f61bdc4fe4627a18221543e88f790f3206022faca050d42281a2c3c7af1ee5148e2268f4a892f161c24b44858106483c89588dc86af042c940431f82160c8218ad0a11e0e1fd47578afa862713b471442b193ae2e1c4178b3a82e328049688b128217044c366810b1b620aa44ec83151b620b4c0b881530a4505c60858db105520c540b8831305a61a9453c82b10e1505c615482d325261c54975815302e2187431d86a513b201e41ab431389de1e6c52842a58e320efa085c10b02a60c5414882a506260c7c5028485173623847fe448589de1e6c2fa8694863f054c18f8a0105220b7c3fc8f7913f61d443138473952e035c316431f80f21b2a189c15303420b4c1488fff0c1e088c189831f129628c403784ef1b2e3d3c06b83e2863f04544908b9b139e2e3c7e5806f014a1214766431382a606841588a0103420b4c307822305be1fe47bc8f4f0ea20f0c88d8a9685630b4c307822306260c7c0a9807905623d3c1fa83f707860f24226812d01064b2c0208bad08e6000c35e917d056e3832152c31502160c7c0d09213056105c6189831f05a636a430786eb04463aa42b88a6c828b0a945cd410b83420c54169870b02161cc40a281a11626260438c81711bf9051694981451402148e38c91d4828b014c365903d0a460512365cffd0d9626ca2d7d2d11401042e277850705221d049498751097a01bc6cb85d71f26035c3fc8f79021616bc316c4bd1f261fe43e884ef070e18b41dd475192761d3627792948e831d047858a0509de1d1e3cd8b1a8e8313bc25d87411e16281c35889f513f60b9c92e474189de1e6c16f87f51e0e42e47858ad28e630684158470b8c1e4b5c947431585a63d8418a46cd85de0ac218ac3151b620aa4527831504962c5a2d7cb130bea2812239c0df05523d3c9528e8d175a3c4407c849b05da11ca25ad14d15f1065e0cb81b0862b0c5436681531b620aa425a8f250b5e27644118a508b5f16bc1258a028b5f13142838053104601d43a044b5862a1b340a98db105521a9c25a89d910462924528869b220112d635386cd02a6092c8fe8d990e2e20d218ac93b0d9a054c6d882a9096a3c941df83150a0e171c4c187d305d2020c42544b58d9a36c44bf82a9129e054c16982910b5e25ec25a812b1be6139c80f89828d9b36c4398829105a60aa43668a4b04962c42366c4ef0e16276450186cd087a36da398cdb10552253c125897e8c43039c525862116211c2e03c926d1df91c1e029882316591be61738ac08ddb16540da46e7a10a37fa366c4bb0b5e3f9c53546cba142039c95146af89ca0fc20dac6af036a357235ecc75017e33ca357cc4503463132354c3ed04451a964f689dc8d2b253403c89d68c6b341c3708d0a8c5b1a449148f1f13f1189e276843323ad182e358869b24462a4a2ffc4ef0beb01bc2ebc4bd01ce3dd48d64101886e16b42fc84bb020115862f0864c8aaf14343fa830f054e283a298c9f5054e281a290cccd0e21143e38d90f48a133b5c56c44d5a36230e2211c6af15d909ae24d86bd0e9d06061358181084511f6578833718922c1a232c229044e2e22135c0e90f8906a6277826a81b713c406d4051835a0142000c1a90001115e599846488470a6c3de40cb9a1a032a101c2031e61107e2a8863488130bb43c2440380ce49021fcc4ed0a1d0f7e21d8dd0879f15346ad41ab834206aa0d3c1a70a610f065dc9264871b02bc00590ca86ab45ec4058cbc869f131c3ce42c1978a1fe2153d03f1fc90a968448b3683d707ac64b4297883e18b4964900e852713bc5b540ff80e203fa0acc63d02b2) (ReplayFast.packedGroup 6 0x5444f0420f829e27ca0ecc64f077e1c740ec83751b3e13148f18197261a27820ecc4c5258e002c32783bf0e3a065c5418dd911664c344f94197898a141c1298a7d00a6054c95084d1032e2a0496381d90b5a083c038811d20da2a42107c96f10e625920ecc25314fa054c0cb82a5254213144b58abf154a2b3a0cbc25314fa054c26883751efe186c15284c516de141c02984ff08c62a0496381d91476020c2ea889f041e01cc0cb8c6083b3094c53e82a902a613441ba8f7f0c360a9426291e300ce13fc23192c70676038409590d102360eec1e083c3003641ac0ec43c3855220cc71690ac877708c47f1433b80ce04ba129c50700a613148f183bb059a045474382db0eea25bc4b1886112be0cec36182fb12d6094c201843b12c10eee91788551ef221643b2895d05c6039c91b435786ae0de21dbc6510ca63a221d1d0171d3a197c74843799d0a196432e8e9486af195c32f8e8a863f0c7c05a80bd19b50c7e68d80c319210c4e1e383f2861b187c98042d385520c8215dcca703fe327a13ecee51a81083e6b18a8a83ef35146ca820f196d051658d900d1409043e44288870051042e2558acc81df004401380d10515032606481448127042c04980ef05a6054c9404093812603bc177810f140905161ed8b73085e2dfa09dd0a90c09043e0878093162504d635c84970de1043e08784ef01261d1a087c1350126043c05084ef235a1fd478382d301de0c4c09d8afb022a08345e5827d160904ee58b824b149d04d64c08093821e03bc177813b012604d45004093812604ec08780790289064615183bb0d01051625d8f930ff23de43e187d10fea314c07782ef021624ec4fd8a070bea221c219907105ae18740a281910d2207dc4ec818b1e7608ec04885db052f3c7c07f89f883ef12ec7c987f91ef213bc1518473222d064635882ef110e447c36782a30b4227643c6818b1e76212495b9257047602442ed414589763e4c3fb84f7245227fc15d8292812703bc17780931402043c09d8093026b49d457b409381de043c09d82d3062613bc03c84bb1f261fdc45183790ff23de408582f121521b0c28182ef060605144fd8887096a0d5c2fd8135155a1b8c4ec86910322102439592cd1dc21b6c90d80931975051625d8f930fee228c27792290dc627ec2fd84b48277051407782ef140204ec0fb814501de0b4c085897d21ea1c6c3078fff0a46208c5c8811d16e904ee0a280ef05de28040fb814524fa0e8c16989c513a204ec429928283ef0c3407781f702160bc485482d3062605140878297076e174c04186431cea0c7c53b8fed18c10ede17886c3032221240c584090e561504343849d1df641ac23f431f8ba6020c3218e751b22318214bcf491c820a5a186c14512f90a5e23186c30a063d241a285e51d56047c1e490e309d21b6c29641f781de05141778a0105a60514077831303ee0c341d186c322fa0a5c31084090c961b6c90f430d874626a44e689c50b5a10ec08a813b0ebe20dc3e084b3092a12447fc813283ef03bc0a283a305a607dc978829796122c0409d875f041907de1d1810b05e242a41698313139a21dc4e2811508be13cc09d875f0fae4bc44de8429061a43ec27e861d01ca0edc90f88d3065e3d5a09dc69b09e63b74451813a828b043c1698079028a07dc18f860f1ffe088c29183c301de0bb417784bb1f261fd462984ef13f2281c4fe8071070e41c414b89d90c3a16840b98f3b210e40621e1c07901de0de6177893a83ef051427780ef05de0b4c0fb83790c1e088c79683c307ee04b420a80d72046207a0fbc14509763e4c3fb8edd09de03bc17782d306f2113415880d703ee207a1bcc145063f03bc169810b0a1d051625d810f1f261fe403c80ef05de0b4c189831f028a24ec1abc9f9026e280a18fc10b01de0bc485486c30a06043c0a284631e92131c1a285e523c6047c755835b0792438c95d8eb0828b0b4c07782ef021e01e40a289fe8627042c943414589763e4c3fb88a31dba13bc34d813b83ee11bc37180d7066e17cc1f1410f81de0b4c1ab40efa08a03bc568814501de043c283813b0afe042c5508acf063e054c169812f01ae0c4c3f08379098a4b1c56289f5023a2b221bcc82314150c4e5088b2501ce04747b98b310ea6110476e861b03ee2cd209dc14501de043c18f81530a0e1f4c38389f4821f03bc568814501de141c087893d00a62622087c14501de054c0858aa1159e0b4c09780d7021e1f8409d80e1131904ee16986eb02a604ac08c87d302162a845678df910da261c014887321ca262a087c14501de0c7c4c940efa08a051407783130e2e043c09d8379211228121bcc15305a649b41bc413b821e0514077815305a6155c09784c305361ad40858aa101ae41e44fc87391405043e0a280ef06261c5c09d810b1542054c1699209021e122435d832105ae430442b87db2112289c51a8a2909ea17ec6f380b511b112265c38b95147213d4244410f828a054c90480ef06261c5c09d810b15420a6c2618557021e035c83c85ae821f042c0a28aa101de04ec0a992090aae0c4c38b82d30252043c75a85af8c5a20d22abc0ef028a0c4c38b813b0a0e1fb2189c15305a60c4a09dc2d302a604bc06b812b021e1f4c189871702760de475a8a0486f303a451c8b7921723b2c7b9413b85a6054c09780d701d2)) (q (ReplayFast.packedGroup 6 0x8c0498085002a15242a1853b003a478c7fb80cd07ba21dc2638361122207cc03e86150b9622740388c82804721ac0668085066200540138023003a065c3fc8f79041e390424080d702da043a107c6e50109065e16f88ec81db0b3c14940cd810a478c24e85490a9a3d7436f8376810b47d4005808501da005400e875900fa14ec2a181970b9603342a686a306623a7c6468e81024f0df4126891281db0214005820f01da112409340ed841e14ec2a480ed0c25083e0428923032e083c1658e2e841f03340cb80851246019c2a6853b0d46002c2c1820f05a6244c48a85fb0f520b3473242d3810a248c0cb820f019a02140338331059a0b4c2fd8f971c960ce449642d3810a019c2a6853b0d460cc449582d31f35083e29d80850016160c06680670a9a1a8c1f7891d123624342d682cd1cbd0336066820f032e021404985490a76185449183ef05a601d400582d507b61234222891485ab0214283869b00a60f04447420f819a43fc484419787860212066c0850016065c06680ed11fe246c049824700e903b61078084819b0f4404280670a9a14ec3518549019a184c16580ed012601d44568e65040a3412165c53b0a92184c042806700160cd42228ed505aa3342076c909120623f40ae8906819b0214005873b0892334430e80cd01da1c644848903121623f48388811176503b6066800b010a11241e8854d0a761a8c19885491d023a4c1eb8ea30c32024c8e840cd900a02160058335010a0b2c17880cd1212240c47f869b125223f49088085019a2424481869b05e223fc2a6853b0d46152430987231eee241a066d1f505960bc4066841f01da24748bc888c81db0334165800b0c7e0cd490880ed125a24a448a40cd85e20b2c27780850a9a14ec351800b066215243098723049a24cc49582d3123612ec8bc8e811d460f5c28588930ff203343e8893520e621e21f7c78b123903b616584ef0976334420a850b0fee228c07642f183e6005419a82f1106210548fa88ed0a9a14ec35185430b9602143918e9f059613bc25d850b0fee228c1f789071af224aa1f7c5ad049a23f2165c085120a0b2c126892e859707cc1b0841f123224c416580850a9a14ec3518549125e184c3918f76810b02141ee89310596024c2a6853b0d46002c2a48543080207cc30a83ef087e3a5a200c08507ba24c4165809300ea153429d86a30a92246430c809b1a090f7604980750bfa180c49781f312310b4e3948932810b024c0428023002a152429d8615004e00741694085812614ec00580150a92009c1998023003a0214899861905a7471c169408580160cd490881f3010a024c03a85490a7618641ee83db866224b41ed891c87bb024c00a91df09de01d42a6853b0d46007421c850b0fee228c1ee8af5123e1a6c3588bff10261b8c108807d18190f76049807523ea4962042c09300ea153429d86a30a9224543d481f30c32243404d808487b7026c8f443c38016065e22481968783045c0a7822086c31004498434f80160cd4199840d013e141c00a801d00fa0cc40aa888b00e210e40f98f91018e30b4446867107ba30ca178c00b06620cd48ad42d5845e087a169c09300ea005429d8f3319710886033812a843f330c10ec21f00e9083e0058331066a4b4a0f9c00b0886065e31f8cd082df3f646a6410589ca112c1f84101844207cc03a40fd8a0629d203ac0fd0592065c03a8a8d12ba2a2c25e820f14fa13bc7c9829303521fe4348816f0fa21f0c7bc821d14f61b0c17789e101ce22045448fef1e9229fc7ed85f9020228ec14881050812062c2d3421d832e2a3403a876f0439083e07e830305a903f64ae80fd069e29f41b08075097a3e4c3fa8f07041e039c106811505a604cc04f888115622af4468824b14750b4e0738075097a03f41a78a7d06c23e4c3fc8f7905e201e434082d314750eee63c8f92869f0d8407e862f22ee48f2160c2af03b503f607e8a7d14f6417c03a421d93c201d425e8f5d093a3e4c89e87f90f3a2a1207ec30300ea12f410e82c1029a03f44f189f11f263ce43fc834f13c9087603a821d05810d860cb8a8c85832a2c03a84bd1f261fe47bc812f01ae2ca453d4197832e2a2c411895c832f27844ae82c1032e2a14450833b829a045c818800b26190b0653e8a8b054b0a844b642538976476a0cbc075096213ac28687f518a6065c53e91ff1515087603c8a8a832f065c03a84eb0f35065e0cb820f85de27820cbca7b1d8601d65438067041e29f40a98a8b032e087406b80752272455416b829106410876543820f14fa054c19d420f841e2a2a03ac0751519083e03a8a8d150e0b74166820e80eb2a1c10e8a7d00ea1c4c317407592ba2a1c10e82a5029e29f44f5825300ea490c4f8425394fa019c12942a594fa019c1df825382de1a9c1668e6a843b2a1c0a992a10e2e1a9c0b78d98841f3ebc0cb41d980e2440c21c82c0832f01d45424151a45e47c442a86911ef22aac91c407580ea13440a7819713c101d60a892a112ba29f412684c514fa01d451d82a100e2054425f8375032e07644f78ebf0e76279c4f4821d0d22419c8bb89e283b3019c0a78361059a30a20a8c19713c207644ae8a89029e054453e82a100e20dd41b0883882a3054415241d9832e131432781d912724bf44318861261907660cb81d9041e1ac424382a114fa) (q (ReplayFast.packedGroup 6 0x3de43e884bb00ce191436182930de61a447e786dd0db606a415a89d902763f6c4fc834b10e106a636d863d0042062c7d5823b01223ef40fe83bd05e105b616f82c90542012c0b487f90976019c01187231ace2e4c3798fbd14c6035c32d914e82d32b8c8bc8a06809712ec03382c90dde1ac40b4871f00963e4c35081a90fea1fe417185f318a61f4449d86f1244e18742d086570cea008a0b4c09309760b2447a893b05be298c07687f90c061a447e787c31ef227ec7a48135850227e202ac6ef097613bc16f8531061e1fd2025c6b10dde12ec27b80670592230c45f89f712e61c7c27780e700f246b40258bc1052606a43fa87f9158605a4349869918a61fa47bc8d670de204d4340829f0bb21f340c5877700aa35220b4cb9302d2024c18c82a9063605b46a28201196d05a64fb8da312e500be017816883e307c410381ed1bd507c672381f11bc50de62bb817e86af0d5c32d83788a1b15c433b440d8b3e07ca04cc1e301310236033808d15b907a60f4840c82ff07a40bf401583d200521aac1e906a909f60f4827c80eb43e403a42b1856201d2285c6a900e9024e049807487730ee403a45019c3e01d21ddc3bb00e913f60f48f0e89e738f403a44d18fca01d225fc1e9218d12e60f48f26896b07a4405417783d205da259c1e920a10d861b08074895707a496a449783d23eea246cfff00e9122e0f49174891307a491e432f865e01d2243c1e91bb911ee0f4921688e707a48da419f833e01d2237c1e90c3d117e0f48f1888bb07a478944478c1201d20b9c17300e9085e10b8074842b085403a4213842601d20f2c1e500e9078e0f1807482f707a40bd44438c1e01d221fc1e90c31079e0f481e68447088c03a44238c2201d20bac17500e9107e30680748437086c03a440d9fea08ea204c71306ed100e1038cb088031004102820719ee34142368c9c82db024c0b644018aba082469d8e4b08da3992175c4b912e903f617586268017002c07e413b801604ea054c00b01510566005815883c3002c0f043ef8016111a1eec00b08f50f6e005848a8517002c145438980160e221ebc00b0c610f0e0058fa88777002c75843b580162f221c3c00b21990dde0058ea88307002c0c141c78016071a1b0c00b0c0d0d3e0059034868f002c96643358016170a199c00b11950cc60058eaa861b002c91042f1801648c2174c00b10650b9e005834685ab002c3da42d380161902165c00b0f490a660058f5684db002c790426180163b82107c00b076907ce00585528053002c01441eb80160084353847920c5065e25d8e2701d905b603a81770619050e14f8d9b14b9049e005802115a60ba498689f4821f019c58a82e905ce28041778acc812b025409540e99ad60844656406d8126045c6e688a700d9032606680c9083a109c5bf40cd885210d421e8b7a81932e342198b7c810b126c25383b107da0eca036cf1304563eec45740218042230406488ef05ba01b443384bd010a0eea064c06d019a032444240cd819a01b2064c0c91172417c43340cda2f223a2064c6c302c2059417e80f7051d021647482a110cd01b646f80671775008603680850622024c0b181610042162c11d40218016152c012806d010a0c6c00980210a7a153c188890f012601d40b1815f02ca34d43f78be104c222e2042c15f012601d40b181ea80db024c03a816302be45ea011c02300da280a011c97f00462c644118b168047008c588808515be1c5c0368a03162e2dbc43a897f09362bb408e912f16050216341806d80460f04588402780ce053c8cc4023962e002c0368b190046280c0138adf12fe12f447182a10abe2b3c07b902905f235f458180ab014e109c28887f90fa21f0c7bc911f0d2247f496680ff15d901b64bf802715be2c5c0368955140501b60138adf12fe2c5c15084bd09ee045c43d8b03084e14443fa87f90f2e1f447bc8085159e03a45948ebd0e661ad479c8fe10532035c348806d15da156478f8b0b08be1fa41b185b9101a3d440c382d904d9021601385070d860bec387864b1606187458b8adf12fe12f427791791f261c8c50187f50fee353c08688a3013e3acc96d83f90d2247f45768f4915f1009e0138a0324ee25fc1818b1701d2141c25a829b227a1ad479c84231615009e4bf80270ede2b3a013c97f022a039c25e809300ea008c58c84ef1f261fd43fb8f07114604cc10690bf013e2c0c57c8ed911a22bb45268387162d008e1748b1701d625fa00ec00b02c6259a00ac61f043d002e013841f010a005400e91e3098e01f424e8ff70016008c476815506c213bc064888911fa21bc79c8071070e23cc61c85d7113242d438f40c9804602147fb88ed00160d8416f88010e92055400a801d23c6131c03e8027005a2174445834f1bed009e0428ff70016008c0428723004e478c0428331002a150c29d801d098e01f406485cb08ba3a2473d81271901009e01187230a76002c2a48613010a241447f8907200e448422e400b804602140058ff7004e055405780850016008c7fb802702aa0ddc08b91e3093a1404199814b0e0a21fa013c53b0a8602148f184c703e6172c0668331002a007403e849d1fee008c47680270286363c6bf8c39113a0df447e91791115009e01188c503e600540138551071a093492f40cd810a3fdc011800b06661c8c899871e8047) (ReplayFast.packedGroup 6 0x26e31f84490e7602b41158227015e065c04881bd0cf219dc38c809b03ca058c0b981cd0b7e073c00e81f303d2095414241e981ea032c0f0ccd918b6030470d41dd89fe1264254849f06ce34cc0e681cf094e12a414680f50196076691f8cd90182316a04dc4490c7e02440de86790e3219dc113822b03d211cc3198091037a0cac25f918d012206f4251809b08f506f625a82148137019c02080450e5e10049168af50392026c0de842f05a22d020dec20719f9065e2bb850c82ef05345ee802a82d3126c771414d97ba1ec2099c56d1a65049e6b58cad0416350a069c0f701a502061ba8080824b0a64388410f88ee1a9a050c68b1b25023682d82f080fb1b0c147406d837a06e2025ccad016a343a016c04b00ce2c4c025806700da2b7403e8a0102aa00b203ec067009601b456e807d021e01b4033804b15ba02840468acd12fa0b2416c82ff16260abc6af86b509f604943b68ef716123efc575410f8096019c0368add01422b340468b1505c2043a050c04b00ce01b456e897d05922c4c15080a11f6a2c52050c06d0d860bf407b80a10042133431e908b0db6049c099821308ca052414782b504ba0c340eb80110cee0a6c843413380ce012c0368add05fa08ec0c582491495049e010821711ee0d82050c04b00ce01b456e897d01420a8458940a18096019c050900b15990286033804b00da2b744be82d9021e0bfc12f89b50f4e3de458982af01421cca087c04b00ce01b456e82c917522c52050cd190166336203ec24d004501b603e80a106220c74025806712fa024c164871516262c54087903310a6228c39a8b09104605a40368eb90c56127413e40a180fa012c03380a10226292c090c243012502860508093024e2fc45f7832718ee048422e8cf309d202d424b80911a49049e0258067021e41740a68a0105ca4a6a050c04b00ce0bcc50082d712fa47043b382f505da216c773407d832e024a025c12700fa04cc0bb80a10095065e12380228143024c08a8021130212f4073828700461c5490981e117262b44586905d1b5a2a74050843315f505de099807d0126049c164814d05ee260403684bd02ed04ce03e813302d2053409382f700da12ec04982c902ef354c531413380fa01e408a84bb024e024c01082c905be298c3fa85f30bfa354c3cf802303be1c5416182d703ee0ddc0ee8176824f01f404982c9024e012c0998b1b09760b7c53182930ff2180c3488e270f863de457e8f4915e20a043a6413380fa049c8dc804a824f01f4177812716362b4437c8980824f01f40498021024e0cec0cb412780fa0bbc25d809309de315440b8127251203b203ec13300fa05a20b6c7f90f861fd4086807120ca0d7c52c838280fb01f457082c902da2b8c3c981fd15b505b603e8ae109760b2416f82930ff21a4490e87c31ef205b456a843901fe25ca0b6c973098e3c7c3ce81251f622b0a099c07d15c204c4099414b92e61ffc8078ad5084e142203ec1d900fa05a416d92ad130101f60a5816d04a20c0c0108067059209ac5c982b5049a03dc17e86c3004635f4122863d03161bcc0558a63051e08ec1868ecf0be6084c008867703ae01f414dc3950cd109ae0ec898104a209340118249149e23e4135414b84a21bbc126814b004509ae82f8ad084a30764181806705921334128816d11ce23ac4c08b1b0e3e2c347e082dd18f62e9c5318f990fea1fe414e8d9b0d2e1a7c2f984910d72314c3e186f50c3a19542ec802320a62f4433a842b0b922bba128c1d908d6239c475898105062c6a0ecc3030266094421381d884a309440ecc1d91f821fdc4518d7920be0b241358fb5049a008c0a58acb161e21f457f425183b23f043fb88a31af2417c25d82c9052609ac7da88010f56092418582d70fea04343cf84ef0606133412680230042052c9448b0f149203dc36190810c7a062c7d5830d051e08ec04f825103be084c16281d709a601ac75683fc83b30764164826b097609340118fb505261a6c0a5897a84d70a84135898305ba1a82135c1d90606032c07b90b51b3507668bc81688297008419d82c90296426c16a80cb05ae0bfc58d898315a612ec3be8ef70eda1f243488f5b15e1052e09282c909de052c58d89830976417c1498ad30d2240a478f847d0901052e277812500420cec08b806705920bfc43d863d04d6133438886db095e1d3c1498499093a131c348814b0902027c19b81d91e022c148498aee83b30cdc27782c91f261fdc45186e90ff21f0c3fa810d0526193c34981d910d221944bc8975084e1aac1af8417070217642d28bd083b317cc34882a1066e1c4436d802100ce07641248a4320be0f5c5628677211e245c22a420d81fe2b520fec021067625cc25e82c91f261fe414987c31ef21a440fe8ac3233a0b5c16a81251e3e2b5479c8ae083fb1a44010833b12e6045c84c9029024a2b6478f842715aa03fc57041a981c2011a0b6c4b1097a25ea0b4c04b00ce05a4500404b80ce28040b6804b140d05b60338a01127612f404980210592298c07685fd1f9e0784011416982662812025c04b140904ee14d8a04826704cc49d897300f21d12099c04b02d20b7c3fc8f790fea3c1c09d89f701ce1a0452080e723820454172820d05ae04cc5618ad9013e425a09dc06702aa05b48bc82df10021eac16482a106160b5c02581690ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b20f0c2cd03be3e4c40087ab06160c0c06588f9197d077e25e84bb130104d64bd905f159504a66c9812c8073141c01c812901ce3f043fa8f07104d04a601c9179130100e650284ef05be1fdc3fc880111461f0c7bc87ab007235e4759919113fe27d449d908109c6484409a403993fa0b7c40087ab0ff23de43e187f7114613bc2818303059a35e4759919113fe1a444fa8fc912761b0c18582d70de61b6c01c8f4913f2109c07f403989ce0b7c40087ab232227d43fb88a31af227fc2778eb30ff23de43e1830313f6467c85f803903c624ec010802d01fe05544fc8331025100e6010802d007209244ec41dd8c66118c26392971ea61afc1f78335108103be00f80ee835700b446341a9812646da0d1c68d1b4105460f38092829b45ec10d414384c204aa033ccbd044500e60c5803919ba0d840ba810080a70f04029814d05ba33243d0811500ce0b3416181df061e21143df85f3043d014e0a681430a0e014c152893a829b0f0400089fb0002053457a82e315f64afc7c2414d80020f044fd8afb02a225da0a1c3c1140900061e080008073150429a8f7a800300e422783c500ce13cc1f880011e0a45ea01cc44f00ce07840d48039048a050a01cc0390b9213240d481e1034605340ee83d31f9e06ac2618a070e9618741228500835725b44a641a9889e00e426281a9004207a20d4c1a3127607840d1814d03ba0a840d4807112da288a0d4c1dd0346113c0f082a103ea130c26281a9029a019c0d586d3223e1ab451183e11f3a28aa0d5c83f0a5e040c12281aa83eb130c34891ed247227f44fc833701ae1d6a0f4c5c90c7602320f0c1a31b3a27da0d1c1e103ba208c0d141e180ce113c0ee81a303c236744b941e1a45e091442a885905623de43b280d70eaa0d444bc41a3889e019c0f081e9077218dc16885630122068a0f4c1e1089e019c16685632276113c03381c9048a02120f0c14d1b3a2b8a046c345011a17920eeca05029a2c6c6ce806715c20b8c1228443043a077c1668e3a8357035c15841a3843e121c8bd4197818a0f920a6cebf0936113c389907717f2019c0a1814d032e068c418804324aa3b6a0d1c3eb1979065e2278713007243dc010863d0cf20f7433d414d889e2fe438990771d7e126c79684b707e1050e22181691e5a088a01cc44f0072132426281431e5a05340b4c44307ed050e6ce82b51b3a019c0428039099213142448cbf0d4e020c90e814318cd00e6227803908860fdc7a780670072021622182228073113c033814d197a05a46bb844f029a053c6ce8085010632fc15a803905a2050a042c067010a07d41aa40858b9e198c97a806722f619b422784ff0766021424f8271013505a62278067029a45ec2b1809106a9053622f846f07ed050e49287ba817b31c464686e11911007602b801c8097012c05e80c3191d03d60b9822281372f740a6816a8003026c224863f00022a8c38c840f079a17c427284e308220db41b784a700ce058c07a82af1e7609bc0f381a30d1e1a9c099c2f1025903d603380011dda112431f841106de103c272812301361c345518719079a17c41b684a709521cec22e816303462f7407a4123a0d604b207ac0f525ce47340b98255005103d607a83010196316a04dc09b0c7e11240008aa30e320cb4386894f149e291436c89d8813718fc22480010e1a2a8c38c841106da127c25484991dda1cec03384ff0342020c04d8123028619b409982b5197e05a4112819718b2318c3708c66832f277c68c80bb1c3505a60d08cbf01064c5c0628db48287068409182b5034232fc0368c05018605aa091c197042a174204dc001089218fc22e840e807307fc61e400180720004048806706a9022615d82051a7d000605780010456024c39d80f50892032c1578e1b01863362000c09b03ca18fc22481630286068c35f81630c7e026c0a1844903ca068c29c822b007202bc113816909520d9c203828f051a1a1c14884f310a20d4c03382230be6101c279809308921cec283864f011200040d581dd059a1d0c36881230c162b820eeccf1018639ba0d5c2cd24390006049806700023f3c0d582db2439000672f8dbf1cae39340008dd482d308ac1138039011205a20ecc09102c600741748d8a8113024c2248067044619b483b851b1e460ea40ec81dd060a022472c41dd8d4e48741ff80c504c907667388c75018233ca0d5cce1018639120b4c63f0892102c27181630136050c0f281a3045600e411380ad012222a40eb81d5035605a4147868f05d220ec35341ab88ce019c27f825504e60074256803b0a2e04ba0a1c36d0285068e1b081f30b8a19da0a1c5bf211d026e0498039015e089c11580ad012218fc22481630136068c20f83c302860d841b6859f0cda146c15a8f228287112420f83c30126050c2548fc48287024c31f844908861cec033864f08161394096912b05e245a4916827f115206c415a814303b2210c4ef899102d630f462e8c4700030dec00041a380ce088a0becc210346307a04dc0930e7602bc07a8039044e08ac056863f0892193c156809b0cee06ac221841f02fa020c6c68db319b2316c70e8e1b06fe38820becba5090a160a04dc0670446024c336875908920ab46c6808303c100e605782270456024431f84490e76019c0cb81bd0cf219dc38c81dd0816139404d803902f9) (ReplayFast.packedGroup 6 0x6fa063c09305da062c4248f2304fa3c443c686872025027e00584bd012611ac7e780ec80fb039c072800b05de0084502809f13fe031c4fe807d03ba27e2063c00b05de109c073849505be48643fc86910f860a5a04fc0e700160bbc502849508d6027c2138fcf2431027e275846b00160bbc50284bd13fa027c5038f830ff21f447e7911e813f1c54898408d801600b438a808c80fb01f4005802d01d6027c07382ed014e0c8414887fa813f002c1778a0513fa440c3fc8c8513b2002c88188010e921fdc451843901260bb431f8f3b013e13bc0638209040a1ba2075c07d001603ac07b8085017103de005808513e903ae5c9800b005a03dc5698ad101d601e494240f7826202e679c8144814f04c41448079062a013a03ec00b005a1c5403e808d972649a203ec8810017002c0468ad700022b7427780b913ee052c3fc8f790fa225cc25e80a7005a2b8438f82ff01fe23ec0c88ac3148203dc03e40ff80162b840468ad700022b74277814b0ff23de43e1883d15b2109c4b98691243a3d2410640b98016023456b800115ba13bc016879b15c62b8416f80790fea3c1c85c8ac322c24202046c00b011a2b84930800b07822b72046c00b172e1fe43e88f7912e612f40468ac315c23ce447d8b2915aa1a447ad921c811b029c00580b913ee045c804809f0a0e40a456c83f9172e1fd4086902706c61244249835d082e0be407b89730a0a1fe47bc80ff1482062c570808d0d861c7a046c00b15aa12f45cb87f91ef21f443fb87cb09da10cc46188bf0c9e05e41468adb0522454436b81070d3a11b42ec808c81ff002c3408ae081732e5c3fc8f7909da002c05c809f01fe2b0c3cd8ae31f562b84520925b12e503fe8928b968173002c08a8bcb12e5029e005802d014e2b7400083c115ae27dc7d2897315aa01c421780b915b2047457040b99f4a112431f851b02d62a8c24c91230245029e0058021014e27dc05c8ae324262b0c85c82e51e0e04e43fa8ad9172e056456b40b9801613bc053879b13ed029e00580a709de052c3fb88a3017217cc07f86e28173029c20a800b09de052c3fc8f790f861f443fa8c5312e612f40058ae1022202e433a40ff80162b8420a84ef02961fe47bc87c30fee1f2c4b98691243a03fc56a844d1dae21c456b8ad9066e0232088c00b15c225cc2d08fe11586484c57186b10dae1b3c14f921d0b920832053c00b09de052c3fc8f790f861f443fb88a30fea314c08b897300422b8405c86790cf617cc2d08fe1158640a480486e315b202ac0538691243a109c07f834715a902e6005861d0c7a41c4571408d8832400a042c2ef005a2e4c7c44075805a1c640a98329064a0bb45c9404f940e01e458d400b8172141c00583030e3e013c0168155059a35ba027c075009e0c0c05c8507001600b4183830905f21c7c7244075809e40a402781172012027c05c800b03be021458d8983160e109c28887f5021a091403a8afd09da105c9068af109261244478915101ae1a4478f8e2680eb02e4213800b088601d40b68af0810b02e40ef804f022e402404f8085172e1fd40868c5309da10cc16e91ff109e2c14248920c810b00b402780b903be045c80480ab010a1fd43fc8c531ef20b748ff848f1302446c08340858042440c75d8511082a109c5798aff011a2b9a027c245001602e4099804f0606141c01680cb03be2e4c28887f50ff21e5c62987d11ef2021438f8e24810b0b5c12480851fca2c6a042cfe514a206044c14075817200b42218085089a0ac40b4852300ea087c06b8041066e3d3c8689039114a2484896812913fd013e099804f0172002c2198427026a2bf457d8af302223b5c4fd41358172002c2468443160a2c1c291916f15fd04ce05c81330866109c563848d159104ce568800b15a63edc05c404f801602e4099804f15a63edc56841338172002c01684151b7a05a404281351e59013e05c800b0266013a09ac46b009e04cc45b88bb050625c2027cad315e2260c2778295009d04ce17086bb233a47dc1754129845e08b46be40b9817225f400580b916260a9458a40b98016000402983c10c5100e609784ab0111002e01c8135162625f41508129022e0b3401680210172002c575807107ca2c240a48acd01ee0bf46be80a7015604ca0a4c2d90ed9048e02b8122801700e409a897d162600842268149099e0d14556808d159a416c0054149859a2c4c01686a7161245f40cb8e56817300e409a897d16260a840948117059a2bdc43d863d160205240c48b091af23fcc1f28845092202e479e4189822e2c4c01084c7155a1f8c566908b076a1b6c06f874e82932bdc08b887b160210744be802d15d611540388e1102d62e4c09180ab171104d601c80010782306438983c117f200b409a89f9140a0f4c03882cd07ca386463889ff17261b0c35b41358e760004743827a825325f49218a00807304d401c8b9280fb42040c586db00fa364c92a4039860604d401c82b505fa03dc08b802d2102062c36d812900f904d60f082d7007204d407b8d7d0292077c01682cd14c617cc113821e826b0784181803903be3e4c3fc8f790f861fdc45184ef005a045c01080cb10f60b345318eb305b209142f98691157625c45688ac9049204d42138a3f01fe384407a8ac5089a3c7c43884c701be0d2c22b838d031107a608b812d805a)) (q (ReplayFast.packedGroup 6 0x24c5ad430b81261c8a183c09314810c0e04989da8603024c4d042fd8126254a15ac09305690be60498ada85ef024c4b942f581262b82179c0930e390bbe049872085db024c50e42eb81262862173c09313ed0b8e049893e85c3024c18042c181262b8a032c09300b2019416042df8d4e0f3a16ec6a7079e207216dc1e302990b4616880dc85ab0ebc15842c981261c8c042811d11560602162c22700710b0e1e282bba1ba0ac2079c43b01e50ace0a680390aee184a158c15901262b52157c0930e46000a0cec093032a0674159408d86e20232156c44300cd0aae05f81208553078c01c42a583aa08a401c42a3824202fc0f3429f81262b7214ec09315850a6e04982aa852f008400b800f22e2090a14ac4e502590a4e06b812e851f002c38d428d8c9a0e8a016c02d1f8504ae016812a829700b40a54153805a054a144c02d1fa9029e01680a6800b00b40024143805a050a037c02d00dd049e016812681eb00b407a40bd805a02f203ac02d00e90a1e01685aa850b00b46fc40e9805a03a2141c02d21a10a06016835484ff00b4285427d805a158a13dc02d07b509c601684d084df00b4538426d805a1faa135c02d26210996016928e84b700b492a4251805a0cba124c02d1be1091601682e6848700b41364223805a339a10fc02d1c9d08760168e54843700b472e4219805a39a210bc02d187d084e0168bbe825f00b40974211805a3942106c02d18d9082e0168ce4840f00b460341ff805a329a0fec02d18d507ee0168c2883f300b462841f7805a31620fac02d1cb107c60168e6083cf00b46384093812607861238122812b00b404a84b483bf070c22f41dd805a1f1a0edc3c9203906de73681b6839307ec42141bf805a35aa001c02d000506f61b884ad00ca167a0dbc2cb0e1d06be0169172835b00b41f141918db63df206ec02d032200b406e8e63031308bc0a6402f8eee1dac017414d805a087a06ec02d01ba394c0618ce881bb00b406e8c6f017e33a206ec02d043e00b40338ce9035a374c0a6818900ae03720d6c02d19d202d41138d1e829b00b4674814d031302d468f414d805a019c0d681af1ea21e1c70a803d0312187402b822b1c8e0c1c127814d039e470a0d7c02d0b1238540c48fcd22ce391c1158d1e835b00b4033803d08e6396c2c081ad0396070470a8dd3035e347c0db8e65043220347a88fcd116106de033803d091506be016806704c61dec3f88219091639920d6cca300cd062601681890323347c05a8ce8831300b40c88c6f0312087a0d5c00b0b990646033802d043e089c6e981af0321065e32c8122820300b408041919e06396a0c4c02d035a089c6e94179805a05e46dd4181805a28f20bcc1ff040a33020b8c02103e504e6250813882df196c09141358cbe048a036c06d026905b60e585dc821b0b2c08641698d0a3a7432a8e9882b309340914153a2be04ba0a8c22f0211053672d86571cc505160c68144809f00b4027412b8256046c0de414b829635b41028cb08297052c10884028297082465341499c121f4c7964145a37e076a033c02d00cd04ee0f182f08273127c233840c826b31840db8c3c82670b2c38841298192294a091c00b0045047608e8d07040e04860168cec823b0824102802d1ccd04560058722822719dc1ab802282231b142cf84a91aad04361cc8708821708ac117870e820f0ba414740ff8bc61b7a07ec53703cd03de05485f681db045c1da40eb805a335a072c4e107f6098206dc02d04b50356270812d018f118c23492b4817300b40954005800a07bc0f68bae814f16dc6f2409f80161aca046c19b0b3d013e027816e8113108421b8b0080f3179c2934075808204ba037c12f025600ec13040558aee01040bd40158bce15dc21f400b801601d400a404f840a4c1200ac04f005a01e400580931996002c0498015090e01540168317025d015600a800b012600b4027846f1122044c01e83230ce20b3c0e4404f80f200e6016814c802b022403c806f0072002c049802d020207c400a811303560c84300804f00aa0512044c0790016024c0168089062e07e2044c00b00f2024c042c02d199501f6016808880f301bc01c800b012600b4046807d0226021404480670bce02e4191866d0ce20754113831f013e029c03c8170817308940a881d303aa17242c640a780de00e401080a713ea280449d8a0503be463c7e080b9227a1fe44fc89ff1ef2113406a40a78016044c01c8289159a25f458a80fd162502160058093010a299c00784b4810b01bc016800b00fa044c0428039011a024c519809f021601e603c8144813f27d409d893a810b024c190822b157200f404a847a80fb00e4037808d00fa0484005407d949628fc4ec8d55129d01be042800a8073002c177800b00ea01bc0058039162649ec4be403980de002c016888105da00e41908079014e260201cc00b110201bc0898039129e29444118a4e8073002c089829100de024c016807d00f200e203ec5ff130101be005806f14021c6443a806f1402002c38c89f92616027c4ec8073140a16cc0378a01000227ec21789ff1f9e036a037c09f13b224ec50281df00de0a8c2778f931b2e1fe406b8f7900fa1a0204fc0c71402027c49d40c7805a1a94005409f8016044c049802d013e27fc17687a30316031c7918f050f1a4b9c33385c91076) (ReplayFast.packedGroup 6 0x61c182404f82b6001c1828023011e09d4017804f017e1954658404f804601542bb88ab009e05cc05f824d00fa0e4c0c4873706b6369c05d4189996a47b419041878ce213520adc30b09a9023e07e802f00aa0c1455c802102b615dc332817f02e6085426a82371096061c04783310615023e11b808e81e319942bb83ed21e1023e136808f04260ae45de408f880a0624047801f01e1023e295866504ba00a4346808f108e43c20c4c52b0032018c02f825703da385a0c3cab90cca15dc0bf85e1080a0dd427f8513028603541ae879082b7062455c40fd957208d426a8055005e070c003830504ea03f4338802300fb02fc32b8cae805f2ae401c8227157200e41d9822f04ea01f400380bf193e328401791ae800f0ecc02a80070072056c6108ab9045e09d42c48c0303f6081460f8be50ed23d440c3804903a5056e55c8055058a001e1038309180607ec1028207042a308c045815b02e60c141d981cd0386308413982750b12177c8d287810ef2061c795800704be3b441c98c2d04b219fc34388070aca30da1c9c3ed14e509ce1398ab8840f30e4619814d060a2ae41c9822f0ce6081c13a4393986605bc6184309986207ec6018205060a08546118c39157219c4011865704ea09ce11b82b9109503c607880b083a72ae404881fb17422e7c18280210456212c15b8c25025e015417880d1219e095c12e80a100ce075c0e982731aae14e43378392860b02b406283bc849f1274254839a837f0ac416a81d706d23822093c43d15ed03a605680c3196d02b602580ad0071021e1858d88809702b46a881bf010e012c11b82b91ae5021e6c281e100aa02b46a881bf195a294c04581cf039646946c08d611e520c243c38086815b02b40748122815b049c6a18cad037e0ecc0258a53015a015419782271ae62f946c28d47060a1da43b585891ea21e247e6824f1ac2195c96040e98c9e03a410a8a531b0601540e783cc81d303a44558d82879b19746e143c3866214721decc03018630ba1dcc66d00cd0ed61fd808081fb03f40a643b3834201521d8c24b02450ebe096812f075b045c0aa43ab8886008a00ac2cf00290ea62fd812286671b0c17d833303161a1c08343a79e9e019a1d2c36307350e8e19a841087430d3c01483672189069e2b381a6868f0cc48d540e589b6039207cc4ff068d019607c8064873f0b3418b40ef8c6a0482012c02501dd0dd61ba845a86a70dd41a9435986ea0d621cec3750ba50ac61d982b087370eac1584399875a0ac21a6c34d05610e5e1cd82b0868b0d14158434986920ac21cac39d05610e461ca82b0871f0e441584383871e0ac21c0c5c905610dfe2e082b086fb16f4158437b872e0ac21bbc3a105610dc61d382b086db0e94158436b873e0ac21b4c4c705610d9e1b582b086c70da415841d98d7e0762181c30319010d86327830a86bf114415840bb88960ac205bc0bb181202dc60b40bb8176030464a434b9a4633bc0598c728653136c0964275986a02fc65941ed84ea4a2a09dc13b0485029e053820503da333a170d25305c10c0e744837d1cf50b9667a8c0b19f60ebc1a542d99da60ac2169c44505610a2e0f2803884ab1afc01e801f04aa05b414542c78982161c238428985ae45b442481c883770a2401a86748373315c05f8cd483670bcc1d1406d80da06ec0dc81b318850abe16c82e506050a3e32a84ca842f05a4091420b84860b6c178414382be01d40a14201856a0802103c6550045080619581ff9c4631a20fec3a3004503ae07580bf03ed06de44182ef058e06da0fcc4df09b2139c27e41ef87620ac206ec6570045005600a82ab002a03740f7817d04160abc28c80bf03fd07be0be81ef0296146408a40dd82fa0374005814b023a146416441ef8556005206ec6b3002a05f433882aa802b05f410381fd040207bc06e821703f20054455820b87da19bc338820a850f1134158420b889a0a1c1584209809a132c377828e83fb0824103417d82fa031405f820a82fb07f4061820682f7048c125824d060d0156005805506160ad41958d668253019c2b9833a82170b4c20941058ce20bba056c22b007102a60108ab90152116409440838596042a02ac22102f6019c02a812f007605f40418329015a0cea041c3ed020a020a194d09d010505f628e84c901050156110817b02360f0402a817d00722ae4058822f001635c419d417d82f6019c2b5803901fa06c40ac830681fb089c55c405582f6019c0068055015b15cc2ba80fc80ab088402a8119001a05ec27084e70782046c0978bd9007213fc55c822b109602b4117822700ce179c1ae809d0e2213240e4832902f90d7624d90a50a3a024c338861286af07941aad0a505e505ee097807525963db403a857d01fb47b40a94055823604bc140807500aa05ec07e814c86a30b2c14741498c3605221a5c37d05610d1e2318f5e8677019c933803880ef01dc158433586ce0ac2168c5fd05a10cc626482b0865f08bc01c409388860bca03fc09300fd06de04981b6822b024c08a410b8126042a196c09324c50cae0498cbe8393024c0e440cb8126032a194c09313bd0c9e0498bd2864b024c79743238126472a190c09324390c7e04986d8863b024c52d41558126055218dc09316910c660498ad6862f024c56c431581262662188c093142d0c3e0498b54861b))) (q (q (ReplayFast.packedGroup 6 0x482024c035001240041a2800b004610ec0254009823e00d4800834508ea002c00b857d008a03540af80cb00fa053c1a78089028200241f3837509d20dbc812813d095900260058023006a40041a2843b08ea15f406a815f00120f141e383eb02a60124011835105963a3c7748da7076e3a42004c15f02ee0fec004811080fb002c01a90010196047c23a857d01aa057c0aa80fb0a3601f40a1814b02221e440bb414b801600d42be80d502be0f1c0a387910135050e28d815f0c2e04441e3814682230fcc08884e881f70554065811f006a400423a800b004615f47a780d502be0fb41f3851909d203ec0e7861702d204f6344818281f7057c0a685ef02121e4407cc68905963682038c4ad09d21c0c07c40358afa01140af8243006a0d64178807108860b6a038c045006a03ec9818023087605f401580710155004609e801081f7057c022857d048600d41ac82f107da0b6a027c2ff05dd00d60a1804502be090c1a2912d032e00d405d839702aa0c2c0088108806b050c065804502be090c0a18345225a09840cb8035088e03ec867829701aa013c7a341118d120eea027c0450afa057c0a1804f02ed00460a08010809f0d14353811102b6053c16c804f01620bcc1c18f351dbd0446011830b0181013e011804f05620a6419a82f3051903ee0118f4f0afa03540af81cf06d60e3c0658f47095a1a240c182cb0365032e28280fa806b01142be815f04860d140cb802301c60a5c7a781871ee200d40e781c104aa044201ac023031200d40a6817705be08bc065814a832f0d14867857d1e9e057c0008443050e0e040a6867d0226061c7b885ed06a209a434740c18d4e03040c9c24d0641061e0a983f3078e05c20c1c5eb0b2e07ca0b7c38509060e2a0b2c22f02d1051e16582f2816f02dc0b28c6502de317c0c18c630caa051c0114183830602dc0b78c5f0cde0c2c634418382de060c62f416f82ca065c63240b798c202dc09a8c5e816f31840c3816f0326008c45582470cae313c6328c69180a20b407880b50116146462e8c130ab6101405b845907a20cfa0b7cc6102de318a0c1c18318d1061e6308067030e008c0c9c67118d1061e60280b51826195c1978c64830714646134165980a05940a6822f016a304a0b2cc050306304c1178039046e05920c1c0b51809059662d81f7040a085415c8c4e828f19cc63440fb89fe055207cc6891b41034e01d80e480070044069801101f206bc09e800301f60adc090cf5519e503ee68b80b519a903e608b80dd028e053c08a40dd802204f40d740af8422195c10e4097812e11840a640ab859a0bda008c01116460452008c1171afa02ac0078011007602bc06e40c19a1632340608e9281bb141407c800301ba03f4274825d0a8e415a07ccecf01fa0a8a057c0ab007601040088b231afa045c057803881bb14ac09040af82ca141403381810016108c0118003015e08bc113818301fa1cfc0d182570a56097c42381a7085210f4126830e819302fc64540ab819235f40b28193033a08bc0c3821901560aac07d81e701f24c0c1b8828701ba07c20cec165030e09ba0c9c165032606746f682bd030e37fa0cec22f1cee02ac35e82bf26060dc414380dd1ce5064e0b282b7032608bc0c38cd51c1602ac0dc9303018603e41b8828701ba381a0c9c2b7057205946ef818781a20e320b2c16502c609bc0c382b9056e377a0c3c16502c61b9c13740c99afa02bc064412197c60adc5f741119726032c71a40c98016032207ec6bd056e06e207cc0f9057d03ee061812081f303f40fa40c99646116406481f51ce203ec07c80d101fb0adc70240fb82ca058c12440f9871a35f2044c11701be0384010838680fb002c004404987f6026a004c04908ea0d140c380e101be118c0a9802100460224191830b05e601f41e086c1023e03e421d86fb0dfa3b3c07d839d22c603f40e681d1172600e40048bdd01220ba207ec1930196462c44d80fc81f710ec0de80fb0222032c5c98e2b247e16b469e40fb8e4e066407d4089809211d428d8023068a0384231819d0b2616442c7902b01122fec0dd83fb17bd06ee9818bde833b01241a2802308763a240fa85ad032b0b3417a4049830e11ac01083d123da416c78882f106d201240dd819519a618e4011830b08763a246ed8d011cf616c42d4914100660d0a0cac195033a016c195800b061607fa0ddc1871e220da48f6846b02a614fc29a83d10016008c293830b073a06ec0d08f030876191c6e441bb80460c2c21d8bde834f3a4c6ed8c811d22069c6e4418782a61504296415387ee054c03340fd81fa336a0a9c1870b1e054c010837f0016008c29a8f0501aa07340b9814b06b243541f980cb025a135c1e4847505d2458a0c3c0671e0a054c0b980d50a6a43541f980b9025a0f240dd81130b2e16640e1847506b20dac0c3814c8387008428d838902a906ee089800b0c920bca0c4c14d0226061e117817682b70cc4262835882a70e9c1fb414b87b2197454a40fd98be02cc68d408383ca020a05bc66b080a0dd204cc46909ba138404c8028811f08b4080407d825e186c029c04302a5014605b834a809f0d8c158404d8582188c18b402f804607bc21d841b0605001e003802f01fa023c13a804f00fa0ecc02a814b02e6193c05f8cb119420134028828f0376014c104407d809e) (ReplayFast.packedGroup 6 0x166c0cd859d0a8a12b401c819f019e090a021c01708d2067c01c40358a8a068405080d9002e2f0c0d888bd19a604e401a859f076a0d8a01ac6c5053500c6009800d0342005c01a88bd0536005c009800d006a06c405080d9051605c423380390062090402b81d88063005c009800d117a06c45e180a10226036417d81211eca00c41b4838f04f100d600b80a10026002c01180d90516058409280f10365004e00681a1014203640d58013014203640238031216e00d400681a1002e15140214047801a068400b8047055a0e72023c017001a068405080d9008e0ab42e6404786ee008400b8035001a068405080d9008716541be81b5024e06da009c035001a068405080d9002e004c01f80fb00ce049c0da866d036d00d600b800d034200d40218001073a0b6404980668087010c0068017008e0ee4006824b0045011e85b86ec808700340d080a101b206aa01ac021001a068405080d9002e0a2c01a8047008616540f985cd0e260642023c39d000200c2021c0a101b200340d0803506ee0e0c09380a101b2056c00b828b059608ec12081330a42078c271805f069e102c0584035802e0a2c165803f00ce049c2048f59073a0d2200ec67b03f900360288049047602840068ba3002e0a2c06c81e3003a00d416580f102660234178825a803b0124050800d01b22e8c00b828b003a096c0998035811202840908112803b0144024823b0142003408980d9174609040f18017051604e400e9169088604ec011401d8142005c0ea81d7007e015c00e8261048600d40688053172645a408380cb07d61b14088400d80c20144024823b03c609045d180a101b2005c145808700860e0c006846301fa0d141a68035005203dc02f8097008e12942c881c70286083c08f847e808f017c2318ef30f22136c057400d81420ddc0be838301b2021c00b8067001a45a4221902b0162017c0238ccd0e22005c03391690886008c05080930181011e16581c706ca051c02e400d814205f406c8087002e019c19480db052a102c058800d0f223d9416581c706ca024c02e4043802e019c0308051009208ec0f1824101420364021835301ba110c2c98da68087028406c80510092090411d81e300c2021c00b806717460a2c07e8043065211fc09684e50286098405880470816164c0f9814980164ac20a1c46300be1e448b182cb038e1b1a021c4630142010c178811f0062017c03180af0196110c256814720ed03f61228057000d021e24c839501ba11d4043812e81bb0d4c1ac902b001a02c2043c4c502a901860288049048203740f4405d8d1603f2024c0510142005c14580610552012402e812708c6036401f90b70062044c1b4838f0c2619ec1e0802106a20e2202ec463022e005c1548505014206bc01c8021025a04fc0a0806701360bc423a83eb00ba01c2030c05100c2012600b828b024e005c01c81630142036401f90e906b23d94089813906d60e3c221804909fe146c0a380e5095a44b40964049822600fc06c8049028e0bbc07285030dfa3d1a030c127007e005c15480a101b20a2c0108039006a08ac0148087216e00c403080a904f9021e010801700ce028406c8443010e41dc09ec1470c2d021e00b806708860284043413b81520162043c023068a10ec0aa8086824f005c01c80a10456026a028c017014203ec0288125844a00e207dc03f00b700e4113809a80a303ec0b080a1002e00e411380510486016c04d4051802e00e41138067014203641548161024a063c0c682f10052098404c835922d2014c06783eb00a2032c1c7836b022212b2092c0170072089c05091c900a10486049804881f70b5c07d8117000604b207dc0fb0332063c1578a3e81f70b5c0b080a101b2005c14580f10392062c8b640f18596049206cc5750ade044a059cd13188a02cc66240d5822e02e4008812c815f055405c40a9859a0c1a050c01704fe019c2ba808980160cea03ec00302a9014e029812e80cb005c0334059815e197c32c821a809303640fe4045886a049a00bc049002e002482c815f008a15f470480311e9e0354005803500b20194054806980ee0912032c38d02a90166878823d047e06340c5826103523d12024c049002e15f40048e0901aa002c02c406186ce01dc0c681be80b313fc9588f45023e15e2024c0091c1215f4022803109fe005c82c83691e9e03540af82450292147c03b867101e22ae4030879104761bfc17940358032037c1214017806a0024704857d008a00c41b48f4f02be0534024801700320d9c03e802300b2022455c817704ce14640b4822900ca01a2044c4ff00460024704857d008a00c41b480d502be1e440f281470406059202cc0170032016203ec38105620d7c02cc3af000e055400883a0809305340048e09008a057c09d4035801238242be804500623d3c0af8077041500267a780450afa00d4004812f025a045c024807700ba01640aa83591de614a491c4049809201f41f6817680fb00240968117025e0554024812f025a13941f9804b8a320422024c009025a045c194812f001600d42be804501aa057c0aa815b0f2201241ac852908fd012605d82d921aa111c0a34009801600d42be80451e9e400423c8475068a002402483ed0172001c0d0815f02da015c072814d0142012c1ab851e809706bc0af8375204a3cd411683570512)) (q (ReplayFast.packedGroup 6 0x1bc008827a802b0934125843d018a030c32c831d181e34240e7832e802300440aa4013800a0004004cdc7000213e2002c005024602542b5800900ee01540388001007208f40ef90f6800b048c00a8095001201dc0028012802b13fc281801a80270254091856b001202040388001009e076c08b8013058610ec02e40138162015c00a4009812a15ac0918001006a0084046801300720024357905b00a635a41f8802d0172168c26b80a7006205dc008809c802702a4000809707e2004c04dc22f013502a6000809707e20cdc04a85f3024616840358377087605bc3e188290cc218740064097824602542b58021000200d404684dd09ae0f241e28283052a025c01880a78a2e0d82018c03b011a00c4003837b05e216d204bc001013600441b085170139025600080510002053422e83f28127000400b821507ed01de2b5807681230cc41cd40078c9e001a025c64f00950176327805c8087193c021408d8c9e051a045c64f083502263278452806f193c01b40878c9e1162042c64f1b4d00be327802e8107193c09440818c9e07e203fc64f067501e632782b280ef193c03c40758c9e1aca038c64f02fd01b63278f1a80c7193c193405f8c9e0c9202ac64f0971013e32784b2809b193c93740478c9e061201ec64f0e6d008e32782f28037193c177400ba1de07c2003c01b028e0fea000c0070016000402380a1004209c401185190a2602e4132812f0846051c0694023808e001c05d800b0a4a09c401084410782003c00084ff010a344428a8023029a00e4211803d039e072c9818031028a0b2c2cb85608047001c05d800b0a4a011c22083c1001e344428a808504e2008400084ff0046019c07a81cf02ea00c410b822d0b2e0cf2011c047000e02ec00584410782003c6888515010a09c401083e90846008c02784e70219008e02380a1000e002c05d802104e211041e0800f010a0fd4128804f0a3e047c0008023009a48045ed81930d91013600380bb08820f04005800f008e09c400080230c9a093402a804d1a11015612680b5009a34da027c0bb09fe02e409688470a2a00ec07c8030801f015c981800f0161002e003804f0016000405d804701420e74100404f800e14640058054809702c41aa809c803f0b3418a400b800e0f04220800109fe011c0508021001614642898265050a09ac2118447028e08ca005c00b000e00041e084410176011c03380390212108c048822b044e02c488c91c50032017c5c98d571b4d002e00380010782110405d80470142057c00585190a2a007c0d680db0846012c0b98243004613fc0278da7021216443c8404f809e16b40ca82a2809f013c02480ab06e60e7a027c20d017e088a025c00701760cac15a80eb016e01cc054401f8082001c00585150176000427f80470142007c1fa84dd009615c46d3916306b63c44896404b803e053400580070a320004011815102d1007e00383c10882013c00c801f0162001c025800a809f001c27f800b023e011c06388470846010405080e321be47b2005c15f000e000402380a10172099409780750232098421184471572017c0318bd92002051c779400780160084027805500ee001a027c3af00da002c14381550196000c09f807f009e0db41c88081010a002c03883af02aa032c08f8003027e01fc027836d07220bfc256814d108e1a2407f408185de1bfc06384ac809f0424143804e80db01c403683af001604040408155000601fc04180890165020e143804701420f441b8830b1b8a33146d78dcb0116156c19f408180160a1c036830b1a8901c6036802100160a1c02380a100e20994095842300aa01dc55c8d450106024a03bc07700dd01c61d7800b050e0554065811f000604fc03f82ff045a01c4177810906e2085a036c06d02aa0202036c167075e002c043806d0201021e0d783af000601fc09f81170a0a002c043807187d201c4044c2ff0209021e0b3806680e304241b68391010a01c2040c04700160a1c05083d100aa0684467830b1afd01b602383d10a0a045c00182ff00da15a4764406d820a011c0508bf5043e37bc42382bd01fe1a3470040658ae2019a005c0470142002c1ba83c507ea108c20a806500da055408b812d000600ec16b81412606006c1b78081020a0774166829f058213bc12982f4810b2ec405a8bb681030f14382810b08ce168a036c065008e02840058375078a0fd4097803b26060dbc02b841300da192c082406d80ca04bc01d930300ae3442032c007008e02840058375078a0fd40aa8117025a000c0a08065020a1bf4380895880cb055408b812d00060504084404780160204023806d00ca04741778375084a02ba040c065050e0b22036c04700ce01b40a64065808e019c0a6806500db139408d827708f5019602380b90a320472023c00b0042011c03285190442005408d809500de0a041bc91be80cb002c1644047830215dc023406180160bca02ec1791156029a029c4dd07e1014603283f680930b34173404780f20212021c01b007e04f41ac4035888e0c4a018c3fb260500360508017001a004c018803f01f606c2018c013001a068400b828b006200d40cc8043053601b2021c017001a004c018828b006a0664023819b0342010c040836a808f068414d8bc68087028400980d9001a06840188541002e0a2c01a81990086) (q (ReplayFast.packedGroup 6 0xdc1a3400185820bdc00380050002053c004400180160f04000400b8002426c14f800709ea12f4153829c8003001c377800100c20014003831f077e147c175802b066100063778001001a0cc4030851e8003001c00080110016013c056400b80021bbc01b803480030b9c000800b001b00140034001801a001c008800101590036377800d061a01841df400d800e039c278833905260b1a005c2d3078500262838042800f05640094005801e2c4c1d481150016001471f8023002a001c007852d1c8600348be8e3301420092002c005001e2c4c00a82a1022a003c71b8009059a07d2004c009007d005614f800f802a005c007811509ea352c25d87f5005a0b3c93a84f501d22f0405090431afe0f5465b4017802e13d400780151a961fdc45183a9003642fc37186910a0a352c3fc8115022e0c8417b803d06d23c4401d80a11d1d005e27a800f002a352c3fb88a30092005a00ac03105e9002e0ac800b022a141c0058b9300c24384021400b8016010408e400b8016019c00580390042006400a801d003e04d46e48051045e34c200fc0051d11005600f802100320564012802f001600e400a8029198a3424029822f193100a600f8021001600640148015004a0ec40ac80390096011c2aa8033016a01343648d1302f606940e287710ee6004c17c8d150e4a1fc419c8044809b007c0108019004a002c0ac8039045e0c84752404b9cfa33e400a80b51cfe08bc69440458b0a0152014c021001600a2017c3211d3d00662ba80a100320072014c039008a0054084822f005d002e010801f0052002c2bb816d008b340c05f8c868053007c0148577003205b400a802f81923422014c0ef056a072c05f80bc804b3c448f6800106d100860108067039a05ea010c0290bce00940e68038803f007c2b6835b03560734025401f804213fc15a801f00c2012c0af857b1716437c3538231172601142628ef90daa0cca00fc04b0e5a007c1188045021208bc10b4021804204bc12d829506521a9c1d68cba8043045415a8269021e008435380df01c22e4c01780ed02a900be074804d00020cd4034802e80ab0d0434d85ba80a70104050805180820ec405a8cf902ae1da47a882630452331a000c0010116048a027c1230002022201bc123000200da026c1230002021a017c001005e048a025c1230002020a023c123000201fa022c00100f2048a021c00106590106000809e807f00047fe403d826e048a01dc123000201b201ac063024500c65e78122805b1e3c091402b82ba048a014c001009a048a012c1230002011a011c0010291007e09180010079006e05181228033048c0009146802f460c09140158cae048a009c001063100462168122801f10c4091400d886a048a004c001024640a40434005800a001c0008123086a0c62003c001024601d416840058246000400380050012033421281548013048c000800708761054198800f066a192c00682bb074602441cc83cb009a0194008800904563c0c080401180420b2a004c0090e21003e0918001085210d4126831a8013138c15d40078246000402281230876105419880230a3500160918001082a10f421d843507862bda000c12303c20014000800f002e001c21d8009005602fc1724009800e003c00d800103c2005c016804107ee108c02980350031001e0078009003600040f08017005a01041fb84231ad2014c35785a320b6024c0af803509fe048c00282d906620b54127808d000e012c008816d038200941708238801f00040f0801b006a13fc091803902c6003c00a800d007e0cbc028842302b6146c04680e5025a007c1c780290026026434a4029802a007c1a281e10036003c01f800100720144211815b02c600d4091851b011a0394800812c803f006c0008015001e00fc0f080510846056c28d80350246010c9814015801e0784000801b006a0fdc029802d084600ec00a8019a606006400f84c501c5007e00d84ff02460004003851a802b0054000801b001e00b401d81e100720fdc21180531ad2078c0b1803509fe048c00282d906620e94003801107760bc416e82a4802b006c000800f005a00ec0f0803907ee108c0298d6902c600d427f8123000a005416c8331074a023400383bb002603440f5868e802b0014000812303c200e402c83f1078a003c016803b03c614940189303031a090416b82cd00020784004802d001e00ec9818005007214940c681d50522078c1f883c50062035c0358123002a1304081916b0eae0c441768ef507bd00560048123003e0b8c18080a5009d003e09181e1000a000400a800d05aa10ec007805b119209340eb82fc802300a400081e1003600d427f812300a6004401640298036048c002800105b210ec292800f02d601cc079895a803700240f08001022a055400d828307e2005c1978d108037078400680090002055414183f08013078400d800d002e00240d783c100aa017c1d5808e803700240f0800107ee0eac1e0801b05fe000c0164009800203540044025804a4854014405580fa0eba027c005000210ec2d68d2a8063015c0588117260600ec09640158002026c01c4013855200a2008c03b000e01ea007c0011e7d001609180050026004412380010a36126416c843b0a6601442b580850b1e40ac0078bde8023004c00281230002008400a8bdf00ae) (ReplayFast.packedGroup 1 0x2b2001c0008507000900060008131008500061738003084a0002001c00d0a0e010c006802700060bfc0a7803500c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32249 : (runProg 6 (evenMask 217) (s32249,get4 s32249 0) p32249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h29 h62 h64 h70 h76 h78 h87 h88 h90 h110 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s32249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1107 24),(R (R Z5242 u26 26) u90 90),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2021,(R Z6713 u70 70),Z2021,Z2021⟩,⟨(R u62 Z2751 62),(R Z7717 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z191 u76 76),Z4195,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1403,(R (R Z5435 u26 26) u90 90),Z1403,Z1403⟩,⟨(R Z2206 u110 110),(R Z6873 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z2916 u61 61),(R Z7832 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z579,Z4566,Z579,Z579⟩,⟨(R Z1621 u93 93),(R (R Z5633 u26 26) u90 90),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7026 u64 64) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3246⟩,⟨⟨Z936,(R (R (R (R Z4988 u26 26) u76 76) u90 90) u124 124),Z936,Z936⟩,⟨Z1858,(R Z5829 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z7383 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1146 u70 70),(R Z5282 u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2055,(R Z6765 u16 16),Z2055,Z2055⟩,⟨Z2792,Z7745,Z2792,Z2792⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4318 u26 26) u90 90),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1432,Z5477,Z1432,Z1432⟩,⟨(R u107 Z2233 107),(R (R Z6918 u16 16) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u26 26),(R Z7850 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4661 u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1672 u88 88),Z5671,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R Z2485 u110 110),(R Z7144 u64 64),(R Z2485 u110 110),(R Z2485 u110 110)⟩,(R Z3315 u124 124)⟩,⟨⟨Z989,(R (R Z5018 u76 76) u124 124),Z989,Z989⟩,⟨Z1879,(R Z5968 u16 16),Z1879,Z1879⟩,⟨Z2628,(R Z7410 u64 64),Z2628,Z2628⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5342 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2077,Z6787,Z2077,Z2077⟩,⟨Z2827,Z7766,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4430 u26 26) u90 90),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R u29 Z1489 29) u61 61),(R Z5507 u124 124),(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u43 Z2251 43),(R Z6940 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z758,(R Z4928 u76 76),Z758,Z758⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7299 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3372⟩,⟨⟨Z1018,(R (R Z5039 u76 76) u124 124),Z1018,Z1018⟩,⟨(R u45 Z1905 45),(R (R Z6289 u16 16) u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2664,(R Z7460 u64 64),Z2664,Z2664⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1361,Z5382,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6843,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7790 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4452 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1579,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R Z7001 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4957 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1792 43),(R Z5787 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R Z7356 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩,⟨⟨(R Z1065 u23 23),(R (R Z5209 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z7593,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 Z1111 24),Z5248,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2041,(R Z6723 u70 70),Z2041,Z2041⟩,⟨Z2770,(R Z7729 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,(R (R Z5439 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u43 Z2216 43),(R Z6880 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2930 113),(R Z7836 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z589,(R Z4580 u124 124),Z589,Z589⟩,⟨(R u24 Z1636 24),(R (R Z5638 u26 26) u90 90),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2456 u64 64),(R (R Z7035 u64 64) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3258⟩,⟨⟨Z960,(R Z4994 u76 76),Z960,Z960⟩,⟨Z1862,(R Z5840 u124 124),Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1187 87),(R Z5295 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2059 8),(R Z6770 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2810 u23 23),(R Z7753 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),Z4349,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1444,(R Z5485 u124 124),Z1444,Z1444⟩,⟨(R u107 Z2239 107),(R (R Z6924 u16 16) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4676,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R Z1677 u88 88),Z5683,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u49 Z2495 49),(R Z7157 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3319⟩,⟨⟨Z993,(R Z5024 u76 76),Z993,Z993⟩,⟨Z1883,Z6007,Z1883,Z1883⟩,⟨Z2640,Z7415,Z2640,Z2640⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5346 u26 26) u90 90),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2083,Z6800,Z2083,Z2083⟩,⟨(R u87 Z2831 87),(R Z7775 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z406,(R (R Z4436 u26 26) u90 90),Z406,Z406⟩,⟨Z1519,(R (R Z5591 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u107 Z2273 107),(R Z6961 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3061⟩,⟨⟨Z775,(R Z4933 u76 76),Z775,Z775⟩,⟨Z1770,Z5761,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3399⟩,⟨⟨Z1025,(R (R Z5044 u76 76) u124 124),Z1025,Z1025⟩,⟨(R u109 Z1925 109),Z6332,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,(R Z7478 u64 64),Z2673,Z2673⟩,Z3660⟩⟩,⟨⟨⟨Z139,(R (R (R Z4071 u26 26) u76 76) u90 90),Z139,Z139⟩,⟨Z1371,Z5392,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6847 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R Z7795 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1588 29),(R (R Z5619 u26 26) u90 90),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7005 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z904 u26 26),(R Z4961 u76 76),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1818 107),(R Z5793 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z7362 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩,⟨⟨Z1095,Z5215,Z1095,Z1095⟩,⟨Z1972,(R Z6598 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z7604 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z5257,Z1115,Z1115⟩,⟨Z2047,(R Z6732 u16 16),Z2047,Z2047⟩,⟨Z2779,Z7735,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z4236,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,Z5447,Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R Z6891 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R Z7841 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z631 45),Z4604,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1655,(R (R Z5643 u26 26) u90 90),Z1655,Z1655⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7067 u16 16) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3263⟩,⟨⟨Z970,(R (R Z4999 u76 76) u124 124),Z970,Z970⟩,⟨Z1867,Z5846,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z7392 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1191 87),(R Z5304 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2063,(R Z6774 u16 16),Z2063,Z2063⟩,⟨Z2815,Z7757,Z2815,Z2815⟩⟩,⟨⟨(R Z348 u72 72),Z4365,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5491 u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2243 43),(R (R Z6928 u16 16) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z724,(R Z4700 u124 124),Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5692,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2500 49),(R Z7162 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3324⟩,⟨⟨Z999,(R Z5029 u76 76),Z999,Z999⟩,⟨Z1887,(R (R Z6098 u64 64) u70 70),Z1887,Z1887⟩,⟨Z2647,Z7440,Z2647,Z2647⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R (R Z5351 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2092,Z6809,Z2092,Z2092⟩,⟨Z2841,Z7782,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4442 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u62 Z1534 62),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2308 45),(R Z6967 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z813,(R Z4940 u76 76),Z813,Z813⟩,⟨Z1775,Z5767,Z1775,Z1775⟩,⟨(R u113 Z2520 113),(R Z7326 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3432⟩,⟨⟨Z1035,(R Z5050 u76 76),Z1035,Z1035⟩,⟨Z1943,Z6410,Z1943,Z1943⟩,⟨(R Z2678 u124 124),Z7526,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4088 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1388,Z5402,Z1388,Z1388⟩,⟨Z2177,(R Z6855 u64 64),Z2177,Z2177⟩,⟨Z2880,(R Z7807 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4468 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1605,(R (R Z5624 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R Z7014 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z908 u26 26),(R (R (R Z4979 u26 26) u76 76) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1830 107),Z5806,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z7370 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩,⟨⟨(R u24 Z1099 24),(R Z5219 u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6628 u64 64),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),(R Z7622 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,Z5271,Z1139,Z1139⟩,⟨Z2051,Z6742,Z2051,Z2051⟩,⟨(R Z2785 u126 126),(R Z7740 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z244 u70 70),Z4276,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1421,(R Z5451 u124 124),Z1421,Z1421⟩,⟨(R u107 Z2228 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2957 62),(R Z7845 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4632,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1663,(R (R Z5649 u26 26) u90 90),Z1663,Z1663⟩,⟨Z2481,Z7129,Z2481,Z2481⟩,Z3310⟩,⟨⟨(R u87 Z980 87),(R Z5014 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1875,(R Z5863 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5311 u124 124),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u8 Z2067 8),(R (R Z6778 u16 16) u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2820 87),(R Z7762 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4422 u26 26) u90 90),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u29 Z1468 29),Z5499,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u43 Z2247 43),(R Z6933 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z749 u16 16),(R Z4922 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,Z5701,Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z7172 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3335⟩,⟨⟨(R u24 Z1006 24),(R Z5035 u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u45 Z1892 45),Z6182,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z7449,Z2651,Z2651⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5373,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R Z2099 u72 72),Z6839,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u24 Z2850 24),(R Z7786 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z463,(R (R Z4447 u26 26) u90 90),Z463,Z463⟩,⟨(R u29 Z1573 29),(R (R Z5610 u26 26) u90 90),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2320 109),(R Z6993 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4948 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,(R Z5771 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z7345 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨Z1039,(R (R Z5195 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1956,Z6426,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z7552,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3683⟩⟩,⟨⟨⟨Z183,(R Z4108 u76 76),Z183,Z183⟩,⟨Z1392,(R Z5409 u124 124),Z1392,Z1392⟩,⟨Z2201,Z6869,Z2201,Z2201⟩,⟨(R Z2890 u88 88),(R Z7817 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4504 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1615 87),(R (R Z5628 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7021 u64 64) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3238⟩,⟨⟨(R Z931 u90 90),(R (R (R Z4984 u26 26) u76 76) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1841,(R Z5815 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z7374 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3501⟩,⟨⟨Z1103,(R (R Z5238 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1996,(R Z6669 u64 64),Z1996,Z1996⟩,⟨(R u62 Z2745 62),Z7701,(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1108 24),(R (R Z5243 u26 26) u90 90),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2025,(R (R Z6715 u16 16) u70 70),Z2025,Z2025⟩,⟨(R u62 Z2754 62),Z7718,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4196,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1404,(R (R Z5436 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u43 Z2212 43),Z6874,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z7833,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4568,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,(R (R Z5634 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7030 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3250⟩,⟨⟨(R Z957 u23 23),(R (R (R Z4990 u26 26) u76 76) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,Z5831,Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R Z7384 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5284,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u8 Z2056 8),(R Z6766 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2795,Z7746,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4319 u26 26) u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1433,(R Z5478 u124 124),Z1433,Z1433⟩,⟨(R u107 Z2234 107),(R (R Z6919 u16 16) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7851 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4662 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1673 u88 88),(R Z5677 u124 124),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2486,Z7146,Z2486,Z2486⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u24 Z990 24),(R Z5020 u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1880,Z5978,Z1880,Z1880⟩,⟨Z2633,Z7412,Z2633,Z2633⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5343 u26 26) u90 90),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2078,Z6788,Z2078,Z2078⟩,⟨(R u87 Z2828 87),(R Z7768 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4431 u26 26) u90 90),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R (R u29 Z1490 29) u61 61),(R (R Z5588 u26 26) u90 90),(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R u43 Z2252 43),(R Z6942 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z772,(R Z4930 u76 76),Z772,Z772⟩,⟨Z1756,Z5757,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z7301 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨Z1019,(R Z5041 u76 76),Z1019,Z1019⟩,⟨Z1913,Z6296,Z1913,Z1913⟩,⟨Z2666,Z7464,Z2666,Z2666⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4064 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1362,Z5383,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6844,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,Z7791,Z2868,Z2868⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4454 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1582,(R (R Z5616 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z7002 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4958 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1801 43),Z5789,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),(R Z7358 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3464⟩,⟨⟨(R u87 Z1071 87),Z5210,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1967,(R Z6530 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2712 113),Z7597,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,Z5252,Z1112,Z1112⟩,⟨Z2043,(R Z6725 u70 70),Z2043,Z2043⟩,⟨Z2772,(R Z7731 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z200 1),Z4220,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1410,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1410,Z1410⟩,⟨(R u43 Z2217 43),(R Z6882 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2934 113),Z7837,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4588,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5639 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z7036 u64 64) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3260⟩,⟨⟨(R u87 Z967 87),(R Z4995 u76 76),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1863,Z5842,Z1863,Z1863⟩,⟨(R u49 Z2590 49),(R Z7388 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3551⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u87 Z1188 87),Z5297,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,(R Z6771 u16 16),Z2060,Z2060⟩,⟨(R Z2811 u23 23),Z7754,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z4351,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5487,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2240 107),(R (R Z6925 u16 16) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),Z4680,(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5684 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),Z7158,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3320⟩,⟨⟨(R u24 Z994 24),(R Z5025 u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1884,Z6008,Z1884,Z1884⟩,⟨Z2642,Z7419,Z2642,Z2642⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5347 u26 26) u90 90),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2086,Z6801,Z2086,Z2086⟩,⟨(R u87 Z2833 87),Z7778,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4437 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u29 Z1521 29),(R (R Z5592 u26 26) u90 90),(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u45 Z2299 45),(R Z6962 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3066⟩,⟨⟨Z776,(R (R Z4934 u76 76) u124 124),Z776,Z776⟩,⟨Z1771,Z5763,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z7321 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3412⟩,⟨⟨Z1029,(R Z5046 u76 76),Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z6350,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u124 124),(R Z7482 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3665⟩⟩,⟨⟨⟨Z141,(R (R (R Z4072 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨Z1384,Z5393,Z1384,Z1384⟩,⟨Z2155,Z6850,Z2155,Z2155⟩,⟨Z2874,(R Z7796 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4459 u26 26) u90 90) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,(R (R Z5620 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z7007 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R Z905 u26 26),(R Z4962 u76 76),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1819 107),Z5798,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z7364 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩,⟨⟨(R u24 Z1096 24),Z5216,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1975,(R Z6599 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z7608,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,Z5268,Z1126,Z1126⟩,⟨Z2048,Z6738,Z2048,Z2048⟩,⟨(R Z2781 u126 126),Z7736,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4240,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1418,Z5448,Z1418,Z1418⟩,⟨(R u43 Z2223 43),(R Z6892 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2947 62),(R Z7842 u64 64),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u45 Z633 45),Z4608,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1657,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1657,Z1657⟩,⟨Z2478,(R Z7081 u64 64),Z2478,Z2478⟩,Z3298⟩,⟨⟨Z971,(R Z5001 u76 76),Z971,Z971⟩,⟨Z1869,(R Z5847 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R Z7393 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1192 87),Z5306,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2064 8),(R Z6775 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2816,(R Z7758 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z354 8),Z4366,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5494,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u43 Z2244 43),(R (R Z6929 u16 16) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z746 u16 16),(R Z4712 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5693,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z7164,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩,⟨⟨(R u24 Z1000 24),(R Z5031 u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1888,(R Z6108 u16 16),Z1888,Z1888⟩,⟨Z2648,Z7445,Z2648,Z2648⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1278 u26 26),Z5353,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2096,Z6812,Z2096,Z2096⟩,⟨Z2843,Z7783,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4444 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u78 Z1559 78),(R (R Z5597 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2310 45),(R (R Z6970 u64 64) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z819 78),(R Z4942 u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1778,Z5768,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z7328 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3433⟩,⟨⟨(R Z1036 u88 88),(R (R Z5051 u76 76) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1949,Z6414,Z1949,Z1949⟩,⟨(R Z2679 u124 124),Z7535,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4092 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1389,Z5403,Z1389,Z1389⟩,⟨Z2178,Z6857,Z2178,Z2178⟩,⟨Z2883,(R Z7811 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z554 107),Z4476,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1606 87),(R (R Z5625 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7015 u64 64) u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z921,(R (R (R Z4981 u26 26) u76 76) u90 90),Z921,Z921⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z7371 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩,⟨⟨Z1100,Z5221,Z1100,Z1100⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6649 u64 64),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2734,Z7628,Z2734,Z2734⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5273,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2052,(R Z6747 u64 64),Z2052,Z2052⟩,⟨(R Z2786 u126 126),Z7742,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u8 Z263 8),Z4280,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1423,Z5473,Z1423,Z1423⟩,⟨(R u107 Z2229 107),(R Z6908 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2958 62),Z7846,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4636,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1664,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1664,Z1664⟩,⟨(R Z2482 u110 110),Z7131,(R Z2482 u110 110),(R Z2482 u110 110)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u87 Z981 87),(R Z5015 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1876,(R Z5867 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2616 113),Z7401,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5314 u26 26) u90 90),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u8 Z2068 8),Z6779,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2821,Z7763,Z2821,Z2821⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4423 u26 26) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1469 29),(R Z5500 u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u43 Z2248 43),(R Z6936 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z750,(R (R (R Z4924 u26 26) u76 76) u90 90),Z750,Z750⟩,⟨Z1744,(R Z5706 u124 124),Z1744,Z1744⟩,⟨(R u113 Z2509 113),Z7261,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3337⟩,⟨⟨(R u24 Z1007 24),(R Z5036 u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z1898 45),(R Z6242 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2652,Z7455,Z2652,Z2652⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1304 u90 90),Z5377,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2100 u72 72),Z6840,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u24 Z2853 24),Z7787,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z474,(R (R Z4448 u26 26) u90 90),Z474,Z474⟩,⟨(R u29 Z1575 29),(R (R Z5611 u26 26) u90 90),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2321 109),(R Z6995 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4949 u76 76) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R Z5776 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3439⟩,⟨⟨(R Z1040 u88 88),Z5198,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1959,Z6430,Z1959,Z1959⟩,⟨(R u49 Z2687 49),(R Z7556 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4112 u76 76) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1393,(R (R Z5431 u26 26) u90 90),Z1393,Z1393⟩,⟨(R Z2202 u110 110),Z6870,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2891 u88 88),(R Z7822 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z559 u76 76),Z4512,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1616 87),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7022 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3239⟩,⟨⟨Z932,(R (R (R Z4985 u26 26) u76 76) u90 90),Z932,Z932⟩,⟨Z1849,Z5818,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z7375 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩,⟨⟨Z1104,(R (R Z5239 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2017,(R Z6672 u64 64),Z2017,Z2017⟩,⟨(R u62 Z2748 62),(R Z7704 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1109 24),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2032,(R Z6721 u70 70),Z2032,Z2032⟩,⟨Z2757,(R Z7722 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4202 u26 26) u90 90),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1407,(R (R Z5437 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2213 43),Z6876,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),Z7834,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4572,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u24 Z1627 24),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7032 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3252⟩,⟨⟨(R Z958 u23 23),(R Z4992 u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1860,Z5834,Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R Z7385 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1185 87),Z5287,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2057,(R Z6768 u16 16),Z2057,Z2057⟩,⟨Z2801,(R Z7747 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z309 8),Z4324,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1434 u26 26),Z5481,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2236 107),(R (R Z6922 u16 16) u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7852 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4663 u124 124),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1675 u88 88),Z5679,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2490 49),(R Z7151 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3317⟩,⟨⟨Z991,(R Z5021 u76 76),Z991,Z991⟩,⟨Z1881,Z6005,Z1881,Z1881⟩,⟨Z2636,Z7413,Z2636,Z2636⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5344 u26 26) u90 90),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2080,(R Z6792 u64 64),Z2080,Z2080⟩,⟨(R u87 Z2829 87),Z7770,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4432 u26 26) u90 90),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R (R u29 Z1491 29) u61 61),(R (R Z5589 u26 26) u90 90),(R (R u29 Z1491 29) u61 61),(R (R u29 Z1491 29) u61 61)⟩,⟨(R u107 Z2269 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z773,(R Z4931 u76 76),Z773,Z773⟩,⟨Z1768,(R Z5758 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3378⟩,⟨⟨Z1023,(R Z5042 u76 76),Z1023,Z1023⟩,⟨(R u109 Z1918 109),Z6298,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2667,(R Z7473 u64 64),Z2667,Z2667⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4069 u26 26) u76 76) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1365,Z5385,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6845,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,Z7792,Z2869,Z2869⟩⟩,⟨⟨Z512,(R (R Z4456 u26 26) u90 90),Z512,Z512⟩,⟨(R u29 Z1584 29),(R (R Z5617 u26 26) u90 90),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2326 109),(R Z7003 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4959 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,Z5791,Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R Z7360 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩,⟨⟨(R u87 Z1072 87),Z5213,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1969,Z6552,Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7599,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z5253,Z1113,Z1113⟩,⟨Z2044,(R Z6729 u70 70),Z2044,Z2044⟩,⟨Z2773,(R Z7732 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z4224,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1411,(R (R Z5442 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u43 Z2218 43),(R Z6883 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),Z7838,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4592,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1652,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1652,Z1652⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7060 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3261⟩,⟨⟨(R u87 Z968 87),(R Z4996 u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1864,Z5843,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7389 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1189 87),Z5302,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2061,(R Z6772 u16 16),Z2061,Z2061⟩,⟨(R Z2812 u23 23),Z7755,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z4356,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5489,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2241 107),(R (R Z6926 u16 16) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2999⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4684 u124 124),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5686,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2497 49),Z7159,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3321⟩,⟨⟨(R u24 Z995 24),(R (R Z5026 u76 76) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1885,(R Z6050 u70 70),Z1885,Z1885⟩,⟨Z2645,Z7421,Z2645,Z2645⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5348 u26 26) u90 90),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2087,(R Z6805 u64 64),Z2087,Z2087⟩,⟨Z2834,Z7780,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4440 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u62 (R u29 Z1523 29) 62),(R (R Z5593 u26 26) u90 90),(R u62 (R u29 Z1523 29) 62),(R u62 (R u29 Z1523 29) 62)⟩,⟨(R u45 Z2301 45),(R Z6963 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3067⟩,⟨⟨(R u78 Z806 78),(R Z4936 u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1772,Z5764,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7323 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨Z1030,(R Z5047 u76 76),Z1030,Z1030⟩,⟨(R u109 Z1931 109),Z6384,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u124 124),Z7484,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3670⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4076 u76 76),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1385,(R Z5394 u124 124),Z1385,Z1385⟩,⟨Z2175,Z6851,Z2175,Z2175⟩,⟨Z2877,Z7803,Z2877,Z2877⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1603 87),(R (R Z5621 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2331 45),(R (R Z7008 u64 64) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨Z906,(R (R Z4963 u76 76) u124 124),Z906,Z906⟩,⟨(R u107 Z1827 107),(R Z5799 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z7366 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩,⟨⟨(R u24 Z1097 24),Z5217,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1981,(R Z6600 u64 64),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z7611 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z5269,Z1128,Z1128⟩,⟨Z2049,Z6739,Z2049,Z2049⟩,⟨(R Z2782 u126 126),Z7737,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4244 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1419,Z5449,Z1419,Z1419⟩,⟨(R u43 Z2224 43),(R Z6893 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,Z7843,Z2949,Z2949⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4612 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1658,(R (R Z5646 u26 26) u90 90),Z1658,Z1658⟩,⟨Z2479,(R Z7094 u64 64),Z2479,Z2479⟩,Z3299⟩,⟨⟨Z972,(R Z5012 u76 76),Z972,Z972⟩,⟨Z1870,(R Z5851 u124 124),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1193 87),(R Z5307 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2065 8),(R Z6776 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2817 87),Z7759,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4368,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5496 u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u43 Z2245 43),(R (R Z6930 u16 16) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z747 u16 16),Z4720,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5697,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z7165,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨(R u24 Z1001 24),(R Z5032 u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1889,Z6118,Z1889,Z1889⟩,⟨Z2649,Z7447,Z2649,Z2649⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1296,Z5356,Z1296,Z1296⟩,⟨(R Z2097 u72 72),Z6833,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u24 Z2844 24),Z7784,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4445 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z5608 u26 26) u90 90),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6991 u64 64) u70 70),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3076⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4943 u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1779,Z5769,Z1779,Z1779⟩,⟨Z2522,(R (R Z7331 u16 16) u64 64),Z2522,Z2522⟩,Z3434⟩,⟨⟨(R Z1037 u88 88),(R Z5053 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1950,Z6418,Z1950,Z1950⟩,⟨(R Z2680 u124 124),Z7537,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨Z161,(R Z4100 u76 76),Z161,Z161⟩,⟨Z1390,Z5407,Z1390,Z1390⟩,⟨Z2196,(R Z6862 u64 64),Z2196,Z2196⟩,⟨(R Z2888 u88 88),(R Z7814 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4481,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1607 87),(R (R Z5626 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7016 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z922,(R (R (R Z4982 u26 26) u76 76) u90 90),Z922,Z922⟩,⟨Z1837,Z5810,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z7372 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩,⟨⟨Z1101,(R (R Z5235 u26 26) u90 90),Z1101,Z1101⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6650 u64 64),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u62 Z2736 62),(R Z7632 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5274 u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u8 Z2053 8),Z6758,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2787,Z7743,Z2787,Z2787⟩⟩,⟨⟨(R Z272 u14 14),Z4300,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1430,Z5475,Z1430,Z1430⟩,⟨(R u107 Z2230 107),(R Z6913 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,(R Z7847 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u109 Z659 109),(R Z4640 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1667,Z5664,Z1667,Z1667⟩,⟨(R Z2483 u110 110),Z7139,(R Z2483 u110 110),(R Z2483 u110 110)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z982,(R Z5016 u76 76),Z982,Z982⟩,⟨Z1877,(R Z5870 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z7405,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5324 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u8 Z2069 8),Z6783,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2822 87),Z7764,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4424 u26 26) u90 90),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1471 29),(R Z5503 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u43 Z2249 43),(R Z6937 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z755,(R Z4925 u76 76),Z755,Z755⟩,⟨Z1753,Z5753,Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R Z7289 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩,⟨⟨(R u24 Z1008 24),(R Z5037 u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1899 45),(R Z6244 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,Z7457,Z2660,Z2660⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4056 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5379 u124 124),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2101 u72 72),Z6841,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u24 Z2856 24),Z7788,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4449 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u29 Z1576 29),(R (R Z5612 u26 26) u90 90),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2322 109),(R Z6997 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4953 u26 26) u76 76) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R Z5783 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z7353 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩,⟨⟨(R Z1041 u88 88),Z5203,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1962,Z6434,Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z7584,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4120 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1394,(R (R Z5433 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2203 u110 110),Z6871,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2892 u88 88),(R Z7826 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z568,Z4556,Z568,Z568⟩,⟨Z1617,(R (R Z5631 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7023 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3241⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4986 u26 26) u76 76) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,Z5819,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3517⟩,⟨⟨Z1105,(R (R Z5240 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2018,(R Z6697 u64 64),Z2018,Z2018⟩,⟨(R u62 Z2749 62),Z7708,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1110 24),(R (R Z5246 u26 26) u90 90),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2035,(R Z6722 u70 70),Z2035,Z2035⟩,⟨Z2764,(R Z7726 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z194,(R (R Z4204 u26 26) u90 90),Z194,Z194⟩,⟨Z1408,(R (R Z5438 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R Z6877 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z7835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4576,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u24 Z1630 24),(R (R Z5637 u26 26) u90 90),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2435,(R (R Z7033 u64 64) u70 70),Z2435,Z2435⟩,Z3255⟩,⟨⟨(R Z959 u23 23),(R Z4993 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1861,(R Z5836 u124 124),Z1861,Z1861⟩,⟨(R u49 Z2587 49),(R Z7386 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1186 87),(R Z5289 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2058 8),(R Z6769 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2809 u23 23),Z7750,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z340 87),Z4340,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1435 u26 26),Z5484,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2238 107),(R (R Z6923 u16 16) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R Z4664 u124 124),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R Z1676 u88 88),Z5682,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2491 49),Z7152,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3318⟩,⟨⟨Z992,(R Z5023 u76 76),Z992,Z992⟩,⟨Z1882,Z6006,Z1882,Z1882⟩,⟨Z2639,Z7414,Z2639,Z2639⟩,Z3616⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3874,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5345 u26 26) u90 90),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2081,Z6796,Z2081,Z2081⟩,⟨Z2830,Z7772,Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4434 u26 26) u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u29 Z1492 29) u61 61),(R (R Z5590 u26 26) u90 90),(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨(R u107 Z2270 107),(R (R Z6958 u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z774,(R Z4932 u76 76),Z774,Z774⟩,⟨Z1769,Z5760,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z7314 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3380⟩,⟨⟨Z1024,(R Z5043 u76 76),Z1024,Z1024⟩,⟨(R u109 Z1924 109),Z6312,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,Z7474,Z2670,Z2670⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R Z5387 u124 124),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6846,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,(R Z7793 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1585 29),(R (R Z5618 u26 26) u90 90),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2327 109),(R Z7004 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z883,(R Z4960 u76 76),Z883,Z883⟩,⟨(R u107 Z1815 107),Z5792,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3467⟩,⟨⟨(R Z1093 u93 93),Z5214,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1970,(R Z6597 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z7601,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5255 u124 124),Z1114,Z1114⟩,⟨Z2046,(R (R Z6730 u64 64) u70 70),Z2046,Z2046⟩,⟨Z2776,Z7733,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z231 65),Z4232,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1412,Z5445,Z1412,Z1412⟩,⟨(R u43 Z2221 43),(R (R Z6885 u16 16) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,(R Z7839 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨Z1654,(R (R Z5642 u26 26) u90 90),Z1654,Z1654⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7062 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3262⟩,⟨⟨(R u87 Z969 87),(R Z4997 u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1866,(R Z5844 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1190 87),Z5303,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2062 8),(R Z6773 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2813 u23 23),Z7756,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4360 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5490,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨Z2242,(R (R Z6927 u16 16) u70 70),Z2242,Z2242⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),Z4696,(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5690 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),Z7161,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3322⟩,⟨⟨(R u24 Z996 24),(R Z5028 u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1886,(R Z6066 u70 70),Z1886,Z1886⟩,⟨Z2646,(R Z7422 u64 64),Z2646,Z2646⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2089,Z6808,Z2089,Z2089⟩,⟨Z2840,(R Z7781 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4441 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u62 (R u29 Z1528 29) 62),(R (R Z5594 u26 26) u90 90),(R u62 (R u29 Z1528 29) 62),(R u62 (R u29 Z1528 29) 62)⟩,⟨(R u45 Z2306 45),(R Z6965 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4939 u26 26) u76 76) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1774,(R Z5765 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z7324 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3420⟩,⟨⟨Z1031,(R (R Z5048 u76 76) u124 124),Z1031,Z1031⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,⟨Z2677,Z7525,Z2677,Z2677⟩,Z3671⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4084 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1387,(R Z5400 u124 124),Z1387,Z1387⟩,⟨Z2176,Z6852,Z2176,Z2176⟩,⟨Z2878,Z7806,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4466 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1604,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1604,Z1604⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7010 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3211⟩,⟨⟨(R Z907 u26 26),(R Z4965 u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1828 107),Z5802,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R (R Z7369 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩,⟨⟨(R u24 Z1098 24),Z5218,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1990 u110 110),(R Z6626 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2725 113),(R Z7617 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,Z5270,Z1130,Z1130⟩,⟨Z2050,Z6740,Z2050,Z2050⟩,⟨(R Z2784 u126 126),Z7739,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1420,Z5450,Z1420,Z1420⟩,⟨(R u43 Z2225 43),(R Z6895 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2952 62),Z7844,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4620,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1661,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1661,Z1661⟩,⟨Z2480,(R Z7127 u64 64),Z2480,Z2480⟩,Z3300⟩,⟨⟨(R u87 Z979 87),(R Z5013 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1873,(R Z5854 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2612 113),(R Z7395 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1194 87),Z5309,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2066,(R Z6777 u16 16),Z2066,Z2066⟩,⟨Z2818,Z7761,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4421 u26 26) u90 90),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1467 29),Z5498,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u43 Z2246 43),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z748 u16 16),(R Z4728 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R Z5699 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z7171 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3333⟩,⟨⟨(R u24 Z1002 24),(R (R Z5033 u76 76) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1890,(R Z6166 u64 64),Z1890,Z1890⟩,⟨Z2650,Z7448,Z2650,Z2650⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5360 u124 124),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R Z2098 u72 72),(R Z6838 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u24 Z2847 24),Z7785,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z459,(R (R Z4446 u26 26) u90 90),Z459,Z459⟩,⟨Z1572,(R (R Z5609 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R Z6992 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,Z5770,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z7344 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3436⟩,⟨⟨(R Z1038 u88 88),(R (R Z5055 u76 76) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1955,Z6422,Z1955,Z1955⟩,⟨Z2681,(R Z7538 u64 64),Z2681,Z2681⟩,Z3682⟩⟩,⟨⟨⟨Z177,(R Z4104 u76 76),Z177,Z177⟩,⟨Z1391,Z5408,Z1391,Z1391⟩,⟨Z2197,Z6863,Z2197,Z2197⟩,⟨(R Z2889 u88 88),(R Z7816 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z557 107),Z4483,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1608,(R (R Z5627 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7018 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z930 u90 90),(R (R (R Z4983 u26 26) u76 76) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1840,(R Z5811 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R Z7373 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩,⟨⟨Z1102,(R (R Z5237 u26 26) u90 90),Z1102,Z1102⟩,⟨(R (R Z1995 u70 70) u110 110),Z6666,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u62 Z2742 62),Z7695,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5276,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2054,(R Z6764 u16 16),Z2054,Z2054⟩,⟨Z2789,Z7744,Z2789,Z2789⟩⟩,⟨⟨Z300,(R Z4304 u124 124),Z300,Z300⟩,⟨Z1431,Z5476,Z1431,Z1431⟩,⟨(R u107 Z2232 107),(R (R Z6917 u16 16) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z2963 62),(R Z7848 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u78 Z698 78),Z4648,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1670,(R Z5669 u124 124),Z1670,Z1670⟩,⟨(R Z2484 u110 110),Z7141,(R Z2484 u110 110),(R Z2484 u110 110)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z986,(R Z5017 u76 76),Z986,Z986⟩,⟨Z1878,(R Z5966 u16 16),Z1878,Z1878⟩,⟨Z2626,Z7406,Z2626,Z2626⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5340 u26 26) u90 90),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2076,Z6784,Z2076,Z2076⟩,⟨(R u87 Z2823 87),(R Z7765 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4429 u26 26) u90 90),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1477 29),Z5505,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 Z2250 43),(R Z6938 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z756,(R Z4927 u76 76),Z756,Z756⟩,⟨Z1754,Z5754,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7298 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3341⟩,⟨⟨Z1017,(R Z5038 u76 76),Z1017,Z1017⟩,⟨(R u45 Z1904 45),(R Z6260 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2661,Z7459,Z2661,Z2661⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4060 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6842,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2859 24),Z7789,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4450 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1578,(R (R Z5613 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u109 Z2323 109),(R Z6999 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),Z5785,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z7354 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩,⟨⟨Z1042,Z5207,Z1042,Z1042⟩,⟨Z1964,Z6438,Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R Z7587 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3707⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4193,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1395,(R (R Z5434 u26 26) u90 90),Z1395,Z1395⟩,⟨(R Z2204 u110 110),Z6872,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2893,(R Z7831 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z573,Z4560,Z573,Z573⟩,⟨(R u87 Z1618 87),(R (R Z5632 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7025 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3244⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4987 u26 26) u76 76) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,Z5828,Z1856,Z1856⟩,⟨Z2575,(R (R Z7382 u16 16) u64 64),Z2575,Z2575⟩,Z3519⟩,⟨⟨(R u24 Z1106 24),(R (R Z5241 u26 26) u90 90),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2020,(R Z6709 u64 64),Z2020,Z2020⟩,⟨Z2750,(R Z7711 u64 64),Z2750,Z2750⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32249 ok32249)
