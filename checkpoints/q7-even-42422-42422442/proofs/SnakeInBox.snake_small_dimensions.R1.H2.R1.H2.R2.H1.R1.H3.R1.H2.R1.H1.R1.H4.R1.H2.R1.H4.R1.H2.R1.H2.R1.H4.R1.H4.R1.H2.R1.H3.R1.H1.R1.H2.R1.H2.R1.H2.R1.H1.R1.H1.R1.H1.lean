import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25112 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 94568603549726) (lf 90119) (lf 90119)) (node (lf 7449485327) (lf 8855446074954330406990) (lf 7449485327) (lf 7449485327)) (node (lf 1053955576194228362) (lf 6936777493816350752788) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 9224444023324234301610)) (node (node (lf 1207006484530044932) (lf 136353669906516) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015777091763) (lf 950362887414054962) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670280) (lf 12616957988) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085497268139327664)) (node (node (lf 1532059) (lf 8855301933377975222302) (lf 1532059) (lf 1532059)) (node (lf 103916399583387) (lf 8781496930589865377800) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007709) (lf 6936804530807277813808) (lf 1007709) (lf 1007709)) (lf 14093884494345342271550)) (node (node (lf 57728185999369) (lf 139650191573046) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691389105) (lf 1071960072789655564) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 114362363281476) (lf 7852564517) (lf 7852564517)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446957) (lf 950362884595482632) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472298815690) (lf 129752305074196) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1067481769849749676)) (node (node (lf 12013723795) (lf 92369177608216) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 14161576004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 7231925408891845099558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136355885383892)) (node (node (lf 10551960982613777399830) (lf 9150593953745941037086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094124077) (lf 936830091722391564) (lf 4094124077) (lf 4094124077)) (node (lf 2056395) (lf 134152230699056) (lf 2056395) (lf 2056395)) (lf 3227913)) (node (node (lf 102815948431499) (lf 131953878499386) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747289221) (lf 747675606019506190) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831) (lf 3375457))) (node (node (node (lf 13355835527) (lf 105565599039546) (lf 13355835527) (lf 13355835527)) (node (lf 102266796662930) (lf 1728524) (lf 102266796662930) (lf 102266796662930)) (node (lf 131405532717199) (lf 936842186350477348) (lf 131405532717199) (lf 131405532717199)) (lf 140203773452495)) (node (node (lf 10268893319) (lf 7600959361861928157208) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 8559928836122088685576) (lf 8120639513) (lf 8120639513)) (node (lf 1728711) (lf 6567833617236861780010) (lf 1728711) (lf 1728711)) (lf 2039929)) (node (node (lf 1843393) (lf 7379562412976084877352) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 294924) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 9003074055346641010738) (lf 1040479) (lf 1040479)) (lf 3490079)) (node (node (lf 33538124898317) (lf 116561118134336) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 7231979438893234110478) (lf 57729796874309) (lf 57729796874309)) (lf 132506789404841) (lf 3342701))) (node (node (node (lf 900812294652502150) (lf 113263120072776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7852236857) (lf 134154579509284) (lf 7852236857) (lf 7852236857)) (node (lf 62128917192781) (lf 855781789896425508) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665)) (node (node (lf 12416393367) (lf 136349643374616) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120780456) (lf 8560036922513145774088) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120967257) (lf 103365502009386) (lf 8120967257) (lf 8120967257)) (lf 1121531563521802424)) (node (node (lf 26940786663461) (lf 139649520484396) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 1098975073886666764) (lf 140200551866551) (lf 140200551866551)) (node (lf 876645) (lf 134152767569976) (lf 876645) (lf 876645)) (lf 3391797)) (node (node (lf 130304812916909) (lf 123158724870216) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 9932406804) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 112160789856286) (lf 1204357) (lf 1204357)) (node (lf 7449600043) (lf 9371954912317672259668) (lf 7449600043) (lf 7449600043)) (node (lf 59928820162573) (lf 97866467393556) (lf 59928820162573) (lf 59928820162573)) (lf 110016382146554406048989228)) (node (node (lf 5301854223) (lf 1835104) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091751) (lf 14966734898) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 13153894436) (lf 1990867) (lf 1990867)) (lf 16577880243)) (node (node (lf 12550627475) (lf 8265042151815214858270) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 104462731952136) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 7010609521500759752752) (lf 1007691) (lf 1007691)) (lf 1148555360443678942)) (node (node (lf 101716168335497) (lf 105565599039546) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953559225) (lf 12751192076) (lf 12953559225) (lf 12953559225)) (node (lf 15638241477) (lf 130855037943876) (lf 15638241477) (lf 15638241477)) (lf 3424585))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 14160265228) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028331806735) (lf 855775192826560548) (lf 61028331806735) (lf 61028331806735)) (lf 8523751535)) (node (node (lf 1677893637) (lf 7379517368183718068248) (lf 1677893637) (lf 1677893637)) (node (lf 1515577) (lf 15839420524) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 101166210285606) (lf 974937) (lf 974937)) (lf 8523800691)) (node (node (lf 10671579279) (lf 131951999451166) (lf 10671579279) (lf 10671579279)) (node (lf 12685107373) (lf 91262015537164) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 8781478939281100046386) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 128655344107691) (lf 8855337980866691924032) (lf 128655344107691) (lf 128655344107691)) (node (lf 1026937276696404100) (lf 1044913185855143950) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15503777959) (lf 3490145))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (node (lf 4094107699) (lf 1004407180440879124) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297806) (lf 11408850980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144046262788341966)) (node (node (lf 10671546503) (lf 109961363914776) (lf 10671546503) (lf 10671546503)) (node (lf 66524279021593) (lf 801715503818375176) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 9002803834970951778346) (lf 2023647) (lf 2023647)) (lf 13872496543863466033208)) (node (node (lf 10773348923201055662084) (lf 105564391079976) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 69823216705591) (lf 792726996127137804) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 7674692312553558081592) (lf 2089183) (lf 2089183)) (lf 3227941)) (node (node (lf 26941055082509) (lf 9371954901322555981888) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 130851414065166) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136905372803301) (lf 3375481))) (node (node (node (lf 2885787659) (lf 1638472) (lf 2885787659) (lf 2885787659)) (node (lf 4093943829) (lf 14161330214) (lf 4093943829) (lf 4093943829)) (node (lf 132505178595533) (lf 1098976173398310948) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107185)) (node (node (lf 101715094446217) (lf 9371720695450234617886) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116998273120665752) (lf 93467615510536) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8120901657) (lf 114360618450986) (lf 8120901657) (lf 8120901657)) (lf 2056315)) (node (node (lf 26940786663433) (lf 8265006136212335362102) (lf 26940786663433) (lf 26940786663433)) (node (lf 1144019871287689398) (lf 936846584397053964) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1925349) (lf 8781532987974186729532) (lf 1925349) (lf 1925349)) (lf 3506487)) (node (node (lf 1062952877965025450) (lf 139651399532616) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8560262142083443769540) (lf 6494019607249497178132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976939) (lf 86871619387416)))) (node (node (node (node (lf 80273610948740) (lf 136350046027806) (lf 80273610948740) (lf 80273610948740)) (node (lf 7449403407) (lf 139652204838996) (lf 7449403407) (lf 7449403407)) (node (lf 130306155323595) (lf 101165002326036) (lf 130306155323595) (lf 130306155323595)) (lf 132507057823949)) (node (node (lf 927828394254614662) (lf 139654083887216) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669479) (lf 14966784056) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 1099008059235991588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131093)) (node (node (lf 12684845205) (lf 9371846796239801221150) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 127552476479496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 104465416306736) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054)) (node (node (lf 128104984289417) (lf 8265060181606887161914) (lf 128104984289417) (lf 128104984289417)) (node (lf 1613893) (lf 15570108428) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 130855843250256) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 102266795671606) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685164) (lf 122607358050316) (lf 131954281685164) (lf 131954281685164)) (node (lf 100949364644900102929432590) (lf 1071947978161569828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438291535)) (node (node (lf 117108257235077) (lf 100065759117336) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558569) (lf 16376291444) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 103365233573926) (lf 581655) (lf 581655)) (lf 17114800375)) (node (node (lf 105014031999119) (lf 139648580960286) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244535) (lf 101158828146700) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 8707709977384637136946) (lf 15101305045) (lf 15101305045)) (lf 3424537)) (node (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 93468018163726) (lf 15503794375) (lf 15503794375)) (lf 66528037642281) (lf 3309923))) (node (node (node (lf 79791760605869319544422404) (lf 112163071557696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4094058533) (lf 116010288283684) (lf 4094058533) (lf 4094058533)) (node (lf 44535523156041) (lf 882802288551657508) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946257)) (node (node (lf 1253401) (lf 8265069170114444247064) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 1044909887320260616) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 97867943788586) (lf 2023575) (lf 2023575)) (lf 136905775554745)) (node (node (lf 100616656707719) (lf 9150539916047970631720) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309023) (lf 855777391849848844) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 103366441533496) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559)) (node (node (lf 59926672416781) (lf 139650862661696) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 801722100888141844) (lf 110514274869385) (lf 110514274869385)) (lf 136904835899561) (lf 3506553))) (node (node (node (lf 13624270987) (lf 131955086458956) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966112292) (lf 1004407181917274154) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 123709085556937) (lf 1062950674377408548) (lf 123709085556937) (lf 123709085556937)) (lf 132507057856721)) (node (node (lf 7969822186296669536392) (lf 9371765731446508404766) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558541550665754) (lf 9002812823478508863496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 134151828045866) (lf 14564368537) (lf 14564368537)) (lf 17114816699)) (node (node (lf 31339370061861) (lf 8265060179407863906358) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019321196298398) (lf 11945787404) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990891) (lf 127555966140476) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 4228259883) (lf 8855446073854818779212) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443769480) (lf 6567833605142233874452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 109961363914776)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (node (lf 4362477613) (lf 9372063005305799114848) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 8560172037099036901396) (lf 130306960629957) (lf 130306960629957)) (lf 1080994218402152652)) (node (node (lf 927828394254614662) (lf 86871619387416) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642742935) (lf 14966816828) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 93469628776486) (lf 134704738771141) (lf 134704738771141)) (lf 136355885498596)) (node (node (lf 14832607381) (lf 8265069173412979130398) (lf 14832607381) (lf 14832607381)) (node (lf 9224227823600260169882) (lf 81366276538380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056415) (lf 127555160834096) (lf 2056415) (lf 2056415)) (lf 3326211)) (node (node (lf 1044936280432255112) (lf 116560715481146) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 117111747322053) (lf 16375513100) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 134156391448686) (lf 7449927719) (lf 7449927719)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (node (lf 3959873587) (lf 122608163454988) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 828755793682972708) (lf 114912858267791) (lf 114912858267791)) (lf 140203907735783)) (node (node (lf 3691192343) (lf 7527136356769936703512) (lf 3691192343) (lf 3691192343)) (node (lf 4362543145) (lf 639585916293333000) (lf 4362543145) (lf 4362543145)) (node (lf 1827033) (lf 8781695105466144456742) (lf 1827033) (lf 1827033)) (lf 16577880247)) (node (node (lf 1843359) (lf 9150404808059149271080) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 114354578292748) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 104465550524466) (lf 1810645) (lf 1810645)) (lf 3359007)) (node (node (lf 59926672416811) (lf 8265069192104676802624) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503777927) (lf 6936804512115580141582) (lf 15503777927) (lf 15503777927)) (lf 108807751488355205487591464) (lf 3342697))) (node (node (node (lf 756688309476966532) (lf 136352327729216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7852154917) (lf 122608163455012) (lf 7852154917) (lf 7852154917)) (node (lf 62127843434569) (lf 1098975073886666788) (lf 62127843434569) (lf 62127843434569)) (lf 62129856716849)) (node (node (lf 10330573028832560988180) (lf 9150593950447406153752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136902151184553) (lf 6272640657369000624136) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973385289) (lf 7674692304856976687146) (lf 5973385289) (lf 5973385289)) (lf 136905641107641)) (node (node (lf 126455112851590) (lf 9150404810258172526636) (lf 126455112851590) (lf 126455112851590)) (node (lf 106115691405495) (lf 801737494051029004) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305041) (lf 127555697705016) (lf 15101305041) (lf 15101305041)) (lf 3309867)) (node (node (lf 59927477723149) (lf 112163608428616) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035269) (lf 882786895388770324) (lf 128107132035269) (lf 128107132035269)) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 1206988890263601156) (lf 123159127523406) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93694038668630720082395158) (lf 1004403883784994864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906966728) (lf 855787287454646308) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1085498367919587536)) (node (node (lf 3959676955) (lf 9150422816960100646942) (lf 3959676955) (lf 3959676955)) (node (lf 138001528627387) (lf 7231970428395444469768) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711885001) (lf 8560090987698906873904) (lf 16711885001) (lf 16711885001)) (lf 2089087)) (node (node (lf 57728185999397) (lf 123157516910646) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 12348489740) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 129755123646526) (lf 7047258181) (lf 7047258181)) (lf 3473729)) (node (node (lf 3288653839) (lf 139651667968076) (lf 3288653839) (lf 3288653839)) (node (lf 15772262603) (lf 8707655917696434176020) (lf 15772262603) (lf 15772262603)) (lf 16040943819) (lf 131951596797976))))) (node (node (node (node (node (lf 1161938600137375748) (lf 102265185058846) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4228210727) (lf 123159127523406) (lf 4228210727) (lf 4228210727)) (node (lf 1679437) (lf 7010564470111323176980) (lf 1679437) (lf 1679437)) (lf 62129722466349)) (node (node (lf 1171471) (lf 1736788) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1004407182454145074) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898653896) (lf 1044939574134423588) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577896691)) (node (node (lf 10671579283) (lf 105563719991326) (lf 10671579283) (lf 10671579283)) (node (lf 138001394393259) (lf 9002857859474782650376) (lf 138001394393259) (lf 138001394393259)) (node (lf 761883) (lf 8707691961886615994416) (lf 761883) (lf 761883)) (lf 140204578889919)) (node (node (lf 101716705222823) (lf 7527136375461634375738) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575609) (lf 1098981670956531724) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 127556503011396) (lf 6778560549) (lf 6778560549)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446953) (lf 14161084424) (lf 62126769446953) (lf 62126769446953)) (node (lf 1062970472097464516) (lf 130851816718356) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1080994217999302828)) (node (node (lf 12013756563) (lf 6715389545532692463640) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 14161674320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 7674647266661679644710) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 10551960982613777399822) (lf 123155906297886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 1044916484389896204) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 6936804531906789441586) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 129205167038635) (lf 9372026955618059157562) (lf 129205167038635) (lf 129205167038635)) (node (lf 1026937276964864197) (lf 792711602964299790) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040911047) (lf 3408225))) (node (node (node (lf 11208417415) (lf 109963645616186) (lf 11208417415) (lf 11208417415)) (node (lf 133053390700723) (lf 1826828) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405532684431) (lf 1044928579017981988) (lf 131405532684431) (lf 131405532684431)) (lf 1144046262788374758)) (node (node (lf 12282175639) (lf 7822320290746845429784) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 7674512142180183867400) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 6789194546121779052586) (lf 2023635) (lf 2023635)) (lf 66528306077753)) (node (node (lf 123158188507288) (lf 7527136365566029725736) (lf 123158188507288) (lf 123158188507288)) (node (lf 69823350956063) (lf 846767993437601804) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 130853829984306) (lf 778271) (lf 778271)) (lf 3522847)) (node (node (lf 59927477723179) (lf 8855446067257749012544) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 8560145012202737745934) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915977) (lf 3457393))) (node (node (node (lf 900812294652502148) (lf 123158724870216) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825508373) (lf 1728548) (lf 3825508373) (lf 3825508373)) (node (lf 62128917192777) (lf 936846584397053988) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488242360368)) (node (node (lf 10268876937) (lf 139648178307096) (lf 10268876937) (lf 10268876937)) (node (lf 1116998273120780440) (lf 8781397851398063046664) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510288921) (lf 8707718980185845383210) (lf 6510288921) (lf 6510288921)) (lf 9187586568371679461560)) (node (node (lf 31338833174565) (lf 7084387493895012302902) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866527) (lf 11811553292) (lf 140200551866527) (lf 140200551866527)) (node (lf 876647) (lf 8707718990081450033212) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 103365905588394) (lf 9371954905720602493000) (lf 103365905588394) (lf 103365905588394)) (node (lf 128107668971721) (lf 6494001592850987663380) (lf 128107668971721) (lf 128107668971721)) (lf 9150634525732254580904) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 113260301500446) (lf 1138823) (lf 1138823)) (node (lf 7449436175) (lf 131955623329876) (lf 7449436175) (lf 7449436175)) (node (lf 59928551661581) (lf 6936804515414115024916) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873101)) (node (node (lf 113810124955787) (lf 139653010145376) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091735) (lf 950362887816708152) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 13959299108) (lf 1728659) (lf 1728659)) (lf 16846315699)) (node (node (lf 12550627467) (lf 8855337962174994251806) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610987) (lf 107761266884616) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 8707709976285125509168) (lf 614427) (lf 614427)) (lf 1148555360443547838)) (node (node (lf 128104447402121) (lf 9371810782835944980538) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953559217) (lf 1098986069003108364) (lf 12953559217) (lf 12953559217)) (node (lf 16443613413) (lf 134153572876356) (lf 16443613413) (lf 16443613413)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 112161729380396) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607913) (lf 14965571596) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929465414) (lf 882796790993436708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584211023)) (node (node (lf 5704458261) (lf 7527091320773662916632) (lf 5704458261) (lf 5704458261)) (node (lf 4362543159) (lf 15839518828) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 7674692302657953431590) (lf 729111) (lf 729111)) (lf 8523800679)) (node (node (lf 10671546511) (lf 9372026940224896368670) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 93461307228172) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 9002839868166017318962) (lf 6510321749) (lf 6510321749)) (lf 3326221)) (node (node (lf 128654404575370) (lf 9150485886046581620800) (lf 128654404575370) (lf 128654404575370)) (node (lf 1026937276964839556) (lf 9529753614) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266164902) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 136351925076026) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825623077) (lf 14161182740) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092566125265038) (lf 801737494051029028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696983758)) (node (node (lf 12282224791) (lf 8265060162915189489688) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719529) (lf 846751500763168776) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 96768432144426) (lf 1826967) (lf 1826967)) (lf 13872496543862660726840)) (node (node (lf 1368103) (lf 9150485872852442087464) (lf 1368103) (lf 1368103)) (node (lf 4228341791) (lf 801734195516096524) (lf 4228341791) (lf 4228341791)) (node (lf 1826975) (lf 8707709980683172020280) (lf 1826975) (lf 1826975)) (lf 3309861)) (node (node (lf 59926672416805) (lf 131954281152576) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 134149948997646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388489) (lf 3408249))) (node (node (node (lf 2885804043) (lf 139651399532616) (lf 2885804043) (lf 2885804043)) (node (lf 7852236837) (lf 14966636582) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573321) (lf 11945787428) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074449)) (node (node (lf 12416393353) (lf 6863008537417445982238) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 8560081958509419560968) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 127554758180906) (lf 15101272277) (lf 15101272277)) (lf 8523833403)) (node (node (lf 57727649128487) (lf 9150449851752004452406) (lf 57727649128487) (lf 57727649128487)) (node (lf 9371810785588751548574) (lf 1044932977064558604) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990885) (lf 107764756545596) (lf 1990885) (lf 1990885)) (lf 3359035)) (node (node (lf 129754989961386) (lf 8265069198701746569292) (lf 129754989961386) (lf 129754989961386)) (node (lf 7969930299079227113608) (lf 6936741465019331723284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315742763) (lf 94568200896536)))) (node (node (node (node (lf 1089541) (lf 1294366) (lf 1089541) (lf 1089541)) (node (lf 11142328842870677880846) (lf 9150666047623862812768) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130305886871749) (lf 9002857866071852417044) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917)) (node (node (lf 113259295359110) (lf 2031736) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841255) (lf 1062972120223285308) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 15838576676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641320661)) (node (node (lf 1548437) (lf 7822338308443889827870) (lf 1548437) (lf 1548437)) (node (lf 9224227824150620029082) (lf 134149546344456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 107763951239216) (lf 2056413) (lf 2056413)) (lf 3260675)) (node (node (lf 1044936280432255142) (lf 112162668904506) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 46734412161093) (lf 1099008059235991564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 134154378182736) (lf 1892455) (lf 1892455)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 105565330604086) (lf 2617319431) (lf 2617319431)) (node (lf 131954281685160) (lf 116010422517772) (lf 131954281685160) (lf 131954281685160)) (node (lf 114912858300615) (lf 11140382756) (lf 114912858300615) (lf 114912858300615)) (lf 8523735119)) (node (node (lf 14295408773) (lf 9371765728147973521432) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 16376389748) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 8560145025396877279270) (lf 974871) (lf 974871)) (lf 16712130791)) (node (node (lf 8191210140077751713934) (lf 94569274638376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 103358119837708) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 8781496953679609561138) (lf 15101305037) (lf 15101305037)) (lf 3473689)) (node (node (lf 26941055131685) (lf 9150503900445091135552) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 96766553096206) (lf 13490512007) (lf 13490512007)) (lf 66527500509225) (lf 3342691))) (node (node (node (lf 92919001325703) (lf 113262583201856) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094058517) (lf 122607358050340) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412365) (lf 936845484885409828) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946225)) (node (node (lf 31337759285257) (lf 113259898847256) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 1071931485487136776) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002143725928598) (lf 6936804527508742930474) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905775456441)) (node (node (lf 127005875314855) (lf 9150593959243499175976) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341879) (lf 1062942977795899404) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 104465953177656) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162411)) (node (node (lf 33538124849165) (lf 7600977402648716738632) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035271) (lf 828743699055018004) (lf 128107132035271) (lf 128107132035271)) (lf 128108474212521) (lf 3539321))) (node (node (node (lf 11476885643) (lf 136353133035596) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950965997588) (lf 14161362986) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 132505178579145) (lf 1071957873766367268) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856689)) (node (node (lf 1269787) (lf 7084387480700872769566) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 7674674271766769500168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 6789203556619568693296) (lf 15101272265) (lf 15101272265)) (lf 16846315707)) (node (node (lf 26940786647049) (lf 112162400469046) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 846777889042399244) (lf 1581121) (lf 1581121)) (node (lf 133056612319460) (lf 129754989428796) (lf 133056612319460) (lf 133056612319460)) (lf 3375425)) (node (node (lf 3288686607) (lf 123158993305676) (lf 3288686607) (lf 3288686607)) (node (lf 8560262142083443753096) (lf 6789194534027151147028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 112160387203096)))) (node (node (node (node (lf 1409392645) (lf 109962437656616) (lf 1409392645) (lf 1409392645)) (node (lf 4362477609) (lf 139653010145376) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 8560226080294565445652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080994218402152620)) (node (node (lf 1204243) (lf 6715371531134182948888) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1044957721847988286) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206549) (lf 6567833615037838524454) (lf 134705007206549) (lf 134705007206549)) (lf 136355885498580)) (node (node (lf 120958896783508) (lf 8855364983772758523934) (lf 120958896783508) (lf 120958896783508)) (node (lf 1548349) (lf 765693303332175884) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 9003074054247129382960) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 1400875) (lf 9150593969139103825978) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 666610812592488462) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 3359063))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (node (lf 11289920815357227327506) (lf 122608297689100) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 131405666967695) (lf 846770192460890148) (lf 131405666967695) (lf 131405666967695)) (lf 132507192058063)) (node (node (lf 3691241495) (lf 8265006119719660945432) (lf 3691241495) (lf 3691241495)) (node (lf 4362543129) (lf 6124958618387998687240) (lf 4362543129) (lf 4362543129)) (node (lf 1777863) (lf 127554489745446) (lf 1777863) (lf 1777863)) (lf 17114783975)) (node (node (lf 12953313433) (lf 7084387486198430908456) (lf 12953313433) (lf 12953313433)) (node (lf 35738356211743) (lf 127550328438796) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810637) (lf 8560226096787239862322) (lf 1810637) (lf 1810637)) (lf 3408159)) (node (node (lf 33538124898341) (lf 8855365002464456196160) (lf 33538124898341) (lf 33538124898341)) (node (lf 1035941177416278150) (lf 101164599672846) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 108807751488355205353373736) (lf 3178861))) (node (node (node (lf 900803497552822404) (lf 1572928) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7852154901) (lf 122608297689124) (lf 7852154901) (lf 7852154901)) (node (lf 62128917192783) (lf 11811553316) (lf 62128917192783) (lf 62128917192783)) (lf 62129722695761)) (node (node (lf 10330573028832560988168) (lf 123155503644696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136902151184537) (lf 6494001586253917896712) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901717) (lf 8707709972986590625834) (lf 8120901717) (lf 8120901717)) (lf 136904835801273)) (node (node (lf 1035927981128999046) (lf 100067101294636) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 140200686117051) (lf 828759092217905164) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272273) (lf 9003074058645175894072) (lf 15101272273) (lf 15101272273)) (lf 3457327)) (node (node (lf 103915728511147) (lf 8265069196502723313736) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912455598217) (lf 936830091722522644) (lf 114912455598217) (lf 114912455598217)) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 1207006482449645572) (lf 131955220676686) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407855654) (lf 950363986791481392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229322191048) (lf 1062952873400696868) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1085498367919587504)) (node (node (lf 1302683) (lf 102265185058846) (lf 1302683) (lf 1302683)) (node (lf 103916399648939) (lf 7674692286165279014920) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 8707664940288851722288) (lf 14564270233) (lf 14564270233)) (lf 14093884496544902529118)) (node (node (lf 57727112224777) (lf 9371954895824997842998) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702576) (lf 855787287454646284) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 130854635290686) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 7449485351) (lf 8855392031758801862734) (lf 7449485351) (lf 7449485351)) (node (lf 13758980235) (lf 9002803822876323872788) (lf 13758980235) (lf 13758980235)) (lf 16040943787) (lf 136349643374616))))) (node (node (node (node (node (lf 1106053) (lf 105563719991326) (lf 1106053) (lf 1106053)) (node (lf 2886000655) (lf 131955220676686) (lf 2886000655) (lf 2886000655)) (node (lf 59928820162629) (lf 7674647256766074994708) (lf 59928820162629) (lf 59928820162629)) (lf 59930162339885)) (node (node (lf 43432789794827) (lf 131956428636256) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107957911) (lf 1062972119552196658) (lf 101717107957911) (lf 101717107957911)) (node (lf 696403) (lf 1062953972912341028) (lf 696403) (lf 696403)) (lf 16846332147)) (node (node (lf 10671579275) (lf 9371810767442782191646) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 103363220307976) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007699) (lf 9002839867066505691184) (lf 1007699) (lf 1007699)) (lf 140204578824383)) (node (node (lf 97318121824393) (lf 8265006138411358617658) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575601) (lf 12616957964) (lf 12953575601) (lf 12953575601)) (node (lf 15906709733) (lf 9003074065242245660740) (lf 15906709733) (lf 15906709733)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 1376296) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 116008409006092) (lf 106114751766697) (lf 106114751766697)) (node (lf 1062970472298815684) (lf 134150351650836) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 14966980688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 97867675353126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817079)) (node (node (lf 10551960982613777367054) (lf 9371954882630858309662) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557187757) (lf 1062930883167813644) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056347) (lf 7010591508201761865778) (lf 2056347) (lf 2056347)) (lf 3195149)) (node (node (lf 129204227498123) (lf 7600959383852160712768) (lf 129204227498123) (lf 129204227498123)) (node (lf 954875284611965060) (lf 882783596853886990) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040911015) (lf 3440993))) (node (node (node (lf 13356032135) (lf 112162668904506) (lf 13356032135) (lf 13356032135)) (node (lf 133053122240658) (lf 1004407180038225934) (lf 133053122240658) (lf 133053122240658)) (node (lf 8781650092566125297862) (lf 1062942977795899428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080995317913796814)) (node (node (lf 10671546515) (lf 8265042148516679974936) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023593) (lf 747672307484622856) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 6936768498711723900970) (lf 1728663) (lf 1728663)) (lf 13872496543863466164312)) (node (node (lf 3020234789) (lf 7600923341861002149928) (lf 3020234789) (lf 3020234789)) (node (lf 4228341815) (lf 882796790993436684) (lf 4228341815) (lf 4228341815)) (node (lf 1843423) (lf 134152364916786) (lf 1843423) (lf 1843423)) (lf 3178789)) (node (node (lf 59926403964941) (lf 9150593972437638709312) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 104463134605326) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 1138699) (lf 131954818023496) (lf 1138699) (lf 1138699)) (node (lf 7852204069) (lf 1826852) (lf 7852204069) (lf 7852204069)) (node (lf 114912858317001) (lf 1062947375842476068) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107241)) (node (node (lf 12416393365) (lf 7084306415907579953182) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424628641944) (lf 91268592222216) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8120901705) (lf 104465013653546) (lf 8120901705) (lf 8120901705)) (lf 1121531562716496056)) (node (node (lf 22542605918217) (lf 8264979114614571089974) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551833759) (lf 828760191729549324) (lf 140200551833759) (lf 140200551833759)) (node (lf 1594336947366314084) (lf 104466221613116) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408183)) (node (node (lf 1062952877965025450) (lf 9150666034429723279432) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119311039013001) (lf 7674593213570546450452) (lf 119311039013001) (lf 119311039013001)) (lf 9150666052579047833768) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (node (lf 4228177935) (lf 9372026969911710318676) (lf 4228177935) (lf 4228177935)) (node (lf 100344827939109294114947140) (lf 7010591491709087449108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057873069)) (node (node (lf 113810124955783) (lf 136355548954736) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802505339063) (lf 1004407182856798264) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 1071984262045827108) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 1269909) (lf 9150485867354883948574) (lf 1269909) (lf 1269909)) (node (lf 138001260109995) (lf 114358336749576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007643) (lf 103365904662576) (lf 1007643) (lf 1007643)) (lf 1148555359906676926)) (node (node (lf 101716705222793) (lf 8265042167208377647162) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953526449) (lf 13153894412) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 127557308317776) (lf 15906676933) (lf 15906676933)) (lf 3539273))) (node (node (node (lf 107762072748165) (lf 136350985551916) (lf 107762072748165) (lf 107762072748165)) (node (lf 105564995944616) (lf 122606955347980) (lf 105564995944616) (lf 105564995944616)) (node (lf 100948774286038799349235726) (lf 936839987327189028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826438324303)) (node (node (lf 14295408787) (lf 8264961083723387158552) (lf 14295408787) (lf 14295408787)) (node (lf 3825655833) (lf 15973638254) (lf 3825655833) (lf 3825655833)) (node (lf 778263) (lf 8560136018197622521894) (lf 778263) (lf 778263)) (lf 8523800631)) (node (node (lf 12819095703) (lf 136350046027806) (lf 12819095703) (lf 12819095703)) (node (lf 105565801365676) (lf 96760244764684) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321741) (lf 101167015591986) (lf 6510321741) (lf 6510321741)) (lf 3375385)) (node (node (lf 1053944578930204810) (lf 109964048269376) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5302198343) (lf 91268994875406) (lf 5302198343) (lf 5302198343)) (lf 1908841) (lf 3539297))) (node (node (node (lf 9740061028098481635332) (lf 1523770) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825623061) (lf 14966489108) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092016033906830) (lf 828759092217905188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385)) (node (node (lf 12282159239) (lf 112160387203096) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 855758700152127496) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 7231925411090868355114) (lf 2023623) (lf 2023623)) (lf 13872496542763149099064)) (node (node (lf 3691323431) (lf 112161460944936) (lf 3691323431) (lf 3691323431)) (node (lf 8523341883) (lf 828755793682972684) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 8781496956978144444472) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 33538393350157) (lf 9372026958916594040896) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485877768) (lf 765693303332306964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789388457) (lf 3424633))) (node (node (node (lf 10403045515) (lf 113263388508236) (lf 10403045515) (lf 10403045515)) (node (lf 7852236821) (lf 1004399485335765034) (lf 7852236821) (lf 7852236821)) (node (lf 132505178595529) (lf 846777889042399268) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074417)) (node (node (lf 14563877001) (lf 7084369466302363254814) (lf 14563877001) (lf 14563877001)) (node (lf 94902964506261946789871642) (lf 96766150443016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 129753781469226) (lf 14564368585) (lf 14564368585)) (lf 17114816755)) (node (node (lf 31338833174537) (lf 105565330604086) (lf 31338833174537) (lf 31338833174537)) (node (lf 1144019871287689374) (lf 1062947375842476044) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925351) (lf 8781587031169715273788) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 129754989985965) (lf 8855365009061525962828) (lf 129754989985965) (lf 129754989985965)) (node (lf 8560226109437932765320) (lf 8560054943508725055508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960491) (lf 102264782405656)))) (node (node (node (node (lf 872488965) (lf 139648580960286) (lf 872488965) (lf 872488965)) (node (lf 11142328850567661928462) (lf 131956428636256) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130306155323589) (lf 103364025614356) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309)) (node (node (lf 113260302033034) (lf 139654620758136) (lf 113260302033034) (lf 113260302033034)) (node (lf 105015642841239) (lf 1071972722408276028) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 15972810788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641205973)) (node (node (lf 1810581) (lf 9150503881753393463326) (lf 1810581) (lf 1810581)) (node (lf 9224227824150619963546) (lf 78067741605900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 9002947953457562779696) (lf 1810587) (lf 1810587)) (lf 3285391)) (node (node (lf 1044931881915957384) (lf 8265096210403906191418) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 11953940561512800755716) (lf 15838576652) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449944167) (lf 134155988795496) (lf 7449944167) (lf 7449944167)) (lf 3375445))) (node (node (node (lf 9597689991) (lf 112162400469046) (lf 9597689991) (lf 9597689991)) (node (lf 1080969475564863656) (lf 122607894986764) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131405666967755) (lf 792726996127137828) (lf 131405666967755) (lf 131405666967755)) (lf 140203907735787)) (node (node (lf 954846693886673028) (lf 8264979098121896673304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023607) (lf 639585914816921608) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038938879508502) (lf 104464745218086) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712130743)) (node (node (lf 1302681) (lf 7084369471799921393704) (lf 1302681) (lf 1302681)) (node (lf 35738356244511) (lf 104457765683212) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 9002857882564526833714) (lf 1843421) (lf 1843421)) (lf 3490073)) (node (node (lf 33538393350187) (lf 112163071557696) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503843527) (lf 7231925395697705566222) (lf 15503843527) (lf 15503843527)) (lf 108807751488355205487820840) (lf 3211625))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (node (lf 7852236851) (lf 116010422517796) (lf 7852236851) (lf 7852236851)) (node (lf 62127843434573) (lf 1044931877552914468) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913489)) (node (node (lf 10330428896601853558792) (lf 8265096191712208519192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297241) (lf 1098953083654012936) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 101166478721066) (lf 1777753) (lf 1777753)) (lf 136905641238745)) (node (node (lf 100066833784966) (lf 123156577386536) (lf 100066833784966) (lf 100066833784966)) (node (lf 69823216672799) (lf 1098971775351734284) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 107764488110136) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195179)) (node (node (lf 59927477723173) (lf 8265060189303468556360) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 846758097832935444) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803273) (lf 3187075))) (node (node (node (lf 13624500363) (lf 1671244) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 14966669354) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 1098979471933243428) (lf 132506252353741) (lf 132506252353741)) (lf 132507057660081)) (node (node (lf 2080595987) (lf 8264979101420431556638) (lf 2080595987) (lf 2080595987)) (node (lf 105016045559987) (lf 101164197019656) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711950553) (lf 7231925414389403238448) (lf 16711950553) (lf 16711950553)) (lf 16846250171)) (node (node (lf 57727649128485) (lf 8265096208204882935862) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 1062950674377408524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 130854501072956) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 7449485355) (lf 9371954907919625748556) (lf 7449485355) (lf 7449485355)) (node (lf 5302231115) (lf 7674638249566820237332) (lf 5302231115) (lf 5302231115)) (lf 15906726059) (lf 113259898847256)))) (node (node (node (node (lf 2483134469) (lf 112161460944936) (lf 2483134469) (lf 2483134469)) (node (lf 7583834161) (lf 136355548954736) (lf 7583834161) (lf 7583834161)) (node (lf 990906280989769924) (lf 114359142055956) (lf 990906280989769924) (lf 990906280989769924)) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 7084306412609045069848) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1099000917376532542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 8560081975002093977638) (lf 134704470204565) (lf 134704470204565)) (lf 1117027414004498644)) (node (node (lf 1302559) (lf 9150539910550412492830) (lf 1302559) (lf 1302559)) (node (lf 4362575931) (lf 792714901499052044) (lf 4362575931) (lf 4362575931)) (node (lf 2056403) (lf 129754184122416) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 3959791659) (lf 123157785346106) (lf 3959791659) (lf 3959791659)) (node (lf 117111478853765) (lf 6124985643284297842702) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 3424599))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (node (lf 102816619585683) (lf 129757338238988) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717255) (lf 855777391849848868) (lf 131405532717255) (lf 131405532717255)) (lf 140203907735759)) (node (node (lf 10268893331) (lf 9150449835259330035736) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 6936615357632695353352) (lf 8120705081) (lf 8120705081)) (node (lf 2023641) (lf 129753513033766) (lf 2023641) (lf 2023641)) (lf 17114783927)) (node (node (lf 1581209) (lf 8264979106917989695528) (lf 1581209) (lf 1581209)) (node (lf 69823350956087) (lf 129749620129804) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 114361155321906) (lf 794719) (lf 794719)) (lf 3440927)) (node (node (lf 24741897609229) (lf 113262583201856) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 7231970431693979353102) (lf 1646665) (lf 1646665)) (lf 136905372803303) (lf 3244397))) (node (node (node (lf 900812293645844612) (lf 139650862661696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094107685) (lf 129756532932644) (lf 4094107685) (lf 4094107685)) (node (lf 53331750395977) (lf 828760191729549348) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695729)) (node (node (lf 10330573028832560971784) (lf 9371954879332323426328) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 136901614182553) (lf 6936723444023752441864) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973385241) (lf 8781496949281563050026) (lf 5973385241) (lf 5973385241)) (lf 1121531563521933528)) (node (node (lf 126456052375686) (lf 105564659515436) (lf 126456052375686) (lf 126456052375686)) (node (lf 140200686117047) (lf 846773490995822604) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764496) (lf 129754720993336) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522863)) (node (node (lf 130304007577771) (lf 8855365006862502707272) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 1062930883167944724) (lf 128107668906181) (lf 128107668906181)) (lf 9150666052579048063176) (lf 3383707))) (node (node (node (lf 9887797121270128132100) (lf 136353267253326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 1004407182319927344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360118984) (lf 1071960072789655588) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1085498367919390896)) (node (node (lf 1269907) (lf 9371783745845017919518) (lf 1269907) (lf 1269907)) (node (lf 103916399648923) (lf 8560136001704948105224) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 9002812845468741419056) (lf 16711884953) (lf 16711884953)) (lf 14093884496544902398014)) (node (node (lf 31339370061833) (lf 131953610063926) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047669808) (lf 882808885621522444) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 134153170223166) (lf 7315693637) (lf 7315693637)) (lf 3522881)) (node (node (lf 4228259855) (lf 116562057658446) (lf 4228259855) (lf 4228259855)) (node (lf 15772278987) (lf 96766955749396) (lf 15772278987) (lf 15772278987)) (lf 16846250155) (lf 1245208))))) (node (node (node (node (node (lf 1138821) (lf 109961766567966) (lf 1138821) (lf 1138821)) (node (lf 7449436199) (lf 123159530176596) (lf 7449436199) (lf 7449436199)) (node (lf 44535388872717) (lf 9002812830075578630164) (lf 44535388872717) (lf 44535388872717)) (lf 13429734148749317144620)) (node (node (lf 43432789794823) (lf 136354475212896) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802102669491) (lf 14161428530) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 12751192100) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 12550660251) (lf 7600959365160463040542) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610995) (lf 8560145008904202862600) (lf 138001528610995) (lf 138001528610995)) (node (lf 679963) (lf 101166881374256) (lf 679963) (lf 679963)) (lf 140204310388927)) (node (node (lf 128104984289447) (lf 8855301948771138011194) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557171377) (lf 1062953972912341004) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443580645) (lf 129755526299716) (lf 16443580645) (lf 16443580645)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (node (lf 132503030833321) (lf 122605478772748) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695823) (lf 792724797103849508) (lf 1695823) (lf 1695823)) (lf 69826572574799)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 15570985064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 6936804525309719674918) (lf 729159) (lf 729159)) (lf 8121147447)) (node (node (lf 86441664369572064459407374) (lf 9150666011339979096094) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559227) (lf 9932275724) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956932425629850) (lf 8707691962986127622194) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244301)) (node (node (lf 102266125508746) (lf 8265042170506912530496) (lf 102266125508746) (lf 102266125508746)) (node (lf 1026932878649892996) (lf 936826793187639310) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577781927) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 113262180548666) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133053390676114) (lf 116008409137172) (lf 133053390676114) (lf 133053390676114)) (node (lf 8191291231262545068174) (lf 1098971775351734308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144046262788374734)) (node (node (lf 12282159251) (lf 9150485864056349065240) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 792708304429416456) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 8707655929791062081578) (lf 1827015) (lf 1827015)) (lf 13872496543863466164280)) (node (node (lf 6778363941) (lf 9150449844055423057960) (lf 6778363941) (lf 6778363941)) (node (lf 34638576148511) (lf 11140382732) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 7010609525898806263864) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 33538393350181) (lf 123158187999296) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 129751902421006) (lf 57729796874249) (lf 57729796874249)) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 1006739467) (lf 136352864600136) (lf 1006739467) (lf 1006739467)) (node (lf 7852204053) (lf 950362886608748582) (lf 7852204053) (lf 7852204053)) (node (lf 123709085573325) (lf 1071954575231434788) (lf 123709085573325) (lf 123709085573325)) (lf 132507192107217)) (node (node (lf 14563877013) (lf 92369580261406) (lf 14563877013) (lf 14563877013)) (node (lf 9150449853405433495704) (lf 6936741458422261956616) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973286937) (lf 107763548586026) (lf 5973286937) (lf 5973286937)) (lf 1121530463204868280)) (node (node (lf 57727112241189) (lf 9371783759039157452854) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 846774590507466764) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892581) (lf 8707746011679214305340) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 129754184655018) (lf 131954818023496) (lf 129754184655018) (lf 129754184655018)) (node (lf 128107132035209) (lf 91269397528596) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052578913616040) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (node (lf 7449600039) (lf 136353669906516) (lf 7449600039) (lf 7449600039)) (node (lf 114912724082885) (lf 9002839851673342902292) (lf 114912724082885) (lf 114912724082885)) (lf 130307900154029)) (node (node (lf 86871016292486) (lf 1966192) (lf 86871016292486) (lf 86871016292486)) (node (lf 101717107859607) (lf 1062972119954849848) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 15570108452) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 1548443) (lf 109961766567966) (lf 1548443) (lf 1548443)) (node (lf 7010609527555859234970) (lf 8781695088973470040072) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 8707718983484380266544) (lf 1810643) (lf 1810643)) (lf 1148553160883421374)) (node (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (node (lf 869299194305118384) (lf 13959299084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 129756331606096) (lf 16443547845) (lf 16443547845)) (lf 3391821))) (node (node (node (lf 1105927) (lf 1409068) (lf 1105927) (lf 1105927)) (node (lf 131953275011240) (lf 116010288283660) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364644900102929465358) (lf 1044926379994693668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523735147)) (node (node (lf 14295441557) (lf 9150404799263056248856) (lf 14295441557) (lf 14295441557)) (node (lf 8120639543) (lf 15973736558) (lf 8120639543) (lf 8120639543)) (node (lf 974919) (lf 8781496947082539794470) (lf 974919) (lf 974919)) (lf 16712130803)) (node (node (lf 12819095695) (lf 9372062969021915398174) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 97859890610188) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 7674692309255023198258) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 128655344099466) (lf 9371846814931498893376) (lf 128655344099466) (lf 128655344099466)) (node (lf 13893181639) (lf 7010528438015769264142) (lf 13893181639) (lf 13893181639)) (lf 66528037642313) (lf 3195235))) (node (node (node (lf 9740205152082650513412) (lf 109964048269376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852204083) (lf 122606955348004) (lf 7852204083) (lf 7852204083)) (node (lf 1712209) (lf 846773490995822628) (lf 1712209) (lf 1712209)) (lf 62129856946281)) (node (node (lf 6715326495144419672198) (lf 7822347312344609701912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 936823494652755976) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630359) (lf 8560090984400371990570) (lf 1630359) (lf 1630359)) (lf 136905775554793)) (node (node (lf 10847144912192706764806) (lf 113260972589096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 69823216705567) (lf 846770192460890124) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 9002857885863061717048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407)) (node (node (lf 59927477755949) (lf 136352327729216) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147973) (lf 792714901499183124) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899593) (lf 3449251))) (node (node (node (lf 11476787339) (lf 123158993305676) (lf 11476787339) (lf 11476787339)) (node (lf 7852040213) (lf 950362886877184042) (lf 7852040213) (lf 7852040213)) (node (lf 132506252353743) (lf 855785088431357988) (lf 132506252353743) (lf 132506252353743)) (lf 132507191877809)) (node (node (lf 14564139161) (lf 100066161770526) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 6936777487219280986120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 130853293113386) (lf 16711885013) (lf 16711885013)) (lf 17114816747)) (node (node (lf 57727112241161) (lf 9371810780636921724982) (lf 57727112241161) (lf 57727112241161)) (node (lf 1144019871287656606) (lf 1098976173398310924) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990887) (lf 114361826410556) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 3288686631) (lf 116561923440716) (lf 3288686631) (lf 3288686631)) (node (lf 8560262138234951729288) (lf 93468420816916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 104463537258516) (lf 130306960662733) (lf 130306960662733)) (lf 130307497500845)) (node (node (lf 113260302033030) (lf 2080894) (lf 113260302033030) (lf 113260302033030)) (node (lf 135802505322675) (lf 14161510460) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007239381) (lf 16375513124) (lf 134705007239381) (lf 134705007239381)) (lf 1117027414004498644)) (node (node (lf 1810621) (lf 112160789856286) (lf 1810621) (lf 1810621)) (node (lf 9224218816401005428890) (lf 855761998686830604) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827019) (lf 114361021104176) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 1044936279962468488) (lf 8855392020763685584954) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 11953940565911115702276) (lf 15972810764) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047274535) (lf 130857722298476) (lf 7047274535) (lf 7047274535)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 116011093688332) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 801734195516096548) (lf 114912858300559) (lf 114912858300559)) (lf 132507192090831)) (node (node (lf 2080579607) (lf 102264782405656) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 846751500762972168) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777875) (lf 107763280150566) (lf 1777875) (lf 1777875)) (lf 17114783987)) (node (node (lf 1581215) (lf 8264961092519480180776) (lf 1581215) (lf 1581215)) (node (lf 69823350956091) (lf 107756703219724) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 103366038880306) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 26941055131661) (lf 9371864829330008408128) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893165191) (lf 97866064740366) (lf 13893165191) (lf 13893165191)) (lf 108807456308923179341512744) (lf 3309929))) (node (node (node (lf 110512261243017) (lf 131954281152576) (lf 110512261243017) (lf 110512261243017)) (node (lf 3422855189) (lf 116010825220132) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412361) (lf 1062946276330831908) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913457)) (node (node (lf 10330573011789929414664) (lf 116558433779736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288604825) (lf 9127100424) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288981) (lf 7231970447087142141994) (lf 6510288981) (lf 6510288981)) (lf 136905641238713)) (node (node (lf 126456052383911) (lf 139649252048936) (lf 126456052383911) (lf 126456052383911)) (node (lf 8523341855) (lf 11408850956) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 114361557975096) (lf 15101305049) (lf 15101305049)) (lf 3244331)) (node (node (lf 59926403915789) (lf 8855355999663247949896) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 855765297221894164) (lf 119311039013061) (lf 119311039013061)) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 909820593553129611) (lf 139651667968076) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 31339772796967) (lf 1004400585250062384) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 12348489764) (lf 132506252353737) (lf 132506252353737)) (lf 132506789224625)) (node (node (lf 2080595979) (lf 8855274911780210950174) (lf 2080595979) (lf 2080595979)) (node (lf 105016045559979) (lf 7010609499510527197192) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272217) (lf 7674647272159237783600) (lf 15101272217) (lf 15101272217)) (lf 1144052310303654074)) (node (node (lf 31338833158153) (lf 116560447045686) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 1098979471933243404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 134153036005436) (lf 7315726437) (lf 7315726437)) (lf 3440961)) (node (node (lf 4228259879) (lf 136353133035596) (lf 4228259879) (lf 4228259879)) (node (lf 13893214411) (lf 8560081965106489327636) (lf 13893214411) (lf 13893214411)) (lf 16846282987) (lf 123155503644696)))) (node (node (node (node (lf 4630618117) (lf 113260972589096) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062963875027697860) (lf 127553281785876) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1080994218401956012)) (node (node (lf 12013707411) (lf 9150341748868272947224) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 14966833214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 96768163708966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 10551960965571011592206) (lf 116558836432926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222026797) (lf 882786895388639244) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728667) (lf 130853695766576) (lf 1728667) (lf 1728667)) (lf 3211529)) (node (node (lf 10994736881380184383498) (lf 9371954898024021098554) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 125908377247941) (lf 81373390077966) (lf 125908377247941) (lf 125908377247941)) (lf 15638257863) (lf 3318163))) (node (node (node (lf 11208351879) (lf 1490998) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 134154579509260) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 882798990016725028) (lf 113813078204559) (lf 113813078204559)) (lf 140203773485263)) (node (node (lf 10671562903) (lf 105563317338136) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 7010402333927667777544) (lf 3825541145) (lf 3825541145)) (node (lf 1777815) (lf 134151559610406) (lf 1777815) (lf 1777815)) (lf 16577781943)) (node (node (lf 1843353) (lf 102265856147496) (lf 1843353) (lf 1843353)) (node (lf 4362592287) (lf 134148203511820) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 127555295051826) (lf 778319) (lf 778319)) (lf 3473695)) (node (node (lf 59926403964965) (lf 9150539929242110165056) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 103363622961166) (lf 57729259986953) (lf 57729259986953)) (lf 132506789404873) (lf 3309933))) (node (node (node (lf 7379454317793297612932) (lf 112163608428616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094107669) (lf 129757338239012) (lf 4094107669) (lf 4094107669)) (node (lf 62127843418185) (lf 846774590507466788) (lf 62127843418185) (lf 62127843418185)) (lf 62129722499121)) (node (node (lf 10268893333) (lf 131951596797976) (lf 10268893333) (lf 10268893333)) (node (lf 864792845495894168) (lf 7010510420318724866056) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288969) (lf 9002857878166480322602) (lf 6510288969) (lf 6510288969)) (lf 1121531563521933496)) (node (node (lf 1384489) (lf 8855355984270085161004) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 1062946276330831884) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 130854232637496) (lf 843877) (lf 843877)) (lf 3277107)) (node (node (lf 130304812884139) (lf 8855446071655795523656) (lf 130304812884139) (lf 130304812884139)) (node (lf 119310502109321) (lf 1098959680723779604) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579048063144) (lf 3408255))) (node (node (node (lf 9887797121270128132100) (lf 1687630) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407757334) (lf 14966718512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898670284) (lf 1098981670956531748) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1085498367650955440)) (node (node (lf 1269899) (lf 7379562407478526738462) (lf 1269899) (lf 1269899)) (node (lf 138001394393267) (lf 8707709954294892953608) (lf 138001394393267) (lf 138001394393267)) (node (lf 761931) (lf 97868346441776) (lf 761931) (lf 761931)) (lf 14093884496544365527102)) (node (node (lf 57727649128457) (lf 136351656640566) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187618913452080) (lf 1062952873400696844) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 9002947964452679057476) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 7449600049) (lf 9371900865823608832078) (lf 7449600049) (lf 7449600049)) (node (lf 13893197963) (lf 6789203541226405904404) (lf 13893197963) (lf 13893197963)) (lf 15772246187) (lf 92369580261406))))))
set_option maxRecDepth 524288 in
private def p25112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xde47318e7c9dd30d3c6d8c5411b610a7e274829e9dbf3b7c3644e838a823a0a76ac54b0196041c09947db87ee149a39cc4e11da91cd639c87db0242143437e429f81b21cd4364429d853a134414f4db19b620482729c3611ca53b9e35283371d053b960908e6306f93b8e21d80949dc339841bd4edf8b761f2a3b2c0f90ec937d62438df48ecb09f417887650edb1f643b64edd890a0e4c2484e199c3209f23b1c7dd0ec5386670c87628f371f743cd84b49db71adc35d85729be7121c6f94ed98a1a3a1a76bc54508ee13cc2ae477d8efe1df276acd9f0f521eac3e88ed38d221b223c9c7c50f25369635382af1b493b4624485269d9f16842f04ecd8916121c05a4ecb8d6a1b82764c53308ea1572750c7730ef61f743d587390f523a840904ec79d0a02dc3d681210e871dfc3a14ec584d631aa3b3c7cf0ecd3b0e3d28ec18f9e1cc275fc6b30d5e15ca75ec5350945399673281209d771dcc3bd87dd0f561ce43d481210a06154275cc2550fba1d8c13e4e81867a3a047464e619cc21f6a74bc53d01f2153c3d087dd016e0d2c74b4e999d321ce275bc43b0c893ad637786ed0ae53ace24486ed0d193ac63a0879706f5128e24384a2893f0e6424f4eaf8b0a186a756c487093d3aae3d587a89d53027c1204db59b6a0362753c0c900c70ecc269406180c200140314ea58de20cb2735c5c91cd53a8e159837c9c43166c2c28e209d4312ac2a84e9f843a0df274ec6350c7215ca74dc2ad04f939c62a08e709d331f743d04e978e720482738c5510f421f7439c87db1ce11cbe15d872e9ceb13742428e749d2b367c1bc8e938f521e5e3d5877a8e5f121426e80b701560364396872f0fba1f6439c87970242140c24a4e9189f217543724e8f8fba1f6a746c5410d5a0cf437e4e8b8f42367a744c0db04be035a743c5410d5a0d5437e4e8589c61542741c6fd1d031f6c3ee877306f139fe1d783f09cef1374242852b1ced39f62a1833501f2048273bc0ab1ced39ee11c82f09cf3121426b8e77892a37146cf4e75892a0364739c7970fb21cba738c12109661bf2737c6f10d6215241ad870a9cdb166c3844e6b8d6215242de85730dde18d43844e69890e1a542fb85729ccf1eac3a04e6586f2398e39c8e618fba1dca72fc4ef0dc139761d683ca9cb700940a44e5989da14e42504e578a6e0e642504dbd87fe36f22d3c5a90b4e134a72ac5fb0c85394e3788e518d7a1c2a70ec5a91c39372e6e582911c7b134c2d48e3c9b97055c17086b31b95393e2b880a3048d1cd63e887ab0e69387e2c78e1e9c9b161430e4e4b83be0cb2724c58b0c412bce0398526959f13e42694ac395e62b3c12e8afb159e098c5614e478bea06a2722c6730b0a16840c385de9c8717bc0f54e418b42061c6fd4dd3897612f46e94e3f8b36190a71ec04502b138ee03781aa9c73102c1cb47298f3e1ca403c4e37884a1d1271ac68704891e163cf87849c671d3c3a24ac382262b0a718c06900f138be2ce857287030e041194e298c9e38a2716c3b3002138ae034807e9c5317a43034e2780ce01e2712c4ed09a5388e1ee85e09c4319942f04e1f893a1a8270ec04502b5372e2d484d28dcf00ac6e546df8dbe12f43734e1b8216042400847258fae1c9270cc7dd0f9104c6098808e9c2f17f42934e158832104c293473781b61c7638e87369c2714842104e118082134a707c04509a538362cd85e09c17166c2ef4dfb807e05623eacdfb0c111f0604f8dee8e371c6c3e0474f8faa1d3a311c0690816188c0cf47b38aca1c6c3d94e098082110c2d183ba9c0f1864702c5f10be6149a701c1190a4d380600781a1048d37fe34386988eab1f5c3aa475f8bea06aa38ac7150ebd1d4e0808312884b1f543a9441f884a144420f4dfd9b8e046a6fdc07f1bf31efc6fbc79f0e5137d62768df38a72128a6f8c7270f071f1c3c14def8d0e091a6f6c7bd0e931f1c3a44deb8bfe01d40d64de9813e1a1c17d82468f7717ec0d546238c121d4c3ea87ba8c3f187c2b48622812f1f7439c4095812a002c04b4de59bd2379422f845110f537a66f2886508aa218244dc2c5056a0b1c44d4de781fa04041234de590da21c422c885e918f26ac15d88c69bc717746f0c58503d5377e07f8ddd80ea149a6edc4b9096e01b403885269bb301bc2fa81ae9baf1a943658dd586fa1f343e787769ba715142ad87090a4211123c5c7c50f15179e002858f075117962f385670bc937462a2848709d6134a568c16b02c22b42225c54708950f761ee83cf09a5373e2fd86449b9b0c5c1f9c6f50de615ca082cdab0266041400843ed87e612ec1f64dcb893a163c1d545f78bf217dc2934dc989f603c26e3c0fd01fe00426e2c7a30b771f643cb45b98b76157c2dc4077820a01da6e1c3ff089937062a484d30e06149a256c4b3095a1bf26dfc547075e0fdc232844688970ebc2254dbd875e151423584469b771bc43864db98a8a11c4299855c9b6f1bc434582468c9317ec0d746478c9215b43234db58e721f743964db38d7a0db26d8c6fd1b5f1d043d587e49b5b069c0d581010bfa0c462ff8526861f0c44292830e9b57031408181329b53161c2ee4da7857a0c741bc4da5847209f26d1c4e9056e1b226d0c33b1b39367e29e84d70a5615424b5cd9f05760ab44b54d9f917a0aac4574d9d817604826cdc09f0489) (q (ReplayFast.packedGroup 6 0x1a9435388b29fdb1a94353897a9fd71a246cd4fe984a235127f3c1a30ae53f9605c829e9fc70cec05d8fe18f9e0de27efc1011f590e761ce80b31cb13f7616786b51d213f6e74c8fc69b5f0d5c3148daf1e113f6611f869e9faf001c02d4ecb859e3b2a7eac6290e013f4e037801088633d642184fd18a221572744c0d71d12036c12682f09f9f0ab406c4fcd9db21e827e5c27d0ec61cb27e4c46908913f1e295854e9f8b3a646cf4daf9b5e1c027e1c59b1d693f061678fbf8e161c3c77686e50dde1bb47dec59b0b0e15ca7abc34d1ead3eee75a87089f7317fc03a81aa9f6f03e41a581229f6b1da43b38e671b3b1f846ce4e7181f20d3c3758e709f671a943644fb18b8e174c2b94faf8b1617bc2b94fad8de20c4a7d5cdf107293ea62ed86e49f4f0d7475a870a9edf03e47b74fa58f0e1d327d1c5d70dbd3e86320863f0ae53e7e2c683a696d7095c5b54f9d8776134a797c0bb1e5d3e6e04b81229f33161c6d48f978ade1a627cac58f07453e4e75585509f231a1434c4f8f8de21c427c6c3af08890f263ce87890791030602980c11ee93e2e31e87089f13148c2104f87875a3c827c2c4fd0bae0b743724f378a56135c22e83931e6d3e0e1d4858d08413e0601f815c9eff0d843884f7d8d621b927bdc6b10e113de611f868c899f12ec26780f09eef17442b94f7589fa0b740784f738f261e9a7b8c34701f23c6a6d2c3471b491f8e3c987e30e013b7e76f84849edf0d3c7844f6d81961af41b282a09ed714842114f6982a61afc2d54f678d6a1b927b2c02900b53d8e276869507363ab27b0c5db0ba20e9a797c0f91e5d3d7e01a805a9ebb0d8c7adc6f10e153ce608086f11e713d663c9873e80c700f40314f578c521bfa7aac2c101b21bee25986c88a1300a420f442b81ba3a3c21585090df53d4e28686fc9db3025c7478d9d9db23672568c4eb15a13d4608381329e9f1bc42934f4d8d4a1bf27a5c5f708821002365c2b70d953d261fd841c9e8f02e415b80da9e8b0eb421647198b6a1c643da4f4380520e927a0c58b0c353cfe1fc85268fbb03343ee4f3d9cce049279dc4f50ab937166e284909e731c2421a85269e6f124c2dd87a30a9d031606280109e6b138c24a4f338b1e0e9a798c3f708891a8631584308d371a842b5869a9e5f1bac1a38db09e5b0fd42164f2b8a9e37142424f29818a0292793c5a502b93c962fb86448acb1c5c2b24f0f8b120e9a1e4c3c90d8912be05b8f0e879312bc1e44f23812e1e8424a4f2187ea10aa77ec69109093aee01583a69ce739cc2494ea78822149a750c58907453a5e3a58e799bee0202734c3af07d1017e02f8e5b804e00a42504e39819a00ec2694e29873e3ab2568c5310ab91f7606380108fb30fe430d47d78d2639a2311c57d0c451f3e29e8eba8f9b14f475041058a9604123e3c0f91df91ee62718e968e5f14ac73c45438a861cba3d5c26d0f551ec62c18e5a8f5f152c753479f8aee38a22aac57d1c7114fe0b48ad08247150c09144958a7a1552216c53f0859121624284948923121424845538a7a154a37ec5410df9049e2a18126823f150c08f41258a86049237fc5410dfd1bee2a086fa886314fc218442b8a7e10aa217c53f085d1c863e387208e331f5c38c47818fae1e023a3c7d70e8d12d63e784b48f3b1f3c3e6478f8fb21e3a3b0c7d90ec11dae3ee876a8ee31dc43dc47878ee21e1a391c79f0e4515963d885648e331ebc2b244b58f3a12d2001c71900051c4e38980029e3f1a94774c6eb01f23ba278ec597029d3c6e05d81218a8604822a7c53d0a9d3c6600782469e2f1a1c05082850489127e2768537093d1c062a087009b471a9c6d14da18a863682736c5491cd93bfe27e8efe9cb3121c72c4f158b4a373a6ddc5491b75370e2a38dc28d1b122434640a5891602922aec5450ab9129624384a48943121c25044478a8e111a224c547089111162a38444889b151c22647118a921c42384c5490e111c362a4870c8e171524385470f8a921c3a76ac35f1da93ace35b8eb29b7313cc6dc4dab8a9636aa789c4f90baa1b8a099c54b02653c46080811a9e1f02ac06c4f0d8762134a785c00d01693b261fb84209d0b175436e4e6d8d7639b273ac0ab1ce91f162a383af09a51eae133826f18d91ea62a28ec88e63053465845b38a7a3a143d487a50f561f3c3e88731059313a4164804b0b661f122a8c53d0aa13c262a180b702413c1e3b9837a8f131f3c3c44f059d860352781c4e701b51e5e39887cf0eee0de23a0c7410f2e0dd23e2c7c501b53b9e2a086eb1dcd3c06375854106921ab437e4e719ce212ac2548db09dff1ad416a86e49dfb1384375834f1ce11b2e35386ca9ca3152c1b28e50892712142494efb9dea0dfa73ac6911ce93b962a18ee48f8b12cc36543cd875a0f323adc7c50eb60852776c6b10dc11cd61a186a5058a150c05b84e91dda1cd238bc0030f3e1c5a763c5431d8d394e05b80d89b3b150c1aa8d9c95c71524729418183022b5a569c54306a236723c8cb0f15a6059c57140dd8fba1e4206ac0dd0956035277cc6dd1d6639aa77bc7630ee53bd606c8ef39d821dda24fc487093d395e2438e569de31eb43be837e8f871f143e14eef84360d041be477f8ee60df23aec77f0eb93bb63ee87730f921cb41be86cb02fe036a732c5431cc93bae19a80b71cfb) (ReplayFast.packedGroup 6 0x399c3ef909c9e973ac40914e258d761adc75a8e9d0e1932e62438e24991b149c618c0711e9500ee01d83d107752c3e25e82a295d70c9c080835b1f592b1e29c8ac6958b13ac2988eac8f232b143c8816f02f630c2570cbff181e092c5ef4ac5961e32e40b28c8c8a7f2b14575853f185e05cc570509d81f2426e1a790998dfa425e25981209a6730ec0ea812886130c2429341e5a066079264ec6bd1a652b1e2788ac695d72b145758c5502ca327284ac4ef212714e42504fdb89de1282699c0c309a534a67ed812098fb032c1524c7383ba1872633cc6718fa31cc1288d4c98fb092c1248c7c98cf319c694825d1a65424616390169f7f410430c85f10e1139a62368e689eef14c425042ef893a0ea2176c2ef0a1a0bb2763c5c51eed296627a86b11f7d28f6280850d1d8d28e652c8a391456075451e468d8d1a15ca847c71d0b6939861be8e610e0142363e7837c9de33bc46cf508b94ea06f4521508994f2074454750878b42055a842c5f505ee06a2555c1d71555420e07c8f08a0fb115c81a4a93831641f252cca5903ae074c54950818e461d2a52cca5903b2297a11ac6730469416e2a4854b20b642048329061a0c22412840d05b0a92152c476896f20ff0d3c4b1507d8b4200e40ad498b8a96416c4c58357069a23ca4c5c5490a9624141a5898aa0f716940ab5079807e055283bc357131541d62f48608a0e700e40ac507180720552837c03920db16840ac4f2f8d5a3cba835c343067a0cdc47550698e521d2a833c52b1ce141961aa834911e5418e1b682a0a0c30d1c4c5505f830a00e42d28158a0bb15242a5836ca0b715242a58341067e0ccc47e414f8066053a82cc6570b2a16da82bc60f0ae541562a3854920a317ec828505380de19227e3c4d71f8d3a6674c8124a0a31694325504f8b4a37ea13dc4fd0dc9097e12f826318fd09e613d84b304f1413600f83951be201ea825c01702914126022803f088d411e2fa81dd1c7541162bf8c631bda182239cc5950af61ce46314eb78bde16943338eb698c700740a449ed874e00a40cc49dd8c661bfa217c62b08b610ba4ebc9dd13ae115c4f64c0584c609346254bdb97b630141318c6297b7092c1268bdaa087028414a824493a711844e949d588aa11644ea49d388b6118c4e949dd88a611744ee50418bde186281fcc1d1916098c6ab463b8c760ed4222503d8a6e0fdc2348611073e106a81dc3e10b1200a41d450398b0a162c36e503789be115c2a7503589be1252215c4df075a115c319849508561e827abc6eb1ead342e29d811a879313942d783c8989f2d7462781d71a1540ce0f681a8a06300a42c483e1074d2b6e15782c111592b1e05784a0958b2b1c0ba816b02fe2b12563cac702f6059c56d4c27a06240cc6864ac7984e2b1a819cc5b03a62d8a818d031190207245c25031838e07345a041c18c7a11ec34041bb837631245ab81d319c106ee81881c103762d02818d02d190130ee8188c3b169e06fc5994c3b838a30ea818cb7f18f606f466d4129825207040e98c4482532d4c0dd8b3c80db04a4036808e963f0084012801d163d3cae26b8f2a9fb7135c7ed502f88ce1572816cb85037a338261dc1d7187540ae24282e4a05333fc683824b18b5324659f8c9103a23162813c2591849409662d8b4103a2324a660c5fb0351309e0b78c2697ff2ffc6608c6904ce2f42660c26504c6301a5ffcd2b17fe09bc62e4c37986e2cbc0d98b58986f06f40db8c4a96972d2c66081c9186d3e062d28f80a047401c0a450218ff211843f9501f89c2154227fc42f09fe153a80ec70d0e1e1aec75a501b8a5a153a80cc681087619ea7f2c5690c893f367e685509caf13b424f8e570d1e029c7f2501789d203627f2c6a71fc93fee3438ff38b161a627f4c2430d161a243854fc58d32163c250497f890211fc459c4ed1cad22062f984008f973b6c387479989c6154239cc5b70e3b1dc43a646a39f8a3c6a242c8811fd20b5c0a08ffb11061a8c348852b015612142dd87cb0f321c747aa46a38d46220416b82cb026e22c445b843111311a8e1c1888305ae22047f482cb05521ce43518f5b1165220616c888105b20b5c3fd82d91fd214ac26b82cb055202ac4bf80b91fe53fa60a082d91fd2285a794cfa50729040e0818f289fd3050416b87f702823fa409b89229fd3050416582d7140e0aa44bc80ab016e1a447fd80d90e3a1f4c3538fe897f307240eb8bf8a02b16dc02787b78e461eda809c43b08fd3696347829e886336942188f709d733ae439640c5819203124ffc62b13fd40462288d6ea01f01241f54da581763692806c0fd20171004293500981fa0902218ce670ed1049e21881269b6b02ec6da8f1a99932d840de8cc8a00f1d243935003a00640248038cc503a62d22804c1b30392071c5a75007837606f45ae5003a006313c59681c11869400e8018b2b039a30ea802c1bb037e342a801c1b7036a2cca5aac1b303922d5204ec09d019d3c2e0028f0aa003001c00780b49ff713847fd4fff816e36d47844ffd8a0215427fdc4db09d223521f1c52f09090f4e1f183d309a516762cf859d09a53fe629584849fd31b246d184db11a93b167f48ff91d8a34da7fcc25504b232027f4cc971fd235da7fbc54b0a920dc27fac0b901b13fce06c8ec30aa13fc6348852f1dbd3fbe1c984929167))) (q (ReplayFast.packedGroup 6 0x2b6a852c2bd214944662799118a2671de43fe45b18b621b1a6eacdd50d91449637890d3062a368e2ff84009a070fcc293495b8f3a1bea41dc79d106f0af43644779a266216c89c87790d8220ec171883b106e14d476b82c7020202dc19f821d06fa1ddc7609091014e343c163840312b6187c1188d0290770d8441b85351dae0b1c08080b7067e08741be87771d824244053883b1a1f0ca408d483b8806187c41d82311a1d20de29a8ed7111d1de642d82c72266040405b85350d8220dc3bc82e31b460ca419f821d06fa1ddc7609091014e046a6d1c64d058e100c30f8d5d12b70b1c3018da312b51de641b913322721bc442d82c70d7a0d843888625067e08741be87790f864494434483b8c0620ba41bd13910b61b0489d82e310760b1c29a811d226220dc044913490770b1c6d1883a9d7b13ac75e4837858e14d48988da3106d44ee8998ae32273216c85e8896a26f1a947435135812a2eea899c85b109a0b1c8605109858e13a43528343221144c631e846f225b374c2ae512b9d3a1c22894c6bd0e11446e29a911988d615726eecddd1b5943ae35382b50d91405e2c285dc9f9708746884e198a26446a56dcadb11b5368e19d80b7224e368c1bc4adba25a2b6c89491189b471a9c05b8da304da09547e590169b471a9c05b8da31c3243aa894c10122563fc405b833f140e25e429c86a7224e0de418d811b014e44a480b512da25a236a897c2bd1cc144b68959119217a2b8c50d50b9812e3a3c85c512ba20a271a894ceb921d5449e35384e90ee61ddc3b1879d1d8209f46d1825b01b144962d7845f0cc5448e32490fd01fe149a88cd1052231446e292811aa233446c88c51218ad2184c0d781e6a23f00340a880cd1bde0a9a7cbc5671f2d44763ee83b2a2370af416088baa233236c4ce90c1138d445e3488a0aa22b05741da85a5089943c62b390f09dbf136c76f498d87262632889c1dd0c3d38661298e18a22300d4047510f94ca293412b8a8883330e941d180290b120662886c6670e11442e7da835504f9442636487c9012e3a3c7a98f088bcb0f9c2f25107813e091a882c1411111440e0aa81570086169a880c4eb1d7a3ccc7bb50ff87b6396c1d350fd80ea06ba1d9c3b3197143ee1288c74a1f30cac30f50f784a634b287ac5f30b1a149c37a86189e1f0f6478750f382021bc418a45f38b1a17cc30c50f18ada1862877c4bd097e0a82876c6850ded43ae05b829ea1d315a42b88698a1cf3c447f950e58d0a1bdc2b48f90a1b700d402c50cf9a9e09a463a501b853a0a940638246852f064c8678198852b0a5c14a84d29f8b1af43874fa78972149a7a3c58b0b1a1292788c56b0ae2186273ac453203536d61aa8db487370e6c44487fd09c2029c86387a51d8243526fac1a1062936761ab834b133d2b4e39e8d9c8f8f071c624479b8a72149a1cdc39b11111b2e3528ee88a7b14e41dfcfc51be50e6e409839b0ffa1f1c27090c70f4a3b047a3879d0d961a9c05d87a1012e14f443483bf0f36141c56947c7a18e1e943ce8da30d1e09d43608df52056138415b90c70f4a3b04729879d1b461e8404b8f711cea0c9c3e34e7584da354272cc35b1b750e6e409839b0ff916ce270852d21b50e6e447883f218e1e8404b839b058239d42d98e59112e3dbc4264e598a7239622d9d0c70f42025c296840306ba1af4571870f0c7a11ec788845d0b66355c16588249e23263c1a590829cb30c9c788439b8736204a3e3cff113310e6e29686c1107e43946fa8e590736439c87486c1116e1a643e38fa711c543a634784e10d82431c3d2879d05821b243528699112e3e9e35c856f1f4d439e193810106b24332872c7fd1ceb02dc1608e751105438e1ae838ea1c318342b941c1838219ea86fc35b1eb543761ad838ea1b71a446e24f5589c215443d2879d1d823d5286cc03900b9371622e83931b8a153a86bc5391b5943561608e52a1a715243788ddd06293fc61608ff0a1a3120c22250cf80720572866cf910d3208fc18950cb89e242a2864ca3d0df9431e29687989d873b0c3cc50a5863a3b9a774c0b71dd1259e19d833512cd41ae83590a511f93fc67f884b31ce9398610e86a50c520d04730406387fe018c04750c5800a001c04750c389e611ac73f4ef79dee09f2860c31d1dd542f605b86a5068642f485dc0971d1e42ea743c3431cca14347414db5817203646da872d0a1a3a3c7434ee581f20cd477250bd858e1dcc85e83789ceb14bc73a50bf815a02cc00850bd858e13a43e4872d0d9209b484850bb868642e67a6850d1e1142de04b8e8f024614347a650b58b82173475a500598ae401466350b38d222702806c00f09164032858cac709e23ccc85440a5817a0292592cb251632072c58e50af89861224856c2470545429619a90a49da7136c76950ab88c2115443c46cd8fbe1db417846c78d8e12a436650a9815e37ca853c6bd0d6e09127f8c4e901563fc27f7c52f1fdd4296198833711e141160eb9044986314446184c738bea31ca832c33d20c9275e4e989d693ab116c4ea4f2b8a563caa12fc26704bd40160d990048d9713a43654f4789d23d1a177c58f05dd42160f09084a05f14cc8174f498a763d22851c4f51dd9155600f8554a1431a242b8856f0c8a1a2c3884f7789d63dda84fc6eb066e3d3223bc4770c894276178876f0eda) (q (ReplayFast.packedGroup 6 0xe6e51e80b709c21a9485c914c810b021431885648243048427085b3014e0e6c84883e3015e26f43d185bb1b4e16c21f1c4e107c6154429688cd057a27f21f1cda7106d0e6e2d980a702420e6c1f186fd015e039441d49bd8aa2367c29689ee90771b0434d82bd1ac21da634888828dfb13843b486fd119a22c429685510f421eb43be883b15c6238a41dce8f057a1a941a190b70e0208041be46fd89c21bf21f1c0a709c220ec4da87a30f4a16ec7608da5117e02bc4de83e31381369627090d493fb43044c949638696258a2d9c121073613842a6811d0286216c43a833f0a5a15443d6877d058a20946d382bd0ed221341bc883f02020c6c89a914510d216cc44142c5858a45d24f3ce8b13dd26f634790cb2165256e15a833b06f920ee2a8852d136920de27088b70dfb0b1c19f8ec28d9302dc7584121a122048408e854d0736050c6d38d9f12b6220a090c9bd02421b16571884c8b633bf44cc43cb8c2a10841fc90fd03d50f2605b82c71dc90486090903d212226f436083cb07921b143d2879d0d36284450f82bd0d2235842d882d112ad16c616285b0879314ec35283430b5e1e8474790b71e9a427c38080830dd2189436491170c4e0f242a383f7089a130429381010d222662364c4e10d4a36942d746c59b3e28421e5d0910242225c1e585af9b3e220a1e5c34309c21a943d087a51d1e42dc3ce8701010618947e4883701120f2634889fc824340f4848812121961a3c8ac84e1079616bc1e49163143d0f268ac90cb0d1e2b1c1c883cb0f4a287c23183c88b5f4564865868f10d60f2e27083cb10d2458c44743cb89c21a941a187a10f4a3a3c3ce87010d8a0f2c2d7888e879718a44f34121a07a42444de8897158e0e44865868f015e13c406184e10d4a0d0c8c781210aa2140437e883b0fc1048627086a50f421e9404b8e8f216e1e743c48f4d0e02020c364850d0c4a0aa40908fc901e212c402483cb08ae21fa8c7d15910d1460e211841f07ee12028a8cc49192607145a0513b86422622029c0532275437e2c78422a1bb08f405250918736216a81ec39b0a9a04740a14e578582395a77ec52b1df9343e0808d0e9eab02dc84844918a56124278fc3f722aa11326d2c83b0f4926f61cd885b0ed220fa3dcc9ad205610c622b89bc885702243fa439b827a1ff43dc813d0856153408e864d073621d2215c7b908623c7c080853b016e1a947aa902b10fe0b046d2842b10d13f261fb8fc89e3f02dc37c8f1ea057121c2a383f708d218ec81e47db8a8e1f6a5e2c3a1094110c644b8bc50f7204f4360843102020c9c378835b21be39647ef8315097a1adc31a82451b36003c29e81ab205608a486e4431886220fa5e2c7b915c61af41ae870f0c7a213408e809506962f14864c08910fd1ee644787b91b5f04f43fe47b98f72225c35284e1219236bc8a887e49b4b22cc24f80a71b493d567aa88829e3f213478f88968f0316dc1ca87810f691ee63dc832706b63f7c11b813d0ffa223c05b8ae3107e1a9c15b919110ea463c8c15191827a1ff415b86a7016e13848c8918f8f421d8c1a8827c8f7304f43fe888f231e213443a852d08c21ee28c7c84d09c2463c8c8cd9f092a458c441844f08b621a443f83f7136d463e07c87a1012e0d2c784518d87ee11947c6518787ee190476844738a42108423985250a42461c08d503da07a340a768c57307e63b422a7c5030a9d26de29d89b689ff1cfc04b87930f4213fa218c431109926ee23189baa317116c4d24f21876a134a3f1c6270fc63c82712ce250e151d763ae87ac9eab14ac05586911ea926ee22b89baa31316341d54f7f8d7a3dfa8c3c42305df00ac1775185a2ee0de28c1d0c715b5458e23184948fa30c8c74047c98f92458c3e851818f4240d2761cfff1ca6140c761517f89423ccc251517d9f261dea8bbc4e122ed45ee05d833b024945e67498d9ea2ef1dcc3bd91639d1e3aac8b1443d887a149a8bac21b06f9259e1a18966a2a3140c7c94da78f5a1df46d34769857a138419d8fe322a209543b45173867e3a7a8b8c6bd06c23e3c1538f15063145be1d68451079545b62c6858b1d5945ae2c6861a935f0d5c4d750c98d4a0d5c86451698ada186a8b3cedb09a51a861d686a0936f0e6420e498393063c7c4db5165910621a41c98874a2c73ff47a64f839f0610728b0c21d111d457e6fc8608807f00fc0474eb19d620482898d1310c7a11bc2888513088a13343844f8788a23e1a8aec33f011208747a5515b843a1fe285dc4e106861a9405b90bb147a45363d0914d1b6145661cc8ac6a2af0c744ce51558982149a88ec39911663d2488e4377843a0dda8a9c2c71dd5453e0808526a23b0e7488e90be8ed31a9c05d827d0ed23aac733914e9b43140c6d05151a1d61f243e880971d56453e6d0914d8a0615428a5c61508413e6e7cd87728df712ac37d4da7866a369a796c4531e59452627082b51fc541fe1aa907e89b70e4c26d4833855e20ca56dc889027e2b6a26dc4db0a5e12428a3d1250a4d451629c80af0235450e35f8f0ca283396c078513f8d7a0d847c7513d8b1a0e8a89dc0c305a203c289cc3670e1544d6061805705a23722899cd39182e095c64350a98d22281a4adc4f121521a3c15e80f9066a0c744ad84ab1cc9256e19a80f9057a0c746d38e6512b61dda56dd1052266) (ReplayFast.packedGroup 6 0x3632791c68704853bf629d83f708d2452a776c0311dcb00540274d4f831a03ac02c45b180de06ba0e3c1c70b6134ae2fe81ac849309246348d3504ba34aa124c24918fe092c6a74249849243ea765c35d0d7a13bc7e04e9f89ea39e629a855c8be317d42f883148893111422483b7011d31ee27e86e0989f1a7c7ed869897b3182473c87be963f05d46314023963e2f6458c8023166d2f6600d801f17b12f4e5e9825b18e9071e63d8c4f038e07245bf4c4f98f62d7c0e98c4e98f707540eb81cb16b916c663d85b1165a076462745b1839e16c263dcc57167a073463d4e998b4e3e72749c373057a25aa13fc6ad04fd399e2fe81a8984b30946b08263192d397624384890d3d38b61a08fd49c530ce474f47118d7a1c426d8cae30d7a06bc2fe87089b4f1bc43844da18dae161c7cb85e2986300542bb840b078a0e52607c3050c91302e1498f80940b302c607826b17a526ee3588f8493530aec1bc49818172449c1bc4967807206140ac496181f20cd409144ad868612b23e8c2ab06e91f0e2e785c31d6912b674780970959153e09281230956153a3dcc69509de38a23d3cf2321051e2615d90c08eb7259c83546638a4630c2084c10921b9124626b84908bff1ae47bc45f3882617ca2d9c4d91fdd16be2ff90fc89ff151c79c439da2d610721ccc3b50899035e1cc839d116613b47a480a7015a38b480780d6884f1a1c34f42c181f23a3c04b86eb213508962a49186824f02ec2d9411f80de00fa01dc225027a040429d812100761bc416088930d62216c447821d023e0fdc3ed84871106367c3d6877d024e18fc320833f22e60dec3dc89bb014e09842278f2a824f1bc43ed8487110614ac7bf8427017620fa08fc88f043a1ac427e853b02021524378887f08b6049c31284ff0f4e047c3e1883f0cc6030c1b082d522e216b415286e30b4a1f5c7f28fd889ff367c81a918f1105047e05d811f0f41049e22d86f11efe3e3c41f832f017613fc08f80890c56129c3d081270a06154a213c6f10a923e3c19787db09823c7c7988083089e3a642a942c180761bc4112813d020214ec09082c111261ac47bd8f850e162b8c312832f10b620fc43f88250176086c0a68089024a1d6c39f42c18c7a0b0201dc225027a04843c48897020214ec213889309fa216c2d780c30d6a0b5477f86e10b0e00ec7ec869f054615bc24485710de625fc32187db22c2347c3148a048077030c080853b090e2b1c0578b3301e245841188a7f09a6167401d83f30fb516be2d780af22b22ccc41f882f1b4221a2213c54d023a109c44984fd0fa2030c35a82d51dfe1b842c3885b12c23f64151864722c225fc68f8627111d25fe0c3823292c3109c057897f16660254323823122c22ecc68f84291a2d1f4642d888f135220fa3c4c8970242224c11284fd027a040429d87d10f12030c35a82d51dfe3e143708e910b7a17247ec82a302b2002c01c80450bce0fcc0788113062e1a7c244857109a606ac28b861508451ee659989608f130b5406184fd020214ec56380af22b20e4459980f12056012443f878920fa21a23c4c7a50f5a1e243be87b906862586417832304320dea3dcc9ad0f72137c72e47d18fa216bc44b44ad8246049428684ac8b5f369c3d085ae8fa3040429d80af22b22ccc4b087d1205621fa4b0c9d113d225844c08da185560c8c26f8fe28fa336846d387a11b62140441f882f05561f426d8d03710d1369e76c883e9b4325b44d687b91db24602599c1010652342a4fec35706a225ba3e4d0a11b350896112854d023a1f240a149b78bae1b923e4c35b15c63d6c35b87c891c3025c74786ff0e02143484b47cf86861dcc3bd87cf1d1e3aac41bcffd09591f661558e808b630744599449f8d661b92112c2250ff9106e09088e087d304844e74225912e20dc20d82250226029c27185af0f461e942dd8ec11ca6220c7fc826104ca3202112c11d0a9a050c05384e3016e14ec05980ad0b623694277822501b23b043d28495089e10bc4db8f630732127c1fd83f90d2615cc71685c307d1089608982a9057e27f41ac838f044a20922d8c631023a15340a180a709c602dc29d8da50b62036476087a5092a113c2178f63073226dc3ec841e8b63044c080853b0a9a369c6d085210dea16c26d3c4ef1d9620fa6d0c2a909de121c24e86950d26368429383f91e8215cc8c186b30b861b922d8c49d0b61369609088929b432a6412e8a64947b0bd4152450b8b161a7a217c86908c6223a08fc0dd012e022408f850b085d20de29d8101023a15340a183270235106e080853b0242153408e8143112620dc43f89fd059e106a41bc0b7112e0d5c51e883693fb20fc4eec631112d26f62458489048926ee2a48421083a163476849a98d5a0d0c313845b0e021f947558e671b42154a453c6b11dda1b742eb82de906f20dc4ee483b9e9242fa41bc7e501123cf231bc72d1d82025c3d28636885b3dcc21647c9864e0d6c7ef81010a76366c08d44ff88b6022431584ff02491e663cc89bb13511e66231918a8dfb3aac73386378f32140c784463189c602dc1aa86ad1f9a28f42818db08b671ab46d845b19e82108a20dc54707ee11a431d85b11da2172430886df0b1e106a2d8c6f50c6e0b022b2c0b702490b062a383f708d2455479842af85820abc45344e19d2612521f1c4e10f91)))) (q (q (ReplayFast.packedGroup 6 0x48760c59072a437159c2b786b30b8a47868f0869e8bff1bcc2ff521997d206f458e4f298b063ca43d852178afe052290ad213200e4352909c01d081201f2051c2fd014637ba908c25704b6325a5e2c5371789483e63881d11661483657a816518ed47062b491c0a04f409c5f05021a0421fda905c57f209548262f686fe8247022419f81229a67137c7c380dd1a65481e3588da69d470ce47514f5d8d623d72902c4fb193920de19b88369f53324c5ca81bd19d937161b28e5101963fe25ffc4f905b23ea25e9c4d71b892b865708bff049e09645e94d338f4239d2094cd33025145161249203228a317a901c24904c2317a701c1111c051a8e3518882a40313d43d44c758576425a570cbff15c2093412b8c749bdb147428c84d28c0f17a42bf86071bda412a8ffc333133d0c3e193830e93470cd44d151fd8992130c08b810f1c09438630990e0a3f7381475751f989ea1b727e7c12f22212d6e05c8fce969b2d6c59881b3169909e611c8278a3ef0acc7145127843a3b8241bc4e306f21dcc3bb877b1d1e3b04755883701b13a6e78087e10ece0d243568e9a914b0acc15a88a49cb70ad48934e399c72396c02c51f5857642424dbc6b505a626da8f9c6b50bae47c616986e4a3df0b1c73051ed80b606527dac35d0d7a0b3c8ef870a9d3702e411c8e9a9d1746e4745427f81763ed413f51eb8172138c24a84e10f421e943b18ec104fa094c7fa49b789ea26da8f4c4ef1be53b8677086fe895f0aec25751e786ca3f1274cce0f1d3120a6415845d10510c461888318a3cb062c83751e38d6616f43724faf8d661abc3408faf0cfd478627786e4a3bf1ac427c87c30dc93f0e358900f1f861c2a8eec6b1210209ea781c04b1e05476e70481329f3703e47cd507b8a9241ec881851d1ef53ffe27380f91ffd4766144907aa3af009c05a51d580560e92815c5372055474e2368f8c9f373e6c1ba476584721d928e8c0a71fe946be05591aea39f1614332861aa39b0bd412151cb8bde19a47a0461d8bde19a430e51c9830e3b3a726c6731c99471e0c680e905d147160148f9ea38715c42c5832d0d3e14e40808e04846b0e1c0c78234a38315c434f51bfa1d218828dec40710bd46ee2b88620a24f02e489351b9868623828dbd0b107493f46279846b1fa23e328dac4f90d6a0b4c7d44fa59f4a1ec23bfc34311c21dfa8d7d1af0b65031606284d2a36702bc27880f0a3631bac37f4ef98d623be2716c4fd0d62420436e46a58d4a38b28d7c79501ba3e1a8d6c6b11eb546ae0838526a3531b743708ec705bd3bce77980d487e3176c1f851a786ae048a8bcc19704651f263e48d0aa12f45e418e9096a34b02ac7ff45f98bf210028d1c4f90f890fc627c83f0a3431a9438050918c5242448b9519f82422b6a8cec5850c31466e8408678a33335d4670820719613c7e2a3853b1e3d3b7e15e86a50d223b7a8cbc6b505aa13f477f86e10b0e109a8cac9bd1b361a2c2934f059e0a15426a0c24b1a81464e1fd8092a3231224123518b900a2b6c428518780e2024a8c1c92d0d22247a475c33f06720ccc475518184ee38ca8bacdf100fd45a61e2904c993b152464e5117838a30d2859c56722d11da63b48892939f42cc4e74a1da22e287205fc0c3017e0d9a8b8c5f7086a1002769c6a51da545ae080830b1bb945662738ff4a2ab45dc1bd4acf95c6399c66087088bbf17842ef86b5159d45366a88c8102c632c2867c66d21011b0e6bb86c31ae1281650287ab219d45161358c5c9a4709541244c5f9a46093c1328c5e9a4731b412c8d229beb004470d8df4a21719ac84050fd825e0252070c0ef01c2134a86ec0e921b938ce00b814f1c66052287dc1010606377286ec027031a436a63fcc7f220543562bf81d718c5430616786b5054142e606182a0a16f0d5c1cd50a188c2154a84fc5670b421a7c371506d830e41b284ec6eb01f20d3c84e46cd8dd60d2411c86cd1e01426e8be837a9f2712a47c949a989c615443d6877d1351425e19b83789dd70b0c775509191c21dca7f7cf3f0ae5398e19c83751cc63fba840ce6b0dda3dea83ec21d06660dea835c4891f4139f618e8e7c8f9f1dcc3e787cd1d1e3d4e2548f529e3702e415b80d89d030acc74044e18576138c27083789dcf0b1c7734f0786862384783474185561d0478d503d9cb645fa81bc5311cb6440281ac5850dbd403e358870e9b9716846fd4d358b120ea21d1c3d90745056e25f828f02b531fe1478dca98d317ac0cf415b9c3a056c02184d2980f113423e423583c208d25e8cbd11a6a30041358251180d2f465e88c6918fe096c62f4c6984a609b46344bd197a22f5412a8bde980334d46008259182534d6137826904ae34d261dc00b000e0162094cc3b025207640e18b2a9e57194c83a46518ca241d200cc0191e56013a7fcc52502653fd61598ff49fdf022405d81249fc718f476d8fba9fb703ec0994fd58d5a442a7e4c28104813f067e0826304ae34b27e0cc11049630227c7c16502e6327a7bfcf7f1f1e2f841298c6a9f1f09a41288c089eff320460a82571a6d3de658283c51ad53dce27c84f509051b3e2c386cf0d313d261fe844c8fc7003400780928caf195c32e8d9688ab11543f14f3d8816411279cc06f03c53cae84087b09a33344465a8161190d345e7958d190caa345a795c6590cae) (q (ReplayFast.packedGroup 6 0x390a0a7c12f21fa1104036810d022a0e14118854706da414c38281eb0a4e1614835406d80da147c287811a80db01341c28233031e04bc212814300da053c1b791351f32155a036c3850466063c0c8812f0286133c11890fd0ba2176c060806d011e342c0378071090607ac8208444829f04bc1c28425028608cc0c781910462053c2e98dc909a202fc01e8b33011e01bc7df81ea829f053c7cc8bd0829f053c1c28231084a0c142b0838504622ccc241812f028608cc0c78191099e43f422285111a1d053e1c28233031e064409784250286133c87e855f029e144429d90d0829f157c09790c5070a109457f90fd033e053c685848308921484384455f870a08c42cd90531bc510961c28233031e08c4720812f218a43f429a819f011e00f421284bd09ea13cc2af836706da0a8c6e98c0f0ac3166c6f1455f8a6a0e1468782308aaf281412f825d04c22f7a212c12f218a14d40cf808f007a01041c2823121fa151c2698d0f15fd09de6e084370ab9067e0058dfc80a314748948ee30ab901362ab842504ee155c097838500a20bac1b6804d21fa151c2cd8705033e149a13bc55f0aae09dc1c282310a7607ac8208424833f0e14119818f025e0144175836706da43f42b085630aae09dc0c8823100da043402081eb033e405c6e4911b0285158e25f80c31cf2050a2b0c557025e3b8c212455f870a09dc6f082308aaf0e14097805105d60d9c119818f1c8242ba028c2771c8201442ab8a67040e29ba2abc0510c4a109613b8385046608c40f58585009a063c0c890fd0a8e04bc0a784250aae11142af81151c0d157e2c2811b0ab2050c2418f1121e213ec07880bf208637322abc5471c0e14d408a84cf028510960268277070a08c40f5814f0b0a43f42a3812f0a76183c68587db044a0ed47688eb506d908968c683850462151c22284670286039c06f84d30b3a38bc6f1414f870a04bc292810100f901460288385025e0d9c13a836d04ee3204119819102be08c40d88e4121fa07ac2c282251dc6110c2cd814f1442067c2ee9205028613cc2ab419f9d3e050c27e8c9c829f338400b8275029e15842b1904b1c661d2c5a18df71c61053e00b86bd04ea10942af85830b02171c3a7819f0ea21d640a78df700f22d0a2e3c59b0a8e0194034808f146e2df45c1803d07ba179c6d485998d263e82212d04b0e8a10940cf80691709089666e8b01195e2e04034874f0ea2053c2af8563209638dc0cf4051870a08cc0c8805114422c040268277070a08c487e854703d604042cd85850bde190c37885270ae614ec7884051809a09dc1c28233031e08c487e8547025e07ac2c281010bda171c028853b0c1e1664112864280a30e141188277046607ac09790fd0a8e06c40af818f1902013400b85ed028603447208755077a2a0466e8caf170201a4019874f0e3e0142540c58520811d561c282330462063c0f581430b0a064424190410202151c2cc8445022a133a2e3c5470b36167c2e38599088a105c24145ed820214d42cc859b0bde155c32184b71e9d166654a8527060e319a2abc5851dc647e42ae404d84ee320472090fd025e14841fb843707fe11040478005005e0e14119818f0322057c118804d05d601f61b3912906d901360d881eb0eaa155c38f8599009a2d0c1038b4e809b013466c8ee5077a0f0c7cf8cd6809b005c2f68069033e081c3ac8cab194e37dc026807c8eab35b466e8b01170201a43a7871f1dca0ef41e18f9f1ad11d3e3a38755209615840cf45578aae166656e820715cd155e3a387b10eaa412c2b085810aae067c10380691685155e66f8cd70dce334c1318bea809b3b9422f804d0576215a13bcc81070a08cc0c7819102be08c40d88e4121fa04bc0ee855715f22a042d78441060a09dc6a5824b1a6109de2bf859921aa2a2c3a284090e9e09da2cccb43156e2e045b98b670b324602545c57f21aa1d143a6874f0e3609dc3288c6684ef35b46558d4915f634bc2cc8277029d2a060378449181e487c540824b15152be62ab812f00de023c01e8041005e0e1411890c503ba3204119818f0322057c0d890fd0a8e10dc57c84651986108a57ccf0f18022be40a14c018ab62a5c18484d315ff36cc1b34af981a204fc24183bd15f2005c028871f0e8e1ec490b8d6695f32be457f8ab708163ca22abc12f00de023c01e83850466063c0c890fd0a22155c2248559028614ec08a8dc90905155e287812f00de023c01e8041070a320487e85470b36303c72a870709a6155c0a1811509fa13ec6d48c00a43f151c220830920a547e629990409c5f1ad4358836e99873c3c69a84672366050a184c30b06111ae635c8e2e987308744424b4d969a330c62681b71871330e0e481bd19853eb60838faca1230d0c84851cf88de3a7a8e6c66f20251f3e1a187ce82b713440ad4f29804a3ca278dc4e91e353f3e0378fcea06f13ac81b4acf8d7a2b3a58fc1c9163d2f4e2968bd2a15f122c8574623838a188a1cbc583072d458e35891f89b4717bc8e747b985024732367c6830d9d198e28d866280eb01d46d1462d8a6e1ee2042c62d0109089631f8224a23713cc88d51258a224492891c5fb224511ce28984729d87138c7614fd581763f52869c10b21a542be26290ae8c4717ac31144df89be458a83fc34320fd0e5e01283969c1f3fdc0ae80431c1d) (ReplayFast.packedGroup 6 0x146097838506da0dbc028829502862b4429a855d097e12f4080806d218a02d40cf8ddb007e0a8c17a811a833f431418382f90546067c01f4405880a2e346c084091b0d11265888d831b1a0f0e1e191bc852b04bc1c2836f0186013477f805106da431487e854702021124149830505ea08fc18385632366155c08a80e71cfe10fc14a851b0b8e3e0c8db45c785d6065c520851b045a08cc326863b21c22aa42af862314e510fe2a384c1087e149a2abc12f070a0dbc061805121fa0db40268eff08920bd411f856323660404862832f099e372408d813f0a2214ec22291b70d3618942af855710ee202447089e713e5158e07680e30a7a1a6c12f4449825e0e141b6810106de030c028804d21fa151c11282c90892158c88880e300e2343c293822d0986061415145638202030c2a380f102260c5c0379047007e0a8c26187db191a19e48bc4449825e0e141b6836f00a20b2411280c3009a3bfc86290fd065e020c374852105f20eac05380af01c639fc7c1869b236e157c2ab84488abf1a6c3b48d8a8aaf139420384da89cb2de45c282611731112643b84490e861f9c7a689f689b7355c6b782611b25112640491a70a0627dc76f89ee880b10146c7840717291016202840b171d0eae86280f1033e4442164c225018604bc86284bd01ce0a8c01f8ddb05f2067a112c101018604bc2898117022a0c5c0378fcf007e2c3c0784051825e0e141b7836d21fa151c140828d00a2050c08082d101ca08b41948d0f0a1e144c0708317008201bc04740518a6a15742798385025e04fc74f836d15a20dbc140806d218a01441188329016a053e34d8bd080a30e14097813f0a6a157425d84b71d3e2b44026805121f9018e3ce8ec1059101461b6810106de0a04154806d218a151c19780b50d360ba4113916b00a219e4220852705f22f42028c2170cd211147988521062e0c6c1ba87750eee16ec3ce889311061a44769887709b621aa026d0fd009a19dc339805107ee14ec2104051825e43f41c2804d0ce619dc336806309ca053c2e485bd1c5e3a7c028814306ce0b5463d414f825e43f41c2804d0cee19b4339806309ca053c11690c5044a155c1d5844906520d9c1b691290a42474c2af4449825e43f41c2804d0cee19b4339806309ca053c11690c500da158c05a81eb01ca01bc1248449060a16ba2b1cbd104be0a0417045578ce619dc2e585890abd097e502855704be2f541328c128abf1da42af856311060e4c4874563a33e158a2dfc5bf0726281c8988a108b7f278489889e88ac7220c2af839310cd157e6c28d7f08122e2a272c12f070a013434d90cf06da157c1b74063a18a151c2438ad1028642c486584fb23a61b3c0314225844a04bc87e8385009a19cc33b866d09ca17542df85cb0d360142272c385025e43f402686730cee19b40a7822d044a01b419484e5240e0d846d3869b05c2429c124c5c718be0922272c225070a04bc87e804d0ce619dc336814f0b5a085c19784e4844b04bc87e8385009a19b4862836706da09d489491310a42050c8e990b1009a19b433b86730b5a04bc1c290fd042e0cbc0a7822d044a108c272c36f0abe13944da455f809a19b433b86731c820e1487e812f0b9216f47178e9f00a2050c7ec86d701860a8a272c94d13ee27e44ec82b909ca375a211c36112e50896097804d0cee19b43398e4100da0e1487e8217065e020c1b3836d15fe44a42908db70892158c03782a303d60aa418d880913263e6c4da414f8bae17042e6869b00a20d9c1b690b52251014606f844907fa014206fc06f00e20fcc30080519fc615cc2ff836e809b0e14118804d06520142036c00d001e023a028c385046201340f08233031e0644720812f218a43f41b3836d00da037c0a784b70a1e01420a7c12f21fa0e148628e41046208cc0c8818f009a078403680df06da0d9c2a3810f0226045c29387050dde1bb46e98fd10aba10e414a8ec71f322b8206fc36d06ce151c0a1810f0226045c26780bf226a46cc8578d350a4e108c38290d080db04bc1c2836d06ce43f42908441225101361c28233031e08c472090fd0a8e04bc0368115021a053c0268367044a07ac2c280df0a360fdc70340df8b0a0db41b3810d022a151c06f81431ba6157c28e91288abf151c8178e0681bf043408a80e701be42bc293859d1d69089608681150a8e01bc0d785af0bfa42bc293404d809a0e14119818f04623904097855f06de089403783050346023c01e82a30ba61ae2112c12f070a157c1b7814f00da043408a8233031e08c472090c521fa151c0f585850bba179c0a180df0bda149c7038307044a133415145ed955a29cc1038a688bcf043408a813f1d9a0e1411881eb0b0a151c2938e07044a0ed41f945dd825e0e141b7810d218a43f42a3851b0a420ffc1fe843f062e1f7435c809f052a039c0a18dd10169157e036810d070a08c487e83610de2157c0f583170bba0fdc1fe919c8bbb043408a85472329157e097806f011e00f402083850462068c18290fd0a8e01b408a810d029e0134119855f0a3615840a180e722ce174e0c785870b8f348c8a24561807a01046e982768abf151c37885270986369a0a7c06d021a045402683850466063c11890fd0a8e11042cd814f084a1c1431f85271da216142c381eb00de303c901914504a2295a212c6431caa))) (q (q (ReplayFast.packedGroup 6 0xfbc08d40ed890e453a029c12f070a0144771804d00fa43f421b85470202014c073c4870f35014e097803f00a6067c0734053825e0e140a180511dc6013489490fd0872151c14682d101ca0e04070850f00a5039e1c2812f007e0144771804d028601f408086c121fa10dc2a380ed044a0a4c34d80e681db149c34d8ab081cf04bc1c280511dc6013403e8101028643f421b85471562149c1128305023d013687e8051086e151c1c285130a3a03b411682330cea013418482f903d50136097838521fa0144076823308de050c23490c508da42c428e803f0d8210e4771804d0a8e0db457f8c9d0dde1bb407080e704ee3f8c34b85ab05262b8213bc143018601b42b38dfb2159067e36090a90242460a08fcd9919e2081c65f40eda1fa014421c804d01da047c05f819705320a6c6f6411f81da01340978051007e1b041c2855b02860b4427880e7032e0a4c34d8ae081db014409790c5070a43f401a811f01da04bc87e8385218a014401a811f01c6030c6a7851d0a2610e464e836d05f20eaa08fc14308d6016a06fcda706cd00fe87e8051087204bc771844f009a43141c28083007e067c3848da70a261474292836701be11bc09f846b0ab609dc2b08233017e047a06fc51d02863bfc64e84f1125a216444380df0f42025c4b0884a833f00fc87e8051086e04bc2278547070a020c2618e2f15fe1af438181010a4e156429c881110b2221c06f87a1012e45ec41e40df9f8e283a047c4d91db900fe1c2812f007e023c7178810811f04bc1c2836d020243f402884370a8e023c06f814308de14d41188527090e108a06fc08f007e04bc1c2836f06da43f4028843708723b8c0268547027e3bfc0618921125e037c269850f090e2ab448e86291b3e249c3d1846908da014c2dd8915121a029c2d940df825e04fc490810121fa151c25b84fb09e2149c486891d0a7624548c18bd2811f00fc097838506de0db487e8051087201342a3851d060e023c06180e1059237b2047c36f0286156c05f86e5102100fe097838506da04041b790fd00a210dc21c804d218a151c01f84870a72149c17c808f028611bc275846b046602fc06f84d3019a047e14c805b032d037e1978e2f10b21fec44a91f5111902fe145828d1bd9023e29c80c3015e13c46f6828d075500fe097838506de01440268083007e15640a18eff10b2220c44388951b3e12b43d0403f825e0e141b790fd00a210e4771804d218a02fc08f846f08d211b433a8143074a3bfc02980a702260394071869b09ca00fc439808f057235742058d54811f25444a98f37129500fe1b6836f1ed2065c2c880df007d014e097838506de43f4028846f0286030c0268eff06da19d4862846d08d20e9421b84391dc6151c220822d1ed20b440cf8053011e1a6c2c880de833f04040cf4441825e0e14687836c833f12dc25e819f0a4d047e097838506da08c408f84239a1e0fbe097806d218a02d208fc12f070a0db4118832906de0144026813f1dfe047c241803b142d047e1c2823305a208c487e8439025e3b8c02690c5231a015c27d83ef231207ac08f85dc817f04bc1c2836f21fa014402680bf08d611040a140bf825e0e141b78051009a43f405f8423046611040a188bd0ab638bc8f844419dfe2162211c46f08d2050c77f89bf135626cc4e78bd3138902fe097838506da014403690c521fa03440a1846f046202d46874051870a216c026838521fa04bc02884410846050c05f8f8d09f639fc1ff9110884714d489640bf825e0e1402680510882112403690c521fa02fc2668aff0d7a1c0c14a8f3102020ff485891b71db61a6c21182310652179c2c84423825e43f402880bf052a0ffc1c28aff00da429c0268441218a133479890b1007e44448db81010e061adc35d813f042e020c33c904721c20c5c116831b02be065c1548422899f11744434423865e0dd43b980970c9a1be421184cf161636245c68d811b06339c64483c7037a1ce2211c32f084621bc8bd8e951225133e2df8e95110502fe0978385009a0144220844900da43f43848da70a421bb46db8367017e11141da8eb5099e19e4870858b045a0cb41688248899f08cc16882a3030a46cc267869b02260922224ce2f1d3e369c0a18eff06cd1106028804d070a43f4097863d0e0e08cc2ab81430892110416e827a889313ec02b8e7e888304bc1c28557028643f4028863d0462110c8628441090e42c405784f1166632741b34441a1fa110409790c50ba601442248361070a43f431e8231065204bc2ab81430e0e18fc38286410886110402690c50a8e46dc2e5850f01c21a6c26d869b0b8e1da42af83c11b29179e8238f11048a0c5a2eec385046608c402681eb1f9e065a2e5c3290202149c76889bd062e1a6c8238590889304bc1c28557028643f4028863d0466110c220804d218a0d9c16885d3236e172c2248d568ba714ec7c145cb825e0e142ab8143218a46dc02890fd088619041b3863d04660b442e5804d0892065c6058aa3193a039c5ed45cb81da259c8578c9c8893171c2e58aa71722327407684488b970f1c1e08aa1161603b464e45c78ac6277c4f281211215158e42f846110c5155e1c290fd00a218f41198705088204bc026806d218a151c568813f0a6a02d42ae8ddb096e444401f8527021e04040cb8fc91efd0a5626687070889) (ReplayFast.packedGroup 6 0x2dc15d8e6496a711447a248f1867223c23f1c4871c711e363f18daa820f041c2a5878c969f18f47bd478d8d6a1e32221c04108861d525a5c4870c5a14dc1f98fee96931acc75f83f31e7d2d0e35a84ef090e2c2c1504b3d8d6a0b4c72f4b2b85762c4e7418379096612a477a4b0f890e45b47034b0b854e0b4c63f4b019c0a186a4ffc53313fd2a8e3758aa295ff0bcc0fa86fe95f70cfc10c909a95f31acc35790e095cf0b0c7774ac585a63e8a3c6c78d1da92ade35a90b8955b38f41514a37856628da554c58523912a9e10e909a91e30d044784659983a308c32c8bfc954718a41a09126911b20444469131012a21f40448bbe9543185c82b4a95843a22322e6c5670b9a0a5a416c21910591a8622c86a0941b089c5064a8f8d7a0d9463e44d18e1e1c342688ff895170b5427e86b10a92175436b8e6b1df212241208a85801a02f47ce4a81855622b2534c56f14d129e675a8f7a90630ccc4184a779cda14742ce4a6f97fa3aa467f474186761d02534c5710c891e5e15987971fe9283630985cd0d0127fe23a914a93f702dc743478d887e134a238c36501961af4238855b1ca2479c29291db1bd91cde39b878c8c6727fc319862913f527fe4ff8a0c94cf1ac481c8fbe86271484291831294c3166c372463b8c76389252fcd0d070a359221dce671ef504ce21d813294bb0b5435a8c7a94af0d9431d8e508d4302243504a5584324552523c041013128de19e84e306f228dc74048e186ae18a4470425d9ade355c12e8c8a946f14048be484b8bae212a4dec629043a3c1a2eec07506110a4614c829b1d310a3e148828f1d31130629884eb1f3217743ee443f80821304293843f230d0e5e7d28396848b152c1228241137a1a2c8d54a21960a32040bd8d709423303463782571a49283e2718f04940b348464b81731625045650289e703960452502c24b049e3242457c8af1a5a31ac1328d4493ef09bc67e49e9948e295412d8a6093cf2cbc62581d118c922be4578c7704b235824f2cc3716951f1e00b80330b2e40520dcc1b90f8e33820fbc1f7196a07c464c41f783de07dc672469d8ade16f434e48f58dae178a047c52f011d0f8e33e859b0d01073e1f18fb2838723d46ce834d124906e60db81b51709067e0cf81b9039e06dc0e141cf8372336c0e68b528373073c0e881b9169d24366798c5d0396349a47acd9d11e9053e0a7890c93b306cc0e48b5692c7258c62d49bf8bde199471f490d921a26fc0eb9116937f2cb40df8b4893672cfc0db8c4692e725cc4d98a2a8c473f043118be0936726cc0e58a8504962a3a4d9ca79049629da4b9d08912e626ae52f81d114a525ce12581d71509259e4b3897317e6095c679497384c6092c5f84967989a30145e74963999606f45b149599a3a255e0eb8b6292a72d0462d81b7189124d6272893492a3098c515494ba41e31324a3c1d118e124f66128939927209941338be0927330441378c76835b15a42b58f19035924de11c8d388ba724dc2e98c02926f092c1268bd6926b028c293492f842e40940e581c9172924b61c58d1c924f040418a49219ce214ac441408b8116370a48ec8e706ae255a48ac6b10e15244e73782e492231484382844c921f090c791868918f524360a78c57198e06f45af48f996e231ac0de8cd0915f092c1278c96821706ac7dc81a90216149a452c1d72429226e475889b068a0d44479489b92c623b20e2c89b114a30f40e28b34914b075c0df8b5091372e1c64281bd19c51c96392889b115d11a623488a512b122be16182b1115d228e45188f919fa092c62c48f984ca093c62548a39a0a313412c8cf28f9b03e419a87cd06f1227e27c86b11d0921ae34387b890973e8c1158faf0dc920f616c8ec70dbd1f765628ebb1d790d8e1b18fac8f9700d421d87548f37193c83a47598afa007c1ca475580de024a392c725113a226c44f47258e4a24d415b89468e4b0acc44d89388e3f0d0419f891080f71c7c392807a8e9f15ec0bd81488e8b00cc0b2804e8df3397436e468d981e1a3235cc5370fb51a5e27784d2826300f409843eb89f20faa31fcf41049118ee37686ef1d3a1f2a311cc77049a31aa300c153054917b627785dd0d2a1b722f3c7e31b6d17762c485871d59174e1318c608b97002402e45c78b4e383a2dfc12d06cd16ce35884f52146161c3724561926e08e449e455f866623e22acc4eb077d155e27883be8a1f3e0465844fb867e0ccc47d439d873a187a272c48b2321136e375833706f23a0c7c9877a89b3077c723446d81d601821d1c589074511ae1ed8f4288d30b1c45288a28893194c2f4840b0c1111060058648884712247de43ef8f0e1cac04043ab8052462217cc57b02ce165c2db42d18b0a19c42f042c981d2475a01cc0391a9d0a4e33482778bde1912112c18520dd07ae25b8fa6838706d45bf419fa00a067c5a481c316b9067e0ec81c51989053e0a781c903a206dc622414f829e2cf40d98b52829f06e40e58b2a823f07240e88a5c822b09946a040ed878e1ce2036c58b1cb9014e2b385690c8501460f58129105d0136437880d233e221a01fc12f070a01341b780511dc60d9c6d386b709861bc401f90fd086e151c08080e70a4e045c08a86c100da09140a7404d809a43f42a38051086e014c2ac812f070a3b8c03e846f04620404076813f0652)) (q (ReplayFast.packedGroup 6 0x4e4045808f02aa3434046817d03320236046813701962efc09a8fdb10aa07e409987f682ab023c0458155033205f65c0817c833304dc4e48985069a05f60978d6482ab023c0458217011a04dc0658bbf026a3f6c197885510921fdc44586eb1dc20844099ccb105120aec6a8408b811e022c09b81328117022c047813710aa05540978c0b1ac9055609a813702aa34345df81f90a1e08046588ce11aea1104793415582aa21bc431817d08f6404443c417d977e18f46ba820b0422338465885af089a0edc88a415590aa19341de88390fee0acc6a8815502be17640c1818d1ae232c45828c810af61f1a0aaca970332055435884f90f5d055641c882102aa1cc206ecf791ae1022e0478139011503264ea89db08be27aa045c17d011e22140648d6f01ba0ebc09b885501162e046b2812f177e112c22383fd0b5e190c67085a518c9037606e886e811b04dc04640dd88be158a064c483011604dc54b808d019604d406486b51ee61f12064c08d09060ebc54c89c718722e041bd8d650ee63a3c06480dd0d4a0b1c6a8828d197228247f8887681bb284c4cd40c9916a3d5c46e408d86d235944b280dc8117221409b8135011602346b79021026621bc6b7845f10aa20e42b18c3905660ebc6868d51046606341f8408d81161ac454b84831ee61f14065812d02560322045c135026e022c6b7808d02670d946b2885506662122046d02110aa221c16388bc811703ec04580cb23ce0d94099408b890604d409b808b01920234809870f0e1a1aec377815d0b624662064cd651fb613445df80c90c8205741068cb081170ebc097812d177e0adc61c82b51aea022c7a4820b035e338215ac32f075e2a5c54c87070f8a32e426a83d7142e25e446d8a070f2e0ad42478d6a856f25a44e288bb056e22f20bec88508fe35bc855886e81bb267c1a2897a811f3044047817d17e60dc406e85d50abd1b2e05b8adb058e44dc43b45d586da158619f8d648abf14d476b813f0abe26dc495455f827e22e405b898310b1037629a813f1dae31b41b68d650abe11bc06e455f9e76157c3f488031dce20521b8cbf302fa14d476b813f0c9a44c404a8bbf06ba03741b889b7085602244238eeb103d0dc66338845111903763f480dd136e0184582880700961ffa06ec095177e1fa4404880b1022200c40382c7066635446b2837905121dcc65880dd04223e1a1aec8050112214a0ccc72505ce35420bec04d1826050c4dd885517e63bfc45590cf1a19023e1ae8c110ac2317c0a086c10c9a070c6b283711fba0b3c6a8813d14be0e140be815f158a47cc2eb868f09de35c40cc8d6b10de263407c85790baa0b043758795011e3dbc774873b0e861aa4355876d0fce1c6490482f2811f231404788d48bab28241c989e28ac305041ae81c31246264407c813d14be2364365908314321cec3a186eb0eda1f9c57f435d828230441ae813d0ac2175423d883d0bae0b64115884b038213bc89e88831ad6218c1c9886e907b018458287f710c6012c41045d58d6218f47c5900f0dda1bbc1978383070a297c61b817d0bae20f47be81c109de142a0bec061160a05f441045618d623a447ee85d509f22ffc1c1838d1ae241ec7f48d0d196234dc0b5856086bb05041ae4971811221b21aec13d101a23644c8835d12e2285a1aec35d069635924b8cadb12e1260e56d898298db2414479836d069a3592422d153233e211245ec2e31aa122e645c8adb1179319e3fd8adb0fe531961028cb09323264456d899a91b3236446549f5a0be32c2365d19f13ea264436588ca8a1f07bc0f981f50a1d31862fa85af15e72bcc0d74bf391362fca608cc11027e222262fc141101930468828c1092e325c41a382b7186d26364c689949823216c409833f109a03e43fe89cd816e458475849a39bca11f46b749879ae644f46b5492b80c22c14480cc110fdd23de47b89871346273247bc90112560cdc47b498786860d3c4c34c5d8b5e385a62bcd51190245340bb905f1609236656d88d898270db46094c4d8bfa1bda623c1b104612dce5b98c6d03ae352a24dc49b1c0931168b68b0082d305a461949478392251a61ec56b2375180e4e58603136930de6a883831ac92df62788b7d0945049e1aa8126984b1da46bb4c1383863592608c8190096213a5edc3f317b525961a6835312c93036114838e98170ce419989648d7f0ce44be46018d7e1802601c6a70172300a474c34111d130161108efa901f08744074925867e0d044924c03867209f2287cd750a1e2efa600ccff04ae316a418c33910612fae0038bea9157086c41048a991520e4c4554bf386ce3592448c21d11210ad635382b51ba92fae1fd8f8297bf048c0448b5396a61cfa5edcfe7062909fe1aa827e88e718542394b8b952a21625c1c1651c65144628d8510963f148c5c54833857a20ca34ec5670d391e6e2bb879a8e4b0dcc39248a580ce22923acc1d71705056e262815a8e9f005c3a7466388161d6228bc57b163d021e28b8662810b021c0424bd7857647aa3b2c3470ec92f562b7909e93030af44c04bd189ba46925c7c32921f5144628891708ef303443bc4b8b8a3644925c1c06724252e061a091fe96ff162c8df4b7d8d0e155a5a9c79316a52d9e2a386bf1e412d4e1fa8b5295471f6c7924a1394262a8c50c4b5f8d6213d481c91f896bb) (ReplayFast.packedGroup 6 0x836204885f0812193400a83c71ae219b46ba8c810bd2075c2bf8bd8837306c430f408f80d2019c0478ce08343011c2a681a10347120c6b741a1808e0684230845d10c906860cb8046833315342418d6f0812065e438846310bd054e20484071ae647146b540ed8812102c6b783db1ad503365828c81144205942c291c91961022e6ba87cb177d011e444813f008e14d40668ed700c22c1404580ed1a1a065c4998219027e054a076c1410459022e4448047011603340768d0d03c614d476b813f00c22c140cb8139028220643ff81a10ac1065e0b98c8081db06c409f85351dae0184582864d032e19d433486731ade35d46b88b85190228840764197845204fc29a8ed700c2065c582813f190228840bb86771aa23a7c1744197827e14d476b8061160a35cc0d885351dae04046408b85023615fc905874b0e9a1e1438d81971ae230c46b591d515a219bc10641979ae619dc33684411ade10143288d7481bb0a0c76240cd827e033406e8153828224aa06ec5350282446409c8446819b0334686821b104903360a08232808f2224045804701ba054c0668141184e2572066c15301ba14d409c8101152e2a640cb916b1aca03346138198832f054c06e8d0d027233840dc850f100220ac4db8adb1059054e0a981390282111c2378e9f032d054e06e85351dae04e40808a971532054c0668345136e07b430990cd1aee1f743b440cda26203320a9c3730a6a3b5c09c8a971532054c309860d034233840d1836f136e065c2ad846f05220254146ccb1040a2efa0cbcad1032d068e09f8ae30de23b6c8868e9f0519068629a8ed7152e2a642ee846f170a2b446b7815510e9054e54b8a9902a607a20cbc69b1849054e29a830b0342068c2ee846f15a23a7c2ae8a0d0cfa0f8c25e869b0d19037608082270456065c06e829b1ae619d42f8862115a23a7c2c581528537257411e8b84832f089c29a8ed70272040406e8d65032e35cc33a86690ce617c43108d6f1b7635c42c6871f078235aa0cbcd6502020a6c67083150de2065c0cc429b9aca2a5c54c8dad21a62e140cc823d83ae32020ccc33f11d10376113853505d62a5c54c803f22d62efc67080dd1ae619a41058d7481bb03740cbc1bf19010376035815f18d208143ab8cb10e92061c0c28d7119022c142bb904a819b1bc48a34047911205040238d0d0116222409c813f0a6a033488c8095177e0d748ad880f01ba2b8c8da86cb1529037609c8535223202545df835d101e04fc8ad8101152e2a641a286f10a4e01d458f8317065e0fc454a8779130220d2066c0471a1a022c44480cd01ba268c09c813f0a6a040454b8a99032e13d474f86b505a61b8437285870b8a06645df84371a0506662c38101152e2a64681810115320ffc28882011ae903765718d0d027204fc8ad8891101e0aec85e8d5105a62e2a066c9a3008e34340458889027204fc29a8101152e2a6406e83530de2149c1eb80cd032f20145c588b90ef2214206ec9a30116222409c813f0a6a040454b8a99068a1bc429383d7051a033629a82b4808f222409c85350282011c2258047011622240a0823103620adc13a819915c604e409f853502022a5c54c80cd1aca08f429386f30dea03745df90c51ebe065c6b8829b1ef20c1e4d788fe853735447998c8104ca35da0cbcec709823e640a9c9cf1aed03764d18231036209d40cc8ae302022a5c54c8083109e00bc06e84411eca43d46408d71160a065c6b9874f02a61d34321871b041b1e7c6ba40dd841a037211ec141134604e409f853502020c4c11e811b05362efc862843715a202d214dc9a307fe08c40d88083109e00bc1b890bf23a903360a08231036209d40cc8d510a6a040454b8a99109e0a6c0664047811622240a0823103620adc13a81991aa22b8c09c813f0a6a011c88c8647012a35d45df8307152e2a642ee820b19c1011e0a08231036209d40cc8d51027204fc02383079aca0aec19f8898808f050411881b104ea06646a8853502022a5c54c8047019b149c1838d3704963202023c03f177e268c11881b104ea06646a8815f027e14d414d804709ea1ad4372897f088232c464080cd1ad50a6e11881b1134600fc0178bbf04ea066409f8535152e2a641b884411ae23d945828197078e0a6c14c8d6f0ab610cc26944418b123aec08d43718462057c6b58c81019a0376658897f030a0372066c1b10f621d2c6fb8370808f0af4463402f84ea06646a8815f000a00bc0668151076e32c402381911ae2320478e87510e8e1ec46b582651e6635da15bc08b11120adc09c853506a61104225d119088f02541ae8bbe86a70dbc6b289fd11da0d4c48244419346022c4448139027e14d40808a9715321bc4293844107af1bc41eb4441856a0b8c6a883fd906625aa15bc139027e14d40808a9715320d143788527056e446458f85dd062e0a341f8cf7b0bb6458c2fc800f1c690ade29a8a971532040409c83450de2149c4d182b707af1c347ad8435097a157215bc9a302720d141b9813f0a6a2a5c15b4371842208146ba8ce1086a07746b78d730eb22e121a2c37306de359419f88f0856f0a3415ace9f1c5e13fa146c37305c63a4c6a84199831a063c0c18b05190235c4658857b0b2e2e0a0bec2bb150105562048407130d04ce1bc91b90ee5023e8238bbe811b07e4658408b811e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c28b40479ae634340238d6f0cbe32040e5857f005e00042018b8503da107c00e903b0102068429b872b1aea108438d83fb0c1217ac3dd8ce0808f35cc6868c81039600042018b8503da00740238cb1009e35c432e81750a2e41143a585e90bd637dc6ba8ce100fe01943dd4047803a34340e5857f005e00042018161242e1d2c3a68df70e3607bc023404fa3ca00ba023ce271e56022c6704015802a019c03d8eec807336fc322402f960a343400084031902005c0b9802f170a309c0bf8d6b0102106420987270e92145c8258d710b0235dc02380391b4635d201cc1f500723382023c4130832343464081e3007235d42cd8aa10d0e34dc7bf824b1c3e1b5c6a84039952e2a641008bbf03fe37641848d64805f2c146868c8102e6005c00084031ae6072c90b874b1bee02045c2401985123592000c0191ad6011c2c68b85190200040d881bd19c217d43104001803235ac00090311ae215ec5c2801d005e0f6c6b78047075614e4014858d077a2a6401c8d0d02ea198428b87390e961d346ba8df70ee217bc71380790b6e2efc03280690b2600d40438ce10c92371c76840398af62e1400e808f00f21c9c3a4814902f2059c6a88039196100065c28b05002a00646b580470b1a00bc1de8c81009e34346138173000232040a485811aee1b9c7bf86871bce046c29c869e809f2e14582858d077a013c6408b05036206f430e8ce11aea17d48238c731c9a2efc3268d71144215ec2ca8eed0f6e16da027cb85011e320400a80790e4e1d24390874f1ae2013c5df8e410e8a32c2027c67318e633846408b851dda082c0af816502ee35d46588d511c16166c30e91d91f861092023c0191ad600bc1de8b851ae6011c1ef83db005240c40768d711ae635bc32d8b851902075c0aa8cb1009e07b4340895e809f2a5c54c804f177e06146fd907921b6030c2d3415582ce0be438e90d4809f075c00e8577114a06840b389f51ae9011e6b980191ad600bc5c28b05002a0ef464081d7008e34340b9920b00031d2c6fb872300f2000402740479902075c5828015077a011c2a681551ade0f646b88a210e9e1d2c6fb8e27177e47346ba864f0e71055664081d70afe2c1400a8a97153210240d080811aea1c9c3a4814902be28840b28c570b1219b4705859b1962056c36983dc82a7019c11e401980322e1400f802f077a011c2a68c810b06054c6b981551a1a309c0cb8d6f07ce35c428b81750e961d346fb87711c4e41645df8d750cce404a0cbc01f080e3eac0404155970a00bc00c81531ae632040478155036206f467085f51c9a35c411e8d6f0cea444a0aacb85005e00640a98d73011e32042c183bd008e15340aa84071ade19d41f2911319c2065c6ba81a3152e2a641038cb1041206146fd90791aca0a642d341a39aea06661058bbe832f473482f828c82ab007c8ba839482a7320400f83bd01da198c0eb83ee803300bc1de8b0502a62e14686801f1902309c0b987b100321d2c000872882a72c145c2801f005e0ef4640858302a635cc04781551ade19d40dc80470a9a065c6b8874f0e9637dc7138bbf239a411c6ba8ce1007e08246b24197811e2a5c54c80790e4e1d24825815f02ca05dc6588d511c8a16840ad86d307a50556203904c82a73204582801f0816198c0eb8f290f0e28840b2872b1962389c7208bbe805f2e140178d0d02aa054c6b58f43005240c46408c27216235c400e85170e9637dc7138f5f177d054e0cc8197170a007c0aa802f1a1a011c2a68a9715323204613858303461d2c3a68df70ee2389c0a98bbf1ade19c4333847b1ae235d421b817520b202040fa839303fe33844418dd91aca14e418441a399021ec428b815f02e205846b88d511962161454985a10bc60a0c36b8ec48333065c0aa802f170a007c68680470a9a320461381990e9637dc0d1815382a602020ccc7b10a2e057c0b08d71196216147674197970a00bc0f68d73081634340e8882a82ff2e1400a8d0d1902309c0b98583204602020aac02f1a1a2e1458280470a9a2a5c54c8155032e35bc24186710cce35c46ba81f519c205fc6b5913d0b1a14e475d8e1902360404630417f82fe0f142bc90590f6a1d1c28b8c80832f2e1454b8a99078635ac89e858d184e14e475d88291a1e386463081e282ab2e145828015005e3434023854d152e2a646b981d1033205546b7847b032e35ac64081ed02e6482c3a58df71c4e01e45df806500d2406467090d70745065e0238b050332074400a8391081615f442f80811ef21cac6b8871b0cd611246ba4155970a34346b981d103da20a2017cb8502aa065c01786730cea023c6b88d6f238a08f46b5402f832e19340aa8b85008e15346b9820d1ade19dc337847b1ae235d42f48c8103ae0a446b58029236e3ccc0308f5f1eca089c115818d005e25746a88fa308d10a465c28f3d02f2057c2368d50847b0f04148420d82a635cc1068d7110be0f046b58029236e320403081d7044e20aa106c1530cda40c46ba8d6b003e15f411e81a1810237e4328419782aa2e14023854d090635bc0a9819682ab2e140d0820d02aa35ca148c4070af241320aacb050cea35bc3398d71078e19a46ba864d152e2a6442f840702aa35ac29c8f9f190228840038739036206f46d68ce0841b1934582820d1ade19dc3378d75160a320451081d70c0d) (q (ReplayFast.packedGroup 6 0xc548c540e381c640f2110c13f02820882118c0f917a1088642d83131d3e4804233834502721fa43fa87f9063608843f680f922b908863fc81390fd20ca43f5822104610d1618983a306890fc6409887f22c20aec731883e874704e41f7813924020c6c19486f107e2220c26e882f05760e8a1a2c31302720d141f7c8130f1221321a2d2011d3e119c09c83291026225c417887f111e189c11082bb0efd08c604a823108562eca189c7fd02720c4c18d83ef068a224a1f7cae307f61a6c3b483ee862704e418d831311250ffe3508f591f6d0fee29983f102261bcc2ac43f18a8a2b44275810f0226039c207909287df0b8c7498d6087b31d6c1ec43e78dd60bca1f2ca2f037a2942157c2af12d50f661ec906112dd0f8e2438c4487b341fc1ec43dd9642095c5b443db84ae34ea1ecd06511d90f5e7f88882878f06c419643c5937a204a1e1c8cd15b622621a2c34510250e8e4098883111e02dc0558c04872b21348a9881286e30fec4ff435386860aec0558b5d0a1a2c4a1a2c7fd22a6213218ac7fd06270b1c4098897016e44da17cc2f915810c2e105821115b10be655d816715710ade43384cf10e5083e4d8820f08ba114c4d242b5841a29e214dc4bb099a40e214cc4890dda0a4c385429593ae277c4f8845114010a4e2a487050121028605082408193274c064429189de1a4c36e428d80163f5a11ec445052a0ed47dd420f934e11444dc403d9db600f2106c58b2069011e01380468413046c07d8142835706c40d541ff8a26384a0fdc5131ed5077628a8f88835313e403041a385020da20d0c4fd05bd06662cb857b0b6a1c74631418b81ce1a7a0c3c1d716f505fe24384ef18fe1b920b9cdbb1cce1c320add207087505662bd817b211e1d3a0aac165195904ee243869682631a4c72f40ed80ea177457940dda0021922066c8230436215a062c1b1035102461849122811f152c062408d85a63d9a045c6b505bd009604880251c2101fe261851d0e1101ee05d8764808f3c2c02c403d8b563eea01cc54700de10e401c8131092e134a01cc547086e0c242d8402f8dbe3dec35886ed23c1009601e8090803304bc0a140158b0e23d2000c019005e01fc0008403190200540af8039160a417c65881671ae238841de83e707c235bc6b58047004a160c1ca8ce10f0e1cac5c281bd00f500e664085ef0cd201240b28a21019a32c42cd8e4100710056640807f003200bc0008403002a2c140458d6f008e33845c2801d037a01ec393874902921ec42bd8d6b1ae206441f08e20808f01fc00c802f00022a5c54c81dd0ebe011c5c280650832368c6b5823d1ae1022e03f8019005e00042018a971532105420b8d6b170a011c67081bd00a701ec80387b0808f17bc33481dd1c8e042c37880530c3500560178049011632c400a8ce1040a011c5df401580fe006401781dd208e2efc5c28da30029022e6408049003201fc2f7802f0cd200042d282930c860fdc045904902b205740c18ae31aa20994131824b1aee30543e08d36811700bc03f80190b4a0a4c33480011d6e11945c28bbf1552005203fc07f1ae200640178c81011628840b389f480ff0234017801918ae057c336807e811b3204045c001170a35cc20181d7003a3a5c86a4087831e01fe1c68232808f00fc1018d648033011c0178c81003201fc5df9047205901fe03f8cb1042235d203fcc81003240b404580191902021c0238d75005e411c5df8fb9170a00540c290730b52113403f8d6f0852051440f407f8cea08ba00acd710002100c5828a21002a0f1c7bc84151add006664080010806022c6b8857b00fe338400c8cb102ce2e14040c07b200e318a00cc081160a35d4043802f030a24cc0bc8d5104162efc104801920f1020600084030e9e02043a5407f9902022c0438047190235c42bd802f0002100c3af8b850016001c032801d00fe1c9c3a48149144205e46a78d508117022c6709199005e35d47208198810337dc040408b805e011c3398c81010e17d47574087808e35d40178001080606c40ee8615170a338403d87270e92082c8cc8209177e35947208d710af6318c0af817907023542023cc811ae6011c033c1d71709011e6b980471ae2019c6ba4081970a01ee00e8e2a80cf0004201879b0f7a1d2464087bf1bee193c2f480671962059c86a8b8480cf32043a78b05005e0004201818520e22e1400e904500fe05e40338d51177e0a0c86e8f7e808f35d4017804719c2082c5df8e412331011e000802f1aea35cc0238b05044a32c403d8211177d01ee0c8803500de44443aa918d00ba01842848677027608ca027c53b1b59011e6ba8b85009e011c658404f805e08441078bbf007e3592023cc81002e15fc017800108062a5c54c8e41030e16845df8159210e389c02280430e4e06843a48d6f21aa19dc0bb85df1aa2161c06e402f984e3204686802f1ae20004201807a805f3204023804f005e06c46d1402f9a1a00bc027808b196202040f78ce08103013c023802f1a1a00042018b85003a02043938749010e2efc046808b8b364872043ca97153200d4829808b137e32c437881610f6235ac0148e1b1c29013e6138d0d0002100c64080871a1a023c5df804f0119023e6868d75011e07ec658408f805e022e0c58dca808f35cc6868001080632040e58047010f35c403dcb85003a) (ReplayFast.packedGroup 6 0x1dac75582f10aa110e60739000886314e43eb8df288330e541a1837887bf1bac18e87d885e3140c28082f087a30f441ef84d28803204c1acd0c90c7a223a107c431041d0d5e2b68b6708010d468458a6486572994160caab14850a5e3be9172845f0a0c0b04229923a0afc4718357113102c627880b0804b15241f1916d0a4a009430d4169810a08ba058c0b12281053634985fe81b31acc5304085828208a44448297112636bc05b84e3010a225c06c884d1ce203e4160834f0dd614b4295872d0f421bf443a8883092a1dbc277844f01ae3a24434804b08c6209421c888e81b303646d780b7010a225c0a68359007611dc43a888f218e23843d0408581b20cac0b48e6f1f6a3b2c447884d08da21a40428882845304dc4094169829a08a206cc141107e222409b88131b5e2774444883f029a10640b4832b026e39bc09882431b5e138c15680d91a5a08e447d83510c6d036605c82ad1aa243dc06c4169907e106409b8e6f102605a4426417799522b940bb8c3283bb0774685441991260a5e09b82ca83bb18540ee41938326106414b448598ba06ba241c5c5093d11b61a5884c86b713e42364325864a2a3a1aac16315ad0d1e1528a7d14f638f2192d13f209e3b52172cc8f1ab205dc58842d98a5a14ac4f742d78156283a166c99d12f2286c74d88da83cb15a40f24279824222220a6c14d059a0b64412414d826e0b34167814d07060e3441f884d10260aa47b883470e7a34643b3814b04f10b3609b889302820b2e444829f8242204a13fc52d10e905a607c83470d4501ee37586ad00f505860b0827f1f1e05a20a6c1410299055e0ab90872206159c35986f882c309fc56b816115c909fe5768f8f18b505364448137102609fc0a682cf15c6224c85b889684ff053416687fc829b20fc0a6827f102600ec27182cb0c6214b44fc427f829a034414f8912829b053409e88b0829b0b5c172829f055209fc16d88a1029a238a172c13d11310b5e14f8e6f04ff04f4172414d829a09fa165c8971f9a20fa14fc141026e122c15482cb05ae0d6c40981210fee2b6c7f68101064a286c4f9897906aa342c053829f186d0d6e165848505b20d6c241863b15d614e47ad856b1b3611aa241c8130906122e16c889289071bc41ad82cb090a0c940908adb15d604044f984690f910a7e05c8f1b1d720a7a232c6b508c911fe3e08def01e200342e54477864a3032114c22921c510c6218884e88df21fc22b886888db1acc786446b897a1adc1df4469890e1ae2233c4ef0262478c5a5446584420a920f2c61303c9117e3618d5081c713c4071419982ce0662215c4c308550a5687f846a8193032414a42918d5e0a42225c2d5156d04c63578130820f032c083444989862d22223c5bd151511062fd868c887f43045a14115842e045221dcff70b8d10e616c884a8867122c54243118dea0c42215c4b70df1109603691c288331acc5ea4413898e10fa207cb55136510362988558880f486c7cb43e7869a0f9a1ffc08907fd0f0e1a183c2872b0d0c1ca43fba04a24bc4ab892c87e324bc4ac902487df258c4ec895287af2d5c0eb8c48878b072458d43c386f60e563b987cf012e3a3c281850121310d4e434804b10490cb674a8996855f0cfc55341059fa60412110c48709de38f20adccc102b5033e27786dc810b03e42318d28807314ec55140258bde1c42009c1410026021442d4013855e088474f8025019e11f427a801314ce14d408986b1090e17b475e84ff0d260cb47d08f7b201e29e429086ef076a113401c803f03cd021609f87fd0626033c1108869010a21d2189c1391025033e067885a86172e7c5db8257175505fe0c686e4819f14d488c8025002604e409f831b0ffa204c067884d066a03e44e640cf95c60fc2012c85b002644c429a8ed7055e044c27a81390d6204fc110854506360e5424385ed21263af4880903707221a4c0028007001239ac74e912b004a18ec37292071d4a0cbc15480cf05be05fc6d8830b06261fb43f887f506a61fca189c3c307ae0c4c42383c5103d0c4e05b831300960d4c40b43d79086206c1e2c0f904361b221e1c81d12e2217c02582f88617201c3f487ff00961e4418582f8872b14d476b8139027e08843fe88751026021443442af855e14d400982210a8a121c56884eb021e044c29e856f0ae21adc37687090a4e10d4288800708ee45fa157c89302720f5c34d813f002608841ca8ae306520b8c30f83c3139e0abc4ae86031ab50f0e34d854d057a0f141f743958272216c09f82210a9a0c6c1ca83c287af14d409f82211dae04e41eb886710b221cc3fd8811010b021444143ef857a08844f786911ac10f5e09c8221027e153443a8adb07ae1fa21e2c69b15b6460c6b043a3998205ca1a9c0f917bd004e0a08012868b3e5475086de8027004c18ac13f0ff90c4e273873722dd0216273831480270d14009885b112e04e418d83c5111d004e44b885b06263a7c23785351dae044c227813904420c6c009832907dd004e1a988831eee44041c88013105e204c43f82bb02660d0c05b83f506f23a1c5ae87730eea1aa428180f5012e1e3c2b2840d0c0a02121a9c3531025033e8f985d7044e065406789ed0da23a621a2c22110e90c4e1898892862b14bc05583931ce612ba099c2bb068604ca189c141027204fc110854d0636))) (q (ReplayFast.packedGroup 6 0x3d6001873b01f20cd418d87cd1cca0de429684ab0ee61dec04b8eab092a113c441837300060bac1e3873b12c21e2401280bb0d7a152407c812301e22334469911d0d2e232426f88de81e3121c2a490cb015e2b1c2788c9d219221d45e2858f07ee0ed41db8eb51b8e039a05dc00305d604741b9836d0e760cd418d8113182e225c20c824d213902a61408ef8809b0b5406187388007004c444884d0c0e2134001802501860c6c1e180a909fa1ad416a8ae3009a044c07880f3030a02ea079ca3d054502ee1fd8827057202c60a28c76809b21340548025009a000a054c84d004a0c6c1e18ae302422252026ceff05aa1ad4061902914fe0bd48cb803b022e0a94563822101623d82012c0bb107d000e1ac8003004a0cec46b802507f60c6c26b852b15f5009605d801306360094456897502fa02dc05584dd07f6086477d40318026236a012cae3004a0474009892511b6004c18d82bb06f2125c0558a06804b004c50d4003867e0d6420d81c5004a000c009802511b5000e001831b05760de43b980970aca2d74079811d0026013481580891405000e18d82bb06f21dcc04b85650eee3b043ba876116ba03d407b80b70176004c2778ae314360fec29c813313f6125c25486ab0d52029c05480db094600c434780030e261c5411d8271028e18bc3d9441b804a02ec1cac01312f1071601280bb002625e40098025142a0c6c57189bd1435009619d841b0a720fec1ca88e3017622c41b08549090e0dcc2778461004a2e3c19f81c4872b0c6c1a1839506f6181e10c83fa8aa738142c6861e88c314e408083fb15c611821acc8b70aa60cee19f831b09c602dc15d8fe0817702ec1ac83fb109902ee15580bb067639f22a9c0131339118627785490d4a3dec45386390fad0d661b987450d4a1cec19d82190c0e1dcc04b917b0ef63aac18d87410a060f1c8a485530076224c43a835908c2223a3a2c73b04320cec3038395112d0d6632683591ef51d0e4f2850d04b609645e7473b8026222239cc4fd022603c239bc42306d91cc631e91e6887f0bfc21f472b89c61e9a2f3d1e71b8a39447b6863d0bcd1ca61a08a548e4b02cc5e247238d1e432c8c144238d7a152406189bb09fa0b548ee8f7d0c6a2974748842308fe2ab2188c31102151c8675f813a8b2b15e41e085950f011c7e8b6861e8e3b310459c81b718a51c6e6738b8d037a322221ccea90f8229720d8c1b108711c660d88c3c8ac306c42b045818b0220ba012c1b1004907960f2882e83bb077441747119bea20ba042c085105d056e0d8815a874706c41d1470d836242ca1b8c371105d05ce0d88172809f06c4027470797b620ba37ecaf9105d1be6550882e8deb06c458046e783621d7a370c9ff105d06b60d881ac821706c408546d383623aba1cec1b1073918fe0d8863e8d9706c48fd46c9a1c220ba212c1b108491b0e0d88b7e8d7706c472446b98362472a239c473105d1ace0d88ace8d4b06c475246a3836234aa350c1b11ccd1a5e77e882e8d233ce4417468d83623ee2340c1b11e810f2e1e5882e8cfb2ccc417466ba24220ba32fc1b11bb9196e0d88e468c8706c43dd4641836238ea313ce01105d18860d88dea8c1f183c41741e183c220ba0efc1df105d076e0ed882e834b0694417422d836208b20d3c1b1034d1836306882e844f089c41746158c2a20ba30fc1b10c4107b60f6882e83cf079c41746178c2e20ba309c613105d078e0f1882e8c3706c430d461d8196450a304c4dd01561e5a303c3230fa10f5e68a8bf504de314a172c085105e15645f041bf8d36127441d41819f5245440df83d682f30b940c0817902f62bd20c0c18118ed075e0eb8c908c0b366c49e458383aa076459843e3869a0d2c48243298f32269c4dc8459138504ae31186931bce42542f9853907c60ca47918def0d6a031c372858302562c3a2c1c4871542166c2ce85190b050f8e1f1882e82572a445328263149901de269808f025601da301c58b084d17e62fc8a90893701b424d850a8bff2a44532824b151117e65328265156517c662d8d0704ca34821e2c3c517d116de2db8a2a89b30c9c26c45e38bc62ddc12c8b648bc7092c1328b6e8bbf0e2c042882f0baa3d042fa83ee8bab044c49e45cb94ca290c0e48a7e87c745b41f1861b0bea0d422e3cb91191e06f467545b7836e294a2d2c951144d0d564f28967169a092c1268562860f12e426486e082ef1c7c183416d82ee48340b683548b07039c6858aaf03be078453a81f514fd16068f190e08aef28b452781c914d9158e5e681b716311586859861b0bde29e2033c06719022d040ec8c9280cf15840338d728ac307540e98b948abf279c67d81c916d915665fc8b248a23422451a41d78a22075c68d81c90a2114de70189ab145507a687c81e88a5f0214417838b029d14564f38be1049a483a08fca51023e28a2288cb9303962d8208ac8a3022a24344a38b7704b22cc2286c40f19923162284c6b10d6a0da227fc1991949134665e82071b2d133e0898ae0899b067418f8ce089830b4c11944af8cea014224fd211204d10e66f58e670872069a24bc7771d821dcc74780971e123d4c729448b8ace3f921fdc329105d07a61c5808507f620ba0cfc19f03d220ba23bcc4b18b2096c5e7446d88da0cfc83b446d91fa0d0447942f1866208e41bc87730ef6) (q (ReplayFast.packedGroup 6 0x152c36c8c7f05a60574002800b008a023a010c3fb026600e401686c100f6152c036864d03be07840428623066a1b5c36c802123e631fc06d8c4903de30ca06dc0db164e307c0cc8be681b7095c5b884ff1a7d0086042836901b644cc01081f11891036e5f08bef164e307c034801d08c1032603d813507f602140f080390c1a1854309813300da01ec01686930d920324277858105be03a474e836901b503a603d8039010a00b484a853903c2183430a8613026601b434986c9019216f4277854b0cfe0a540ca85a7025a18ec06dd133106203a2064c5bd09de152c00980cb0c3a1c845b385a308f619fa016c07b026600e430986150c1a078404283fb026a03d409a862305d20aa4065869b1fe61a0c7c881030a9601b43478013063600b4153832f019206542d686710bb2051415b86c70fa61df41bc885a819314e402480c921260f4481e40c989aa216c18d83790eee1e7476087fd01b61bec449402d819614e42a5818902a20a240648fdb0932376c016801081eb0b8c311407b8072184c04283fb01ea01ec001881280f7004c18d898912060d2c0b0836d13a2174c03d812312d90586009863b06ce048e0a18737089503d604280f51026000c1f4412188ba114c46040e990820d3442e40cd922211ea03bc46d06660f8a029c47700a62fc412c8bfa80a7095c4fb40398072044c042805300ee44cc0f08335092e1afc4e540c981f63f6c269841321da3ad42d1901c80a701dc01c8113026601b488783fb00a60214064853b019a03ec09a80cb1fb603a436886d9161503a62c58ff31f221a6c17486830a4e11a488f9192819b0214029811307f600e40f0833500ee032489981330b16077c00980cd01d23fcc7c8869b028a1a0c38588b311ee070c2318176819b04cc036910f0db20b4c63f81f6819304cc78882710a1501de01c8113026601b40f0833500a6021409086d100ee0b54145828905a603248d1806102c2106203bc329010a0784029811307f600e4090810f02661b6436b86d10b1601b488781df06d205d415190950d2622cc09a87250be61be416f80770b520ee48f640c98652044c1fd8039021e04cc2c5806d221e0d9406480cd0c3243b41ac40cd822600e48878133002615c4307850b024611e2064c32906ca014c09082d3010a078408983fb0072043c09986d7065e443c1548013028a03342b8860f0a16048c06440cd8266443c03683a10c8e162c19a85730d26105c24a80cc874315b42b790f121da142c70a909486530214029811307f600e4090810f02661b64368858b00da443c1b3836d051605d415184d3212a1a4c459860f082a15cc0a283b501ed048601c8113026601b488783fb00a6021407490e71fe61a6c0a2853b0d0622cc090852301f610741b380f709320e8414584d3076e371a090c113007204cc873869b116614ec20180e9028a162c7c8806d03c20cd400980850fb60ca40908c3880730fec089805303be078404284e5093e043c7fd841b05021ee41b48ff70ade1a243458f1100721c2220dc41b084607c40a3449f810a07840ef805302260fec24f44ab83ee106a250c98b153d127e24f8283050207dc6658d110406327a24fc4e505fa090479182430d163c4429d87db14d23dec1b481470f1a226a24bc21d10b5125664a865904ae350a010c02104ae33445b88d3f00d21186834851688b341a40a4442398922fbc1378cf08837316c5fe826f1a4103a602980e921cd0f0e27283c28833033410e8818882f004c18d86331a2e285474a89ca87872a1c5318259156108be2a585490447262c1b68a9e82e315e48b4412b8026050a029c053022604ac3114053845e02141fd81df03c21a6c49e88af0be217e408884e5220e1a2c1118f111c2a35846788c971b162e64201817100a508be29c8113127a188c7a38dfe82eb1ac47df806d0a1615242b7868502e907ae2a4828105163acc53b86f882eb00e453c40e9882a100c0ef81e1010a07ac34d80e902ea088c6c58cf1192e014c5cc4223943a08744e7417598b62d8c66580531a2503a634d815f05d20b840ba8c5b1a4209bc12c8bfd19fe03a411741758d3605d450e8223139d05d60af8c97140a05d42f28d9483d7104420b84150c2e044c25284a11f22043c0f54359882e3a9a17ec2fd20110cee30984270d0e37fc2778580866b30045fe402f9db61c240178f90854b314c67b825717e90a8e87386d914cd088629f822084e314e42438113021e3d1c8878e06849b044c099423b85120b7a110c8e7000625220e2c6bd054d04ce24f8c6b026635120bec3d906d635f464382591a7104ae49e820d084e13bc09541479afa321c1378c16828b322c60e82571a7904ce1378c08824714e42768b0e8243048430a812310ca116c430412388c6115c43d412190da115c42f40e181c2050a07bc0130652000c07b8a151216115c48d40f78026048407b845912110486231845b120d03de0098919000626e207ac013101a000c42a40f198862fb412b8cce8177334412b8bee804b334412c8cf080071cec0018335063603c474a82bd112603d439d831b00060cd4078852b09ae426c05d802505d6108c8b040f580061e243fe40f181ea220c00187890ffa14e415e82b9055202ec012800301f20cd4175831b018602bc27891b3104a224c89a903d0846100c8b080f11e95) (ReplayFast.packedGroup 6 0xa2c042828503d21c641938a29052a046408891071c0a05841c4802c852b0a14596808502d62c64207828f84ce0e245a6428b810a1c641938285037a06cc145816b243209bc5b0428b945e07a408c8111220e38144f2816104b22d820f4c5770b6e06f40d98a3082d7021438c850b0a7205840b5858b064e07a41428c4f071247f41aa8e91048e00241d34285871609c60dd8084805b00b42f18b30849f298c5328526847b097c04f8248839b1b6c2698285014106d60e681b516a1042e2fa80c7021507de6428b8703a6358a0fad0c9102507c6351852683df07bc5b9417382e60e8c38586430986434a0f7c58316ea074c63840df81be1c3a0f6c33d06fa1dcc3bd8e8f1d563ff474641a785863c0a094c6b10a6a13d479d910b0dc90496358863b201e15a481c866f034503fe0d380ff0cb628e409f85350362046a044cb4f0a4218f48cd8445053604a2022c3f508a60cfc0448045024a153c258842c83cb14b485041e19de60df200dc6ef0035077e32a8594810306f404041dd844e07920e3c2270b99070e358846a834740cc0cf41a18a5e01420cbc4250009031e34580c682ef053c0f341758d0200120b5c6c30009058635d800482bb400c0f14153850e3faa0a8c6870ae5052635b8298825308f480e412389921122081cb530ac9012e02585351dae04e4015854d062a21d4409886915b602dc2738893239e26dc43f883f075a040c2838505024d040e2a086ad096a2b4a025c13f0ffa0c4c081887f027e14d476b8061104a02dc1a185351dae0b0c025837d02461dda025c5351dae0d0c0948565058602dc2a2886909ce012c7818a2315ea1cb439991b91db21e2c2148b0d079a156c0b58ae5051e20fa094c2c3016e1cf4091cec11e0621a2081c02b239e0c4c4498735233e207207ac81315b6224a078c1c703d903a643e8089102100ae0a0885b062a00ac9008897112604e485e88128133059c56f402b8272480444980f122621ea425e84f701ea00ac009853301d2040c25b854501321c2431a8669021604a204cc21706e61bc4350809902460cbc38786690251048e16383750ee6025c40990c90ac903c600985330f5211d427b802b01d203c425b8545097a1c2431a810b00261ea427b802b200603a2078c5210842184407841038f5213dc3fe40f58282216a078c63b216a1c1433f40e98c2a089c0f6404f8c2a107a015c7a909e613ac25e8141240211d4009804f0d2e1b8430a837103ba14841fc841f00560bbc69a83a900a219e42b381af0c962b8c38582e7181e0922027c7a909d613cc25b81410a6611d40098545045a2fac027900281b705bc5d040c7861a313204cc85b063e213203dc97d055a237a038c31d05e101ae1808310805b178c0164045812e1e8439f87931cea129c796403994b62a0c1258a8c8043174c508401b8a9217dc7bd400580e203a401c860d000a036c343861300f63fec31d80450d92180c277806d004218540ef81e1010a0fec29c8f231bde01dc006800f018e0d5c5b38935013229145388a491476296c54d8a7d00d6006c23040e9800a036c34383fb220d036e1fd807100f600e43098085022618ec03b814680e3152c03d80050072184c1fd80fb01d23f6c08b863b000a139401080390c2a18340f080db191a149c0388881086e19fa074c0cb0141036e34586f681931b7c0d086dc811f0324468407b800a01ec01c82f51f9218343dc868b011e152430a86130ade3f8c08b900c8193232c22888c480f700e403d8004811f001404282f506d20a0401c807b86761752010c005010a0084064807b05ea068a03dc0c90072023c364800503be078404280db00f60b7c2eb82e280f707840ef80390cca021401080e907f601ea06dc6870506036a074cd111af607d467240db822612aa064c039000a023c36486870ba9023e0108039000a184c042856f0b8216f434c83fb220e090c49e82e90502051c03dc13500ed011617f86f6804300e433280050c26183476d90810c7600843848ffb0d16441c3dc893c805b2cbc1278b3e80433b6c6d34005822600e4309864d010a04cc036807b005a1b0437e80c90a1615bc34280210c76443438486650c4600140748045011e0f7406d819907b6306a06dcbe504ae328a047cc2d03f204bc5d3404581d200e430a80c9005a1bf401081330a161a14384866503c20214036807b0ade077c309863b0c46001404781950756011407880db165207e40978b1481b7036c61581f9025e2e9206dc3c101b503c607881ef185d011601c8615019200b437e80210266142c34287090cca0784042806d00f615bc3118005011e06541d5802302be1b04326804501ea2dac59140f58af605243a687710b6a16e42cb83c11689011607480390c2a032401686fd004204cc28586850e1219940f0808500da01ec2b781df0c26188c002808f032a0eac011815f01f618347f1854b022e149c440806500f21c9c3a487b10a2e306412b804481d300e430a80c9005a1bf401081330a161a14384866503c20214036807b0ade184c31d8623000a023c0ca83ab221a1b0432682a5025e048c0748103033203d2091cc5118aa2cb40a98ba282072c7412b8b5881eb2fdc12b8cf881d3326c12b8be281b715e40cb408f80f6021401081330192142c3428e510c4604d416f4045994233d40f78ccc800b)))) (q (q (ReplayFast.packedGroup 6 0xe2c623417187160f1a08fc11f0a6d05be28d8e5d00da437a0b3ca7307ca06cc0db8a2880d70bdc17d806a824b13f416e848281db03b45658ad504aa2b22076c0ed15e209ac57740ed84a2096458140c7818e149a04cc09901d9040e74e867a81ff478c2b940b18162225a04cc09919660594583409982f60262076cc83185205bc56640df83ee037c0ec81d51669037e0c38c7881b314ac16b408b8dba022c36f409d9d7e0b540644097992a33bc0de8b96810f15ac29e4075828201d404384f5002614d474f809d205e03fc04b85b314b2397401f8103086a0a4c0284097813a025c0b38198812f1ac403a813f012e0274260808701fe04e400980d901bd03764e089890462240a06cc68f01b2245419787fd1106216c2a1881281b31bc406e409d810e025c04e80d901da036404b848a81db29a434f40d9813a04e404386b10e1e369c7bd86ed0dde1a7c2b3817106cd027629a84f500ea025c35885ed013a29e40cc817e813b13d42a48013012e021c29a86b100ea08cc0cf80d90bda15b42d187211e2e0b4c0af8c4702723a7c7718487091a04fc092809d122a0674076849d080607d40d18bbd174a09445da41a3872e2eaa04ec6f11c321924005809c824b13d42a48013012e1ac403a8233033e0364169859b02aa04e474f8ee300a2299c20a841108063ddc08680e70de204920cfc2771b9e01420cec5490e0a0d9c08083170cfa17720ccc09700ea08cc16981390d62037a0bfc483046505c603a80970466191416985b314f1037602880dd1c31059e04386b10a6217b42cc4155832205fa03ac075002603c2081cf7b0a42025c35884f50b661b948ef8a790b3e301a03ac07501ff13d404b902f14cd01d609f84f5012e021c0aa810314ce36e403a86d70aba05042a480ff00c231fc16f853f10462b8c238881b0ffe205c1ff881e81ff13d40aa855d012e021c081801301fe078c53384111b7201d436b82d30282025c0b3900f235a3c54324828d0329059e2a4830902720d9a03ac01301fe078c08184f502aa157435880970a921b9452c807508fa10441498309056a16842e2859d025a04fc030816d10361ffc40b881f07fe208a03aca5909ea1ac437285491b721f0c03a80911ef5055604b851316be3dea094c9ad063a263a092c705113607d455f8b1717822ebc5e1806902e1040e27a80870d6240e472e40ff89ea1ac481c80970ac1035e09481a2810f428c8b180970d6213d4009854901ae021c07f85c50ba20b4c7e18eb514f204a4763812509123acc12081cd001a003c1dd8441205e040a094c5fb0bde067a092d16301fe17142e88a791f86021c04b84f500263b1c3228eb3205e0c14081ca67033d03fe09f808701ae458c04b86b109ea03fc7bd81031c1a39bc57185690ad646a207fc08701ae458c00986f10dde03fc27a85130aba1bbc37885250a3a021c06b90a322c6025c00981a30706152453385850dea0b440f585bf0b39040e04b80131ef638347108569034503fe8078e210345021e8519163012e021a06bd0a322c6025c2e785db1f860e04358809722c6173c2e187c31f8629e406b84f51b72299c009819e81af373c220806f1b79025e74f86b10026025c3789207221a19bc0784097802614d409484f51d3e442c8b18139028204941b391f30512035c07f8ed7027e01841979131012a1a3c154802b0c9a1b0412482170cde3dec6d880bf1c32002c05383bb0b26025c0fa819d156a2ae455d81991581025e030809702060dd43ba876104e6055456e816715f905560ac81548207018404a835d12022af204bc0970ee60dd41ae88e5113a25144a181031281025e04b87fd0ffe420c40b4249802614d409484f51d3e442c09c8141024a0d9c8f982891dae04fc030853f10490676480812b863a213206bc01302ba3a7c00984ae8163035c3fe80b1064e216c058873b07f60c6c15d812b11060864778412b8e7602c40ce812b022e032c1af854b07f60c6c2438729112613bc21f8106825702c406b8327025506760588327107e216c39d80d7063628dc3fe40d781ae03e609a881281af02c4193800310b502c618d80b1109a035c07c86cd107d035e058883f1026213411c834906363c043ef876d05da067409a8085109a3a6c1ef87ee8163213406b800310261bac06b83370162220c39d8c75047b04d43fe40b181621cec18d8539078e001411e81350ffa13844d4844f0a5a21d44598ec908dd08f605380af047a1ff206bc85b01631cec09b884d10260d3c0588893073636ba058c73b109a04dc4098921059e1cec09b8813069e021409e84ef0ffa138c73880b7016218dc395852d104a113c43a91f301ae10ba058c2bf016108f618d8b2a82d70b5429584d71b3e1e8c2dd84910f56124a085d16110b502d65128a3f04b628ca016c085037205ac016823d010a196c19386e7027a001c3348e590bea02d429c871f0972042a05ac23d010a00b432d8327027a1b9c00780070bea187c2c580b504bd08f61c6816b805a021408c83270cb5042e2fa861f0b16097c11e80b50492121c0854119984e0212016c271010a0a1408c850d005a044c0b5826f078905ae042828f17990466042828503d21c640b0816b0222126a016c085005a06dc1458719064e0a14286811913ca441c1478bce82330a14042802d036e08dc0898742805b) (q (ReplayFast.packedGroup 6 0x2c20a7c6490b5e01340ed80b1022e006c0a4862682630134042836d00ee051c6f79132823f013400281db210219ea05ac36b07b235f2035c6d70d361b3c1748da105c22b1c06183cf197100e626484cb09720134042806b060e1b948f1858702a20a8401c406b8a8e13242a4804d000a076c0e685f90bfe19ec828814e809b013426c80b5009a411c84285f5078e0bec18181b902c201b40ba853b0cea08c403586e71ea2002c08f81bf221d047e00981158022050a07fcab3049e09bc526404d81fe06e434680ff06060c0417d804d00220cac07391c1035640040ce811700d5013607f830106061a3434d853901ce0b0402640ff82e202d607f80b50b960fc42fa8e4b02c201b4181853b00d503fe05a81b9078d02d626c80b4818b04c427780fe816b0c9c31080b50712047c08a40b5871202d419386211bd23c8c0d6868701460b943598c4d0316144413189ab0b4902d619380b50022059c4b98111036102d605a832721d2031205ac113071202d40eb409d85a602720dcc2fb04990666457893d05f63aa20cac2170c4604cc36886d9055206748878011010a065416f8227033202141fd91331062216a0ccc10f022e0fec042832f06d204b426981990b463c94382843c83330fec0428f7b0dd20044009831b10b61ff41bf87730ed6222418d89a90a0620fc0ea884c8037043c08b862302661b5c0ce910f07f60014042833503ce0664058801b035e068c42d883122661c1433d810a8333067404280110026188c09986d90da2050c0cac2d303720664058408b96e22d0412b8b26808f004404540378c46109c49e4027804e004402c8061008e00dc1d986b1016103de29c82e3015e04d45be80f6810f0fec29c80850162065417180af09e204d486581c3010e3e4489c4195816214e435885ed052200140bb81950392088674e8fa11e2907260ca86b109de0fec04284870e1e0d9c096843a82fb05f40e48d3f04ae323a0f4c54b044507462d187d68393195c68e864f0cba347a0dcc0cb0a9638f20ceca8714c6095c5254193850204ca0becc211846193c60f415586da0a740a7c68720363c8a092c5f50c3503ce1978f5b1135008616f8f230041038626381e8809b0fec5328a63009902761fd83270459015e5328bab192a2e3c1058c48809b2e3c0c0401181c202748cb80c305aa3bfc35a8057002213f40268ac707c200a423f90d901e5027602b801101c23c8c193809d07f5038609a80e107f6029407282d505b603de1b3889b2265038605280e5014a0b6c008910f00ae03dc036822d0dae1b4416a8013026a03ac0708e1d044103de05282db002208b41f840e385f22e6c0b28b9c817b04d41b340a58226188a02bc05705b631ec3578a5d0c0a133a050cc3304de32fa02bc1130266015c1fd8011013b0bec11683ee80af29741e3824d04861a2c27280a10ad615bc2b886af0482003c008890f013a029409a8056814b0bf4002801109fa15240e884d30bc207241ea83d3022e067202bca5d06d60f640be8439028d004616e8113127a0b740898011009a3dd405e8e350c45004609a801300ae004426485471f0a120409e80f7154900460088113018201546e3805709fa049407181550d5e130c08b813d078e02945c7850b0301038e00880e31f0a014a071c11305ba04f43578011018201546e38057024a0f1c052850b029e059a052cb4b21610046042805705ba044c09a8013014a038c00884c90a8e3e1424080f7207d038e16e81130d0e188a052c3fb010a0b7427e8113026a06440aa8eff0d623c8c0dc4011800a044c06080551b8e049416e84fd01c6029400881e7034a15cc76386951dfe064a071c3fb000a044c06080551b8e015c09284fd0486091c08b86b51dfe465c0f380e308663b1c2fe846883ff245428986b10c7617b480791ad01ae19b4337889f0b2201440ff8649000e0e920bfc17f09a5097e072827a83e318840f84255904200ec3ff42518d2647a2063c4e5018d092631381ae8043226c0104231898a132c5c741f7800a079a0f5ce150aa507a627785a30861078e41f80711099076615d89a100e225f20e5c68f2196072a038c4e300e1075618e8e7a807315242a5905b06d600e20e6c113039907461fd8005048609042b8868b0d12003c38481af0cda079a0e6c93d0c46161c6ff41b987b20dac010411f89ca075c05a91070d16380c08f82650a2102d60dc894b04ce02d45e741cb8e46000c4e741c98b12388a0dcc26f0ab106de2b8800f035d06ce72781ae83330d940cc41a39bbe079a0cfc36d00ee296c54682651539067620f83eb098e0ebc805416782ce259a0ccc0cb038905fe7048fda82df14e489141678a2a07240e58b750496157a0a7c3c705f6053a029c05302fe0fc205acb2503a22f72029c0530712177a029c1b9080605fc1e381010226045c0b78199016a14340b386cb0dea15d42c68f4700a60bfc1ac819d07ae067c5968c55186a314403483c12099067e1379218833b044c0ce81c9036609bc58d419d822605fc38e819d16322cdc59d848f0cc2282a0cec1b7179a30fc247888280a7143402989e504b2096c2b140b582fe0f1c080811702de044c17d8053033a27a40e480b4833b0f1c089817f0202045c181865f03330f1c0f482fb221d05be0dc816f0b1605d437a85f503d1061e0cb817482ff) (ReplayFast.packedGroup 6 0x37bc00d818107f5006e0cb858b0052061a00ac0130012000c0428a4316f22d040d0826504c6092c0168b99164e23e404f80a31bde3fec30184670bbd004e004811301162c9c5a0826f1732005400980eb0d0e1ee45c4800316ae0b7c1418203168d003e001800e802b000c042838707dd004e001818d001f0fbc0fb40098012000c00d800503ce00540c680850026045401840098006006c00281e7002a063400780850a96009c0048195026a0ba2013c18d010a009c8e34015814a003c00d80098d0e044c00883fb026a37bc791800d0012016402d91b50d3613b429e4011810a004c0a181170022155c34d400f8006006c00281e7010a00542ea818d001e00c607582e88037000c1f7838b003500a67fd80c5084d007e01b8623018a3fea00dc00303020fbc1a8822d031a006c0cb858b080e0544052401b80060fbc11681850302007c3348097002a006c0de8025840e30ca00fc00303020fbc1a8801f031a00940c385d4804b000c1f78181003e06342ef401f871608b200ac003002a0fbc0c081910ce608d42ef822c802b000c042800503ce064400a866d04650056001800503ce06440128035002a00a41f0805c802b000c00281e7006219dc32680251c820644202801f19da31246778c9919d2339c2be85e90ca23cf43de81630f063354331855521ba0ef424684230d3a005200fc005080a001401e84d100d217ac00f403d9b12081c65b401f8afa007c3ea4031800600140f38191010a08ca012c003000a079c0128225007a00c46778211193100f60018bb11792081c5d64031800600140f38085032208cc33b864d0062082c6c840318bd610241058c950afe457c3ac4025800a000c6768d9704162f1a010c2df00220b8200dc003189200946788423013e099466a82c9238e054c067400f802206a40234003809a0fec01080030036013404280130062003c475892311de23ec15580710472226469c801103963fa479180b4801f00c4010801b002604d400782cd12f226747f48331126d003e010800f006200e615d81e2801f003c0108031003604d401c804d03b622c445b83311f9500e60098a1503b2237a018c0210006006c0078013063600e40188a151252268409a80cb1fb6237c82982bb1f8a136c50f4031803600f40658030807b008400d804d03b613ec7e540398042000c01c80cb102500e629480210006006c007804d000a004c01c892311f624a4296852b122e247c243803d126215247e286bd0e16149437681fb073e088406381c4807b1404281804d000a076c0cd831b066e34446bc82f30ca61db43ef91b08073006c018cfdb20a63f140584021809a021442d401b809a021401c8011006222fc0268085004200c44e0804d010a006c018896d001e076c05589890472042c5374031865e008401c8011003600c41ca87fd06360aec74a897680630134042800f065e008401c8011003600f40cd801306360aac0328031132a08e4176876d0eea0dda018c32f00720044032803106361822032c32f0042019401c80110ff90196155831b00e23a544cc403d80260c6c50a897d11be01ec4e580710659006e010804d022600f48e0801b006e188c2b5824880370134089803903b60a0400d403980421a6c01c8113007b064c49e403980421a6c0cc8113026609040db87b8804302c4010804d010a41742d78539090e12340ed8293007203ec8f3848501ce002c0038065034a1bb4381813500de13bc2f686e51d6a0b7c043805b03120ec401e406f809a001404282e307fa06646ae8b790d32163c03c8d548073044c007804d010a121c29c905d0b5e0a4c03e8525018e008400281db02fa223a010c04d010a41742d78539090e076c010850900720a4c3848525018e044c00d4039809a021482e85af06da03ec08980e704a23132010c04d010a08bc02681cd0b5e021403980f70502008401c836c804301340e68085001e03dc14085af0a72121c1498db1225206943768fb11f320932007c04d000a076c042811f01fe121c29c8021001e15240a781a300de1c1433d90b500e70ba403590ca80df003c026800501fe121c0ed85490a72047c010814f03461bb403980c700de019403b863a80f3007c2aa8df100f101de0898076803b007422c40778aea14e402681db010a04cc19a808b2266155c2c782e90046057c03c87270e92318c0fe8baa801f008407f8539090e047c026808503d2040c007807701fa04440984077809a040c08f808501fe121c29c802103d2003c03b8c870b5e039c06390e51a7209646be400f81f604d424282e30016001c00780cb0209040e0268085023e07a401080ff0b5e0da41b68281007303ec08980e721ca04ca010c0ff090e047c026800503b602140e6867b0bf600840b7854b0a9213240cf803920aa05541b74021809a076c002811f039a19ec324807301fe14e42438519018e008487288ae804301340ed8005023e073433d905301fe14e424385af010a05241498103099e163c5638113077e12fc8778fdb038e00820a7c04d03b60214324866b1b62407405e82e281ff047c34d8167022e053c02683c301fe17e4063414f80e606ca07fc04d078616bc042814f018e146407f40c78b5e031c24285270dda189a0a7cea9220e0a04345814e82cf047c34d824c823f044c08f414f8942149a08fc14f023e))) (q (q (ReplayFast.packedGroup 6 0x13bc26a8075000e0b6400f85510f4611ec2dd80571106001405591650925001e29285131eba000c27e84ef096e152400d800700c2028c4cc406180063d74277801b0646152425b84fd0a26149400383ef042e3bc415482bb0556179c4584007800e07c200fc31d003e266201ec8c31a66233a01bc4fd006b01d4018c0010285007e0008129063a007c4c9402f8a5626a474a82a905560d1445480728007000427e80750006009e7ae814280070004001913b0045000e00180270a760292013c0010006022427c8075041e00c2001d10b09f213bc25d80750006470436c802f004e19bc8078f7b011600d4066402f8c26199c01740038002442c27c84fd0d6201d400180270c261854886863b1d6a148400c8012804f034c33d40038002442c36f82a909fa13bc3588675044e000c064832f06ca009a01ac00100ea13f400c900e8063000401a84f909de44f4018403589f201d401a8003006e070436d8092806f000427c84fd0d62433c11386df01922404030828101ad00d600084f909fa01d436c86d50382089c4808061158500c602b8d81025200c41c989b4803703ec27e84b70a9214ec30a8007090a006a018c001138100b6080853900d100ae00082de805320fc7ea8896804f037445f400b8a7601ec28f85230122006a003c00b000e400403b401f97a609b479b40098d6215240158a78800300041c68028800300dc0a08009003e00040168085005200c41c285f5018e1bcc05a86110d3222ba00fc001005a04dc09e8085006a17d4182803d003e08ac33981ab187605e412a401f810a0004016853b026e00d4182830d017617d432081010e1a1b4c3408e551e3e1a34013801e801300a40048037010a08ac3868001041a0fcc0928385016100d60188084801300d400480850066005c1068124806b05a4004c029000202140048035005a083430586731d7e09ec37284ef084e188c80081ab01bd00d60008e6f027a04dc04280c5070a08a401a40098dbe19cc00440df870a0c3a001c00303fd035e00180ec81a7000c06b40cf800605aa063c0030ea5031600181ee8177000c0b940b5800618fa058c003124d029600183ca8147000c26640a18006082204fc00321e5027600181dc8137000c38840978006143a04ac0030e0d024e001825c811f000c1b1408b800611ca043c0031efd0206001869080fb000c70c407b8006342a03cc0031fbd01de0018dfc80e7000c6b5407180063532037c003190101b60018d0880d7000c60a40698006046a033c00315ed01960018ce080bb000c5dc405b8006340202cc0031a8d015e0018d6e80a7000c6b84051800632c2026c0031609012e0018bbe808f000c68640438006359201ec003071d00060018001010a0c8442640378006019c04240358006037a00fc0030dbe117c00f403380060572018c003037500ae1dc84d3008616aa014c0030231009e00181bb0bea0e7412781d3148629041ac40258282009403a81390056153407a8874804b216c02588968047000c0004021806a30ec049401f800602540748bbe803b03e43fe401b8006014200bc00301e1005605c821d1d460ce477b40138cce0e6423d401190262134797883e801f0b6c16e822c801b0c8c42d40098006019a002c08f02422332001c0030716003a001c113001a0054001800f000a33c4099801f197e08141018bcb007e051a002c00f001a00140ce910f001200440098c32802300240078005221e067400680110027060c63f80ef0db20ba2008cca504ae2f9a004c00f000a0044899803f0616004c10280088027000c1028c488023000c0088203189100461018009800602ea002c00d0026000c4358f23050600146248c87040630ca002c00d00263c8c141886b0012000c0028ae91612080c5724005800600340098f23050637bc04d828704ea21ac087801b001e00140088c9914d632f45a3857f002e161c2c78cbb196e05ec2058080802f1a1c78b886b1bfe1a7c058813b01c2403a008c01b000a000c0088ced040635e2008c1650066005c00d800d002615fc9058b830e96165c38b84a10022063c0354011800633ac0348b90801b004c1e3800500260024001893d0c46003c6f7800d00222fbc5f08c21003a2c9a008c0210012098c56b80d30c4624f4343823d0021008600a8d6100362de40028d5d0012000c66a80130c4631dc6f7800d001e00762bf8069003a05b48368178802b00540898938802b1a3c0898133001e005400fc1830506008200ac68f0226005400780030d1e044c2118203040a051c01f8b9f04de2eaa00dc013078d00560508be68027044c00983fb00062fbc5f081bd164d004e007832707f608b40af801300364704053810100060054301850b00da058434086b9221e1a1420183591c2a19cc0a2871b0046171c0ef809680370c9c00d83fb045a029c0018133127a108c17a8183028e080c050401b87f6000c1f7401587f6000c0c04013814e0fec0808003090e14e400a84a3094a12e409982ff0025005629c8487014e0fec08083270006014c00a90950d2a0d4400781811c0a1ae40f5801f012e0bfc04e88f90042095c0c18025189100561fd85390202014c2438003001e06043348ffb1fe623e43428257063200fc02b401383d60602004c00900262de4521801500062d04132826304962e645938b71013e) (ReplayFast.packedGroup 6 0x14a429684ef10ea19f4316804f0246127437140018046001441f82ab002a1ff40098003111e00044448e290ef63aac6cf81e509be220c8c788748027004c4494015800a20fc01180011112138c00b87a10f4a1eb43b1879d1d821df47fa91f7111e005427190eb04b6006200bc0011112138c06885510a5200cc000888909c6008c2a8852d10ea005c43f83f70a52367c4418005107e0acc19c80a7015a3b0c3cb88130256091404740178002222427185510a5a21d46cf88831e6a001441f845b08ae223c4348e57002b000c4494005802a008c000881311120cfc0178825043600143fe80b709c60b0c8464005805e00144498023104a086c00a8813067e1af4061800309fa0b54013801706c204ac15c805a805f0054409800111123694011800322c200544098023067e00bc3fe8003111e00040618889006a03047ba913500aa21a426f87ad0efa0dec09583230de204241b0809a806b029c05788831b3e14ac26b872f0f5a0abc1308296805f005401e800180ea000200ac02f112604e400a402f8006223c1b281391112371404181350ffa032c35e85490046458401782d3151e052c01f884d0666010c43f8045006a137c1d78868808b008c42687ad0efa04ac83e404388b618ac79a875d042900fe04186bd0a9244fc04f86250336110c109875d006900be011800322c2009c01783330d8900be1b28d10800b209400286c10002222414f86c10002222435e8549004604d43fe802f05890016360802306660cfc4268813026a0012017c4e90eee1dec0318eab10d2367c2a88f35110614b4227911d10e900560118ae3109a0ccc0098031002a008a009c13f026a0b2a008c023057a034427480110026222401881cf112e00561b28ae30256010a009c0230d8204e400088132212225a008c01100462b8c1a088968023008c199884c80030094000888e8017225c3fe8023023a002c4268011063a0b5435a80c3213a08dc017400b8a721ff4057800a8003000409c813f0ffa009444980231026004c01f884c802704fc3fe802311260b1c03c8237002620fc11f80151eaa3b043bb9172802b029c055840d1105004e01182c70d4e0052000c893027e1ff4012832f004604e4409803f109a0d8441f8001002500fe8b083c8807b0344018403981721e843d287631d8209f41298b5a806f3b048e8867c806b137c6cf88691972220a000c001021500ce00080a0805f00048314027800208ca011c00110b5008600082e2803f1c0437f84a91ff9006e097805c80330b1c6014017800208cc1a340139cb6256a007c2b91ddd0036000832300da0164169822c801704040344009856607b2002c0010009001e28985ed07e5001617483248007001c4dd80031eba00d2001c0010006001c2eb808d137601d4002885b0ffa00e48ab4005801218e400180070bae0234358800b013a10ac31d8e0f0c6a00140238051001a16c40fc804a801b00140238003000e175c046809700c9002e002800a8013000400186b1000e175c36e808d1376001403a8549240e403c7bd807f0cf619fc1b386ed0dde40e42b980090017056c1f74009800214840458019025a0d6c00940078002001400186b100160aa400382df15c6003c36e8017003e403c7bd807f23ce19ec197823b0a261bb405f808b2072142c36483b1076a006c004805f0a7e01f4053800d008e012c0fc8050801b0004094800d113a23947ff893a803f000400186b10016001c16f8ae3000a034c81c8001000a002c00382df15c6000c358800f0dba18d431c8e9d02a21a4c01981af2002021a00dc081148d005e35983ee801f1b5c2e480a91f85001e005800500061ac40078e2d0dba3be431e85c90cca001c7e1400f8016001436b800f1ef619ec376850b015e01f2007c00b0dae1ac412f86350c72001400186b1002e40e40a880868017000c7be90810cca001400b4007888e0c140bb4005800a000c35890cf0dca0b5401a91f30d621b9416a86dd0a92032c1b28e5123ce1cc452b8dc50a3a05fc337858f00420fb2002c0010006152435890cf0dca001416e81570c9a1b04003805300a203ac2cb822d009a056403740078006001400f86b1219e1b9416e800f000e002c00d401f80022d3c31e86f1017a403a005c0030d62433c36e85490c2a022c7bd891504be002a00dc00110b6003603a831d129a25544a7893f008a3d74473400780061ac486786e5000a152416e81570002193409a80eb01ca03cc04c803f06ce369c20080e305f209a406d8ba8800b000400186b1219e1b9416f8227001a008a001c001000a000c27e8075000e009c8ab4007800a01d42778a0709fa236c055800309aa1ac4003899d15c63d6c4bc832f0f2d001e0038075000600142778a0709fa236c055806b021a15241758031003606c40514007800e001427c84fd09de01d400f862513e6278446d8a07235e280a00fc005000613e427e84ef00ea481c8ab89f313c2236c5038393015601cc8ea806a800f000427e84bb00ea001a002c00109fa12ec03a8005000f2d3c31e8521201e00642264005800a24541978f7b0c4a00dc7288f5d000613e427e84ef000e007c191801a803f13bc27e84f9000600dc7ae80051ca23dec3128915065e001c26a88830a56426c10c801a800f0b6400f802f135200f44f74005806e3d7400184f909fa)) (q (ReplayFast.packedGroup 5 0x1400182a90012204c09c888909c628dc19180390aa214042968e8d10ea00dc3f040098006001c00280d10012224c0158001112e20fc3568023067a0aa4318802915a627ec4448ec104a6009444791591b6a035443484a70092176c6dc90c310ea115443f4007800a03440038031000a001c44480091126000c16988250002225c011800b0002225c0118341001e0024449814d0a72121c1af80cb01f6152c00182d3104a0aa401180111ec60d6c04a821f001900460078ed50012224c35a80cb0a9604ec020800305a60014068853909de1f8c1af82a9004600b41a980a7016602b485f806703c204140da82170101003e00388890012224c00182d3104a00141548001112e008c426812b066e1bac84b84db106e0de474188830a5a029c3bb84b310ea3b0445981a710d1001e0048893004a001a004c0030552000444b8023001222240128e61111d002600286c101a2000c00480208017220c6cf87ad0efa2b9a004c001112e008c00182a900120d048c240098002225c0118341000a00441358001112e008c85d8813214a21341af8c86800b1ff400987fd027e222400182d505ba20fc00288248007002400088970006224c01183410016223c012888922ee003c163837d1aa608640978bbb03e608040fc8cd52342357c65487e520a23aac34b827f203d003e11e80088017000c4498001112e44bc01140098006224c000889700460024012813f111e47bc3fe40099026000c13c88928007000c003c88f0002225c0119161068218a400382bb06fa42443b9877b10263a3c7558139003e2222003c001112e008c3fe800b027e04d444188891d16204a001c001112e008c0128889000620fc00387fd001613f44418d9f0f421eb43be80091026419c256884d019e0e4400788250bae07d401d8e6922c9003e0008897001e008a004c23d000f009444480071106000c41f86b500460aec73b80d90d1e3c4c5628352800f0344012803100460aec2778539090e000c41f86b5004a22242a580fb019604ec0048b3d03a200541af81070c02001a00ac0230002225c1a0884d0256136c1bc805900e2140c3b9801b04161dac1f3400981f6008c15d8003107e00944448001112e0024426812b09b620dc29680a700f621d2004c0cb0a960d7c2324003804a222400088970046000c412800509c6086c004400580460ac400088970016220c26b821b03d9000e0008897004a222400187fd000a002c44184d71f9a0072005c7fd000204d40058812800b000444b85030a02049c07c40038046000444b83df109a040415585d70d5a0cf4012888909c628dc5eb80390646113c6cf85511106) (ReplayFast.packedGroup 0 0x444b8023000e20fc00183df1099000e0008897000e20fc3568023067a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25112 : (runProg 6 (evenMask 217) (s25112,get4 s25112 0) p25112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h72 h78 h80 h82 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have good : Claims4 f s25112 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4769 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u23 Z1158 23),Z5843,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z1939 u97 97),Z7239,(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2731⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4891 u8 8) u72 72),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1387,Z6498,Z1387,Z1387⟩,⟨(R Z2100 u72 72),(R (R (R Z7460 u64 64) u82 82) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5273,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1500,Z6853,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z7643,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1009,(R (R Z5707 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1656,(R Z7006 u70 70),Z1656,Z1656⟩,⟨(R u49 Z2531 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4794 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1216,Z5994,Z1216,Z1216⟩,⟨(R Z1993 u70 70),(R (R Z7289 u64 64) u128 128),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z4950 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z6650 u64 64) u128 128),Z1409,Z1409⟩,⟨Z2203,Z7515,Z2203,Z2203⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R Z747 u16 16),Z5304,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1524 26),(R Z6911 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2325 109),(R (R Z7687 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3353⟩,⟨⟨Z1076,(R (R Z5748 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1775,(R Z7068 u82 82),Z1775,Z1775⟩,(R u113 Z2605 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4849 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (R Z6098 u64 64) u70 70) u128 128),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2038,(R Z7417 u82 82),Z2038,Z2038⟩,Z2830⟩,⟨⟨(R u107 Z547 107),Z5022,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1429 26),Z6743,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2232 107),Z7567,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3052⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5373,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u23 Z1581 23),(R (R (R (R Z6945 u64 64) u70 70) u82 82) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7728,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465⟩,⟨⟨Z1103,(R (R Z5777 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1849,Z7145,Z1849,Z1849⟩,Z2661,Z3817⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4869 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1320 26),(R Z6342 u82 82),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2063,(R Z7436 u82 82),Z2063,Z2063⟩,Z2859⟩,⟨⟨(R u80 Z597 80),(R (R Z5054 u62 62) u126 126),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R Z1461 u90 90),Z6801,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z7604 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3101 u128 128)⟩,⟨⟨Z990,(R (R Z5508 u62 62) u126 126),Z990,Z990⟩,⟨Z1611,(R Z6980 u70 70),Z1611,Z1611⟩,⟨(R u49 Z2491 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3564⟩,⟨⟨Z1136,(R (R Z5809 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1879,(R (R (R Z7201 u64 64) u82 82) u128 128),Z1879,Z1879⟩,Z2677,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4776 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1163 23),Z5856,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1959,(R (R Z7247 u64 64) u128 128),Z1959,Z1959⟩,Z2757⟩,⟨⟨(R u23 Z320 23),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1391,(R (R Z6532 u64 64) u128 128),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7473 u64 64) u82 82) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z663 109),Z5280,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1506,(R (R Z6862 u64 64) u128 128),Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z7652,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1023,(R (R Z5715 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u80 Z1663 80),(R (R (R Z7015 u64 64) u70 70) u128 128),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2551 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4804 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1242,(R (R Z6042 u70 70) u82 82),Z1242,Z1242⟩,⟨Z2006,(R Z7403 u82 82),Z2006,Z2006⟩,(R u23 Z2796 23)⟩,⟨⟨(R u26 Z473 26),Z4993,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1413,(R (R Z6698 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R (R Z7530 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u80 Z752 80),(R (R Z5308 u62 62) u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u78 Z1553 78),(R (R Z6932 u70 70) u82 82),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,Z7694,Z2329,Z2329⟩,Z3378⟩,⟨⟨(R (R Z1090 u81 81) u87 87),Z5757,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R Z1781 u97 97),(R Z7077 u82 82),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2617 113),Z3762⟩⟩,⟨⟨⟨Z141,(R (R Z4854 u8 8) u72 72),Z141,Z141⟩,⟨(R u26 Z1308 26),Z6204,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2046,(R (R (R Z7422 u64 64) u82 82) u128 128),Z2046,Z2046⟩,(R Z2838 u87 87)⟩,⟨⟨(R u107 Z556 107),(R (R Z5027 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1433,(R Z6782 u82 82),Z1433,Z1433⟩,⟨(R u107 Z2236 107),Z7576,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z906 u17 17),(R (R Z5380 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1585,(R Z6959 u70 70),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7735,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩,⟨⟨Z1107,Z5782,Z1107,Z1107⟩,⟨Z1858,(R (R Z7171 u64 64) u128 128),Z1858,Z1858⟩,Z2665,Z3858⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1324 26),(R (R Z6398 u64 64) u128 128),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2078,(R Z7442 u82 82),Z2078,Z2078⟩,Z2870⟩,⟨⟨Z605,Z5221,Z605,Z605⟩,⟨(R Z1465 u90 90),(R (R Z6817 u64 64) u128 128),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2252 43),(R (R Z7622 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3105⟩,⟨⟨Z995,Z5667,Z995,Z995⟩,⟨(R Z1620 u87 87),(R Z6986 u70 70),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2507 113),Z7779,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩,⟨⟨(R Z1145 u70 70),(R (R Z5816 u62 62) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1884,Z7215,Z1884,Z1884⟩,(R u49 Z2682 49),(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4781 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u23 Z1167 23),(R (R Z5862 u62 62) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1972,(R (R Z7256 u64 64) u128 128),Z1972,Z1972⟩,Z2772⟩,⟨⟨(R Z348 u72 72),(R (R Z4900 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1395,(R (R Z6568 u64 64) u128 128),Z1395,Z1395⟩,⟨Z2176,(R Z7484 u82 82),Z2176,Z2176⟩,(R u26 Z2962 26)⟩,⟨⟨(R u78 Z703 78),Z5284,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1514,(R (R Z6877 u64 64) u128 128),Z1514,Z1514⟩,⟨(R u109 Z2315 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩,⟨⟨Z1034,Z5727,Z1034,Z1034⟩,⟨Z1731,(R (R (R Z7030 u64 64) u70 70) u128 128),Z1731,Z1731⟩,⟨(R Z2574 u82 82),(R (R Z7841 u64 64) u128 128),(R Z2574 u82 82),(R Z2574 u82 82)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4838 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z6056 u70 70),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2021,(R Z7408 u82 82),Z2021,Z2021⟩,Z2804⟩,⟨⟨Z500,(R (R Z5000 u62 62) u126 126),Z500,Z500⟩,⟨Z1418,(R (R Z6710 u64 64) u128 128),Z1418,Z1418⟩,⟨(R u43 Z2223 43),(R (R Z7538 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z767,(R (R Z5312 u62 62) u126 126),Z767,Z767⟩,⟨Z1573,(R (R Z6936 u70 70) u82 82),Z1573,Z1573⟩,⟨(R u109 Z2356 109),Z7701,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3434⟩,⟨⟨Z1095,Z5763,Z1095,Z1095⟩,⟨(R u107 Z1818 107),(R (R Z7106 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2646,Z3773⟩⟩,⟨⟨⟨Z165,(R (R Z4860 u8 8) u72 72),Z165,Z165⟩,⟨(R u26 Z1312 26),(R Z6302 u82 82),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2050,(R Z7427 u82 82),Z2050,Z2050⟩,Z2843⟩,⟨⟨Z565,Z5037,Z565,Z565⟩,⟨Z1447,(R Z6788 u82 82),Z1447,Z1447⟩,⟨(R u107 Z2240 107),(R (R Z7587 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3082⟩,⟨⟨Z970,Z5405,Z970,Z970⟩,⟨(R u23 Z1589 23),(R Z6963 u70 70),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3500⟩,⟨⟨Z1111,(R (R Z5788 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1867,(R Z7191 u82 82),Z1867,Z1867⟩,Z2669,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4879 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1329 26),Z6420,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2086,(R Z7449 u82 82),Z2086,Z2086⟩,Z2878⟩,⟨⟨Z615,Z5257,Z615,Z615⟩,⟨Z1489,Z6837,Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1000,Z5682,Z1000,Z1000⟩,⟨(R Z1624 u87 87),(R (R (R Z6991 u64 64) u70 70) u128 128),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2515 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨(R u23 Z1150 23),Z5828,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1888,Z7227,Z1888,Z1888⟩,(R u113 Z2712 113),(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4789 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1203 23),Z5867,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1986,Z7273,Z1986,Z1986⟩,(R Z2781 u126 126)⟩,⟨⟨(R Z352 u87 87),(R (R Z4935 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1403,(R (R Z6600 u64 64) u128 128),Z1403,Z1403⟩,⟨Z2195,(R (R Z7500 u64 64) u128 128),Z2195,Z2195⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u78 Z716 78),Z5293,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1518,(R (R Z6902 u70 70) u82 82),Z1518,Z1518⟩,⟨(R u109 Z2320 109),(R (R Z7681 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩,⟨⟨(R Z1041 u82 82),(R (R Z5741 u62 62) u126 126),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1768,(R (R (R Z7036 u64 64) u70 70) u128 128),Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4844 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1255 26),(R Z6068 u70 70),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2029,(R Z7413 u82 82),Z2029,Z2029⟩,Z2818⟩,⟨⟨(R u43 Z522 43),Z5013,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1424 26),(R Z6733 u82 82),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2227 107),Z7558,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5360,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u23 Z1577 23),(R (R Z6940 u70 70) u82 82),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7711 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3460⟩,⟨⟨Z1099,Z5769,Z1099,Z1099⟩,⟨(R u107 Z1830 107),Z7128,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2653,Z3800⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4865 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1316 26),(R Z6316 u82 82),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2055,(R Z7432 u82 82),Z2055,Z2055⟩,Z2850⟩,⟨⟨(R Z588 u16 16),Z5048,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1457,Z6793,Z1457,Z1457⟩,⟨(R u43 Z2244 43),Z7599,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3094⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5451,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1599,(R Z6971 u70 70),Z1599,Z1599⟩,⟨(R u80 Z2476 80),(R (R Z7762 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3524⟩,⟨⟨Z1115,(R (R Z5794 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1875,(R Z7195 u82 82),Z1875,Z1875⟩,Z2673,Z3875⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4884 u8 8) u72 72),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1381,Z6456,Z1381,Z1381⟩,⟨Z2096,(R Z7453 u82 82),Z2096,Z2096⟩,(R Z2887 u128 128)⟩,⟨⟨(R u45 Z634 45),Z5265,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1496,Z6849,Z1496,Z1496⟩,⟨(R u107 Z2276 107),Z7638,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3211⟩,⟨⟨Z1004,(R (R Z5700 u62 62) u126 126),Z1004,Z1004⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z7000 u64 64) u70 70) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3617⟩,⟨⟨(R u23 Z1154 23),(R (R Z5837 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z1924 109),Z7234,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2719 113),(R (R Z4747 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4773 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u23 Z1159 23),(R (R Z5845 u62 62) u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1943,Z7240,Z1943,Z1943⟩,Z2750⟩,⟨⟨Z300,(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),Z300,Z300⟩,⟨Z1388,Z6504,Z1388,Z1388⟩,⟨(R Z2101 u72 72),(R Z7463 u82 82),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z657 109),(R (R Z5275 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1501,Z6854,Z1501,Z1501⟩,⟨(R u45 Z2301 45),Z7648,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3250⟩,⟨⟨Z1020,Z5709,Z1020,Z1020⟩,⟨(R u80 Z1657 80),(R Z7007 u70 70),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2532 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4795 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1219,(R (R Z6026 u64 64) u128 128),Z1219,Z1219⟩,⟨(R Z1994 u70 70),(R (R Z7291 u64 64) u128 128),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z449 65),Z4954,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z6670 u64 64) u128 128),Z1410,Z1410⟩,⟨Z2204,Z7516,Z2204,Z2204⟩,Z2999⟩,⟨⟨(R Z748 u16 16),(R (R Z5305 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1530 26),(R Z6912 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2326 109),Z7688,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨Z1077,Z5749,Z1077,Z1077⟩,⟨(R Z1778 u97 97),(R Z7070 u82 82),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2613 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4850 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (R Z6100 u64 64) u70 70) u128 128),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2041,(R Z7418 u82 82),Z2041,Z2041⟩,(R Z2835 u87 87)⟩,⟨⟨(R u107 Z548 107),Z5023,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,Z6758,Z1430,Z1430⟩,⟨(R u107 Z2233 107),Z7568,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3067⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5374,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1582,(R Z6950 u70 70),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7731 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467⟩,⟨⟨Z1104,Z5779,Z1104,Z1104⟩,⟨Z1850,Z7147,Z1850,Z1850⟩,Z2662,Z3829⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4871 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u26 Z1321 26),(R (R (R Z6346 u64 64) u82 82) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2066,(R Z7438 u82 82),Z2066,Z2066⟩,(R Z2865 u64 64)⟩,⟨⟨(R u80 Z602 80),(R (R Z5056 u62 62) u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1462 u90 90),Z6803,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2249 43),Z7608,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3102⟩,⟨⟨Z991,Z5653,Z991,Z991⟩,⟨Z1614,(R (R (R Z6981 u64 64) u70 70) u128 128),Z1614,Z1614⟩,⟨(R u49 Z2495 49),Z7772,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3572⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5810,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1880,Z7203,Z1880,Z1880⟩,Z2678,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4777 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1164 23),(R (R Z5858 u62 62) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1962,Z7248,Z1962,Z1962⟩,Z2763⟩,⟨⟨Z341,(R (R Z4897 u8 8) u72 72),Z341,Z341⟩,⟨Z1392,Z6534,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7478 u64 64) u82 82) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z664 109),Z5281,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1507,(R (R Z6868 u64 64) u128 128),Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z7656,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1025,Z5716,Z1025,Z1025⟩,⟨(R u80 Z1665 80),(R Z7020 u70 70),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2553 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4805 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1245,(R (R Z6044 u70 70) u82 82),Z1245,Z1245⟩,⟨Z2017,(R Z7404 u82 82),Z2017,Z2017⟩,(R u23 Z2797 23)⟩,⟨⟨(R u26 Z475 26),Z4994,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1414 26),(R (R Z6700 u64 64) u128 128),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2214 43),Z7533,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u80 Z755 80),Z5309,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u78 Z1559 78),(R (R Z6933 u70 70) u82 82),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2330 45),Z7695,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3380⟩,⟨⟨(R (R Z1091 u81 81) u87 87),Z5758,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1782 u97 97),(R (R (R Z7081 u64 64) u82 82) u128 128),(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2626,Z3763⟩⟩,⟨⟨⟨Z161,(R (R Z4856 u8 8) u72 72),Z161,Z161⟩,⟨(R u26 Z1309 26),(R (R Z6230 u64 64) u128 128),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2047,(R Z7423 u82 82),Z2047,Z2047⟩,(R Z2839 u87 87)⟩,⟨⟨(R u107 Z557 107),Z5031,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1444,(R Z6784 u82 82),Z1444,Z1444⟩,⟨(R u107 Z2237 107),(R (R Z7577 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z936,Z5387,Z936,Z936⟩,⟨(R u23 Z1586 23),(R Z6960 u70 70),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7737,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3495⟩,⟨⟨Z1108,(R (R Z5784 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1859,(R (R Z7172 u64 64) u128 128),Z1859,Z1859⟩,Z2666,Z3859⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4875 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1325 26),(R (R Z6400 u64 64) u128 128),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2080,(R (R (R Z7443 u64 64) u82 82) u128 128),Z2080,Z2080⟩,Z2872⟩,⟨⟨(R u80 Z608 80),Z5247,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1466,Z6824,Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z996,Z5669,Z996,Z996⟩,⟨Z1621,(R Z6987 u70 70),Z1621,Z1621⟩,⟨(R u113 Z2508 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5818,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1885,Z7218,Z1885,Z1885⟩,(R u49 Z2688 49),(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),Z35,Z35⟩,⟨(R u23 Z1171 23),Z5863,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1975,Z7263,Z1975,Z1975⟩,Z2773⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R (R Z4901 u8 8) u62 62) u72 72) u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1397,Z6588,Z1397,Z1397⟩,⟨Z2177,(R (R (R Z7485 u64 64) u82 82) u128 128),Z2177,Z2177⟩,Z2975⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5286,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1515,(R (R Z6883 u64 64) u128 128),Z1515,Z1515⟩,⟨(R u109 Z2316 109),(R (R Z7672 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3323⟩,⟨⟨(R Z1037 u82 82),(R (R Z5730 u62 62) u126 126),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1742,(R Z7032 u70 70),Z1742,Z1742⟩,⟨Z2575,(R (R Z7842 u64 64) u128 128),Z2575,Z2575⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4839 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z6058 u70 70),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2023,(R (R (R Z7410 u64 64) u82 82) u128 128),Z2023,Z2023⟩,(R u23 Z2807 23)⟩,⟨⟨(R u78 Z503 78),Z5001,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R (R Z6712 u64 64) u128 128),Z1419,Z1419⟩,⟨(R u43 Z2224 43),Z7541,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z776,(R (R Z5325 u62 62) u126 126),Z776,Z776⟩,⟨(R u23 Z1574 23),(R (R Z6937 u70 70) u82 82),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2357 109),Z7702,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3436⟩,⟨⟨Z1096,Z5765,Z1096,Z1096⟩,⟨(R u107 Z1819 107),(R (R Z7117 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2648,Z3774⟩⟩,⟨⟨⟨Z175,(R (R Z4861 u8 8) u72 72),Z175,Z175⟩,⟨(R u26 Z1313 26),(R Z6304 u82 82),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2051,(R Z7428 u82 82),Z2051,Z2051⟩,Z2844⟩,⟨⟨Z579,(R (R Z5040 u62 62) u126 126),Z579,Z579⟩,⟨Z1448,(R Z6790 u82 82),Z1448,Z1448⟩,⟨(R u107 Z2241 107),Z7588,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3087⟩,⟨⟨Z971,Z5409,Z971,Z971⟩,⟨(R u23 Z1590 23),(R Z6967 u70 70),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7747 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3517⟩,⟨⟨Z1112,Z5789,Z1112,Z1112⟩,⟨Z1869,(R Z7192 u82 82),Z1869,Z1869⟩,Z2670,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4880 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1333 26),(R (R Z6446 u64 64) u128 128),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2087,(R Z7450 u82 82),Z2087,Z2087⟩,Z2879⟩,⟨⟨Z618,Z5258,Z618,Z618⟩,⟨Z1490,Z6842,Z1490,Z1490⟩,⟨(R u107 Z2273 107),Z7633,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1001,(R (R Z5685 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1625,(R Z6992 u70 70),Z1625,Z1625⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7793 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3614⟩,⟨⟨(R u23 Z1151 23),(R (R Z5830 u62 62) u126 126),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1889,Z7228,Z1889,Z1889⟩,(R u113 Z2713 113),(R (R Z4743 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4790 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1206 23),(R (R Z5868 u62 62) u126 126),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1990,Z7278,Z1990,Z1990⟩,(R Z2782 u126 126)⟩,⟨⟨Z406,Z4940,Z406,Z406⟩,⟨Z1404,Z6612,Z1404,Z1404⟩,⟨Z2200,Z7501,Z2200,Z2200⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5294,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1519,(R Z6904 u70 70),Z1519,Z1519⟩,⟨(R u109 Z2322 109),Z7683,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩,⟨⟨Z1042,Z5744,Z1042,Z1042⟩,⟨Z1771,(R Z7038 u82 82),Z1771,Z1771⟩,(R u113 Z2602 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4845 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1280 u17 17),(R Z6072 u70 70),(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z2032,(R Z7414 u82 82),Z2032,Z2032⟩,Z2819⟩,⟨⟨(R u43 Z531 43),Z5016,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1425 26),Z6734,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2228 107),(R (R Z7560 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 Z809 80),Z5363,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1578,(R (R Z6941 u70 70) u82 82),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7718,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3462⟩,⟨⟨Z1100,Z5770,Z1100,Z1100⟩,⟨(R Z1833 u97 97),(R (R Z7136 u64 64) u128 128),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2654,Z3810⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1317 26),(R Z6320 u82 82),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2057,(R (R (R Z7433 u64 64) u82 82) u128 128),Z2057,Z2057⟩,Z2852⟩,⟨⟨(R Z590 u16 16),(R (R Z5049 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1458,Z6794,Z1458,Z1458⟩,⟨(R u43 Z2245 43),Z7601,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3098⟩,⟨⟨(R Z986 u81 81),(R (R Z5452 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1602,(R Z6972 u70 70),Z1602,Z1602⟩,⟨(R u80 Z2479 80),Z7764,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3540⟩,⟨⟨Z1123,Z5797,Z1123,Z1123⟩,⟨Z1876,(R Z7196 u82 82),Z1876,Z1876⟩,Z2674,Z3880⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4885 u8 8) u72 72),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1382,Z6462,Z1382,Z1382⟩,⟨(R Z2097 u72 72),(R Z7457 u82 82),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5266 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1497,Z6850,Z1497,Z1497⟩,⟨(R u107 Z2277 107),Z7639,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1005,Z5701,Z1005,Z1005⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7001 u70 70),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩,⟨⟨(R u23 Z1155 23),Z5839,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 Z1925 109),Z7236,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2720 113),(R (R Z4748 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4774 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1160 23),(R (R Z5848 u62 62) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1955,Z7242,Z1955,Z1955⟩,Z2753⟩,⟨⟨Z315,(R (R Z4894 u8 8) u72 72),Z315,Z315⟩,⟨Z1389,Z6520,Z1389,Z1389⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7464 u82 82),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z659 109),Z5276,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1503,(R (R Z6855 u64 64) u128 128),Z1503,Z1503⟩,⟨(R u45 Z2307 45),Z7650,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3252⟩,⟨⟨Z1021,Z5712,Z1021,Z1021⟩,⟨(R u80 Z1659 80),(R (R (R Z7008 u64 64) u70 70) u128 128),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2549 113),Z7828,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,(R Z6034 u70 70),Z1238,Z1238⟩,⟨(R Z1995 u70 70),(R (R Z7292 u64 64) u128 128),(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2787⟩,⟨⟨Z455,Z4963,Z455,Z455⟩,⟨Z1411,(R (R Z6672 u64 64) u128 128),Z1411,Z1411⟩,⟨Z2206,(R (R Z7521 u64 64) u128 128),Z2206,Z2206⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z749 u16 16),Z5306,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1547,(R Z6913 u70 70),Z1547,Z1547⟩,⟨(R u109 Z2327 109),Z7689,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3373⟩,⟨⟨Z1078,Z5754,Z1078,Z1078⟩,⟨(R Z1779 u97 97),(R Z7075 u82 82),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2614 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4851 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z6140,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2043,(R Z7419 u82 82),Z2043,Z2043⟩,(R Z2836 u87 87)⟩,⟨⟨(R u107 Z551 107),Z5024,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1431,(R Z6779 u82 82),Z1431,Z1431⟩,⟨(R u107 Z2234 107),Z7569,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u26 Z894 26),Z5375,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u23 Z1583 23),(R Z6952 u70 70),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7732 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3488⟩,⟨⟨Z1105,Z5780,Z1105,Z1105⟩,⟨Z1853,(R (R Z7151 u64 64) u128 128),Z1853,Z1853⟩,Z2663,Z3830⟩⟩,⟨⟨⟨Z194,(R (R Z4872 u8 8) u72 72),Z194,Z194⟩,⟨(R u26 Z1322 26),(R (R (R Z6348 u64 64) u82 82) u128 128),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2076,(R Z7440 u82 82),Z2076,Z2076⟩,Z2867⟩,⟨⟨(R u80 Z603 80),Z5198,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1463 u90 90),(R (R Z6805 u64 64) u128 128),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2250 43),(R (R Z7611 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3103 u128 128)⟩,⟨⟨Z992,Z5658,Z992,Z992⟩,⟨Z1617,(R Z6982 u70 70),Z1617,Z1617⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7775 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3574⟩,⟨⟨(R Z1143 u82 82),Z5811,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1881,Z7209,Z1881,Z1881⟩,Z2679,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4779 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1165 23),Z5859,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1964,Z7249,Z1964,Z1964⟩,Z2764⟩,⟨⟨Z344,(R (R Z4898 u8 8) u72 72),Z344,Z344⟩,⟨Z1393,Z6540,Z1393,Z1393⟩,⟨Z2155,(R Z7480 u82 82),Z2155,Z2155⟩,Z2942⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5282,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1510,(R (R Z6873 u64 64) u128 128),Z1510,Z1510⟩,⟨(R u45 Z2311 45),(R (R Z7659 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1032,Z5720,Z1032,Z1032⟩,⟨(R u80 Z1668 80),(R (R (R Z7021 u64 64) u70 70) u128 128),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2554 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4810 u8 8) u72 72),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z6052 u70 70),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2018,(R Z7405 u82 82),Z2018,Z2018⟩,Z2801⟩,⟨⟨(R u78 Z492 78),Z4997,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1416 26),(R (R Z6706 u64 64) u128 128),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2221 43),Z7534,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 Z756 80),(R (R Z5310 u62 62) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z6934 u70 70) u82 82),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2331 45),(R (R Z7696 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩,⟨⟨(R Z1093 u81 81),(R (R Z5759 u62 62) u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u43 Z1789 43),(R (R Z7094 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2628,Z3764⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u26 Z1310 26),(R (R Z6232 u64 64) u128 128),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2048,(R Z7424 u82 82),Z2048,Z2048⟩,Z2840⟩,⟨⟨(R u107 Z558 107),(R (R Z5034 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1445,(R Z6785 u82 82),Z1445,Z1445⟩,⟨(R u107 Z2238 107),Z7581,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u23 Z941 23),(R (R Z5395 u62 62) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1587 23),(R Z6961 u70 70),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨Z2435,Z7738,Z2435,Z2435⟩,Z3496⟩,⟨⟨Z1109,Z5785,Z1109,Z1109⟩,⟨Z1862,(R Z7189 u82 82),Z1862,Z1862⟩,Z2667,Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4876 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1326 26),Z6404,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2081,(R Z7444 u82 82),Z2081,Z2081⟩,Z2873⟩,⟨⟨(R u80 Z609 80),Z5248,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1487,(R (R Z6828 u64 64) u128 128),Z1487,Z1487⟩,⟨(R u107 Z2270 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z997,(R (R Z5670 u62 62) u126 126),Z997,Z997⟩,⟨(R Z1622 u87 87),(R Z6988 u70 70),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2511 113),Z7784,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5819,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1886,Z7222,Z1886,Z1886⟩,(R u49 Z2694 49),(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4783 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1173 23),(R (R Z5864 u62 62) u126 126),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1981,(R (R Z7264 u64 64) u128 128),Z1981,Z1981⟩,Z2776⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4902 u8 8) u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1398,Z6590,Z1398,Z1398⟩,⟨Z2178,(R (R (R Z7487 u64 64) u82 82) u128 128),Z2178,Z2178⟩,Z2986⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5289,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1516,(R (R Z6886 u70 70) u82 82),Z1516,Z1516⟩,⟨(R u109 Z2317 109),Z7676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3324⟩,⟨⟨(R Z1038 u82 82),Z5738,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1754 u33 33),(R (R (R Z7033 u64 64) u70 70) u128 128),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2576 49),(R (R Z7848 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4841 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1253 u72 72),(R Z6064 u70 70),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2025,(R Z7411 u82 82),Z2025,Z2025⟩,Z2815⟩,⟨⟨(R Z509 u90 90),Z5007,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1420,(R Z6713 u70 70),Z1420,Z1420⟩,⟨(R u43 Z2225 43),(R (R Z7545 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5353,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1575,(R (R Z6938 u70 70) u82 82),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7703,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3437⟩,⟨⟨Z1097,(R (R Z5766 u62 62) u126 126),Z1097,Z1097⟩,⟨(R u107 Z1827 107),Z7121,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2650,Z3794⟩⟩,⟨⟨⟨Z181,(R (R Z4863 u8 8) u72 72),Z181,Z181⟩,⟨(R u26 Z1314 26),(R Z6306 u82 82),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2052,(R Z7429 u82 82),Z2052,Z2052⟩,Z2846⟩,⟨⟨(R Z586 u16 16),Z5042,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1449,(R Z6791 u82 82),Z1449,Z1449⟩,⟨Z2242,(R (R Z7596 u64 64) u128 128),Z2242,Z2242⟩,Z3092⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5410 u62 62) u126 126),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1591,(R Z6969 u70 70),Z1591,Z1591⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7753 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3519⟩,⟨⟨Z1113,Z5791,Z1113,Z1113⟩,⟨Z1873,(R Z7193 u82 82),Z1873,Z1873⟩,Z2671,Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z4881 u8 8) u62 62) u72 72) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R (R Z6448 u64 64) u128 128),Z1360,Z1360⟩,⟨Z2089,(R Z7451 u82 82),Z2089,Z2089⟩,Z2882⟩,⟨⟨(R u45 Z631 45),Z5263,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1493,(R (R Z6847 u64 64) u128 128),Z1493,Z1493⟩,⟨(R u107 Z2274 107),Z7636,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1002,Z5693,Z1002,Z1002⟩,⟨(R Z1646 u16 16),(R Z6997 u70 70),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,(R (R Z7795 u64 64) u128 128),Z2522,Z2522⟩,Z3615⟩,⟨⟨(R u23 Z1152 23),Z5831,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 Z1892 45),Z7232,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2714 113),(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4791 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1210 23),(R (R Z5869 u62 62) u126 126),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R Z1991 u70 70),(R (R Z7282 u64 64) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2783⟩,⟨⟨(R u65 Z434 65),Z4942,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z6624,Z1407,Z1407⟩,⟨Z2201,Z7507,Z2201,Z2201⟩,(R Z2996 u90 90)⟩,⟨⟨Z724,Z5300,Z724,Z724⟩,⟨(R u26 Z1520 26),(R Z6905 u70 70),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2323 109),(R (R Z7684 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R u23 Z1044 23),(R (R Z5745 u62 62) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1772,Z7039,Z1772,Z1772⟩,(R u113 Z2603 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4846 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1292,(R Z6088 u70 70),Z1292,Z1292⟩,⟨Z2034,(R Z7415 u82 82),Z2034,Z2034⟩,Z2821⟩,⟨⟨(R u107 Z542 107),Z5018,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1426 26),Z6739,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2229 107),(R (R Z7563 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5368,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1579,(R (R Z6942 u70 70) u82 82),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7722 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3463⟩,⟨⟨Z1101,(R (R Z5772 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1837,Z7138,Z1837,Z1837⟩,Z2659,Z3813⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4867 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1318 26),(R Z6334 u82 82),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2060,(R Z7434 u82 82),Z2060,Z2060⟩,Z2853⟩,⟨⟨(R Z591 u16 16),Z5050,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1459,Z6797,Z1459,Z1459⟩,⟨(R u43 Z2246 43),Z7602,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5471 u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1605,(R Z6973 u70 70),Z1605,Z1605⟩,⟨(R Z2482 u128 128),(R (R Z7765 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3543⟩,⟨⟨Z1125,Z5798,Z1125,Z1125⟩,⟨Z1877,(R Z7198 u82 82),Z1877,Z1877⟩,Z2675,Z3881⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4886 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1383,Z6464,Z1383,Z1383⟩,⟨(R Z2098 u72 72),(R Z7458 u82 82),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5267,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1498,Z6851,Z1498,Z1498⟩,⟨(R u107 Z2278 107),Z7641,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1006,(R (R Z5703 u62 62) u126 126),Z1006,Z1006⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7002 u70 70),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3619⟩,⟨⟨(R u23 Z1156 23),(R (R Z5841 u62 62) u126 126),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 Z1930 109),(R (R Z7237 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2725 113),(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4775 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1161 23),(R (R Z5855 u62 62) u126 126),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1956,Z7246,Z1956,Z1956⟩,(R Z2756 u62 62)⟩,⟨⟨Z318,(R (R Z4895 u8 8) u72 72),Z318,Z318⟩,⟨Z1390,(R (R Z6530 u64 64) u128 128),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7467 u64 64) u82 82) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z660 109),Z5278,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1505,Z6858,Z1505,Z1505⟩,⟨(R u45 Z2308 45),(R (R Z7651 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3255⟩,⟨⟨Z1022,Z5713,Z1022,Z1022⟩,⟨Z1662,(R Z7012 u70 70),Z1662,Z1662⟩,⟨(R u113 Z2550 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4798 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1240,(R Z6036 u70 70),Z1240,Z1240⟩,⟨Z1996,(R Z7399 u82 82),Z1996,Z1996⟩,Z2795⟩,⟨⟨Z459,Z4992,Z459,Z459⟩,⟨Z1412,(R (R Z6686 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z7522,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z750,Z5307,Z750,Z750⟩,⟨(R u78 Z1548 78),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2328 109),Z7693,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3375⟩,⟨⟨(R (R Z1089 u81 81) u87 87),Z5756,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R Z1780 u97 97),(R Z7076 u82 82),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2616 113),Z3761⟩⟩,⟨⟨⟨Z139,(R (R Z4852 u8 8) u72 72),Z139,Z139⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z6174 u82 82),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2044,(R Z7421 u82 82),Z2044,Z2044⟩,(R Z2837 u87 87)⟩,⟨⟨(R u107 Z554 107),Z5026,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,(R Z6781 u82 82),Z1432,Z1432⟩,⟨(R u107 Z2235 107),Z7574,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u26 Z901 26),Z5379,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1584,(R (R (R Z6958 u64 64) u70 70) u128 128),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7733,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3489⟩,⟨⟨Z1106,(R (R Z5781 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1856,(R (R Z7169 u64 64) u128 128),Z1856,Z1856⟩,Z2664,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4873 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1323 26),Z6366,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2077,(R Z7441 u82 82),Z2077,Z2077⟩,Z2869⟩,⟨⟨(R u80 Z604 80),(R (R Z5206 u62 62) u126 126),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1464,Z6809,Z1464,Z1464⟩,⟨(R u43 Z2251 43),(R (R Z7617 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3104 u128 128)⟩,⟨⟨Z993,Z5662,Z993,Z993⟩,⟨(R Z1619 u87 87),(R Z6983 u70 70),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2506 113),Z7778,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩,⟨⟨(R (R Z1144 u70 70) u82 82),(R (R Z5812 u62 62) u126 126),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1882,(R (R Z7214 u64 64) u128 128),Z1882,Z1882⟩,Z2680,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4780 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1166 23),(R (R Z5860 u62 62) u126 126),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1970,Z7255,Z1970,Z1970⟩,Z2770⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R (R Z4899 u8 8) u62 62) u72 72) u126 126),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1394,Z6556,Z1394,Z1394⟩,⟨Z2175,(R (R (R Z7482 u64 64) u82 82) u128 128),Z2175,Z2175⟩,Z2946⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5283 u62 62) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1513,Z6875,Z1513,Z1513⟩,⟨(R u109 Z2314 109),Z7663,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1033,(R (R Z5723 u62 62) u126 126),Z1033,Z1033⟩,⟨(R Z1673 u128 128),(R (R (R Z7026 u64 64) u70 70) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2556 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),Z88,Z88⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z6054 u70 70),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2020,(R Z7406 u82 82),Z2020,Z2020⟩,(R u23 Z2802 23)⟩,⟨⟨(R u78 Z498 78),Z4999,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1417 26),(R (R Z6708 u64 64) u128 128),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2222 43),Z7536,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u80 Z758 80),Z5311,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1572,(R (R Z6935 u70 70) u82 82),Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z7699,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3433⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z5760,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u107 Z1815 107),Z7099,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2645,Z3767⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4859 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1311 26),(R Z6300 u82 82),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2049,(R Z7425 u82 82),Z2049,Z2049⟩,Z2841⟩,⟨⟨Z559,Z5036,Z559,Z559⟩,⟨Z1446,(R Z6787 u82 82),Z1446,Z1446⟩,⟨(R u107 Z2239 107),Z7583,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3080⟩,⟨⟨(R Z960 u17 17),(R (R Z5401 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1588,(R Z6962 u70 70),Z1588,Z1588⟩,⟨(R Z2457 u16 16),Z7739,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3498⟩,⟨⟨Z1110,(R (R Z5786 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1866,(R Z7190 u82 82),Z1866,Z1866⟩,Z2668,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4878 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1327 26),Z6414,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2083,(R Z7445 u82 82),Z2083,Z2083⟩,Z2876⟩,⟨⟨(R u80 Z610 80),(R (R Z5256 u62 62) u126 126),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1488,Z6830,Z1488,Z1488⟩,⟨(R u107 Z2271 107),(R (R Z7631 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z999,Z5671,Z999,Z999⟩,⟨(R Z1623 u87 87),(R Z6990 u70 70),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2512 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩,⟨⟨(R u23 Z1149 23),(R (R Z5826 u62 62) u126 126),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1887,(R (R Z7226 u64 64) u128 128),Z1887,Z1887⟩,(R u113 Z2708 113),(R (R Z4741 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4788 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R (R Z5866 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1983,(R (R Z7271 u64 64) u128 128),Z1983,Z1983⟩,Z2779⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1399,(R (R Z6598 u64 64) u128 128),Z1399,Z1399⟩,⟨Z2193,(R (R (R Z7488 u64 64) u82 82) u128 128),Z2193,Z2193⟩,(R Z2993 u126 126)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5290 u62 62) u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1517,(R Z6893 u70 70),Z1517,Z1517⟩,⟨(R u109 Z2319 109),(R (R Z7677 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨(R Z1039 u82 82),Z5739,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1756 u33 33),(R (R (R Z7035 u64 64) u70 70) u128 128),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2579 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4842 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z6066 u70 70),Z1254,Z1254⟩,⟨Z2026,(R Z7412 u82 82),Z2026,Z2026⟩,Z2816⟩,⟨⟨(R u43 Z519 43),(R (R Z5010 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,(R Z6722 u70 70),Z1423,Z1423⟩,⟨(R u107 Z2226 107),(R (R Z7551 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5358,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1576,(R (R Z6939 u70 70) u82 82),Z1576,Z1576⟩,⟨(R u109 Z2360 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3439⟩,⟨⟨Z1098,Z5767,Z1098,Z1098⟩,⟨(R u107 Z1828 107),(R (R Z7127 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2651,Z3799⟩⟩,⟨⟨⟨Z187,(R (R Z4864 u8 8) u72 72),Z187,Z187⟩,⟨(R u26 Z1315 26),(R Z6310 u82 82),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2054,(R Z7430 u82 82),Z2054,Z2054⟩,Z2847⟩,⟨⟨(R Z587 u16 16),(R (R Z5045 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1456,(R (R (R Z6792 u64 64) u82 82) u128 128),Z1456,Z1456⟩,⟨(R u43 Z2243 43),Z7598,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3093⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5417 u62 62) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u23 Z1592 23),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u80 Z2474 80),(R (R Z7758 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3521⟩,⟨⟨Z1114,Z5792,Z1114,Z1114⟩,⟨Z1874,(R Z7194 u82 82),Z1874,Z1874⟩,Z2672,Z3868⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z4882 u8 8) u72 72),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1362,Z6452,Z1362,Z1362⟩,⟨Z2092,(R (R (R Z7452 u64 64) u82 82) u128 128),Z2092,Z2092⟩,Z2885⟩,⟨⟨(R u45 Z633 45),Z5264,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1494,Z6848,Z1494,Z1494⟩,⟨(R u107 Z2275 107),Z7637,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1003,(R (R Z5696 u62 62) u126 126),Z1003,Z1003⟩,⟨(R Z1647 u64 64),(R Z6999 u70 70),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3616⟩,⟨⟨(R u23 Z1153 23),(R (R Z5835 u62 62) u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z1918 109),Z7233,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113),(R (R Z4746 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4792 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1212,(R (R Z5871 u62 62) u126 126),Z1212,Z1212⟩,⟨(R Z1992 u70 70),(R (R Z7286 u64 64) u128 128),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z440 65),Z4949,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z6628 u64 64) u128 128),Z1408,Z1408⟩,⟨Z2202,(R (R Z7511 u64 64) u128 128),Z2202,Z2202⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R Z746 u16 16),(R (R Z5301 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1521,(R Z6910 u70 70),Z1521,Z1521⟩,⟨(R u109 Z2324 109),(R (R Z7686 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩,⟨⟨(R Z1067 u17 17),Z5746,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1774,(R (R Z7052 u64 64) u128 128),Z1774,Z1774⟩,(R u113 Z2604 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,(R Z6094 u70 70),Z1293,Z1293⟩,⟨Z2035,(R Z7416 u82 82),Z2035,Z2035⟩,Z2827⟩,⟨⟨(R u107 Z545 107),(R (R Z5019 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1427 26),Z6740,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2230 107),(R (R Z7566 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5371 u62 62) u126 126),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u23 Z1580 23),(R (R Z6944 u70 70) u82 82),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7726 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464⟩,⟨⟨Z1102,Z5776,Z1102,Z1102⟩,⟨Z1847,(R (R Z7144 u64 64) u128 128),Z1847,Z1847⟩,Z2660,Z3816⟩⟩,⟨⟨⟨Z191,(R (R Z4868 u8 8) u72 72),Z191,Z191⟩,⟨(R u26 Z1319 26),(R Z6336 u82 82),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2061,(R Z7435 u82 82),Z2061,Z2061⟩,Z2856⟩,⟨⟨(R u80 Z592 80),(R (R Z5052 u62 62) u126 126),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1460 u90 90),Z6798,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2247 43),Z7603,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3100 u128 128)⟩,⟨⟨Z989,Z5484,Z989,Z989⟩,⟨Z1610,(R Z6978 u70 70),Z1610,Z1610⟩,⟨(R u49 Z2490 49),(R (R Z7767 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3559⟩,⟨⟨Z1130,Z5807,Z1130,Z1130⟩,⟨Z1878,(R Z7200 u82 82),Z1878,Z1878⟩,Z2676,Z3882⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1385,(R (R Z6492 u64 64) u128 128),Z1385,Z1385⟩,⟨(R Z2099 u72 72),(R Z7459 u82 82),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5268,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1499,Z6852,Z1499,Z1499⟩,⟨(R u45 Z2299 45),(R (R Z7642 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1008,(R (R Z5705 u62 62) u126 126),Z1008,Z1008⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7005 u70 70),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z7821,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩,⟨⟨(R u23 Z1157 23),Z5842,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 Z1931 109),Z7238,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113),(R (R Z4768 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25112 ok25112)
