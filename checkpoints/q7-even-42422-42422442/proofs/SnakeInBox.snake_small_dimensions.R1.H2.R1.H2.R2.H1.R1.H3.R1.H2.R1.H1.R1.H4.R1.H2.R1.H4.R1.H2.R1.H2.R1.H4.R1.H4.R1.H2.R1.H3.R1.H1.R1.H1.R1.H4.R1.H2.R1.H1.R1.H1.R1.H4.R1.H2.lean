import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s42695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664576213) (lf 7010564480006927826982) (lf 57349)) (node (lf 119307817394313) (lf 12080021539) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573265) (lf 936836692550746120) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 40134926082057) (lf 16980385985) (lf 40134926082057) (lf 40134926082057)) (node (lf 88253503491431971867082756) (lf 6715389541134645952528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362559533) (lf 9298059835337991585850) (lf 4362559533) (lf 4362559533)) (node (lf 5973286937) (lf 6125057699778824273932) (lf 5973286937) (lf 5973286937))) (node (node (lf 1140973579) (lf 3162419) (lf 1140973579) (lf 1140973579)) (node (lf 1044928033423917192) (lf 7084369463003828371480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681115943859833552900) (lf 950340894631034892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 87970862792724) (lf 942187) (lf 942187))) (node (node (lf 3422740499) (lf 3309923) (lf 3422740499) (lf 3422740499)) (node (lf 7449403407) (lf 94569274638376) (lf 7449403407) (lf 7449403407)) (node (lf 59928820162629) (lf 1044951123167608870) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 936846589766008882) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1597579) (lf 16577880247) (lf 9003074050948594499626) (lf 1597579)) (node (lf 12550627475) (lf 12482797626) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841255) (lf 7822284277342989189172) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981))) (node (node (lf 110512261111941) (lf 3211529) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526040113556504708) (lf 7084387473004291375120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1024045) (lf 7600977398250670227520) (lf 1024045) (lf 1024045)) (node (lf 1007643) (lf 8560054939110678544396) (lf 1007643) (lf 1007643))) (node (node (lf 711647915559436422) (lf 3162431) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 59926672416811) (lf 112160387203096) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302181895) (lf 950349690858405902) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 7010564470111323176980) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840614172431630340) (lf 3408249) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318390276241) (lf 7084387486198430908456) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724033677) (lf 950373882396278832) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 1098982773421408318) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 10000343173) (lf 8255266875) (lf 882809985133166648) (lf 10000343173)) (node (lf 87421577519247) (lf 13826023502) (lf 87421577519247) (lf 87421577519247)) (node (lf 31339772715033) (lf 7084387493895012302902) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 1044909887320424456) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 9597722763) (lf 3473689) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174565) (lf 116557896908816) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372703) (lf 9298167929425630068808) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 8707718963693170966540) (lf 8389402717) (lf 8389402717))) (node (node (lf 44533509398537) (lf 3457353) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318390292621) (lf 9297915704756752678942) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 950363984912433172) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1044925284241702948) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080579607) (lf 878307490117713936) (lf 2080579607) (lf 2080579607)) (node (lf 100617462112403) (lf 9298077839840896450600) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 130856044576824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 8560036937906308562980) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 9597689991) (lf 16980599021) (lf 9597689991) (lf 9597689991)) (node (lf 123708011454617) (lf 9297843639466133225488) (lf 123708011454617) (lf 123708011454617)) (node (lf 8254873651) (lf 9298077847537477845046) (lf 8254873651) (lf 8254873651)) (node (lf 1728711) (lf 6493920523659648335884) (lf 1728711) (lf 1728711))) (node (node (lf 5167751181) (lf 3227941) (lf 5167751181) (lf 5167751181)) (node (lf 57728186064937) (lf 7600815246673852039192) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575585) (lf 14160748600) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 936836692953399310) (lf 778319) (lf 778319))) (node (node (lf 97316510998665) (lf 3359063) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288686607) (lf 8264979101420431556638) (lf 3288686607) (lf 3288686607)) (node (lf 8560262138234951729288) (lf 116012436684880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 855777398426681386) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 878301994170105896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638579237) (lf 7527091331768779194412) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523156041) (lf 6124949611188743929864) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 855774093315080228) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664461493) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 1008906383028650038) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134152566751380) (lf 7600878312461798129716) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085524113) (lf 6125057697579801018376) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 79791760605869319544422404) (lf 3195139) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88255274414894044026257412) (lf 8264916043329066860560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 483381) (lf 9298086856935755857978) (lf 483381) (lf 483381)) (node (lf 14564368537) (lf 7010501415318493364236) (lf 14564368537) (lf 14564368537))) (node (node (lf 43432789811215) (lf 3326259) (lf 43432789811215) (lf 43432789811215)) (node (lf 90068884532266470469812234) (lf 9297978751853001097240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 950352989259120652) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1062937482922655764) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 7379508369780556333096) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 950357389318963242) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 104464342564920) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1089541) (lf 7986913337) (lf 1071953475719856176) (lf 1089541)) (node (lf 172045) (lf 900827140743299136) (lf 172045) (lf 172045)) (node (lf 135802505322663) (lf 7527172400960118521908) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 7674611221371986198536) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110512261243017) (lf 3326217) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811120682653817520134) (lf 9297996761853464100880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 9298077853035035983936) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 792710503989641228) (lf 2056413) (lf 2056413))) (node (node (lf 927828394321764486) (lf 3440961) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7315234859) (lf 8265096191712208519192) (lf 7315234859) (lf 7315234859)) (node (lf 15503843527) (lf 116008006647822) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 1044916484390191124) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (node (lf 105564995944616) (lf 102265856147496) (lf 105564995944616) (lf 105564995944616)) (node (lf 130306960629957) (lf 1098994319367241776) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1098986071956291652) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 11074117765) (lf 16980598971) (lf 1098982770468175928) (lf 11074117765)) (node (lf 855771900802187414) (lf 14228676692) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 31339638497305) (lf 102266795671606) (lf 31339638497305) (lf 31339638497305)) (node (lf 729159) (lf 8707718961494147710984) (lf 729159) (lf 729159))) (node (node (lf 10403045515) (lf 3391773) (lf 10403045515) (lf 10403045515)) (node (lf 26940786663433) (lf 6198817661073102192664) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819325111) (lf 123158993305676) (lf 12819325111) (lf 12819325111)) (node (lf 761941) (lf 8707908114877520871436) (lf 761941) (lf 761941))) (node (node (lf 10035389090457605750792) (lf 3359055) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130303739125901) (lf 6715425577628246376478) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877768) (lf 1062965520469164052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 765703206855852070) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080563207) (lf 878294296514854936) (lf 2080563207) (lf 2080563207)) (node (lf 133602810945683) (lf 116559507521576) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405666967751) (lf 1044951125180874820) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930598572) (lf 7010528450110397169700) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 10134610055) (lf 16980484317) (lf 10134610055) (lf 10134610055)) (node (lf 1008911880453079192) (lf 7084261372214724771856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911276699) (lf 9298113876334496874550) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630359) (lf 747685508469276684) (lf 1630359) (lf 1630359))) (node (node (lf 112711552835723) (lf 3162407) (lf 112711552835723) (lf 112711552835723)) (node (lf 92919941079177) (lf 9297915701458217795608) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 950350789967396872) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 7674584203072756809742) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559501) (lf 3391835) (lf 114910844559501) (lf 114910844559501)) (node (lf 7449485351) (lf 7822284265248361283614) (lf 7449485351) (lf 7449485351)) (node (lf 5302231115) (lf 134154579869812) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 1062942981286101034) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330428896601853558792) (lf 13087604776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852171315) (lf 7084387488397454164012) (lf 7852171315) (lf 7852171315)) (node (lf 44535523123217) (lf 7674476113383164837896) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 8560145024297365651492) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1335429) (lf 1135041812513980596) (lf 7674638261661448142890) (lf 1335429)) (node (lf 253979) (lf 12214362166) (lf 253979) (lf 253979)) (node (lf 34638441930803) (lf 9297978767246163886132) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322158224) (lf 7010501413119470108680) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517145063557) (lf 7084360451406527102992) (lf 99517145063557) (lf 99517145063557)) (node (lf 1024059) (lf 123157785346106) (lf 1024059) (lf 1024059)) (node (lf 1008925627771322520) (lf 6494001588452941152268) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 5301854223) (lf 3211577) (lf 5301854223) (lf 5301854223)) (node (lf 837764100167843978) (lf 7379562404179991855128) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377182341) (lf 950367282910494732) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 7010501419716539875348) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 3288670225) (lf 6863008542915004121128) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114897932) (lf 950373881993625642) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 129753110380600) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 4630585349) (lf 1693418338862825560) (lf 8707746005082144538672) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 1008911880586788928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1107986125593821334) (lf 9298077846437966217268) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007239381) (lf 7674638242969750470664) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 7379454317793297612932) (lf 3408145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127005875298439) (lf 8265006115321614434320) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341815) (lf 116561118134336) (lf 4228341815) (lf 4228341815)) (node (lf 1728667) (lf 8560081960708442816524) (lf 1728667) (lf 1728667))) (node (node (lf 26939175854093) (lf 3547567) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702989) (lf 9298167903037351002136) (lf 3288702989) (lf 3288702989)) (node (lf 1646665) (lf 1098994317085540366) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 747687708834709540) (lf 7315693637) (lf 7315693637))) (node (node (lf 810731505810817156) (lf 3391869) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864788446778294416) (lf 7822284270745919422504) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8117504253868195217548) (lf 1044951123972915250) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 1062977066146562152) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 13221798021) (lf 16846315707) (lf 13221798021) (lf 13221798021)) (node (lf 88521357598865) (lf 1135030264486920288) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362543129) (lf 7822284278442500816950) (lf 4362543129) (lf 4362543129)) (node (lf 974919) (lf 8781587002582412951560) (lf 974919) (lf 974919))) (node (node (lf 13624500363) (lf 3359007) (lf 13624500363) (lf 13624500363)) (node (lf 57727112241161) (lf 6862900447727854010392) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 138552290541646) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 6272559595874242691086) (lf 15101305045) (lf 15101305045))) (node (node (lf 97316511015053) (lf 3539279) (lf 97316511015053) (lf 97316511015053)) (node (lf 130303739076749) (lf 98966650126366) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 116009618112550) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 882796797167697958) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 133603213598867) (lf 138549740404776) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532717199) (lf 1062977069569114216) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413527748780) (lf 792723698129174564) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 13356032135) (lf 2056383) (lf 13356032135) (lf 13356032135)) (node (lf 319523) (lf 6715371526736136437776) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 7379562422871689527354) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 87970325921804) (lf 6510288981) (lf 6510288981))) (node (node (lf 112711552835717) (lf 3162411) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447402121) (lf 94568200896536) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 116007603994632) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 7231916388498450808846) (lf 15101304993) (lf 15101304993))) (node (node (lf 114910844690577) (lf 3408225) (lf 114910844690577) (lf 114910844690577)) (node (lf 4228210727) (lf 109961766567966) (lf 4228210727) (lf 4228210727)) (node (lf 15772262603) (lf 1062965521542905892) (lf 15772262603) (lf 15772262603)) (node (lf 7047258153) (lf 855780696961564720) (lf 7047258153) (lf 7047258153))) (node (node (lf 10330573028832560988168) (lf 918841537910636588) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7852204085) (lf 7379562415175108132908) (lf 7852204085) (lf 7852204085)) (node (lf 53331750395921) (lf 7674485120582419595272) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 8781695104366632828964) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335431) (lf 1135041811574325428) (lf 1044928579018096682) (lf 1335431)) (node (lf 3959676955) (lf 878307492936286266) (lf 3959676955) (lf 3959676955)) (node (lf 34638307680295) (lf 9297996781644673400884) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 6494001586253917896712) (lf 1745107) (lf 1745107))) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 7084369458605781860368) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1024065) (lf 7600959383852160712768) (lf 1024065) (lf 1024065)) (node (lf 1007699) (lf 6494019602851450667020) (lf 1007699) (lf 1007699))) (node (node (lf 113809185431687) (lf 3178813) (lf 113809185431687) (lf 113809185431687)) (node (lf 1053944578863022218) (lf 8265006119719660945432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670170696942895236) (lf 1071972719187050508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 792714902036152340) (lf 1990891) (lf 1990891))) (node (node (lf 5704458261) (lf 3228021) (lf 5704458261) (lf 5704458261)) (node (lf 35737416605713) (lf 7600878305864728363048) (lf 35737416605713) (lf 35737416605713)) (node (lf 112713566560397) (lf 1098994318964588586) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 936853186835775550) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 2483200005) (lf 1693417238545760312) (lf 9003056039848619868208) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 12885450816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825655861) (lf 116560312827956) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 801715504221143048) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1006739467) (lf 3178773) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 109960827043856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11732417495893935570974) (lf 138551351017536) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1126020867216195738) (lf 855760899175546892) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 44533509398543) (lf 3293509) (lf 44533509398543) (lf 44533509398543)) (node (lf 7315234853) (lf 7527028273677414498334) (lf 7315234853) (lf 7315234853)) (node (lf 57729259986953) (lf 950352989795991572) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 90170691354660) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087049461892) (lf 878294295977984016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92487031319406406334308386) (lf 8265042157312772997160) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898083468) (lf 116011630624824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 1099008062188847212) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 2617319431) (lf 8389615725) (lf 2617319431) (lf 2617319431)) (node (lf 123705863954577) (lf 6198790635077291409424) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228341811) (lf 8265042165009354391606) (lf 4228341811) (lf 4228341811)) (node (lf 1777875) (lf 6493893502061884063756) (lf 1777875) (lf 1777875))) (node (node (lf 1140957189) (lf 3490079) (lf 1140957189) (lf 1140957189)) (node (lf 31338833158153) (lf 6641584554839210524696) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362543153) (lf 138553498501216) (lf 4362543153) (lf 4362543153)) (node (lf 16980353237) (lf 765699907113009166) (lf 16980353237) (lf 16980353237))) (node (node (lf 114908697059465) (lf 3424597) (lf 114908697059465) (lf 114908697059465)) (node (lf 1062944631225090188) (lf 8264961087021922041886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 10738098232) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1071947981517602854) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 8929061900174174208146) (lf 7822230229749414133804) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071971074416656526) (lf 1099009165123027054) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040943823) (lf 9002803831672416895012) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 13745036271621) (lf 137455464202430) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368227) (lf 7527028265980833103888) (lf 1368227) (lf 1368227)) (node (lf 1126004372998078618) (lf 8265006138411358617658) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288969) (lf 1044923083876270092) (lf 6510288969) (lf 6510288969))) (node (node (lf 918828891648401546) (lf 3457327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 128104984289417) (lf 8264952076524132401176) (lf 128104984289417) (lf 128104984289417)) (node (lf 55531042086981) (lf 936823495659749384) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 738678309751390228) (lf 843877) (lf 843877))) (node (node (lf 7674638256168252850312) (lf 3514795) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7449600043) (lf 123155906297886) (lf 7449600043) (lf 7449600043)) (node (lf 8634004080183119200394) (lf 950357389050527782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 1062946279820984368) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520954929289) (lf 878307492533633076) (lf 88520954929289) (lf 88520954929289)) (node (lf 7852171301) (lf 109962706092076) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573325) (lf 765699906710355976) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852564565) (lf 792724797640802342) (lf 7852564565) (lf 7852564565)))))) (node (node (node (node (node (lf 90117) (lf 139104664576181) (lf 855775192826708006) (lf 90117)) (node (lf 720660063086346376) (lf 12080930868) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134702322458773) (lf 6863008549512073887796) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1044923083607834632) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 79790579942186610048679940) (lf 16913268928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608610) (lf 6862963493724590800912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 532539) (lf 112162668904506) (lf 532539) (lf 532539)) (node (lf 729113) (lf 6272631652368769122316) (lf 729113) (lf 729113))) (node (node (lf 43431850270731) (lf 3195187) (lf 43431850270731) (lf 43431850270731)) (node (lf 1044931881915957384) (lf 7822239225953552613400) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 117111747322053) (lf 116009215295500) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 855771900063236116) (lf 942147) (lf 942147))) (node (node (lf 3422773267) (lf 3178857) (lf 3422773267) (lf 3422773267)) (node (lf 7449600015) (lf 6715425583125804515368) (lf 7449600015) (lf 7449600015)) (node (lf 44535388872717) (lf 1062965521677123622) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541313192) (lf 1062947379332612146) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 1335443) (lf 2023655) (lf 855780690384846896) (lf 1335443)) (node (lf 12550627467) (lf 13087752250) (lf 12550627467) (lf 12550627467)) (node (lf 100617327796375) (lf 8265006135112823734324) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 8560036922513145774088) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 92919001391241) (lf 3227913) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368103) (lf 7527109330774125920272) (lf 1368103) (lf 1368103)) (node (lf 11658900736126495391788) (lf 7822338327135587500096) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 104576584825608356753915930) (lf 8707628891700623392780) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7600770206283894702214) (lf 3350935) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3020251173) (lf 9298077831044803428376) (lf 3020251173) (lf 3020251173)) (node (lf 13893181639) (lf 950352989393338382) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 855765297222058004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190675) (lf 3424633) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 7379535391378320605224) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306960662733) (lf 1044951123838697520) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 936856485370658884) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 11074084997) (lf 2072827) (lf 936853181466918968) (lf 11074084997)) (node (lf 105014032031887) (lf 1008922875703066708) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825655849) (lf 7527109351664846848054) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 1062924286098341896) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 10403029131) (lf 3490073) (lf 10403029131) (lf 10403029131)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 8707745985290935238668) (lf 794717) (lf 794717))) (node (node (lf 10035244958226898321416) (lf 3375437) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 130304007577771) (lf 6715389548831227346974) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877828) (lf 950367283447365652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1062939682751217700) (lf 16443613413) (lf 16443613413))) (node (node (lf 1677910023) (lf 13087408144) (lf 1677910023) (lf 1677910023)) (node (lf 133602945179827) (lf 8265069178910537269288) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 134154579509304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 8707610890496253411364) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 10134560903) (lf 139105067245805) (lf 10134560903) (lf 10134560903)) (node (lf 123708011454609) (lf 6198817656675055681552) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638576115755) (lf 113261912113206) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 666609714423037964) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128457) (lf 7822176175558769311768) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953460897) (lf 950336496316022792) (lf 12953460897) (lf 12953460897)) (node (lf 778271) (lf 1062937482520002574) (lf 778271) (lf 778271))) (node (node (lf 114908697043081) (lf 3408215) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449485355) (lf 102265185058846) (lf 7449485355) (lf 7449485355)) (node (lf 8560262142083443769480) (lf 127557510103144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 882798996190953514) (lf 16040911015) (lf 16040911015))) (node (node (lf 1253401) (lf 900827139132686376) (lf 1253401) (lf 1253401)) (node (lf 64325255864371) (lf 7600878308063751618604) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412365) (lf 6272523563778688778248) (lf 53331750412365) (lf 53331750412365)) (node (lf 8255332403) (lf 1044925280483213348) (lf 8255332403) (lf 8255332403))))) (node (node (node (node (lf 1106053) (lf 139104664330421) (lf 8707908129171172032550) (lf 1106053)) (node (lf 972865490711134344) (lf 1008913531129298998) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1098977826827436180) (lf 7822239241346715402292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322191048) (lf 6272631650169745866760) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517413531813) (lf 94567664025616) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389091381) (lf 8265096210403906191418) (lf 8389091381) (lf 8389091381)) (node (lf 15101272265) (lf 8560027917512914272268) (lf 15101272265) (lf 15101272265))) (node (node (lf 5301739535) (lf 3359031) (lf 5301739535) (lf 5301739535)) (node (lf 102815948431499) (lf 7084387477402337886232) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 950356287794053132) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1098966279941685268) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3195245) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 8264952085320225423400) (lf 4362477613) (lf 4362477613)) (node (lf 100344237589254090412032012) (lf 116009885696042) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255283307) (lf 107762877497400) (lf 8255283307) (lf 8255283307)))) (node (node (node (lf 872488965) (lf 7986815033) (lf 1098975073886732336) (lf 872488965)) (node (lf 761869) (lf 918841539252813888) (lf 761869) (lf 761869)) (node (lf 855784546461073558) (lf 7600959377255090946100) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632900) (lf 8560054936911655288840) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 6198790635083801870468) (lf 3244301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707719) (lf 7379562399781945344016) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592311) (lf 8265069192104676802624) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 7010555458514021908492) (lf 1810587) (lf 1810587))) (node (node (lf 927828394254614662) (lf 3473729) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 59926403964941) (lf 116558433779736) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 950367283044712462) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 1062930883168108564) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235077) (lf 3539321) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318323159184) (lf 9297996775047603634216) (lf 97318323159184) (lf 97318323159184)) (node (lf 130305886822541) (lf 116010422566962) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1044949473497514064) (lf 1941613) (lf 1941613)))) (node (node (node (lf 13221601413) (lf 2056435) (lf 1044949469739221048) (lf 13221601413)) (node (lf 855771900802187406) (lf 1135023667417153620) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 3825639465) (lf 9297996782744185028662) (lf 3825639465) (lf 3825639465)) (node (lf 974937) (lf 7674728314962298044424) (lf 974937) (lf 974937))) (node (node (lf 11476787339) (lf 3440925) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128487) (lf 6346391613663047041048) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819325087) (lf 138552156323916) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 8781713105571002810380) (lf 8389369933) (lf 8389369933))) (node (node (lf 10035389090457605734408) (lf 3408207) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318390243469) (lf 6862999530218191224862) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 1071972719723921428) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 792724804620124198) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691241495) (lf 878301993096364056) (lf 3691241495) (lf 3691241495)) (node (lf 102816619585683) (lf 9298113868637915480104) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967695) (lf 1062965523690389572) (lf 131405666967695) (lf 131405666967695)) (node (lf 1067481769849749676) (lf 7674611236765148987428) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11208351879) (lf 1139548161054703836) (lf 11208351879) (lf 11208351879)) (node (lf 1008911880453079184) (lf 8264852992934283558928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 138001528610995) (lf 123157516910646) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023575) (lf 765699906978791436) (lf 2023575) (lf 2023575))) (node (node (lf 95117487743109) (lf 3211559) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447402149) (lf 6641602569237720039448) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 950352988990685192) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 8560027918612425900046) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 97317584773257) (lf 3440987) (lf 97317584773257) (lf 97317584773257)) (node (lf 4228259855) (lf 8265006123018195828766) (lf 4228259855) (lf 4228259855)) (node (lf 7181279307) (lf 950352990869733412) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 1071950180540858410) (lf 1908841) (lf 1908841))) (node (node (lf 10330573011789929414664) (lf 1135014319756378152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64324987412501) (lf 7822257251347178405932) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 8559919828922833928200) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 8707718976887310499876) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597573) (lf 1135041812513849524) (lf 8560081977201117233194) (lf 1597573)) (node (lf 221203) (lf 13087719478) (lf 221203) (lf 221203)) (node (lf 31339772796967) (lf 7084387492795500675124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229187940496) (lf 7674584199774221926408) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 110511187370119) (lf 3293443) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229469349) (lf 8264952072126085890064) (lf 125906229469349) (lf 125906229469349)) (node (lf 532533) (lf 9298167921729048674362) (lf 532533) (lf 532533)) (node (lf 761931) (lf 6567788564747913576460) (lf 761931) (lf 761931))) (node (node (lf 87420906365067) (lf 3227961) (lf 87420906365067) (lf 87420906365067)) (node (lf 1053944578930204834) (lf 7527136356769936703512) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670172896167502018) (lf 950373879980359692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 9002749779680795328532) (lf 1990887) (lf 1990887))) (node (node (lf 1677893651) (lf 3342701) (lf 1677893651) (lf 1677893651)) (node (lf 4362477585) (lf 7084369471799921393704) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323595) (lf 1044951123436044330) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255266859) (lf 130852622024760) (lf 8255266859) (lf 8255266859)))) (node (node (node (lf 1409392645) (lf 1693418338862825528) (lf 8560226095687728234544) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 1008913531800387648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1107989974220062870) (lf 7822347327737772490804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510599237781) (lf 8560081958509419560968) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 7379454317793767399558) (lf 3440913) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 819747502366670982) (lf 105562780467216) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576148511) (lf 9298113881832055013440) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 8707655913298387664908) (lf 2056395) (lf 2056395))) (node (node (lf 44531361898509) (lf 3178821) (lf 44531361898509) (lf 44531361898509)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (node (lf 57729259987013) (lf 116009215361044) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 765702107344224292) (lf 7315693605) (lf 7315693605))) (node (node (lf 954846693886673028) (lf 3416479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1062965522482430002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845393964) (lf 1071984265401319528) (lf 13429788191944845393964) (lf 13429788191944845393964)))) (node (node (node (lf 7231862348606289805445) (lf 16846250171) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677910169) (lf 16912769148) (lf 106113677910169) (lf 106113677910169)) (node (lf 3825541145) (lf 8265006136212335362102) (lf 3825541145) (lf 3825541145)) (node (lf 581655) (lf 9002947931467330224136) (lf 581655) (lf 581655))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339370061861) (lf 8264852997332330070040) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592313) (lf 123159530176596) (lf 4362592313) (lf 4362592313)) (node (lf 15101305037) (lf 6493920524759159963662) (lf 15101305037) (lf 15101305037))) (node (node (lf 114908697059469) (lf 3244369) (lf 114908697059469) (lf 114908697059469)) (node (lf 792728653582860428) (lf 9297969747952281223198) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455598217) (lf 116009886548010) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 936839992696242214) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268893319) (lf 878300893987373086) (lf 10268893319) (lf 10268893319)) (node (lf 6863008549520194945170) (lf 6715425585324827770924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532684431) (lf 1099005866588143720) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 7674638258362913259556) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7305658333200028598407) (lf 2023663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 352291) (lf 6862945479326081286160) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 7527136375461634375738) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 855771899526365196) (lf 5973385289) (lf 5973385289))) (node (node (lf 774698310208405636) (lf 3244331) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318121808009) (lf 6715425574329711493144) (lf 97318121808009) (lf 97318121808009)) (node (lf 55530505183301) (lf 950367282642059272) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272225) (lf 7674638246268285353998) (lf 15101272225) (lf 15101272225))) (node (node (lf 6493974569610265067656) (lf 3440993) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 2886000655) (lf 8265096195010743402526) (lf 2886000655) (lf 2886000655)) (node (lf 13758980235) (lf 1071972720797663268) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 882802294725836848) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330573028832560971784) (lf 819754099167117364) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638464533) (lf 7822284272944942678060) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 7674512142180183867400) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679253) (lf 9003056033251550101540) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1597575) (lf 2023543) (lf 1062942977796014122) (lf 1597575)) (node (lf 10671579283) (lf 1008913531397734458) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 7379562419573154644020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 6567788562548890320904) (lf 1728707) (lf 1728707))) (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412526040113757855906) (lf 8264961079325340647440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 434221) (lf 7822320312737077985344) (lf 434221) (lf 434221)) (node (lf 679963) (lf 765688906225369100) (lf 679963) (lf 679963))) (node (node (lf 113810124972175) (lf 3244349) (lf 113810124972175) (lf 113810124972175)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1098994316951322636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 8560081965106489327636) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 3277173) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416572945) (lf 8264961092519480180776) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886871693) (lf 950357389721616432) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 1044939577892864062) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4630683653) (lf 2056315) (lf 8781713125362212110384) (lf 4630683653)) (node (lf 88521357615247) (lf 13087801408) (lf 88521357615247) (lf 88521357615247)) (node (lf 35737953558569) (lf 123157382692916) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206549) (lf 7674647250169005228040) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 2885787659) (lf 3375385) (lf 2885787659) (lf 2885787659)) (node (lf 1035927981061849222) (lf 9298059812248247402512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691405495) (lf 112163608428616) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 1044912086343680012) (lf 1810525) (lf 1810525))) (node (node (lf 26939175837705) (lf 3342661) (lf 26939175837705) (lf 26939175837705)) (node (lf 59926403915789) (lf 7600815249972386922526) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 950356288330924052) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 855774099891798052) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087250813060) (lf 878300893047848976) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 92487031301390908245950482) (lf 109962437656616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 116012436029496) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 6272640672762163413028) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 1543626759) (lf 8389566573) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454623) (lf 6715299469142098378768) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341803) (lf 109963377180726) (lf 4228341803) (lf 4228341803)) (node (lf 1777863) (lf 7674485122781442850828) (lf 1777863) (lf 1777863))) (node (node (lf 3020038157) (lf 3522847) (lf 3020038157) (lf 3020038157)) (node (lf 57728185999397) (lf 6715371531134182948888) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047669808) (lf 116007872749580) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 792721504877281294) (lf 16980353229) (lf 16980353229))) (node (node (lf 97317584773263) (lf 3473749) (lf 97317584773263) (lf 97317584773263)) (node (lf 1062946280693858444) (lf 100066161770526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262142083443769540) (lf 14161281080) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 792727003643379754) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671546503) (lf 1134996726899245086) (lf 10671546503) (lf 10671546503)) (node (lf 8929061901273685835922) (lf 98967589650476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416623758) (lf 5239505895649074839560) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 801730897383931940) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 22541666230281) (lf 2072801) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400995) (lf 8264898028930557345808) (lf 1400995) (lf 1400995)) (node (lf 1126004372998013082) (lf 105565599039546) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794713) (lf 1062937482385784844) (lf 794713) (lf 794713))) (node (node (lf 918828891447050372) (lf 3178801) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 792726454291169416) (lf 98966247473176) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 46734412128261) (lf 1062965519663857672) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 747685509006147604) (lf 876645) (lf 876645))) (node (node (lf 7674638256168252833928) (lf 3539297) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449436175) (lf 9298167906335885885470) (lf 7449436175) (lf 7449436175)) (node (lf 1679437) (lf 116009617260582) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1071953479075741744) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 88520954912905) (lf 918841538447507508) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852171285) (lf 112161729380396) (lf 7852171285) (lf 7852171285)) (node (lf 114912858316945) (lf 792721504474628104) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852433461) (lf 7010555472807673069606) (lf 7852433461) (lf 7852433461)))))) (node (node (node (node (node (lf 155655) (lf 134706483601589) (lf 936839987327336486) (lf 155655)) (node (lf 7969714099905612644488) (lf 13087703092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517749035156) (lf 7084369478396991160372) (lf 99517749035156) (lf 99517749035156)) (node (lf 114912724066449) (lf 1062937482117349384) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 7084324422609508073488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140539) (lf 9298077849736501100602) (lf 8389140539) (lf 8389140539)) (node (lf 15101272277) (lf 6493992581253686394892) (lf 15101272277) (lf 15101272277))) (node (node (lf 1140973575) (lf 3227955) (lf 1140973575) (lf 1140973575)) (node (lf 1044931881915941000) (lf 8264961083723387158552) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 125907840344261) (lf 950349690724188172) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 936836693356052500) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 11142328842870677880846) (lf 6862999535715749363752) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 59928820162573) (lf 1098994318696153126) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108407095464) (lf 1071954578587369522) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 1597587) (lf 2023607) (lf 1044931877552980016) (lf 1597587)) (node (lf 837756402512576650) (lf 1135009371618508858) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 135801968418983) (lf 105565196386356) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045637) (lf 6494019600652427411464) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 110511187435657) (lf 3260681) (lf 110511187435657) (lf 110511187435657)) (node (lf 3691323431) (lf 8264979093723850162192) (lf 3691323431) (lf 3691323431)) (node (lf 1564735) (lf 8265060184905422045248) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 9002776796880513089548) (lf 1810643) (lf 1810643))) (node (node (lf 927820697673220230) (lf 3375425) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 59926403964965) (lf 8265069170114444247064) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 950356287928270862) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 882786895388934164) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751733905) (lf 7822257249148155150376) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510062301325) (lf 1062965522348212272) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 1044942876427747396) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 13221568645) (lf 16980599027) (lf 1044939574134423608) (lf 13221568645)) (node (lf 105014031999119) (lf 1008922877850550356) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825655833) (lf 7822257256844736544822) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 7674701293364533772296) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 11476770955) (lf 3522841) (lf 11476770955) (lf 11476770955)) (node (lf 57727112241189) (lf 9298167898639304491024) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575583) (lf 113263388508236) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 8707800028486463782924) (lf 6241820749) (lf 6241820749))) (node (node (lf 10035389073414974177288) (lf 3391821) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 95119232770189) (lf 6862963501421172195358) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135164195684672269221896) (lf 950373880517230612) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1071946882005975076) (lf 15906676933) (lf 15906676933))) (node (node (lf 3691192343) (lf 1134996725959720976) (lf 3691192343) (lf 3691192343)) (node (lf 102816485367955) (lf 113260972589096) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929432590) (lf 950367286265937982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 6494019616045590200356) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 11208302727) (lf 16980549869) (lf 11208302727) (lf 11208302727)) (node (lf 864779649745617040) (lf 6641539514444890226704) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 67624193450035) (lf 8265096208204882935862) (lf 67624193450035) (lf 67624193450035)) (node (lf 1728663) (lf 8707529812508821061644) (lf 1728663) (lf 1728663))) (node (node (lf 95117487743115) (lf 3309861) (lf 95117487743115) (lf 95117487743115)) (node (lf 57728185999369) (lf 8264898033328603856920) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115624206496) (lf 950340894362599432) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 1071944681774759950) (lf 1843297) (lf 1843297))) (node (node (lf 97317584773261) (lf 3424599) (lf 97317584773261) (lf 97317584773261)) (node (lf 4228259879) (lf 9297996769550045495326) (lf 4228259879) (lf 4228259879)) (node (lf 8560262142083443753096) (lf 129756533358700) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 936842191719497770) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301641) (lf 954870334661230632) (lf 31337759301641) (lf 31337759301641)) (node (lf 3557187621) (lf 8264961094718503436332) (lf 3557187621) (lf 3557187621)) (node (lf 44535523155985) (lf 6493884492663606050824) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 1062939679261130788) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1138821) (lf 134705544077493) (lf 792726996664057898) (lf 1138821)) (node (lf 972865490711117960) (lf 12214255651) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 134152566636692) (lf 8264961099116549947444) (lf 134152566636692) (lf 134152566636692)) (node (lf 941365585509941392) (lf 6493992579054663139336) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 92918464454791) (lf 3227907) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119098552453) (lf 6715425569931664982032) (lf 95119098552453) (lf 95119098552453)) (node (lf 483373) (lf 116560715481146) (lf 483373) (lf 483373)) (node (lf 15101272217) (lf 8707601870102859120652) (lf 15101272217) (lf 15101272217))) (node (node (lf 2080497675) (lf 3424567) (lf 2080497675) (lf 2080497675)) (node (lf 129205167038635) (lf 8264979098121896673304) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377247941) (lf 950357387305697292) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 6567779561946705330196) (lf 1876163) (lf 1876163))) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (node (lf 3288702993) (lf 98967321215016) (lf 3288702993) (lf 3288702993)) (node (lf 100344827885064449117683724) (lf 950363986388828202) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742795) (lf 114359947362360) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 1409359877) (lf 7852597305) (lf 7231979457584931782704) (lf 1409359877)) (node (lf 1279072873453092876) (lf 954868685058244672) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1107989974220161190) (lf 109963242962996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762089264516544363790356) (lf 8707628889501600137224) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 7379382255801213173892) (lf 3293453) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 7527136352371890192400) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211743) (lf 113262583201856) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 7231916387398939181068) (lf 1728715) (lf 1728715))) (node (node (lf 1187857) (lf 3506497) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 9298113859841822457880) (lf 3288703013) (lf 3288703013)) (node (lf 15503777927) (lf 950373880114577422) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 1098959680723943444) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995944592) (lf 7379562412976084877352) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306960629901) (lf 950367285460631602) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 1062963872007028816) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 11074183301) (lf 2056427) (lf 1062977062656868408) (lf 11074183301)) (node (lf 855771900802154638) (lf 15033720928) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 3825639449) (lf 7379562420672666271798) (lf 3825639449) (lf 3825639449)) (node (lf 729111) (lf 8560226073697495678984) (lf 729111) (lf 729111))) (node (node (lf 13624270987) (lf 3473693) (lf 13624270987) (lf 13624270987)) (node (lf 31338833174537) (lf 6641539518842936737816) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292319) (lf 116562057658446) (lf 12819292319) (lf 12819292319)) (node (lf 761933) (lf 9003074034455920082956) (lf 761933) (lf 761933))) (node (node (lf 79724190736521) (lf 3440975) (lf 79724190736521) (lf 79724190736521)) (node (lf 130304007577765) (lf 7822230222052832739358) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 1098994317488193556) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 91270202982438) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691175943) (lf 1008913529116033048) (lf 3691175943) (lf 3691175943)) (node (lf 133603213631667) (lf 123156577386536) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717255) (lf 1098994320709419076) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930401964) (lf 8560054952304818077732) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 13355835527) (lf 2056439) (lf 13355835527) (lf 13355835527)) (node (lf 1008911880453030032) (lf 86871082516496) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911211163) (lf 9298167919530025418806) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004269683425430) (lf 792721504743063564) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 112709673787525) (lf 3227943) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121824393) (lf 6715389545532692463640) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 950356287525617672) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 7231889366900686536718) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 114909770817673) (lf 3318163) (lf 114909770817673) (lf 114909770817673)) (node (lf 7449600049) (lf 105563719991326) (lf 7449600049) (lf 7449600049)) (node (lf 5302214667) (lf 950356289404665892) (lf 5302214667) (lf 5302214667)) (node (lf 7047274569) (lf 1098971778305130538) (lf 7047274569) (lf 7047274569))) (node (node (lf 10330573028832560988180) (lf 837764099630121004) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639461) (lf 8264979109117012951084) (lf 3825639461) (lf 3825639461)) (node (lf 53331750395977) (lf 720654014831771656) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 8707800041680603316260) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1138823) (lf 1103514964915290292) (lf 8707655929791062081578) (lf 1138823)) (node (lf 221195) (lf 1135014320695902262) (lf 221195) (lf 221195)) (node (lf 65424767508531) (lf 8264979113515059462196) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 8560027915313891016712) (lf 1728595) (lf 1728595))) (node (node (lf 110512261111943) (lf 3326211) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517413499013) (lf 98965710602256) (lf 99517413499013) (lf 99517413499013)) (node (lf 532525) (lf 138550948364346) (lf 532525) (lf 532525)) (node (lf 761883) (lf 747674507715854348) (lf 761883) (lf 761883))) (node (node (lf 113809185431691) (lf 3277113) (lf 113809185431691) (lf 113809185431691)) (node (lf 1053936882281627786) (lf 7600923333064909127704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7822338331541218279556) (lf 1044951121422778380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 6494019607249497178132) (lf 1892547) (lf 1892547))) (node (node (lf 5704425491) (lf 3285391) (lf 5704425491) (lf 5704425491)) (node (lf 35737416605737) (lf 7379517376979811090472) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724082829) (lf 1062965521945559082) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 134151156957240) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 2483134469) (lf 1693418338862694456) (lf 8707800048277673082928) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 12885426211) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653868811560468630) (lf 113261777895476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 8707655911099364409352) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 7379454317793767399556) (lf 3457297) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1035927981128999074) (lf 9298023783451228373008) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228341791) (lf 123158187999296) (lf 4228341791) (lf 4228341791)) (node (lf 1663131) (lf 8781442889593360089100) (lf 1663131) (lf 1663131))) (node (node (lf 26939175854089) (lf 3195205) (lf 26939175854089) (lf 26939175854089)) (node (lf 59926672416781) (lf 6641584558137745408030) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 950349691261059092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 792723705108496420) (lf 7852564549) (lf 7852564549))) (node (node (lf 954862087250813074) (lf 3506557) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439284441139) (lf 105564391079976) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132620) (lf 1071972721737187378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824868412175078228012) (lf 1099005863165591656) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 123705863954585) (lf 16913031292) (lf 123705863954585) (lf 123705863954585)) (node (lf 94298575369917379513745432) (lf 105565330604086) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974871) (lf 8707908112678497615880) (lf 974871) (lf 974871))) (node (node (lf 1155085) (lf 3440927) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 86871619387416) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 9298167936022699835476) (lf 4362592305) (lf 4362592305)) (node (lf 16980386013) (lf 738678309348737038) (lf 16980386013) (lf 16980386013))) (node (node (lf 88520417992841) (lf 3375445) (lf 88520417992841) (lf 88520417992841)) (node (lf 1062946280693907620) (lf 6863008537417445982238) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906181) (lf 116010289201200) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 1044926383753330726) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282175639) (lf 878301993499017246) (lf 12282175639) (lf 12282175639)) (node (lf 8929061901273753084066) (lf 6862999537914772619308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071971074416656582) (lf 1071986467847127148) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449960527) (lf 8560081973902582349860) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 1122313) (lf 2023615) (lf 1122313) (lf 1122313)) (node (lf 417827) (lf 7084306408210998558736) (lf 417827) (lf 417827)) (node (lf 855786745484361882) (lf 7600923351756606799930) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 729173) (lf 882793497290637324) (lf 729173) (lf 729173))) (node (node (lf 918813498284261508) (lf 3260715) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 128104984289445) (lf 7084360455804573614104) (lf 128104984289445) (lf 128104984289445)) (node (lf 55531042054213) (lf 936823494854443016) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101206689) (lf 9002803819577788989454) (lf 15101206689) (lf 15101206689))) (node (node (lf 7674566190327676371080) (lf 3473761) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7449436199) (lf 116558836432926) (lf 7449436199) (lf 7449436199)) (node (lf 15772278987) (lf 950352991003951142) (lf 15772278987) (lf 15772278987)) (node (lf 13282128667113555558440) (lf 936845490254381104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88520954929301) (lf 878301994975412276) (lf 88520954929301) (lf 88520954929301)) (node (lf 64325255864357) (lf 8265006130714777223212) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396576851988690042896) (lf 738678308946083848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566549) (lf 7010528451209908797478) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1204363) (lf 974903) (lf 8707718980185845383210) (lf 1204363)) (node (lf 10671579275) (lf 12482723875) (lf 10671579275) (lf 10671579275)) (node (lf 93696104703966975552176150) (lf 7527136372163099492404) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 747672308692598792) (lf 1990867) (lf 1990867))) (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412490009117514285188) (lf 100065222246416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389042221) (lf 8265042170506912530496) (lf 8389042221) (lf 8389042221)) (node (lf 1007691) (lf 7010528436916257636364) (lf 1007691) (lf 1007691))) (node (node (lf 113810124955787) (lf 3277117) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288703019) (lf 9298023787849274884120) (lf 3288703019) (lf 3288703019)) (node (lf 1630279) (lf 950340894765252622) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8707655917696434176020) (lf 1925283) (lf 1925283))) (node (node (lf 5704425477) (lf 3252619) (lf 5704425477) (lf 5704425477)) (node (lf 11215908654132547092496) (lf 100066832859176) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510062301381) (lf 116010288349232) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726059) (lf 1062953976402378814) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4630814725) (lf 8389615675) (lf 9003074054247129382960) (lf 4630814725)) (node (lf 105014166282395) (lf 13423370312) (lf 105014166282395) (lf 105014166282395)) (node (lf 35737953558553) (lf 9298167918430513791028) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 855758700152291336) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1812062219) (lf 3408153) (lf 1812062219) (lf 1812062219)) (node (lf 1384489) (lf 112159850332176) (lf 1384489) (lf 1384489)) (node (lf 106115691405471) (lf 113263120072776) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 1062926485121597452) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361882121) (lf 3408201) (lf 44531361882121) (lf 44531361882121)) (node (lf 7315234829) (lf 8264898036627138740254) (lf 7315234829) (lf 7315234829)) (node (lf 44535120437257) (lf 950357387842568212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 882795697656070180) (lf 16443580645) (lf 16443580645))) (node (node (lf 1237015) (lf 878301992559493136) (lf 1237015) (lf 1237015)) (node (lf 92487031319405306755432466) (lf 9298059825442386935848) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028331806735) (lf 127557509644344) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 6494001601647080685604) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 2617368583) (lf 14020088513050675347548) (lf 2617368583) (lf 2617368583)) (node (lf 106113677861009) (lf 7084234350616960499728) (lf 106113677861009) (lf 106113677861009)) (node (lf 3959840811) (lf 8265060179407863906358) (lf 3959840811) (lf 3959840811)) (node (lf 2023641) (lf 720657313635139596) (lf 2023641) (lf 2023641))) (node (node (lf 5167521805) (lf 3178789) (lf 5167521805) (lf 5167521805)) (node (lf 57727112224777) (lf 6862945483724127797272) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691323553) (lf 116009886015530) (lf 106115691323553) (lf 106115691323553)) (node (lf 1135030266232471756) (lf 87970460139534) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 114909770817679) (lf 3490133) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288686631) (lf 9297978755151535980574) (lf 3288686631) (lf 3288686631)) (node (lf 7969930299079227113608) (lf 116011228725310) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 801734202898137130) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282224791) (lf 1135014319085289502) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 6863008545114027376684) (lf 1482805) (lf 1482805)) (node (lf 1071970524325265550) (lf 720652915320127496) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 131407344877774) (lf 7010564478907416199204) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 40133852274697) (lf 2072769) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466531) (lf 92368640737296) (lf 1466531) (lf 1466531)) (node (lf 1126002723126591642) (lf 9298023806540972556346) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288921) (lf 1071944681640542220) (lf 6510288921) (lf 6510288921))) (node (node (lf 918828891648401540) (lf 3211569) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1044931881915957412) (lf 9297969744653746339864) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 97926681079912863791333380) (lf 1098994316682887176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 765699907515662356) (lf 876647) (lf 876647))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 4228177935) (lf 138549069316126) (lf 4228177935) (lf 4228177935)) (node (lf 59928551710789) (lf 950367284655325222) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542568) (lf 97867272749106) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 119307817394325) (lf 954870335466537012) (lf 119307817394325) (lf 119307817394325)) (node (lf 99517816152213) (lf 116559775957036) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573321) (lf 87970057486344) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727329169461) (lf 8560081975002093977638) (lf 68727329169461) (lf 68727329169461)))))) (node (node (node (node (node (lf 155659) (lf 139104664461525) (lf 1044926379994841126) (lf 155659)) (node (lf 972865490711134356) (lf 1135014320561684532) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 134152566751396) (lf 7527091336166825705524) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085556881) (lf 1071944681372106760) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88255274414891845003001860) (lf 7600833256674315042832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 3959857197) (lf 113262180548666) (lf 3959857197) (lf 3959857197)) (node (lf 14564368585) (lf 738667308461096972) (lf 14564368585) (lf 14564368585))) (node (node (lf 2080514063) (lf 3277107) (lf 2080514063) (lf 2080514063)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 950350790235832332) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1044923084413141012) (lf 1892581) (lf 1892581))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 11142328850567661961230) (lf 7084360464600666636328) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 59928551661581) (lf 950356289807319082) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1098976176351641650) (lf 1925227) (lf 1925227)))) (node (node (node (lf 7158066364012550996100) (lf 16577781943) (lf 1062946276330897456) (lf 7158066364012550996100)) (node (lf 221205) (lf 900825489529700416) (lf 221205) (lf 221205)) (node (lf 105015642742935) (lf 9298023803242437673012) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995510293) (lf 765686707202113544) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 110512261177481) (lf 3293449) (lf 110512261177481) (lf 110512261177481)) (node (lf 6912663591) (lf 102264245534736) (lf 6912663591) (lf 6912663591)) (node (lf 4362592315) (lf 112163071557696) (lf 4362592315) (lf 4362592315)) (node (lf 1810635) (lf 6567833600744187363340) (lf 1810635) (lf 1810635))) (node (node (lf 927828394321764490) (lf 3408193) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3020251149) (lf 113259898847256) (lf 3020251149) (lf 3020251149)) (node (lf 13490512007) (lf 950357387439915022) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 936830091722686484) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136283283) (lf 3473785) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446778294416) (lf 8264979106917989695528) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306155323533) (lf 1071972721602969648) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 1062957274937262148) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 10000375941) (lf 16980599019) (lf 1062953972912341048) (lf 10000375941)) (node (lf 720663361889681550) (lf 14228414548) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4362543157) (lf 8264979114614571089974) (lf 4362543157) (lf 4362543157)) (node (lf 9003002017000365523092) (lf 8560145008904202862600) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624254603) (lf 3375389) (lf 13624254603) (lf 13624254603)) (node (lf 31339370061863) (lf 138548129792016) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911309471) (lf 116561923440716) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369941) (lf 9002947933666353479692) (lf 8389369941) (lf 8389369941))) (node (node (lf 10035389090457605750796) (lf 3457357) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 130303739125925) (lf 94568603549726) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527523827993837576) (lf 1044951121959649300) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 1098968479770247204) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080563219) (lf 1135014318145765392) (lf 2080563219) (lf 2080563219)) (node (lf 133603213615283) (lf 8265096200508301541416) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644899552838074382) (lf 950373883738456132) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598604) (lf 765702100364902436) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 13355786375) (lf 16980549853) (lf 13355786375) (lf 13355786375)) (node (lf 1008894837821472912) (lf 6715326490739862650896) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911276715) (lf 116560447045686) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023623) (lf 738678309214519308) (lf 2023623) (lf 2023623))) (node (node (lf 112709673787531) (lf 3326245) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318121824421) (lf 92369177608216) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 116009215262728) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1098966279539032078) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114909770817677) (lf 3359067) (lf 114909770817677) (lf 114909770817677)) (node (lf 3288653839) (lf 7600923336363444011038) (lf 3288653839) (lf 3288653839)) (node (lf 1663051) (lf 130856044986478) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1044928582776586282) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 1008913530189774888) (lf 31337759285257) (lf 31337759285257)) (node (lf 3557187605) (lf 100067101294636) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412361) (lf 630578718380752904) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 1098968476816965668) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1204357) (lf 1135041812513980628) (lf 7231916403891613597738) (lf 1204357)) (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 738665109437841416) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 125905692598437) (lf 6862999522521609830416) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389091373) (lf 9298113878533520130106) (lf 8389091373) (lf 8389091373)) (node (lf 14564270233) (lf 9002749775282748817420) (lf 14564270233) (lf 14564270233))) (node (node (lf 2080497671) (lf 3506487) (lf 2080497671) (lf 2080497671)) (node (lf 129205167022219) (lf 102264782405656) (lf 129205167022219) (lf 129205167022219)) (node (lf 117111747289221) (lf 116007872430092) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 738671706507608084) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 9297969753449839362088) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947084) (lf 950367284923760682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 127554087092280) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 2483101701) (lf 7852466233) (lf 8707718983484380266544) (lf 2483101701)) (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 1107989974220161174) (lf 112162266251316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632852) (lf 792708304966385672) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 7379454313395251101828) (lf 3375377) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774343) (lf 7600923328666862616592) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592287) (lf 8265096213702441074752) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 9346855575561) (lf 3522881) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941055082509) (lf 123155503644696) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 1044951121556996110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 9002947938064399990804) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136283269) (lf 3219847) (lf 117110136283269) (lf 117110136283269)) (node (lf 105564995911824) (lf 7527136365566029725736) (lf 105564995911824) (lf 105564995911824)) (node (lf 8707854109071898132676) (lf 950373882530496562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 1098992669026058320) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 13221666949) (lf 2056379) (lf 13221666949) (lf 13221666949)) (node (lf 855771350710796430) (lf 15033983072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362543145) (lf 7527136373262611120182) (lf 4362543145) (lf 4362543145)) (node (lf 679959) (lf 8707800026287440527368) (lf 679959) (lf 679959))) (node (node (lf 11476885643) (lf 3522845) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999399) (lf 6715326495137909162008) (lf 57728185999399) (lf 57728185999399)) (node (lf 864796144299327646) (lf 123159127523406) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1024093) (lf 720657313769357326) (lf 1024093) (lf 1024093))) (node (node (lf 88520417992845) (lf 3457359) (lf 88520417992845) (lf 88520417992845)) (node (lf 130304007577741) (lf 8264952079822667284510) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 116009483894820) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 855775199403425830) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268893331) (lf 13087473688) (lf 10268893331) (lf 10268893331)) (node (lf 133602945163411) (lf 9298167911833444024360) (lf 133602945163411) (lf 133602945163411)) (node (lf 113813078204559) (lf 1062965524495695952) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 8707628904894762926116) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 11208417415) (lf 2056431) (lf 11208417415) (lf 11208417415)) (node (lf 303139) (lf 9297870661063897497616) (lf 303139) (lf 303139)) (node (lf 138001528610987) (lf 138550679928886) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777753) (lf 801728703997820940) (lf 1777753) (lf 1777753))) (node (node (lf 112711552868493) (lf 3309863) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289447) (lf 7084324427007554584600) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 950357387037261832) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 9002776797980024717326) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 114910844559497) (lf 3375457) (lf 114910844559497) (lf 114910844559497)) (node (lf 7449485327) (lf 9298023791147809767454) (lf 7449485327) (lf 7449485327)) (node (lf 13893214411) (lf 1044951123033391140) (lf 13893214411) (lf 13893214411)) (node (lf 7047274537) (lf 96767761121328) (lf 7047274537) (lf 7047274537))) (node (node (lf 84628054252196339615170568) (lf 878307491996762156) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639445) (lf 102266124582956) (lf 3825639445) (lf 3825639445)) (node (lf 44535388905489) (lf 6493893499862860808200) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 8707908128071660404772) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1204359) (lf 9298262528114529304756) (lf 9002803834970951778346) (lf 1204359)) (node (lf 483355) (lf 864793393975787578) (lf 483355) (lf 483355)) (node (lf 34638441930791) (lf 102266661453876) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 8707601867903835865096) (lf 696403) (lf 696403))) (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229502117) (lf 9297969740255699828752) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389140525) (lf 7527172407557188288576) (lf 8389140525) (lf 8389140525)) (node (lf 680011) (lf 8560036924712169029644) (lf 680011) (lf 680011))) (node (node (lf 87420906365063) (lf 3309881) (lf 87420906365063) (lf 87420906365063)) (node (lf 8633913990596238000266) (lf 7822284261949826400280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412634141899923931268) (lf 1062965519932293132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8707628896098669903892) (lf 1892515) (lf 1892515))) (node (node (lf 3556974613) (lf 3482023) (lf 3556974613) (lf 3556974613)) (node (lf 26941055115281) (lf 7527091329569755938856) (lf 26941055115281) (lf 26941055115281)) (node (lf 130305886871749) (lf 1071972721200316458) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 882809991307231294) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 4630618117) (lf 1693418338057388088) (lf 8707908134668730171440) (lf 4630618117)) (node (lf 10551960982613777367054) (lf 12886237248) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339772813337) (lf 8265096207105371308084) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 9002803816279254106120) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1138699) (lf 3522833) (lf 1138699) (lf 1138699)) (node (lf 1035920284480454790) (lf 8265042144118633463824) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228309023) (lf 9298167925027583557696) (lf 4228309023) (lf 4228309023)) (node (lf 2056347) (lf 9002803818478277361676) (lf 2056347) (lf 2056347))) (node (node (lf 44531361898505) (lf 3227973) (lf 44531361898505) (lf 44531361898505)) (node (lf 3020201997) (lf 6715371534432717832222) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874311) (lf 950350790772703252) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 801730904363253796) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 92484965266054652776169490) (lf 9298023796645367906344) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854107422429315212) (lf 1098994319501459506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944442740780) (lf 1071986464424575084) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 1006706695) (lf 8389615733) (lf 1006706695) (lf 1006706695)) (node (lf 106113677910161) (lf 5829855753602429288464) (lf 106113677910161) (lf 106113677910161)) (node (lf 1531963) (lf 9298023804341949300790) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 720654015100207116) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 1140957195) (lf 3473695) (lf 1140957195) (lf 1140957195)) (node (lf 57727649128485) (lf 9297870665461944008728) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356228145) (lf 138552693194836) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 747685508603494414) (lf 14832804045) (lf 14832804045))) (node (node (lf 97316511015049) (lf 3391829) (lf 97316511015049) (lf 97316511015049)) (node (lf 1062946280693907596) (lf 7084369466302363254814) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128106595131529) (lf 116010423418930) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1062940782262845478) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671546515) (lf 954870333990141982) (lf 10671546515) (lf 10671546515)) (node (lf 8929043885775664726162) (lf 7084360466799689891884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 936862535504150670) (lf 1099008065611399276) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 8707655926492527198244) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 13745036271623) (lf 1958079) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351843) (lf 7379454313390888255504) (lf 1351843) (lf 1351843)) (node (lf 1126004372998078634) (lf 7822284280641524072506) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385241) (lf 936836692819181580) (lf 5973385241) (lf 5973385241))) (node (node (lf 7527046280383705464964) (lf 3359023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 128104447385737) (lf 7822230218754297856024) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734143692805) (lf 950373879711924232) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013430876934635680) (lf 855761998687174670) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7674638247921714299016) (lf 3490145) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228210703) (lf 9298113863140357341214) (lf 4228210703) (lf 4228210703)) (node (lf 13893197963) (lf 950356289538883622) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 1044931881311469616) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84122774184073) (lf 837768497676632116) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 105564659515436) (lf 3557072917) (lf 3557072917)) (node (lf 114912858317001) (lf 747685508200841224) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566517) (lf 8560054953404329705510) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1335435) (lf 2023667) (lf 8707908131370195288106) (lf 1335435)) (node (lf 12550660251) (lf 12483584058) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407757334) (lf 7600923348458071916596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 7010510420318724866056) (lf 1728659) (lf 1728659))) (node (node (lf 110511187370117) (lf 3178761) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412526037914533249156) (lf 9297978747454954586128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1024053) (lf 109964048269376) (lf 1024053) (lf 1024053)) (node (lf 614427) (lf 7231889365801174908940) (lf 614427) (lf 614427))) (node (node (lf 113810124955783) (lf 3326269) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941055131661) (lf 109961363914776) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 116009215311886) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 801722101290909716) (lf 1990851) (lf 1990851))) (node (node (lf 5704687637) (lf 3375481) (lf 5704687637) (lf 5704687637)) (node (lf 106114751766697) (lf 9297978760649094119464) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323589) (lf 950367285326413872) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 1071961175657136190) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 9463472261) (lf 8255332411) (lf 1098976173398360114) (lf 9463472261)) (node (lf 105014166282383) (lf 13691805772) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543159) (lf 138550545711156) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 936823494652919816) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 2885804043) (lf 3424537) (lf 2885804043) (lf 2885804043)) (node (lf 26940786663461) (lf 113259361976336) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575611) (lf 123158724870216) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 7674701295563557027852) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398541) (lf 3424585) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390292645) (lf 92369580261406) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 116008409301012) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 936838893184614436) (lf 15638241477) (lf 15638241477))) (node (node (lf 1677910035) (lf 878304191582781456) (lf 1677910035) (lf 1677910035)) (node (lf 102816619602099) (lf 112161460944936) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465414) (lf 129756532932664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 747687701855387684) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 4764852231) (lf 16980599029) (lf 4764852231) (lf 4764852231)) (node (lf 123705863905425) (lf 83572547584016) (lf 123705863905425) (lf 123705863905425)) (node (lf 3959840795) (lf 112162400469046) (lf 3959840795) (lf 3959840795)) (node (lf 1777815) (lf 6272559594774731063308) (lf 1777815) (lf 1777815))) (node (node (lf 42334217707533) (lf 3195173) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339370061833) (lf 7084306412609045069848) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575601) (lf 116010288668720) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 855771899660582926) (lf 794719) (lf 794719))) (node (node (lf 88520417976457) (lf 3539285) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228259883) (lf 7084387480700872769566) (lf 4228259883) (lf 4228259883)) (node (lf 8560226109437932765320) (lf 116011631378500) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 93469226237994) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282159239) (lf 810740302842593320) (lf 12282159239) (lf 12282159239)) (node (lf 3825639475) (lf 7084369473998944649260) (lf 3825639475) (lf 3825639475)) (node (lf 1712209) (lf 6051162634893771505672) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 9002812838871671652388) (lf 1990771) (lf 1990771)))) (node (node (node (lf 40134926016521) (lf 1843393) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351717) (lf 9297915697060171284496) (lf 1351717) (lf 1351717)) (node (lf 9224227823600260169882) (lf 109963645616186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729161) (lf 1098966279404814348) (lf 729161) (lf 729161))) (node (node (lf 1171471) (lf 3244337) (lf 1171471) (lf 1171471)) (node (lf 8560081976655523119240) (lf 6863008534118911098904) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115941660810297348) (lf 950337596096102412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 801728704534691860) (lf 942183) (lf 942183))) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (node (lf 7449600039) (lf 7527046293573482151976) (lf 7449600039) (lf 7449600039)) (node (lf 42336231399437) (lf 950373881725190182) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 855781796473192498) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119307280490633) (lf 1008913530995081268) (lf 119307280490633) (lf 119307280490633)) (node (lf 134702322573477) (lf 123156845821996) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 855771899257929736) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676543674628493180980) (lf 9002803832771928522790) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))))))
set_option maxRecDepth 524288 in
private def p42695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c239847106160c3431d87e9222518ee1ee863b2227394c1f88e3e8c7709dc8298189009a33dc88784ed0d7218ec0dc510f8e46009c1588723004e209c885c1df086543ee00e830b07b143d613b874b0fd20a8400783d6a1cb1fa440850e187de38fa2dcc35f1c89091671f85b91be60fbc122490385ce09dc481829d0e0e1c2488549038016003415b871106290916872824505ce240c7298e3f04ee43840249112a1c316e489149078ebe1df2481c24505ce16e46f990e504ee1d2c88f48898f3a0c52381c17f076d09168728e21048a1c0c4448e2891172244483488984ee39141bf837d21c11c0e1228e4506e238822b2d11d123109162dc8df321f6443c72991191c9e091471483290f1e1d2c71082710b7237cc8728e3f04ee0a841ff8e3b02fe104c22e83b7120a223c47990f5061109168878e5322321d2c71082710b7237cc8728e3f04ee44a414e82a1057a0bd41ff8e4d1c7605fc2098245016e032c0628df11bd20174019856511d6222c444890300121c0c1dd42459be638ec0bf827119ee0c54188871b0f4e1e8c22b846d1ca20edc481888b11d615941c080551be2009c0c78669048a175409551299c9e01240288de91c9616cc2c3833d17f54466710910f1ca61d2c87288652231449e27480510e9a145a892c4e900a21d3428c511188ce11da887ce3f2222443a890cb7f1c01443e71f9121221d448e8808de8a24343942dc8df30e8209dc88fd0fb053944764d688f0a2371e743e54b7f82b60eb22dcd0e504ee01342dc8e4f0e8e0a74150840316fe394a88cc7c90f2e1e7472883751c51445e47589af120516e602690e51c7e09dc2dc84031ca62dfc889c29d0e82443a5bfd1111c7d16e62dc8de9009a439413b829905ce38845bf8e29222603cc88ac1651c01444e06090e296ff439413b90550b7237a406283148b73013487282770b720a843a0874b1ca6443c71f45b98b7238a402690e51c7e100c729833d16fe444487b4b7f9ca603543d590e51c7e09dc72585b30b0e2dfc14e911185ea443e4168e4c96ff439471f82770e0e1c243a082931c9a2dfc1678e2122170adc884c015062916e605d832b221201348728e3f04ee0a843a0874b222239322d9c5b90d4e16ca872c27706360d341a5833f1c9e37a4714878f0176440c8728e4b0e9a442c14f82e705ea388471f8e4d21f237cc88781b90c7a44464168e52a21f09cc0be81891c761174209830911e626741ef8905076d443611f8264a2170d34727834b1bd20cfc71480bb0636442488048ad92da22b2884c3dd0f1e09cc1fe84031c7e38ec729845d10b61f8418488f111e6221c4478919120a128c21f83b8a1cb0d2c6f4833f1c5202ec1a68e4f0f1e09cc18d87310b0e43948838e3b08ba0c24478888713121ed4114885b1be6100c729510787fa4402882c99d126d43961a58de9006e0d3472785870e62139c19f8e29220602ec3c78273063609dc882829f0e161d2c729885b0f6a26244c68887111e23c449b83090a02115c22e86291c7643946f95105869637a41a68e4f0b0e1cc419f8e290f1e0c6c13b82e705ea38847268755220a221c4c487b0a20b393c6f4873109ce02ec3c7827311e225f4184870508ae11743ef8e3b07b206248805103809a44061148df2a1ff1fa41ec50fd9be643ee02490f9845237a287bc27700a21d3414e50f586e2391405d8de9069643ce05f8df102a243c61d690ef89ba3802876c98d133a2382875c73300720a22874c7a701a20c5a873c3f11ca543960c483d8a1c70dcc6f8497f911e25fc38250e19be2394486fc0cb21bb1e8c18a47d18da21a1437b47cd8f9a1c243e850db915e43664db88d0a1af1d6483641298e7e1dea093c127002a04a286ac7e907fe2052867d0d5219e2af42f08abea1ab2ae465d85e51979434e227843f08a22b6a868c44308a62c02867c5ef0bd23312866c30305f61d043bd50cb81a21ae2864c7e90e7a203a863c0cd0d714316065879d0631430e26d89a3134a24a23c2c78516e143064cb8940a17f3884718835d1c5142f634586090ded1e163b98b3e8f071e143838782a1770e345fb50b98c321a1433650b785960afc70a50b58ade175a859c0c5068203ca2aac5550a9a19b2858c7a30fb942be6cf866ca15b119c1ed8719063142ae13e846707b21c6418950a98f4a0c52853c47d214b214c4288722a14741c412790a1843a009a84fc5250a4e0aea2b2c7550551157e2b2865b0abd4276274863d0e92146a3cfc7a10f3e1ae284dc5750d721e7c2ee50998d1e082284bc68f041542564b890939366255a848c21d01a5423e364862d211b08b4845c959134a232a844c6c3045a1ba4843c8c9136625c2842c5690b15420e13b8279060142060d68208a0ff148c2b785f70bad41f629185daa0f7148c83cc5fd0bad41de424886aa0eb386471782cf1c6511de3d18318841b23444db88ba8407083432f820288eb11dc35b8474a0e70e9414e800d062941c60eb821b049d41be3ec8124a0db1cf43bd506b8f721efc3915069890612545f650678dc6084482f50658f761f043915063843e09221dac3b50835418634184451069417e256905aa0bb1b7c33886bd0dd5416e0e58232a0b31afc2f8858a8dcf19f437350578186031c35c50558e3a1c2402682a0a0a706241eb505184de0a12827c04701e9) (ReplayFast.packedGroup 6 0x38a4122914d223238ec22e8bd5048a27ec8a691191c7645247148e3106be39142148427081e0d846f883631ca21e044f7828b051e0bac7268e3f04e644c431d8cf7111e1c043c783b91c9e24041a888871bd22464251882d10aa08a47298df322522062447cbd5048a27ec8a691191c76103c3c089ef05160a3c8a482eb1c9a38fc7148273226218ec47d83511bd202ec18488f111e6221c4478919120a128c1dc882d10aa1f7c4088e5291f72f544fd8e29048a38c41af8e450f0227bc145863b11f6450c60948fb97aa1e048a4914d05560ab412289fb223238a471883611be20d7c72289ef05160a34147863b04ee12ec4fc88fb0182454485348fb93f638a41228e310f0245241758e4d1c9e1c9c5ea827322620af46f480bb061223c444388fb13120e7406e87b097ab091471884d91c7d27be8a489ef17aa453c722514da29227ec71482451c6209dc8a64bd593f638a4122835f1c6127be5ea82451c6238fc26c89fb1c5238ec22e835f13de39128aac7970f9127be3c08293052245244fd8e2922620914718827706c60d847288df10ec601ac15d89ef22862fa24f7c4bb13de429c8a9c22322a308840134bd5848a38c48a48e3f09b227ec71491310c7609dc5eb91511c7611745ea8475097645328a8c2451c6227ec71485b92292453e4fd8e29048a38c413b8421229b0d8c1b08e511be21d8c8a5c06b057545264fd8245217d44e60c481b0a1cf26dc4cf4885910a00224fdce3f048a38c426c89fb22620914718827721ce391489c8e212292005406280cb1bd205dc6f88131150a0dbc72887a30ec60c4c25d82baa293439c72291391c4227ec89882451c6209dc18883150f4639445fb84bb06de44b46f851479112393a896c06b062a1c4415d50e7a25a091471880cb21cd44b61228e31225a1e8c1b68e50a25b44b44fdce3f0f0218ec1228e31068a0a2c6f484d913f6032c8a349fb848a38c471f84d9068a37a43c0828b0c7627ec8a3cdf102ee04c4548836b1c8a450e2708e0093f7091471883470f0244e471082eb0c760d1414589fb1c7e1364146828f04ee33dc03591431ca230941b68e4522921c4415d84c1228d452613b91391c4201ac31d8781051609147188e3f09b20d1c1758cf7051e0a341a289fb22863094728836d1c8a0c6425e9147824213840bd514380d61d8c3d184770576450c39183cd228d27ee6f48e4f09d2392c2d9858713f5451e38f8851004e45161108478a28701ac3b182bb08ee1e8c233846f08da12ec2138429098e27e4090812b0e46009c0bd85d30fde063c336912903fa06ea89cc2451c6244e41b288771c8944fe1388413077144e612291391c6144ee3a387c8a2730da47285137847e3802898c31b048a38c413b8331063a0ccc6f48e291c9e0314444512d84ee0c52895c99d1319441e274851b8b56146a87ec6870c8543e62d485970d711e061228e3104ee1e0418d90f9053a01241988de8a1f31e041228e310e8e0ccc72750e1935a2402462c1f11137226c4624cb78f5e1c144c489ad12f92666251913b12011e063c08e3e912330b43b98b8c8f031e040268df3227e43e23c0c8910f01264e036866c9123224489b489d89d2146a448c34713251e0689f8de9048a38c426c90e11ca618ec13b8cf71c9e1cbc42d90fd22721e04274805122260d5c448857b0a36449c310868722020ff471d87e10ffe2664447891b0946115c22c91311c8a3884896912b056e10a4213889980e219b2448c781222644fc6f48891220e38ea448c7812226014427784e9048a38c426c90e11ca6393c42d90fd22721cbc89f8de90c7633e467a83b30fc210240c89143131a263c4478891133224743ff84a30c4220bc22c846108be08ac28d8e450c5a38044aa895709c2227444c896712e21a8c37485670b6a1b6c3788cb6a28743847298e4f10b61cbc3db4781a1c2394c727885b0e5e44fc6f48e4b0b0e1e04448898f0f6d1e0672584e7227e37a401b8e4f0b0e4384729872f048a38c426c885b21fa44e431d82291be609dc026829f07fa38ec8a184fd0a6216cc48e84a308b220b47228e011c9a1e04270875f175e0b1c7105143a1c2394c727885b0e5e450649b888f131a1eda87ed13f21fa44da89fc049226e0d144c9513d8aca128a89dc9ad123144e631d82451c621d0414b8e4d05c22e3289bc2451c6209dc14e87411c9a0b845c0513580d60ada899c9af11f944c61228e3104ee0da41b3912f9ca237c40658476a25b091471882770e221d8c18c8e5101960dbc6f8512b85660ad400a8711063143864c990e1068a37a43a5827721fa0a7c2019100a2071d7c72650fda20637a2870c74b04ee0a6c14e840321f9264e71482451c6242fc1b0899300d637c24c9ce29048a38c413b90bf06c60adc3b18e50912f225c4c948e9935a23a231dc63b21c1444e13b80510e9a0a7a870d11307ba09dc3a5829f009a43846f950558eb21df2476c88f11d918ee31d90551c7544a631b863d0cda157c855c4eb00da174c3b0852ea0ab0f7c71f463b87ba0914718827721c237cc02681890c764154150870b20a6446418a90ab01963914873c36b1be118ee71f90e11be60f7413b863b20a61fa4873463b8c76091488c511f8f321e6c35c51199c5238c485f835f0842391231dd0e11be606241ee82770c7643fc889463b851e)) (q (ReplayFast.packedGroup 6 0xb6c710878b1c991e3667b80fd08d611a489884250f1927be6f8837b06e63944710876308420aea4cdc15122b603da3c6d11501f103f63c682451c260c8c714878d22a237a4212827d048a384c0628339228d03e607c800d01f91e364f7878d1c5239142128e0106ee2dfc6f8478d8f1a39142128e3f04fa0914709847307da134c5eb83bf17be105c7108cf51ca221e41c18765133533d63b187a322120aea5f4c79d06251e363c689ef89c638024cdd14b1be11e3613e89391c7e3914269842517d2116c3c68e28927309148538e12910f1cec3af82ef0ef91e36722842504fa0c4418980cb0f4637c41c18e5087eb38fc1228e1307e60fd46f9878d1ca51e2e13e84210ebe0bbc15a4425848a384c4f78e290686393c399878b1ca209bc18d8e3f07da0d046f48035051223844ce898d084a394c42d8886884b24e422b8424927327bc71483411bd21e3488044259c7e27bc71483411bd2109426982291c8a37cc233878d84fa4592212c7e90f16394471f89ef1c520914709826f06360fb41a18e4f0e660d046f480350512237c4d78911084a078c13e82291c0237cc271818908020f5c609840f08ce115472282c105b60e0c7108e4d22e237c23c5ce3f13de38a41228e1306360fb41a18e4f068237a43d1878b0f1a394c49c84671c8a134c87147ff8e9220423c6c2451c2609bc71f83ed0e6600d414488e1133a263442d87ae8f1727bc7148e3f048a384c137831b07da0d0c7278733068237a401a828911c626544cd88e1133a246c4c68cf919ea1c043c5878d10ee391426991031ca6216c25187ff042e08ac114882f0d46259c4db89550c5a161c3db510393de38a41a08de91c7e091470983ed21c708a47008df309c6100461249398fd227bc714827d063243ec200893893df27bc710916106ea43ba4f7ce3f048a384c13e90e313de0b6c726875f22e2459c6f883771c8927be71f82451c260fb421281e30636146c46f89af122210a413e89ef056a01ac3b19102a1c70c6c1d090e30ec644dc881ce5106f637c2871c42503c60af418d8e3f048a384c1f6851b11be26bc488842904fa0aec035910c8fbf0dec87744299c7e091470983ed081e108422a84d31c89109613e90e31c4245bc035910308521f7c714831b1c7e09147098cf707da146c470899d123627bc1cf83a1226e0aec2108423084a3914269845b06f2128c72888550fba220c2e9866d0de6380289bc06b13de440c71f82451c260fb428d88dd135a23c438982ad0ec639443c883791c8a45cc00e9136a2e709f41228e1304de0f6c22b8309016e44da4f7c27d056e0acc3b1842113dd45c63af82ef2269440e71f827d048a384c15e82db22060ada8b7c7df1c5244366f8837706f63914877c8771ca1146e1228e1304de146a871c7df1c52458487790e28a370a0c44782810e66394c28d8e4ea1df43bc8868e00a2db03342e7916b824201a4336491d932a24728b2c189080243fa214c7df1c52459471084291bd20dd472883711c8a45ac1d08e0106e637c411f87d9024d45ae1b88e451c02059426e83aea2d3137c1d751659c7e091470984291bd20fb41a78e4f0e661e1c38887df1c520c6c1379165051243ac1418029000637cc15e818922ce3914269845b061223c44d689190946216c72984010361459e13e8421056945963c3831b048a384c13788dd135a23c48b2830908ae457a8b2c71104fa02dc05f8df100d6054415d84211c8a0de48378e50a2bf1e1c1228e1304de0c2422d91651c8910a63c387df1c520c6c71f82451c2609bc01a80bb22be393c3cb8e5107da10a446e89ad11e20c241bc845706ea39147109165884227e2214c31b1c7e0914709826f05120a0439682c11c9a10a4710515f8fbe091406a87ab06b144360ad910ca2471b4432147df868237a43ef910092730d0489147df9c7e0914709826f06360d0c7278733068237a401a83ed051224e4470899d131a09f43ef84011ca6216c8af9164a15b09f421083db215a1c4c00a82baa2cb216c0c482451c2609bc39980351c7e0fb414488e3132a266c470899d131a06cc31087ff0e021eba8afc2451c261ccc006804f1c96161c3da878706311f7e0c4831b0686393c1a08de912720914709826f0e6600d471f83ed0512238c4ca899b04fa0f6487f87190fbe394c42d87ff0c4206dc006831892730914709826f0e6600d471f83ed051223944b6893911c2267448d845708ce391426984a310b608a47298df3080206240d881b5009e457a8b1c0cb062945861b88e44a2bf392c310915d89ce161c280515b801644de89b8120a2b3002c090515792da24e28a8c245066e384a8a7c73b20a9453647488dca2931c2c38c87caa28703ec898c59b0b5a1ae2894c5250ac544660c480470361429e19b8323067237a47148e4f018a1e748535111818a0c4285fc78f0f69429e1a08316a13b149c0134e3b8e261c2c3be4bd589ce18a427f49fb86c238a24fcc27d0e221c6415d801707b527be72883791c89240613e8015003a0aec38983da91f738c413e8e2106ce42fc1b483651be2394472280cb2221146e3a182451c2600a401e8039006a392c6f98de909d218f428d488f84de1cdc1fc8282910f1e243d747818d0e19b231dc04f0c7a06e2214c75f048a384c137828905021c9415e877c884f013c84e424593f6) (q (ReplayFast.packedGroup 6 0x9ec86e51f78e761c8a8fac1c103d9190e30c86d90c8547ce11191f18ae61ae21d3c3a717ee2e045efc44f095e2f7a5f0c07b03e12a0654080dd17c147be1df8406a3db185c0c8862ea3d7013414e505b8dc6416a8b0c66904090e9e43d83a692bb25e44ae48b7926222da4a4c9b71291440e4249102a1fb0e6c5454889807e03ca0f9c27b111107a60f9864d03d1438e485892497eb185c33a819f0ff61b243174bf38c3245825f8c0dd0bca051a488c61912212f7e1c7892c874f0e9c5a34aef877e2dfa496c6df21c50e9e42484cb043e11e413e8a85074e24b45c08aef17c92f5e284863e925b0e9c42484cb043e11e413e8a8512592bbe21d838f09560ea4811492d8dbe468c4bb8979125a2e04227838f09b612ac5f343a797ea212410f84cb08f209f45428bdf0dbe2e0433d83a708862bbc0e28bd7117e26944b9918c97af07b40f88191032e06640408bd717e62fc486fc6190db2202c87e4a85904a437c8ba43a78996266c1288849043e11ec0e8824f019611e413e8b8117be44b42218a8517020e9c1c882a51ff146a633b91a8a33f186436c919ea0eb3ff41729074a3cb113c8f251e980ea158a8f3c2a5083d438e87191a2a3cb0e3c26d48f9932e23e28f1c1c5083a0b440f851e18c32467a86fc84f0992087c86f91d8885b1a0c21651df8d061b3c30b81990fea18bc8eec9a1106946fe30b8199237d476e0d781a7004d47660ee91d7843e093a8eac6690cce10ba8e9c6d910d5474606e822ca39f15bc35c51cd8d6a16da8e5c1a5004d10b60f6878b106910ae215866b085947263648199038238828cbd1971061471e0ea91c58d12081a8e1c6a90d5611e28e0c617237f1fd431751bd846633de67b84daa377172c093514781fe451a878c6ab21e146e626490aca36f029484b49a1a12626828dac0970116009a873d0e70835242e4db890aa367268441a50e7a1ce242a4b0c9b712c2195a8d8c81f10461c8a871d0e309b5190e3448642a35f0f9479c492f926224ba4a7c997129d46b60cc87f51c4146ae03e81f0a34b084437191a4a35306640f651a784221b8c33d91a58d861bac4b789b711a2416e25b905a876b207421c83b4a34719ec36186eaa1bf437c23d51a18996418a8cfc1ad0c8546761df8408a337187435c5199a0ae009a8cbc6510a9146563a0829aa32719e42f986e8a32319ac8c7c4bd20c546363618e4ca223249449689b712f223444bb91110465448e30c9122a31739340e0897b0466236e49888daa3131b4c30386f6a30f235420d9185934a24328c1c6c30cfa39340f6918192e645fe4d288bea2034404468517d8b961f728bdc84d10961c8a8bcc0470362007407d51778c3a212c3f75175909e132c43c51738236175a8b3c61922cd45be28e866ca2cf1b5c32151658c32190a8b0c5030c7d457e2fd856f0b61456e7bd8f5b06ea3d2a8a8c73b0f91452e7c484d91ee1451e06a8172a26f186431f513392f225da897c18907a5448610681ec816b149c33640b38166002c05a51158dc6041c11b51118c9a1baa886c07d0a8944261df8474a2070efc23c5101936e25ba879c4c121e3077412450ef843a044c1234e218cee185c71050e392ee25e449650ad877e10ba853c12f0459394610f906308f2075c0ee83d69c9f131c0ee90629c9b19f43754e458a46158a4d8c9b3136138fe4b8905c92b326944ac4e318c2e19c43178e29a12a4172710c62f03da255e4ab89b3117937c60ea820691b325e446c48c99366232267cc97712f226a267bc8d1136e24925bfc1d513df2094217499b83a2418a49cc51f0a89248610e8248850b00f414249118dae140c32048fb818a4372478c7670eca19b2470c7190e3a06341ec47df808e03ea3c5c9a90a3725e446144d78e9218f440c44258e761df21fac73d0ef903f607e88fb07ea03f413e8245084a391421089f91202135c18c8df10fbe38a226bc06b0b720c1415944b98f3a03141a48316884b03f4718842506be38a2214d13311bd10961fa80fd1c6209f41b6836b225d0fd671f82451c2603f471882d304fa115c1fa8e4509ae146c714832d084a237446f89ad135e2484488836506da0dac7108e511be21d8c065806b0576103c2148683097238046f88cf9045e08440e081210462053c4688de9136e08a445d81ea8b731d7c8a5451b81fa38c41fa85b8884b38fc1228e1301fa38c416983ed0a350fd607e8e3108ce38a443b83631ca103f671f82451c260fb41228e1307ea37a401a878b01fa09bc212845708ce45447148281017623744d688f106121e448774425884a2384714442581fa109413e83110626007406587a3215a37c472883811c41238607e84df084a0eb4700815b0fbe37c23c6c0cf0d710fd613e878d127209f4212878d222238a41fa815101fa109487843f591c2393c3c5878d07ea146c46e89ad11e203f4212827d1be202fc1b98e210842457c1bd8e510ec60aec3ee801700e20f6c2eb870b0b361f2a470c0fd04fa238400a80c113dd238621288e101fa266c3ef80fc91c31e3c1228e130e661e2c3c683f50a3623844ce898d11ba26b447880fd084a09bc2bd87b509be44846f880bf09220c223c6c78b01fa109471f82451c2609bc22b84671c520fb4191851b11ba26b4478878d1c9e1e3c87983089337266c6f8478b81fa38fc1228e130582) (ReplayFast.packedGroup 6 0x111490d529d8a46175a94dc4f1250d4a662b985b0a52f071422281f0a52b147c2e052938ed245ea948c65f049d4a3e3a187c8a51b15c435c508f83be423a940d28112a9481e5f98503240d42363678199211a46fa945c1c1042208c2944d0d912de1baa943c6bd0fea4174942d0950c554a0e36186eb042225bc940d0d9046149fe84989710dd549ae35e87fb24d549f607f85c2a4f718b484989710dd149de93b8878a4f3075c01352778fa6171293ac07503d549ce1e0818ea4e31d2428b51b381aa03fc0ba48198ade1752409c8190e16204a710c6770fea1b1c3178e21212619548d94429a0a210a41ce526f8ad21702936c69f0b8149ae37490950c5d49a60eb818ea4cf191c893840ca4cb224c4b35263a2fe25a4341920d235149863418199237e255e4ab81eaa2170aac885525f8446476a8ead1d50ab9150e2a18830a4bb1fd4830525780a21d3415045438ca2150a925c5690b7d491e1fe82eb0861486629c8836a3c71b0c92b51a3877e10aa8c9d13722ca06bc28b51838b261ae28aec5230ab544b68c088c2a223110492350fd8082011432050fb83be43ae033866ca1a3148c2ae50bb8fe2064432250b78a4a1c8a847c1d9004d422622091e2a1031b8492549a78d12269a839c6df230538c636f911099eb185c8474be98dbe42224dbc3a320e526ce3399218935f1af47184395872a43f24d6c6df23250a1639c8284934b1b7c8d149a384f644b24cec27b17d1265e398915c932b09ec67a498b889e43424c3c2c9216d260600f90fa8e070e4c85d427584ea1c0a4bec26f21d525b63449080846b1b8c11a46ef8dbe1bba1ddc27507750ee613a83b8877b09d41de43b784ea0eda184c273061113f627384fc89ff139c27f450189ce1402141c26f05050a2613782888b831b842e0462f8c2e18ba315c6170c551bb636f86ec84731b8c11c42318dc608c211bc6e3046d171e37085c68b8b1b842e245bf8dc216fa2e1c6e10b850a1e1378286850309bc140488d933a2232451c99d1145244e4ce8912926b26bc49a48df935e237a4b5c9af1315251e4cb8946916b265c45a4657934a195a4b4c9a51345258e4d98962928b26cc4a24965936e259247bc9b711ed248e49189869277248c49d48a792da229a48ac99512291c164d68704910b26b4442470592fa1c124b3c9810e091a8e4b586a292cb259c351496392d21a8a32bc9650cad22564b1865680132254004488d911a002292dc755055309c41545259839608ce3718232a4af19f4374c6df0dd1495623383130e320c44929c01d07b12fce34386d717e5418640e9060a0bf1b8c82f4bd78db22f5a897c27d225d16e613c85b8a2c709ec8b1513584f244d247dc27b11f5431613d90c4a1ab1d2c86a50ff84fa43fa87ac3ff21e9427e13c909ea4a31d8c85850a984f642a223bc27b08ed0a8613b82a0853f09dc14f451389d2144a28cc4e90a311fbe30e87ee831f187c0c7429b84ee0a6a14ec27705390a6613b8298857309e415c42bb84f20aea188c27b06210ade13c82b6856b09e415a42b384f20aca323c6190c8d190630c86408c8b1864322457989da15e228ac4e90a29145e27485168a5f13ac297431984f60c62189c27b06250c5e13d8316862b09ec18a4e13848a384a1ecc27d07b10f6e13e83da87af09f41eb43d384fa0f4a1eac27d07a9414e13e905292bb1a2c4ae51d9898e47628bbc81f22ed12e613d84b8a2e309e48b850e984f643a2481c33f1205493e0e78204a43317bc90c524d8a4a19b2925c2310d3e1702924c5230bfe158a923c1c50dcf19f436f81f123021b9a462c8c512f5491601f80aaa4230a9470e518d899a43c2895c6050ab92f5e30c880717ad39360cd92108c7f1dcc31f49b58a4619b24d3c207041606948da4979898e077421749778c5236a24aec6d30c061bda49bd12b126d25064ae89b4917f1b7c726897712e625e44d289a9117e488a461c6df231918fe30c80810d06114c4d386550ca207c446088c3132e25e44a089a90a8e20e427787f10c7d490e0898117004d46fe34186cf237d488e341845301021dcc91152418d1a220a91fc55f0aba1cf43ae877c91a326dc468905aa47b07448d046eb8dbe1baa91dc21120b548e63348562a46f110c40e8834934f186434184530ee648dc41b8653134e26a44cb89791282230c2a381e909de064432052378d06114c040877303e21e2c41b52358e92203a919c3bf080948c60d691c6a45f1b8c0e08232a32b09dc8ca522d89062fba915c19122c90e9e5fb8483074d48a63b98836874f0e9c5f74847908e211439152278bf616ba912c6ab0d6e21aa49fc9a5127d24c68c081e8919f24c44675223a41a07c2482c99d1209488667c8836a43f059c2d751738a4617fc8b9521d8886486e40e8836a4331dcc03f84f10a95467e344919ea42f051c16f8144a42b03b4013462d8c2e18b2909c1970d9248463fd8e20a41f066471043a790f60e9a8dec6e32379483632a8836a3cf1dcc7c7490d91aa269448691e69e373c6c1148eb097f31dcc5fc520b8a3e15228e8c6cd23a1482613b8406a05b13c4816520790ca16ca902c04d0365480e355886aa3d7101c8f58408874f0e9c5ff520191aa47fe8c2841e912700244b6889295df132457751fd8d8608448c5c6e32315467e405919ea3f711d48fcc22321bb)))) (q (q (ReplayFast.packedGroup 6 0x15829c3d38724b150a64b991e2a84f418467c88c2a84b07049da53f78a5604642eb535b8e32205293fd27f07ce4fda93fceff07ee3cda934c21b03ae09223fec7fd135d236635e927e89674d6c27e43b5843649a211cc4b303960ed410c890f11b208e2a11c4bd049550860eb918ea2430844890541f83824e6aa0ec4b7280d4ec606c93b0a83725c446154198b96183aa0bc1c520e5505601f80f4a827178ca08c5690b85503e3f8842ca56719d49595121832e12dc89053f9876a4fe497f540d84420f5aa05c1c503822d22a04c7ed07ad49e60ed9278a80f066433b821122413c861f28f20a80b1a2c3048562a8071fd48ee54018c12029c3458562a41f1b240e2920ea7ff084491753fd8d0601f494b53fb83322bea8eed1dd0c550ed60e583b4a7f3236448753f787ca3be21dac4b3076944860e5912124b14fd64268878a18b0d4c862835aa7e71fdc3fa8c36a7e34fc41968323066e3a629f8d3f11d0a0c9c7e253f1863a0cc474153ef830a07829f6ceb7064e405a9f5c04d27d31d2c15053e38cf64f8a9f3c1c1224248ba9f2c04f11394f8e33a868316514f86362862ea7bf1d743ad866ca79b1af431753cba79a0fa49e553dd8e8e0d4415053db838a07b29e6d3cd1f0d4b7e3fd86c525bd4f66278862ca7af1fec54b53d5906a33e437453d38d0625a48bf88370caa07b29e8c479215211d29e7c00d06294f361f28f46a7970fe479b53c9869207ca9e3c39f06b54f161868722a787071421653c18cbe09229dfc7f5182137b672b8ded02763b6a9dec67b17d14eee05493b983aa425a9b6d36d0dd5098e1318bfca737065c8395281832e4e6a131c26315e1445625d83bf2385255e0e5911484c72fdc4ab825b04c62a2c5a392811102300284ad09517e906ee229807b03d106d60dd800f03694ede2f880dd17d12d0e2228b42a76b066483953a58fea20d2853c75f0575255e5fb887d15e22ffc9d28c00919f0704108867703321b244ab862f12aa257c86c88cf214e08c2940c1c1042242348df9261025e4a029d9c197089a41ca9d8c0dd01ae4ebe27e8009927600229d6c04901e54eae0658026a753025401349a38196268a9d3d23b15d9214e2608852a74706649d153a5a0ba25c484991be91a323444b751f9877e213c9b4882508ea47e443c513b8f3a44ea9d1c4451c414e86108905b21b225bc461539fa2fe07aa9cec2a306054e6e21b81ec97c3114c5f05399818a0c529cbc41b121622ea9cac06524894e4e9ac85d4a72313b435c52e38fee4b8a9c7c74b101d4e360888230a4bb497467c905ca71706f421753898d7a1ba29c3d10120b94a8e3fa92a2a70b436497f53838cd6093a9c0c7590e7a1c8a88ac4b722294dfe3d38314a6fb1e9c0688314a15b197c32e84bb21594dee10c9379896a08d29bbc21f220548161df91030812101c0c39204a6eb012415053738eee1de439153718e864dbe3cb8722a6db33e4830536b80f6114c3735369877e4d9e4278478a5fb042497e85c2a6cb1a7c2c75363821208c29b0c97322fe25bc48581c503da07c40c8807508120c0c1d982a308394d7e10c84b5245d4d7614e800b056d444603d9110a6b724ec47353598fb61f6439153578e8a145a9aac21d023a091a9a9c21104654d46297866ca69f18ac4d0c9a110614c169828230a69b415c079534b820e08d29a4c73d20da4d1e3898810a68b1d2428953438ae616da9a0c8db1355421e84386ea8fcf1f9c408533f83a602ba99ec0c101e54cee21c8834a673213c43c533780ea082a99ac1d504154cce29185d48a871b5c8b386410fe213bc2a153318d3a163a4b2c56912c94cbe0258514a65b19ac103532b8d6a16d2994c7490a31492e28f924aa64f1af433885ed09e249ea992c119004d49fe93f862ea64714643a285b4a64301ac15d531f905a3e4298ec77324394c6e967886aa32f01fc3b99196a633440437453178146080a98ac0a304154c4e1e687eea623196c3348208a61f15bc2ee530d8e9a2272864c40521921032985c66b04154c264a78974a60f074410553058ca61702981c5e324954c062778560a5ff12cc10c9258a5fb1a7c11852fb8a46183a97cc55d09de18b297bc7970f954bd603282fca5e7232411652f1a302478a977c0dd25714bb603a8142a5d70704974c21125914b9e0e2844523514b962668248a5c7113441a52e189de162a96fd1dd0c5d4b760258516a5b71fb482949419282217296cd17f12994b5e06080f6a5ab147c08492d51299255e4ab862ea5ab24fc2a452d3927e1512968c1dd104a1334217529f8d021fc432384ef0a964a7c2a252cf8d6616da966c6f504d94b2e41284cd10f14b260838230a58f018405652c5802e06c2961c94f11ad02d603480b4a583211c35c52bf8b4e03da8f6c7f123d94af622681ed2577195441a52b98d9a23244a2822d0d3e162a95bc04701e54ad62b88722a5672fd43fd91dca56341ac2b885aea55f20841e187eea55b415c07b52ab8142142c2ae52a98fe24592429c21f077e476423c847510a6458a4b5c7890e4e1dd43d8896b13094a9e23986b8912b185c2b1855f0a3a13bc44a90930c551e2e94b878b24354a96389880ea4e707649395081819643724a6c8d5129a4202951d2970f164182950c88511b94a7e329882d03e148ae3f8922a8ba31e7c2e88578a437) (q (ReplayFast.packedGroup 6 0x1a14ab053eb88064faa5ebc68717ad510e1e39176a35b1b3c8d645db8bb617642959442aacf0efc14982912acd5676129918e8f0318643c045bf8bce147c2df559b8b9a1f722e8c6b9019a17428dcc825237156660ea80a912d9555eaab840c92eb17c42c889752711565e10f88490db61ae28a5c21f048d40ce2b494dc9497452c26984d51edd281e27484eb0e2a1c34343903293fb292c4fe87f5140d565638a870d0ef9292e3fd87f71495564e25284e4ab231a143689136a09713a427686d30c0e16ba819c55b0aba029c3be5009a09640cc1639008ab1f13a438f870d0d12190489b81ad102125063fa8940ab1b0bcc14e557781fe01d40b94e1989d213b430d86d928f244da4c3ce192aee261c7e082d51c45562e27484eb2b131a3c2b05587a856425aac2c27f067252c2ac1c46d0d715606a628354aaff186c2759571904a55c24bac94712e955f627484eb2af70294abcc68f0ab955de70c8e331faa0b0c7fe557585ea47aaab9c2f52a7555c60ea866caadf0774219556d86861f2aab5c28b073e0c12ab4c45128a5559e21582ab055a454c8528478aacb0a2c2035563822a15dc2eb49418d8e250431755618da21902aafc63d0a312a1e0888107150d557637691010469556e485841caab310343a19557880a1fa4407510780961d14883555597621fd45db535d8ebe0b9c3a0935caaa70ff423c555186220c4c0069540aa9f09f413d847ca79303149e4554d8f521c8a9cac1612729552e03280aaaa931c4418a554784f60c5c38d8026aa8b1d2c14e55438e820a72a4fc049293d5506384829caa7f0594135553d818a0c42a9dc7412a73012414e553785f62e02a9ac15b024d54ce3af82b4aa631f841de552f802a0c52a96c74105ee54ae021829caa3f0bc4a8f552991ca229c0415527914e2392a92c7110f95548e3af8424aa431564057551f8ebe0ae603282b8aa3b1d8c15a551b834649caa8cc0cb06a5545e03582b2aa2b1e243d85513808202baa88c065056d543e03282b2aa1b0194a85c75f056d542602b8086aa0f04bc02b80829677042c0838b3aaa0b0adc00d8722aa070bb403295018ec60adaa7fc059055150ce396875328660a0aa7ec065004d53ee3de8722a9f301ac21954f78182048aa7ac0cb08ed53ce10886c304592f162f58bc4a9e319ec37753898ce24e22a77cbb709222e827f4c7632269391e01a82809c23384416d82d91c8d38467f482e51c214fbe0fb93eea9db101c31e8404a9d701c403585d6a9d31e741a19162a9cf1ccca7390ed0f6145f63cb876322f9539e01a9050a9cb449c28b80450609538e37c86fd0f613c7ea718f1f07ee3f6aa71c3e707ca3c3aa70c197089241caa6fc68d04be4622a6ec51f0bce1702a6dc7e907ad5366a6c8cbb0bce3312a6cc5e30bda32f2a6bc7970f8d535628685aea5831b6c96054d38aae1cfc0228518a11718bc84591d0a9a319e42f386e8a99f061c0648026a99b19e437754cb80d65172a64c1dd0982095c12654c78d12025c0d58204a98b0c4c18c80c506b544fe3f0913ea987011439f85570a2d53063ce8747068e1f2aa5fc345009203eaa5ed4bd1fc63f041668e14a97b52f416082d91c4552f672082c3200d52ee008801f01e5522e0b6860e9c33386416b82cb05c6382270cd48b05ba0b1470c548ba9163832a5ccfd9066e3ada8acd15901e952dea5b831d065a3f32a5bcfd50646404aa5ad4b51d620cb474554b5866e0cc47ea4bf997f22e02a59c40d03120f6aa58d4b1064e0cdc7e754b19d460c8c74654af82a205a42eb54ad801a00740d954ab8016005c0d954a98476032409054a78042004c07d501da94e40741938ec0a94f0ca419e8e9ca94b0a4c4048406a94707ec05554a18032006c8d8549f8e8e0a72a4ec8b712f5526e1298248a93303740a554978e960a6aa4ace6b0646399a98cd3190461524e82b92b6a9231e8c189548f813a52360488026a9170b447de548989620a947a75487854a3d32a42c2f30531520e00e81b8a903415ca1d80f2a8ff046c3ee547d808e06e2990c763264151ee35f86e8a8f3217c35c5477898a490aa3ac11f023a009aa39c07d289151c606280f4a8df19f42f9807d0dde460494b546d809a191a9e0c6ab27821912a35c81d169151a602680510c81519e38a871b0fb9488691086e8a8cb1f7443c54638e261deaa30c7590ef6517e38487dca8bb0aec411876310f1516e45493c392461dd2915c96922fe48aa488c68717e624443f8819127854db633d86c110b64db2a2cc22306291a5e46b894f11aa1b8c084851f0cae1a5c2e052f381ba1b3497954538d0607b2915c68320c248ac0f654518d0a1b44a2887e920a6514a9e1c81d2785515e3a18810a89f44dca279164a8ab087c133545390221d243205451a2ca44dc0c4944f809e06c2a26c6a90d5611ea3f3c8470fcd512e47882baa89303742f78144a88f1844a20860ea88b41c4a22824f21461ad429585d6a88b19a40ed85d7288715dc01354418d0e2442a1fc23706ce107aa1ec7110ef550ee023804b0c81490e9349242a5b711ec96d8474a487490c850d269049a092c0ed90a0a87302640468026a7bb01249ee543781820492978d2f123514cc642e80df266150d633e86eaa8671dd449188e6a863234482e542f897a087c23c542d843e092aa15c65f0cd2) (ReplayFast.packedGroup 6 0x20d2b75c84f2bf65ba623d96e78f4e15e2b72c5e52109259e4b38037112533de1c9843f039633dab71c3bf2ac95b862f285c0adbf0e240b956dd8d0a448ab56cda90666375aafbd6ad2bee30fab6dc68b0a4617f42ae56d983825b0284ec4eb21395b5e3a28354adab11342228c04a3d307c43b591e8a21b17bc88656d38e8a1cec2ad56d1a1b24d7ab67c92909b5436e86d8146ad9b064493a56cb8c024fdab64d08f104a59dab63c4b518ed5b1640e843f10695b0e05396b98e761deab3ac28b074259d2254c4a92d710e2e1c58bfead7b0e3c5e641ef83de23529cbd6bd004d439e4118878885b12b440e81c1085a0fec1f4939728a510b640e81c120c2439c21656c1872633dab5fc5ff20f95af684782ab011a04642958072ad77029c2b156b9895a311ab5bc4af096a31e2b5ac0492c4d4d1e3839346ad670fdc7f356b18e1a1c7c40856af8e3e203ab56d5f70ff6335ab55c2bb0a521d8c2ee56578e0e595ab54c70f0e2e1deab53c70d0e2a1deab52d3df0ef55a8e17d85b906095a8638a82b68473041c11c569f8e1e1c5c3be50e787ce439ab4ec06102415a6e219842b10420f62b4cc5530aa20c14986c05126195a5e28a8513224e011439f8304ad2b195c3515693889a111460856918e121c443be568f809a0a7ab46c5590f055a2e0538302ad130134b16568785161032a59d4b3080d5a160608120ad0706241ec56818a5619b2b3fc2b3056a01bc478567d8d0a448c9389560acf70adc037842eacf3034418c56778a4e1e02b3ac08d05560beab39c27704f60d4a2c8c30526e659b22c6c58d0d261642b38c28b06a559be4059266acdb0c1417d875f20d959ae26f8f88acd312fc272566785164f1ab32c4c309c9598e0c48478a38319d48e056618e8a1e6c3e3565f8e8e0a7ab2ec79910f1596e1a996598f3a1f1ab2bc7110f8d595632e865f085d585e32f865d086256dcb0b56538a4e02542b0442d838210b2b28c7090e322042b27c1090b815936b1b9456ac9701840555645ac8a3e42b24c7090e32203ab23c74b069654e2721d04d1fca0b7472156459e12079c7025643869a1f32b20d64106a957c617e95f10609590638494c4ac7f1d24025889cac7b0d3c3e6563b8fd2580ab1cc7430e8a191ab1bc70b0e321f1ab1ad5b7236958ce2938562ac631fdcb05562f8bc651eaaf0c1cb2bc211148c09452ac5b1d1c15040f7818a03da992c115264958ae185847aac53442c01356278e960a7ab12c0ff02e5588e86c8956ac431d0c407561f888a20744b4918520c2106c3f883b30811587629585dcac3707c42a08f8cac33148c3c056178556009a97ad2f50609585633d86bf0ff64a12ae5d56b05164bd697a80aca03f572c80f561385160bf2b08c7070575037e3d680df0b1d583e2f18cacac1b303cb05c67b0dd625cc4b4917f2579582608d824aac0f283c5098026a5f7158497d855ea7cb1d149f256058a46558a99dc81d267557d64d890930d9619d43fa862b2bea20e2942c5ed09e24a1437456038e962042b00c5d90bba148c30955ff8e864fd6a6b93f50f8d57f632e9338abf7213c865847aabf3114c2268b8c9c9b113472655f78fea1fdc61c5267a4ce4592afac57d10b957ce3a19580a4cf1a1c93355f180ca0aea998c9b1128a1b2c3d69330abdf1dcc2a5535b8e124d6aaf6c27708092ae62f68ab8abd7041c55355e98ff618baaf3c68303e220dc03a876b060557963f99264abc70a4c20655e18d7e50d2aefd5df088a113460755df95f610e458355dda3ea4604a1a55db8f561fc443552dfa1fa0812726d2df0caa3932aecc00b001a0482aebc68b0bfa391267bc107095e33dc11b55d5872a0e645c050e389b6438c20d41ef8516071440e8969230a07bc830841b03221fc41d9840aaba70f6421a4e4d8d8a39329d4c68b0bfa148c2ad8563008a4ea2ae8c68308a220da8eed1dd08723152ae7cfd706464052613cc270fee1fd46104c27984e1fec65955cd85160beaae5d01b105a4082ae4c4eb0c3619b2ae3c6190db2210c82b55c581ca03ac013524f8d12069492755c3884a1ceca9255c1878a56f2adfceb70c523982adec1cf031d56ee32c8665040d4cb632e932cab73074c03955b784fa09e421855b58cc618741ec8430a2c3196c8b055b38a4e01caad8c0a52b2a562aad7c5630aba1cfc44e55ad9a5219b241cc6170d8a258a419c1ad262d192e419864b107156ae0ea9314928319d44a055a9881a10143f483da93b7276c4ee8026a3bb19fc36284f10ff64772ad3c0a904054a762ff929cab4b209440f83d6ab471a2c2fe86f6a8071b2c2789402a5bf1a0c0cd92deab43196c37b55058c021bdc32d865f0bae1ad412353d98d8a4f629cec1db030a009a0f7c1c5103a1a0c4b4917f230a486c0f7841f0ed601d49ce54e784f25412a19c2d728650cee19d94e6a50307149404be18d062f8294dc67925351e2e341878aa4d719ec93549b784f626daab6c79d2ad9528e39e9054a27f0104a5143e387c644fa955c68725554a1e3389286a6d313249b4521b8d06486a94bc683252d557e3a4955ea72b0bb49ca549b83a2526a9f7c06327dd52fe06294bea90b010ca42537781960c42972c1dd25c90a16263937684df09bc1424997806e265aacfc7eb0e321c4c3ee87ed10f149ee33886bd24f556760e8959caac3))) (q (ReplayFast.packedGroup 6 0x46dc101866903224be2bd7d7a718855eaebd59122af5b46dc0de821109a608cabd5c67b0d7e1bac4b790d92772419c6244c45a0ce3112bd4cc032f4f419c88089a4adfb15a4b7e53b9814a4ee2b7dc43f088e5bec8db57a5890631fabd0c32d2865448e891979f90f614daa1fc80b2db9448ea1f8b2f287e448cb9fc4931875448e29b943f08a21a0c89184af04224f9c0c8819921be334ab95c483192150febb0943f2cfb124c57d543facfa5d848918537134a25ec497896f12164364a1f843f095e5cac583543f8a6e12bc26d972b160e072c40e943eae570efc2649103104a11d410786b5267208cc11a81bd01fe10d494e9250acfb5d84a2cc483161d2b860888ae0a80b4d6443c540384fa09ec23a51dd8c0a5cfa8e9c80b23a5448e65f9761163d43061df93690992516423a489583825caa365c3bf081514debb58cb90a6e448ca6f88828a8f19ec46897328a734fdc8a94537aed6329cb3e88832ed61b8c36591230a8e5e8430b87f50cea225486084f118aa477431581cb103a2554a01934f12c22a6428f85390a6e028cbb98cad0a2a180472548958fea1b2c62a80a50c1219d430b868d0dc6072c40e8895280a1dacbcf50c1aed6327a4adc28b2ee9151e44191230d1a1b2cbb581d52b565e9433f97a10fea13c45da862b0ee6256c10590c100ea151abd2d1232ed607548db8c9eaf4720942649339086a494423f57a1acfa5dac6585405814a20c43b591b70cd250122a3c67f269e19442a35123a2465dac58d567daed6448c4418b1b2f421f4430486d10d0a06b4b3e90fd04055e8624f8c24af3f4d3c4cf84ef12c214742ae579d8e8a1d0c89b579ba0b6315298ecc1b170e4c7460256258fee4cea486c1cb096e243482d5123aed6448c65c5261808e06ca92fc95111b608c2891c1c12ed6220c89191890cbe1a1465891ad093e12442228c2518f646e462a519381fe175a891c21103825dac8918cb1235a423493091bf0942114c06a807512aa2fdc5da90d9074258941185123aed628ec51b88830fa21a1436886090942327c5fb863f176a124463d9123088a113462a8c25077e4da4b3a828b24be1012891c3a10c12177c6538683093e30941459123101a464cb2d835aa32718240b1966ca2471b4434291232b22464c0c884ef0e8a47d41ad88bd01aa4ae28fdc4c926d20efc8fd9338af331d143e4579785160e841ad41ef888a084425b81eea16b17ec85a5795896a2e82b68d6d112dd4b862b492e0a84b2c44a128c9aaf2705cc07083a117ed5e463b98bb4af1f416c626578d8ee62f32bc5c7110f915e2663f85e7190d5d1e1d19668a26744cc4d4444b88965d1abc3d1b10cd958d60ea8203265a58d2899d1332e911c7638e87c8af0b444c2db57838a1e16c2bc0c6050a0616c2bbfc805255d462e360918aaefb17b42c455dd8d825772bbdc061004d5de634786050ac54e9633a93a4a63b19fc98e57778382072c58455c184425702991d3230b615dbe1c98ac6aed7120c24c976b087e5dbc637577581460e84105830505f6074c8535773813a06a4101576faed61144227972704221264b92882516661a3491881d515de37c499a957f191e56dc5d581910352068c03a80a3012219d436480271552041c2578393046a234c46b88c9212622d411691d10c5a052406a8c8509de177c3699298aed75dac10884992ede5dc46374fa58f063ed478382290c5239e47d2932f8b424cbabb7c4992e4a0e2425797692ede0a2c637881d0396419c46a8969230a106c20f83b30546559417e87f10ed6192abb8c4ad039646f20f7c1ef245d5dbe24a8c00aedb0e3c5d5576baeca12bc2648f88aed30e3c5e857678c0e1f42bb2c4991929550602480c5068a550418a5763837a5ca286dd0db04695d8625791fcaebf21644b1575d901a1434323575b900a1fbabacc56f0bf616d2aeac72d051147c65078a1323e2581a1cac3952baa29f2babc7ad17cd5d5639c8288aea7197c8dc575180d60482ba7d43b01e95d3628590fd287651a4029524b8bc2492aba5c3bf26d211d413d9152ae9319ecb9951c18d8e4702ba3c7730c955d1633086b8ae87140c343909d011e1572ba0c45127cd5cfe077817aab431b4c2fc95a1103112162428c16a3e3454c8f8573d87262a52b9dc5f90ded5ce630487d0ae6f1a3437b57358a1a5642969d2d312e55cce36086eaa7ab19ec9ea573183363882b97c7dd26714aee32692ba8b9320940ea93390b9219b23ffc6410ffe4592b96c4af04694c0628e9300ae570844b94c4af04655c9e2688882ae4b12642498c3eae4710fc223845115e55c863728882ae3f10fc2288b08a4df178c937571d984a112c5da571b89e25c4ab8ccc4d08862eb254ccc5508862ed2548ca9108722a628eecc55184a327c40e91dcae2f315421c8c24ae2b15a4b7057138cea1b14315571183a659dab87d6eb0d715c366dd8d9d027234a2b85c7f519255bbeb7793f318794936413924cae130e6c5e65707889e10fc5cd40f7868a03da956c31b25595c1687e8208ae0720942649338ae03075410456ffa67223ec23d56df81fe5b7ab7ec1110b815bee0ea8c0cadf301d410152198cae25a490c56f78a4617fcad756f583aa5bce0549098ade342742b056ef87ba4fcc3fd8cd4addb20244018722a69f19d49a756d7a24e5b5c28b50c3a186) (q (ReplayFast.packedGroup 6 0x8440e088c312de436411880ff12e645fc4b888c90a6e1a0c0f78e4d03d653cc03a80d502e60e845195205838207ac03a97c29c9b1b6464dc1912cdd28ce5fb80e1194d28c6bdc81c103de14dca8c95e1193628cc5188ca5193a32bc05381991c9a5d8c61192e72d52314a64dc537038208440f788c323fa4ecc4b78971094a4364464823101fe326c0539205088a30949f0d23329e603540b983a117ee47ec0708c4ea46706440cc8a2f145a3144ab39232a40b4ed46584c9b918625cc8bf8971212647f425281c127661a0c64b8c9b183606649f092e70fe2481462655e1aa321a0c0e081ef0a6e57846528c9d014e5d2c611844d032e5d8c8fa574b814e28cc34181c121be06440d7976323ea1114629882509925d2abb1c6cd042222ec45e90d9119208c411680ff2f255786a8c81c103de14dc9d995e12ec63092bc9c0d52f255d8e05382110382230c4b790d9046203fc4b888c903de14dc86f819120e653cc22280d502e65d8c62a55e183824ecc64b8c1b145247f4252880b2f6206440d795e1189a2094ba5d10b2e955ec68ce84b718995466341821103de08bcbd897bf2f8a329463c8c9d195e308c36680a703325adc91793e711a6111424688c918a62fdc11683a12cea0a2c06a812b2a3205cabe2c1c10422230c8fe896f12e24364464823101fe31c405397c12f8753cc06a817307422fdc24680e118e55f060cc96c6af7f07bcbd8853710861a0c10886d92f7e28cc5188c79193a308c053880b21be0644b5b93e7088a1234629886b17ee4abc1d0828b0f764dcc18257bf83de5ef68fe84b518f55eee0cc9326af7307bca7097b7996a1b0c45f8bb4af6b15fc41c57b3a84a114c5d657b1838211349cd848918f153860e081ef29c22ed465a8cb12f5f114c9da57ad8382084491791fd11aa2ecc657917f08a646a2a70c1c103de14dc5da8cb5193e114c83994e10322437c61257ab814e0e848ee573f8a3e04442e252b18db618140538bf30a0620042af877725624dcab94d1650c8e1a1c89356a9904a46e48fd81d909920e84902956722162194ae2835aa99b143c3234c71896a31c2a52c6bd03361fecb0552478bce32b2841d6a92105451e3a2889c95b311342298b86840b11145c941ef840a07bc56c8537228e124c43d8c3b2f4e303a8a3c4950926028cad593170d1a12bc0c88c3b17b60e848a35219809a06e28a3c211134a25bc4b890d9119208d48a394f2840b07bc29b887b040a2b640519219262e06448cf8211090612549238be70742529290cc67f0dc6072c40e843f20ce37f46ac921911a952966358be718ce0a2c99382fb060a317c2dc973ea48f12bc43d9773262e467c05181d515de491c1d08beea48f20942988a4b248e0ab421094a50a32533426c8dfb1ee614fc3bd8f76a99b19fc6fe8f8b0a7a14fca668c90adf701d42a4442d8e660a0a0f7c53710f6084456c96fb2e525eac6358b2f085a5dc461d8495071207bc5ff57ab887e11445825729adf62cbc2418c9109921144b9456fb934a25bc86c90672df65e36bb08b06adf726944b790d904225bec223845115f612bc11981bd23725162b7dc483095e24b48fe83892df62c3abb1c3a123f55cfe0778172aabf013caaf5729895e3e228fdc82523f55bee2648a4aa48f0c0c92382fa97bf24744c74ad995b22f7cb94853695b35bec5ef8ad92e7e26944b790d920ce2f7c5ce573f95de124c5c6572990f62f32b7dcbdf09062ea2938c64124e24592a66d4cd241b25bc4b990d912d2483411956bd8db603bc3e29758a3cf013414c4bdf889e0814298878323cd2b6629b887b040a14c45ef8ad90f063e3c3b98ae7179a507c5c64bdf8a6e210c5ef96bd21a646e42648825077e077c43c950108555af610285310f065af4bc68f8ead7b5af4bb08ae6ad7b26944b9896912de436410282110cfe1dcc41b86552e512f7eb95848317be2ea2ae0d2af25f341ac4354ad9888e113c2288ad8a24710d43b194e6840b14dc43d82048953068cae04205840a448c97c84a92e7e4eec108868f236e06f4257895b071646f421f849517c912a6108820522464be425497632df65af4bb893b92f5504ae0b9817b0bfe04aabd5c49318195d8e1088aef2e0e5b7eb5e977118d5081689192f9040a26944b790d92f5908164d2896f21b225c44648211014a08140c894f301aa12bc49696df04690816108868f2ec60812bd4c68f03565d32bd2cbdf17195e8e412861f030e06244da97a297af0754264882519164ce4347957f109218645eb86d90f0259dca6389b50a4a454c3cf97a3079a1c8a97cd2f9197d17360ea88250992322c99c88490c321b64344957f0cda454c3b0852f0b9a1ae297cd2f9134a25bc86c906718b54be6254912315de4be2ae3c3cb03714be62498c2c991709f413c8434988b132441293390c320754344866d215608140c8957f298e1b644248c4502ea05e406a95c701f60d3c1a0886b08f611d410793bd1002201c13e935929b1311634486190992172430544a9a2465e9462284830a6e4ee4108868f014a1b8c62384a90396207421f90672ee241a424988d5071230544b4918523ba467c20f8c8b0c2e19d432b88370a3a1dac16585630ac25a645d34c45af4a120c249853722464ee433d868f014a5ea48cf97ab2f5e18144d2896f12e243648498c450d7a) (ReplayFast.packedGroup 6 0x327aa68c6590c3e534401354e18b6e16cc2b78610a9a30244b8054258be62acaa0ec3cb2b79150e49f89690d12150aa07c27d2bd94f860499098a74317ec9bcc56f0bb14cde3e2886a8d7b1af4af4531d87420a2cb36840ca6170704ab44aff88a22bfa982c6bd0c554bf630f861d07b54b4e2b797450bb949d61cc8be6a4d717ac63146a18bd6042434ec94921b21a8434e9304a467143c320521381661e0c4c3520da8822fcc0c8940ea417138c18251fb8b4e166c2ea519ba0fe1dea84ad095233546ce3ba84fd126a26128cdc5eb25f945be08492fd212b194c2e25087896a462a2c9c2190b25328e2b785f7266531d603e8148989b11348fa4c45ac4625ba5c3c5eb0d7e1ba44b790d91292234256cc723214a466a468c5690c5f04249824593820e4de20c7c3cb031d04564af81150146164c56c853103de1e0cbc8971d1f1d14de2f392d329a104564af8b8729be07bc08a8cb4889723443744115822a164c0f78c4c822b07bc5c38ad90cfe257c927853708964c5c0c881ab022a08443618c450dd104562ef9247147628dc2b78c7127ee0354013811502e914de225859312be07bcad586891899112e2c98ad90a6207bc3c197910a6e19fc29886c30dd63e3c4b98969263a0fc4225453783de2b64bc885310f06164c33f895f03aa14dc2ef86c30dd2358c4b988250c5e31366588a1998423092317c67f0d1245bc8d9453792be07540f78ad92f2214c43c185930cfe2e1c29b82110d861bac7d589710bce424c612971d195a2fd4906856f196212d49fb94c70b9a31ea2c9c95f170e537c0f78cb50b262b6433f81ef04221b0c63a459392be2e1ca6f81ef196a257c2c980a3012e01d40ea8537233e2b6433f8531170e1b6c0f786c30dd625cc49f882515de56dc3178a190bbe17ec33f8bb5195a1dcc9054a19812e4c8c27686b50ae63132317c0ef0c5e2fdc2468a18989b31348da81ff24e518be06a80ef01ce31c40c8963507821014aa284088b27257c5c394df03de32d4108895f040606a40d18191266a196464e81d50a6e2e1c8cf8ad90cfe14c436d81ef045e1b0c63886eb01aa25bc4b890d92126328c658862f0fe2164c5148bf7091a2bbc63d45938db6210c577886b0f8a1efc2c98bf7053a1ae41938337044a033c7994ca3ab6e05d499180ff09da15cc11a8027094a53e2638c6c3210e53ca4d0c9a10c5d2b665c3895f29be2b62626d3351be2025c04581a3004e15cc0739322983b19940e9919897af14a43364b878a6e07bc5c3887b19692e1e8fd86e517ae31344af81ef170e30746518c21a12a417260ec1ef12be1b946268bd723f62e1cb0a8cb0970f19ec60e8c210bda1afc99384f10dd206444b99317127e31c45c351fb83de329c33d86bf0dca2f5c2f686e903de47ec4b790d904225e6a225c44b26762e4a8fdc1ef12be1b945eb86892b561a240ea8619104a19b428e9791194e19ec2f686bf0dd225cc8d9c93f0d124cdc2a450d1809e15725ebcbd703de32d25ebc1ef12be2f5c0528c9e97af2f5c0f78ca697af2f5c35f867b03de084463ac6eb188b25bc86c979a97af313429b884312be07bc0ea8bd7193e1a3c1018191188a5e8c0dc804f18ea32c49358c2498eb177c868960e988b31340f78c25183f122463d4bd792be14dc60f8bd71889307e4af81d50d12313441286190cda147435f867b03de327c4da86eb12de2524b0796fd183e122463a4c4d83de313465a4c9d8cba4c2a638c7732df2152a626c6c315b219fc3758973127e14dc4af919f03de313403a80a3194e17b433f8cb1176a13c4af74c4d83de329c4af8203032214dc8cf81ef264e32c256cc1ef246632d4361867b0dd625bc86c895f014a1a3c99a821103de5e6a519c48d17ed257e519853710f6257a513c1990c5d257e4af81ef196a07049d98c2492bf14dc0f7895f144e5edc5148ad923f632d48fe84b718a9306e25a8c4095b307bcbde8cb494531f140779796944f07044af81ef0a6e2b6451386051452538405397ab183647ec6388c4d1186308c22692129837029c0f78c1b189a230c62984452839306e0f78caf27423142514c95f0a6e07bc56c8a270c0a28a4bd58c1b17ed31c665793b31841306e0538c1b189a230c2468c78989b066436481c1042225bc4b890d9119208c48d9822c983732bc63b84b523f928a60f78ad92f5a070451497952f5e5ada514d6c72f59289e0e08c9d1452289c8fe93b3284a5ecc60d8445189a5aa46384ad98382257c0f7853724ea1814a208bf3140e064440593e125622b64903907301de308c24d8bf6a7c3004401181b0a4eb070436d8211193a230c8fe93b312de306c86c880b18e241dc3e287b921825e3a4afd79f12bd48ce0f78c9ea40b202c83b4a3383de2c6a4afc1ef12be2c6a518d05701f5257ebdc8683038208440f78a31146648146528caf033213c49ec8cf512aa257c06a80e121b2226c5fb823103d60e84abb5205838207bc9d9920518425eec60e520583de1a0c90282110382230c4b790d9046203fc4b9917f12e223248fe84a52a3211149f0923324e954660f78683240a08440e088c312de436411880ff12e645fc4b888c923fa12949da81f100ea546425b8c50aa33103c9f0520584220704461896f21b208c407f897322fe25c446491fd2f824812519c1ef196a07040f793b3184a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e44a748edd2fee59aabfcc0492ff20a7417383a51e9a4cf48598edd06e63d7abfcc7090e8e3e44194833d1ebe4e647384a33890628cabfbc37706fa3d7c4818f4cac7358e432391650b561a1c96e57f58ebe44d2aa6c61b0c3a1ab4357954cafe75fcc78083f11e155fce1f783fb1f295fc639f85188f97160429e84fc8a27154428945f586361f2a2dec5bd0be95fbe18d83a892fb0ce44be57ed88b211747b057eb8f1e0c22bf4c741120d5ebe07980c3048d5dd600a800d015d5ce61a3952cab17005400680aaa96352c419e83291d051fae3f287eb081506860bf81a09c3300c470c8086850f1cb414343bb88260eeaabec2c1050d51ae0ee925f0d6e093a9edc43d27b550ae0888237839608da8d5c68123554ef6347909d004e024c2ae533f8436091a468c1dd104a4b2c21987db22691d961df91a3085e1d9489a46939292436410888d08c0318043495299814a1a3c36b850328821814bd4855d034a42740739298a3bb081c99f8202864b0c9485f47498e924b724efc40120a5277639e881092b715d42ee489d802e0074092417b830e0892095c3a304ba029484b81cf113a074c4ad95b12b8a05ccbd7820302f64774095800d019606e41a98357052e451c4ee887d2cad256e12e80a50406425c0ea81cf02f61a3c4ad9775051a06e244ec17b04ba02941d191dd0e1e1c5c008846d113a2776052877d2b0d275610886c1903a2432236c27704f20bea0bdc17b04ba02941d191dd04ee09e438b870f04fa425c10182fb035a1df4a158987084e4f2c4ef417b84ba5ce4052924f07461a3c0bd801b004255f4ac595b10bbe1dac419979304065ebc0c8846d2cd2274c360812b01aa533a4e9ca1b14a2122c4ff46c193ba274c4ea84390d813866a93826e88db13a401086d909ca44dc70c8865041e0894236835701aa4ef4527417b84ba0294927817b2b8a074c8db52218cf64882360c67b0d821ba44b98969106e192c3fb946aa99f1b0ca7988c912e21bb298cc49f181d4316108867b0d864c620bdc87d014a09741d1817b0c12177c0b9924f0c32477484b82032f5e074c0ea81ad0356533c01380cd01964312bf3c67b25054316b3480ff09ca0d5c2528871218a595c35c82bb0d760c0c3b597e716b6557463557e7903a5f9433d86e912e625a441b84392aba2d42bf2cc3b19b2122c648555d84225572bf1c25d014a080abf0c257097a1392befc25921795f76bd697dba93a051abdcc84f239e15bc33185b50b964ce2bdbd7b72f710eee47490e129fe1bfc1dd44639f123d7c2318f7c99f333e441857d990fa124461f57d78416081c0308041299d5f5602197d38e820a7a8bec5b10b6e45f443c52df8d1206ac96f57d18fd20f52b47c4032d1d4316862804d2cbe0a7c1ab87092f9f032c18c57cda3b65b72746c061015a00340924e859d1a3a12be5c4cb043e5f26427970eae9b087c4279175210211eaab3d55305f91526a2e94cb03b6093a0f2c6810ca607942a451e18d12478281fc6872e993f9e25d8fdf077e11d42158405080e0ab415591db101a201418787229fbf12ecab343e587ca3f7c1f6903e87cb0f7c1f28fe6af8f358435c4cbd8bd632f2be2caef04c95f0e3ce879908f55f062ea85d90a560482bdfc76307460e9486e8015056d5ef605c80e2af773f447f182cb1f7d5ee679a8f3905c23d02746c32d06720cdc7594e859d1a0ccc19e8e849d1b3f5c1988e8caf6f5edc16b82d31f1d5ede7bb82db1edd5ece7a38ef90c523cf29a8c8f126a15ec63d28312af5f07441299096a2bb17dc8ae57ad8d7e17c437649658dc21afc4b25505830e06c263ac5f318e9497e41288788d27046ca8282590d4e1aac2eb8669048d170e2f5869312de497c2e157ab83a20954126472780561c9c2c397a38a7e13f2bcfc3472c595e6ea128cb49e1f3cb41fc8f0eaf331e748b1579583324f9abc9c25d2b555e3e0e093b2a71f4e3c204576384161394ba5c06505da0adaba2c6c30dd559ee2158713104259eab3cc1df085d1a4e4a490d922dd170e37686ef0d26170aaf6c6c10dd91a56af6896f0d29598600c801f0241541612c9504a79b19c49e6541d84425072982c67126094c4e4109312a7b3165cb3046738ce64f624fcc7a72cf124062108467120227e418c522b888a48aaab3c2772acd422e364908aa9031864a4051978cfe465a95ec6832579244622289108d2f17a434b52a38cea4a8a728d4031ca132f62f98cbcae275e642d8564f8ae21ea2961c3ff0fd2205a34ac1090bd65c4c37786950d26192411a92c32c9d170e32685c2a4bf1a5437645c38212497c2e15095821217acb8986ed094a25bc43c90d912921f4c84a571d85de0ebab89c5eb0dda57b44b756fd8e96205ab7cc7412dab01341505181a30207aab63c743102d5ade1e5842e9de713b427485b69cb7396c09d8ef2ad53187c30e83d6acdf19842eb56358876136ab11c11118c558762b7961ca48f491c64f55ef80f657bab02c67d2bb957be22081f0abdb252486c8109046e08d4329926cabd30e4c54e46bd8cf61af2af0c0a92b79576eb6a8af508722c022c4d7132bb61622ae0c5ff2c0903de02480f6ab7b1a3ca158208989b19ec626557785161012aa2c4af23c94a269448592aa3315cc06954f9ab82200c39188092b814e4630d9390a71f4e3c2025425a84a) (q (ReplayFast.packedGroup 6 0x25ec45b84d11fd6052406a80db01ba01d45f38c5f1106213c3e286db08f221acbdc87e913be42643084ad98a8631ac361810f03a2120c62484cb2a6a213c8eb8a9d01fe2b643768971212612642498c6f181e467caf48c671c923faa56cc10f2a6a2a740e884cb23ae087c5078a130be649ac62d811d023e2b642f88c5e95b3148c347856f194641bc43987db136a1a9430f8ad9004e141404f855c9fd75f6c3764e4981aa036c06e8be718be1f1436d85b310d613bc3f893049c632154441454390f63922087c10f18d6150c43d8c6e8a87150c29949178d26231a2a1c10f10fe31aa087cb5b021e150cc27985d1fd61b0c5078a131c625d2448b896f21b247c454e90950b26318c62484bf288621e42069359052e4c762508be6a3e30974bf193170406316c5ce950f0f061dcc7c78fb51eaa1fd416382c118ce3ddc7a086890c8a0e8c87b4e31b0ba19ec7f58a0f1426245c2488c49097e21e43e991f10d122034402935918c6588c2e197e71c622a728f8c7f109223124254974912f622dc4b9893f12d2245c5078a1318ce2364250822917ce47c454e81072fce06f498e8c5b301a426298ec5f30a621fc48cb8147028a2e741c48075051659b28f8c25d2e8d464e14598109fd7210c637884f09223122718c25d170f06f41034917ae9225c4849819123824c640d68c668a872d6c62a8543032212bc36182110cf62694249896f1c6231c4607849521b2479406a8be7046a4d2c5ce828b01fe588c54e80a3074205dc17d830506b617fc3af96b88a8731545ad86c3042212bc4d2849312de38c460790d923ca4d4c9a58b9d037a2a74b7980a3092a4c745f3453389323152087c6e516b6043c63385330a86315413589172659150e2998a9d0cf6199c331866b0cba1b941088a0f1426617cc2e919f18de0824ba4807512e625ec45b84a109222f9c624884f097e12a4c068c5b0be6150c62f97f70c262e1ca2486a72326318a2a1c6d70a8643f48f8877301222e72299c81b0cd619742998c551fd6617e0d6985d90fa48a698c8c6e9fd71974335881b0a66315412e932c8a6719ec4d2897312d248a429988350fe2245c8b286d91c9312646374917835a224e2498c0e8a67111c10481ad181d043e33d881b0cd619740878c6f0fea5d2446c8973032225a499682090a662a7412e922918a914ce32e866b0cf62d6c372810f18de1fd446c819110365d244b98969274a08249968831093e303c2488c490952213c4bd88b7127e25bc86c8195250e00ec27786170dc6078c5088a0d025a617c13584d11c92316c2f991970a662e7422a89610122027448b81c92c0e02dc4494e498cba19ac10480750ed612a43338a0f14265bcc2ad980d173a177c5f382e11c33036c0a5410f8dca2d6cc2e810f025a21f4135410fb0ba210c33d881f1046206c335865d153a097462a89a512e625a42418c492452082462a8493181e26944bd892f12e2424c33d86c3141e284c0c888d918e218b43f8849517ce4194a11907718be21d435585830b0e4c9c25791e52aa655747248feb021e3862914c0a50146316c5ce844f2451617633d974512de4364c2e8a9d042221f462a934b895e4d2ac2fc211094a4d2ac2ec87d02291e863d08578ad9f45fcb67585b8c1e56baba1c5070d6a1aac30294412f024a640c3950501ce5d0c8ed58598cce1572283c6b50d56181428380ed0b61615e10f8c4930ab120c248984f18a94c6e36d87c52635614e12b918f30a33124248984f90fa31bac26d4f3045a2d6c10b8257231e3122872c74b08ea0ffc87257ab83a25eaab47c74b2d1d612e13e827908555e8e39597a2b093087c42784cb08f51bfe37f82a8a1cf0ad4a8e90e6b08f1cec3e358458dae140c2d7536581ba4d945f45843ad52414c3f686b8b08302a484b583fa7e20d4c5fb493192621baac1ecfdf23dd60ee1df84bb234611d4203983992061392874d0e90f3a1e3418b5837825e07aac1acf4f06ea3e7ac19c60f17e61842bb8c2112ee1609e06180f4969b609c5a6583184fa09ec23f582f8c3a0f62c16c1d50866082c103982b80ca544abb5d76b14cd0e5ebb58a6c872b0e545fb8bb5072e2aca5a6cb4d16a560a60668124b04f1fdc3fd8b76b04b39b40978dfa96ab12bc25584a716a9608e8bd9404810b24ec4548084969b1fd45a6582183a643aa7ffc2cf1ffd607e43a866caf171c1cbc5581dac924a3a9ebd3d7158130760e78c1ca7af1fd49eb581b82365322c0cc0f90db6415ab59c46713393c3e78783fb2d653f6e1fc8fdab02f0fa41f2581585ea4652c09c18920a612ec1ec5811873e55ac17e980f80ca5172c06c093013e58ae01391532c5554d6128923ca8471b6c3e29076a29b08fca9a5051805e53fc8a6905084b7096ca11580b83a209548a5580983aa10bac03c44312195cee369973ab00b0c2c01350878cba5f5a10cc219210d600e0dc8208acf71fa4b3d528da51a1c8ac00c5f926f15ff62e88878af57095434697fd2f555ffe03882b6affb5f5c12457fb83a6024c84b41ed838a11140f65383a70621e2bfcc6650cb2082229bc6790a3e14dabfbd0fd24e151ee07480f1004d25962f1947b12ca25bab35d403109e209423d910b22a53dbeb358f6f063a0ccc19897f6acd759ac79c833906460cdcbfbcf911ebe4f24738566baff239c4193833d1ebe) (ReplayFast.packedGroup 6 0x1b0c8f1896f12e24364464894526c608c463180ff025e41fc03b822d18be319c0c8868722ca191436c84ef18de085642d858c84272a740878b07019a01f462d807500f200245ad87f10426317c5f9895d18ce4dac13242138422043c58380dd0426319c0cc867719ea01dc27788c72db61a4c631421381ba1b34108810f160e0704ac896dd09de064497791d111a6233449c8231128e318c07f858b0ace41ea066c07900122d6c108810f160e07043f88a9d019a319c1098c5f0d9a037410a95912dba13bc0c892ef23a2234c49e88bd119a24e411881eb128e318c07f86810b16443462d856720f1085654e821318be1b3403c800916b608440878b07038231ac13391e30dce25bc4bd90d9116e48bca4c84a509a60e242728c5484272a740048b5b00f20334633810f160e07043f88bf318b61a0410981eb03225b7494f8c6b127e50a2109ca9d00122d6c108810f160e070445d90d925910336108810f160e070436481990cee07ac45d88bd22fe4364464909312e64d8c03b91d10c5a478c63180d518be13bc635856f0da617e42d8407980122d6c108810f160e07043f88a9d00f2033463381990cee07ac45d88bd21b22324118813300ed033654e87f100122d6c03c85df0422043c58381c12dca31ac34286d12dba1bdc0c88265110231bc34186cf03d622ec45e90d9119208c4099822c80f308440878b07038201f409e813718b608c446988c900ee319cb728bf318d6317c56c96dc80ef1b240cc822c80132a740878b0704b6002463380cd0ada01d403c807d00f601dc09e8b9d30c6316c2ef821318d61b544594213821e2c1c33b8199142228342f8941b0d922324849822d0c5a084c10a8735275d22ce3f88a0f14261a2c44086f70ff6315411f823b181e120c624884920ee11e4be183c726e6157c2b18745216d15b60048c670ada613c62a456d8012319cc318e4909a203340878b070012319c0cc825b153a21ec635826d0be249ac62f811d023e15bcacb861f1a66339c0209606819b096c0048c67019a31ac2b6936b18aa03fc3f89863021e2c1c33b81990d922a7422881e9117a230484988b50c5a52940a484ef01aa037493a931b18bd15b60668c6b0012319c2b6936b18a915b654e810f160e01f462d807700ea0334635800918ce19dc0cc86c904b603fc5088a0d0ada120c62495e9115e22c44598949212645fc3168be909de1cd432981bf2db64ec4631926d045915b60878b0700fa316c03b807900ea19dc0cc86c91422283446388cb129245fc4ac8be90c5a194c0df856cabd3096c07f87f12bd115b627787352db6318c2e085690ada4ebaaf4ca9d294a036c06e8be718be1264a118c6ea94b2a74af4814697d3043c58381992ad103360878b070012319c33b819904b603fc54e8a11141a4e2493d897b0e6a22dc0668c5f09f6035406d8be7021e2c1c0cc927b09de1fc498d986289f705145f4807900fa01dc1098215275d03360878b07153a0024633938912f622dc4b88945119261540cc927b0cee1b2412d80ff1422283406e936523a213ec0a381450426085403b833310b6221448c95e9294a128a004c25b01fe1fc454e80cd18d60024b72c5f30be26172004c10f160e19f431087f1142228348f1897112e625ec49f917f116e4a7c62f80dd028e05141c8838d00f201f403b8b9d17ce00240c881972d0e303a004c94511921b0c9b292ef23a21cbc27f8213042a0022b70c10f160e478c4bd88b712e225144b7894901ba15a4b7296e120660514277851d18b601d4343855ca53f1fc40878b0717e61b5c94f40cd84b61fc436896dd019a15e643f8c54819b18645078a13090612642498495189231bc6078be7043e41dc42494230f761ae40668579023e476a8a5c5e92529096e8a598651892087c12d854318a96196c32848318a9619644091f0a21b043c583851d0a46316c340910c927323344a388cb127e043c58396e518be2fcc62d868100fa17a449c56e58d9a0374b7258638fea31ba9b5c7f5110231ba8a5d36b18ce452cc27c7f5309d452e54e8c6b2e8e6154624810f160e0664361867d0dd225cc8bf8c5504da452c0de9568a6d731ac54e9747021e2c1c361867d0dd225cc8bf893f0fe24dac62498111936317c5f9929f98b601f494f819103d207ac41681e4993760440878b070d8619f437489711192122460782170af612448e88c9b18dd61869118b9cb0231b648f8536bb02231546358a9d2e8e043c58386c30cfa1ba44b9917f12e21fc45078a13097a087c8eb824b0cbe06f4334866b03b6617c35486d718be1a9c8ba87d309c64ecc9b598492386303c5ce87a3078e61842eb87db26b20aec30995e30ef2559ac30ca9d01ba31ac0878b070d8619f43748971128a25bc4a48a0f1426318cc199085249613bc62d93730ab5617e0de865f021e2c1c89b916509de06440f592ef00fa617662f8bf318b5614636c86b8b02331ac54e9747021e2c1c361867d0dd225ec49784d104da120c624821f049657a4252810f160e114426d5747ae8e17cc62d57f7813a0822bf1c4ef03224bbaba3c5f124d641fc62f5671ace24c6256cc19123a1043e0878ad918aa5674c2851f1892231ba56cc10f15b22a74a9a8e4895b32b64724c48318912b6609695e9021e074426591d701fe087c096854318d61b0c56c85df0dda))) (q (ReplayFast.packedGroup 6 0x84e25e8532829731bc0a593188327043c4618b068297052c2b78c630ae61ad42b3810f160e31ac33e821303262d6a109cc6f0012283c509821303ca12442658c488427043c5838c6b18de19f4b99896f12920024a20888318b6131412b94dd01fe092a0f2c1af23b649e408b824e83270704b119282829748a46358c6f0012043c583849909223154624814b037a07045ad8257231d052e00484a117ce03bcbc08c5b021e2c1c33e973312e645fc4b48971136218640a5986109422f9c004849918aa0e8c2488c490d9e599cb3887ab10ba1fc4ab28471254d052e00484a117ce03bcbc08c5b093231541d184911892043c583867d2e6625cc8bf89690c32283c509883b0d72087c25f8b5b2506488c5ce96672ce21f0c3de84712362588cbad9404829321ec63541058d92289a004c00918d621ec03ccc6f093215e2004c10f160e1a0c03c85df00122a745078a130d865d1c2f985f124d6230c62d8c5f0ade148c65189712126289c63386870dae140ca20984522ba15742d88191229e0254060960b23b6303a06bc451257655a203cc0d718aa150c03c4101833219dc84540d790fe01e2050c1af207d01e6004810f160e2a745088a0d18d61b0c33e91e312e2424c5138c6700f2317c0508101020a303c0cb84891892087c25e80d718b62fcca20931918de2004424905308f1035e8f1897b116e25cc8bf893f0cfa01f40f581e9037a194c0df81c303ca475c2a2872b01fe035c27d4105820200240878b0718d61b0c33e91e312e2424c5138c6700f2317c36b897b116e25cc49f8a9d02922fcc0828c5b032208a403e91650c8e052c0a2865b09de143c1c480ff0a6e152c631876b0ee615bc2eb8b9d0b3e1684ae58ecd06662f9a0a4c101014200240878b0718d61b0c33e91e312e2424c5138c6700f2317c36b861912de252454e880b18de1244624821f097a213c8e786b908f2318c2b384012882042ca6e8c5a820b04040508009021e2c1c63586c30cfa478c4b89093144e319c03c8c5f0dae25cc8bf893f11922a745088a0d17e6617c62d807d03d607a432981bf038607942a2876b0e5613bc32381af08a62e7408280ff01ae08b41078217049e12f462440d781b2035c44289330a01041654e810f160e316c03e810118d6478c4bd88b7028a052406d83892b962f9a080c07918be00240878b0718d61b0c33e91e312e2424c5138c6718aa124c6078c550dae1264241849518de31245f387c52409033640588828143043c5838c6b23c625bc86c8a9d25d62d6a03cc10f160e31ac8f1896f21b22a749758009021e2c1c63586c30cfa478c4b89093144e319c54e80791936312203cc009021e2c1c63586c30cfa478c4b89093144e319c066868716b601e454e810525de13bc05086410202202cb064101843e01e463793190932100462a84bd26cd02860878b07153a31ac8f18971020a19f4361894526ca02840668b5b00f200248498a2718ce283c50986d918de5d5c98c8499101a315425e98490202470a082cb5b043e028406680790012043c5838c6b0d8619f48f189712126289c6338a9d141e284c0c88197181e437c4068c6f26622f9c265884f309211e4080c30b061a49e48d88781078a4272050c0cd16b601e454e8009021e2c1c63586c30cfa478c4b89093144e319c4bd88b700160034007850b020204146248193207e1b646378213032e303c9988be7052a014c03a80a129320e445ce4213953a03740878b0718d6478c4b889450cfa1b0c9b28e5d0f565d5c1369319052a084a0c9c21f141e284c8ed8c0f29b64c642498c6f18aa212425e8478820b043c58391e312e2232410b981123a2064481f4101819a00240878b0718d61b0c33e91e312e2424c5138c670a161a1c5ad8079153a03742bd897b116e03e401f804928764bec36c981118de3124080860f0a9e041407f8145028e16e403d838905f62e72082c73d0d561aa43538a0f142617743ac8533097a11e4a2687e927890406343855d0a46318c08596e0819b2d6c03c857b021e2c1c63591e312f622dc54e8a11141a316c309807d28920334014825b01f21d2401f80470636392c7098df309e6065c0c98101020a4a84144425b96b6043c5838c6b23c625ec45b8a9d18b601f4a4c94490af6184c06e80090d8619f44b89093144e319c73b826d1936312425e836b1d7d033654e80dd0af6184c0878b0718d6478c4bd88b718b601f4a249499019a03fc00486c30cfa25c48498a2718ce283c50980f524f239dc1368c9b189212f48eb40cd953a043c5838c5b00fa005400680ad1bd203144fd4079953a03742bd8c6b0012043c583807916b6033462d861300fa3b1c729803f015a037e00a80f4819b00240878b070d8619f48f189712126289c6338a9d0d0e033463786d922ca5f8c89b40cd8012043c58386c30cfa478c4b89093144e319c3438a9d01ba15ec4a288c9141e284c2488c49043e033434f905901be163c2778be70f56191489b86a909324c6462a81af097a5134aa9830b273a03d48c7821389c60d6a066c0dd0922312410f8687141e284c8e884a10322126498c8be722ca191462a86a909de142c25e847b08f2421418583c518c649e4b03811f23ad01e654e810f160e31ac8f1896f21b24baa004c10f160e2a743f8800916b607041088079019a01f462d821318d6) (q (ReplayFast.packedGroup 6 0x1b9c506981505ce289c7b48f091f4e22f47d896451eae09cc05d84e70eaa0164044889f11d22214a7f817f081e43d47c14a2786563bf47b18f671ebe3d2429f872703ce016449d88a901110c8615e831b1cba0c8473d8e751bba605417387311cf239a4738853f0eaa01640f3945b011120a64148e6b065239ea508cf3306523d0a507c33906463da2506ce05065637e24fdc3271bf1257e021958c9183230449e494781c22af249ec327066e3cca49cc719102d230618d832711823db49f582291df923061938f5f06361d24414832711821f52466c82d1ed9230617a95c2917b3ec429f8fa691670c9c7b34893905a3d7a422cfb9263e3ec2414c33d064e3da23a4c6f70e920cc4400c31d1cd51f5e18d87cc8fab20b47b347498dee3d6c1938e6c8def0c6c07c46e78dce0cd41958f5a8dcf3da418f8f78864339b473d83211cd51a7e12f81148ce712bcba045c1aee6009a2dfc1991c41163687b86448b1709647274579838a48aa2b6d8212a25153e028946c8a974b9435b92ca8a8b09b413581d123ad150e256843d280d14de93c866c8a6720942194501874a028c0b944fb8a3e17a42e244f79b3a366c2098d7683cb216c6d441c3908a4aba0dfc38d1c3102f621f84ab072624b203cc1990c5900260878b0700f202f40c88199032e319c60786190db2202ca1f90df0c8e31ac62d84ef0d8626944b88945001261546248849043e41dc35c90f90f56159cbbe8c5e8327002405e819100f2043c583819918ce065c60781bf18aa1b6440591650cbe46847244009817a064403c810f160e06646338197181e50fc0df800916b60526134895e817b01e40a4807930aa312442481bf18aa02f463386d90c32043c5838009032625cc8bf81c3101655a498581bd16b6087c26598492bf61ae48eb937f0236508cbe541c3837e224c62a41bf90fa01e205ec10f160e44b40878b07017a25cc46140bd821e2c1c33e86c30012256431684ef017a318c0df91a903d601d40e18c5b0a4617fc2ae865f2ad2114c4618c55173a25c41d288c9309a0354c29817716b603fc94141c38d86043c583867d0c5a13bc03c8009141e284c339853d18be478c36d85fb0ade25c49fb85b11192035407680e7045a53cc013821716b6187cacb8c48837f00240878b0703822d6c08d81bd30ae093c123825718aa132c72440bd817a316c361810f160e19f44ac862d09de01e4004887d18aa4c2c241956908a2498c5ad8c49037a07a43b5821f0996468403a81e50abd02f6361810f160e19f44ac862d09de4f343f880790ce6179c62f91e312e2232405e869f045a035498d8be7092a21f462a40bd821e2c1c2f391e312e223244b789490a3e1b0c33e89590c5a13dc9e687350c2e1b7c2df94dd01ae02f40e181bf25e220a432b40bd817202f403b41c3942228343eb87d52bc9035e02b81c303d501e663780d718ce043c58381990cee01e4635825b8fea236206bc07901ad052e8d084cb109e19acbfe824a81af31bc06b86d7263a043c5838c6f18d613cc607867d2e6625cc8bf89690d561aa43538009141e284c12d8b5b038247f4941814b094a03fc62a83a323e2312423c944d2c460f14186929d18b6488c5ce91932cd2611cb3395c502ce4fda12dcc6f09223124004888307465f82109c3a304ae13920f2c15d049d052e087978c81af052c0878b0718d619f463786cf00125ccc4b88973119225a48bf8491189213cc607825b032213ec0f280d7226e197c3438c5b24462e7498e828b0742126462a8213309a1c1c06a835b2d7257c206bcc6f09f606440878b0709e6303c33e973312e645fc4b487f1101a035c62a931d0427043c5838c6f09e6303c33e800907465f845ad95dd299e035428041e598de13ec0878b0709e6303c0d781910cfa5ccc4b9917f12d225c462f800909de4ae498e80d503ca316c893935724460d6c1d08b9c83cb043c5838c6f09e6303c62f867d2e6625c427d84ef263a064495c80d512e645fc0048a0f14261424280907323ea06f45ad98570426093c08981e48a0300240878b0708a611445ce8c5505160e84b2d93c689f7043c58384f3181e069c0d78c5f0012283c50985df0bda178c62d8c630d0e148cab191db011e4fdc08c855d249215d42ed84270a121d64a21872284b7043c5838c6f18d613cc607814b18be1244624867d2e6625cc8bf89690c32096c8b286410fe2201440684fb0bbe17b42f18c5b18c6148c2808b9d08a6192c95d91e88a03148c0048a0f1426029c92493730aea4e4a27dc7f1021e2c1c6378c6b09e6303c33e973312e645fc4b4896f12921b3c004931d09f614045ce83a109323154b34840504ae0f14299876b298620c4b3682fb1036155403781e08a670c1405394e48a03317c0878b070cfa0024911845318b64f5432592bb0ca21dac0f880752492318cbe585690b82588c5ad44fb8fe2043c583867d00120a2c5ce84530c964aec0f882e305a259fc7a6900502e23fe212dc10f160e31bc63584f3181e19f4b99897322fe25a43438c5b24462e7412d828b2639096e0878b0718d631bc343814b0cb613cc2488c4904b6220c0878b0718d631bc33e973312e645fc4b48c5b24462e742798c0f0012283c50983a52cd21014b368257078a05b404c808d16b6009c0e092832ac6588a279c6cf032e58c212dd267181d) (ReplayFast.packedGroup 6 0x559418a49bb9392412c38d87150e1a12fc4dd825d2cd247c495095b10efa4dac3ee8fb31eaa0dfc7cd49bb939626944b9896912de4364361867b2096213c4e489d90422064c52089c3137630844e689c71582589498a89bc939b26944b790d90d86084484a9363093e20940e58a14937726ec84a9363104a072c4fa49c3934a25bc86c821115de270c9b181cb021d272e43f8a4e9393412c9578a4113b221fc4e48a3d149d27264e689cb0396278a34ac28b219107be38d870d1391064e825884913b22904509887b10fa293c51d81ef0d86270c9b290950d2a209425681929427284c43d8a4e942721f482589d9045e4bbc51d97a714262bbc2498a04947b07044f1c1112fcd27664f18a23147a293c4ec91910cd61c6c38a84cb2e5d4e4e24c8a54a3232764010801b099646848eb8259024928f64ec8a3d13c6288c010801b097a464412b812523ae19ac9c95411a26e100c32053d587fa0ffc3235191897a46449c9c71b0e2a5cba9c1c68721754cc61c49612a17713a4009802503625ac432248d98cf6066446c4a3d93b228f4825c9e3144540ce36c92c88a8b1514a164a3fa0c242ec0f64a3dae4213b430d9597147e213c265821f0e361c5451e87dd270528f6520867b2c5e25bc4a485e309da186cacb86e501fe40cca0887d322ea197433591a1147a13a4275904b02ba05542ae504b8c1e4cc413649c9a0964e4c9ea49b9939226e2a15c211046950a60d08f789d6b138c75a540785c20b6c70652d58cf2492c4a492d4828b25ec45b8144a80b06649ed53d589d213b430386d30b614e360e0821127194ebe30b867112c94e7622993d2a6631a3c27484eb0ab61574054959493c7278c43e9330a72703bc3e453919dae3b641ba8ee4a6ff1314a4d536b947a1dcc4f45011a0220cb47e553658bd6270a9a8c25103a246da998c49114a94c7e3479570a63b202c0d849e3890628ea4e4c9e313914c6636b958ea62b186c27586892ae14c2e12c9766a5e355849f59590a5df1b9413452eb899a51aa4f1c07d00f6278a942c67125094b66bf68f7ea5ab25bcb174fdbab0a52c21f2c3e51fb60fc41f252c990924ae2961c6890c814ae610f9390a55f519cb81425b8cf6096a953c6d12b1d41163449044a5431c5400d92a094230bdcbea4a0f941e2842950c3a5056d4a7e0ee95c8a4eb19ec225526d8d5e19b2935d7db0dd131d6a4e8c74a4cf04244578bf0a4c71b6489b4b4383822d0a91cc16701f148be3a18722a457425c3479238a4531d2c9615223827e0e72902c33f12bd47e64598e789bbb04c46ee51c5835a47128f5d20923d52f569e883150e320f5a4f6c9ed1702095c20782a5098a2f9c5ea8f4e98bf567c1eb4bd58962131412b8bd5285a2fba5eac25717de4644ba649ed898a2e0413d827904fa500c4f68c5f17a9429e17d90a7060947c61d284e4a3d31b6c8e751e3838a01f4340843d2d9e07c262dc45118b546be16090248387200c0e151ab8d6a16ba8d4c25729923fa42a5518f9fd210ca822c1ad0c8938467089044a2bb10fcbb8512d877e468c21788272ec5444625f91f8a21b041c94150b79286163a83cc4911801401643f8bf710f61a6e24c8c008d2f127c5ed46578d2e195c34d9362922f084448b91d098b712bc62d5001821217a428f81c125b246aa7fad46927d12d0e340807d25a92b2e5a18aca9d8f114462d4ebf8cfe072c34b4e53847e049a44cc89926a1277e3f489de9c973d5416d8f309c9355d42034e219bfa543c7a64e19a35e3df2709c713104e0f642174df3888a3e22225c6c30422112a6f4c0312f4533d61d2968a9937097498a4c6f814609aa635d00705ae3fe2633c4b72855318e30285b498bf0a94258845d1fe92f561528bd498b7084433b979498ab19f49404c498cfa2fa60e295ee97cf0ad4a8b82b30e2a002c8504bd5896240025cecaed03962b2a5adc5f122212c1ea4b854f05312a7612b92e4941b08449f3424384860324466d7c1024d22e64168e7e810b015c01887310a7a1f2c09b8084910b06e40d887d58d1244da190c2d11e9906861948f5f0f560ce479981a106423db418d88292a761f52190c31b0e960a740248828834322147b181a10a620ce479987ab06360af41998f5b05e60b9c6fc8f490062016445c832127d60ffc1ee8b5a91730ce479983331eb60bd43ea8f6c912700ec5ea488586723ccc18d874d110a37e44af8a0c910b3d7c19c8f3300a20c6c3a682a107ba43dc15e81a10a6222147b693eb07fe3bf47ae802d03ce0ccc0bf8f5b05ce3d2402c8b06877705fc1dd488586723ccc18d90f706663d6c17a87d483430ce4799831b110a37e45068893057a0bd41738f671e923d7c54e8f630e9a014415088cd07ba01443a685190c42557c1ff8efd1eba00b40f3817f03420eec45c4a9d941a0ce4799889305ea3d9c1738f49110a37e402c8f5f057a0c6c018853f153a0f744168f6d27d60ffc5adcefd1eba079c0bf8b0781120eec44f4a9d8f560ce47998a0d11260bd47b38f5f06422332449c3391e661eac18d88931ece54ec414489386723ccc50687ab112620a2513c6d70a9d224eb2388931ed922164428a0d86663d6a442c3391e660c6c02187ab05e620a40b08884917b00540794885aeea03ca373c17f2a610c8618d949727d61d2c9f49375057a00a402880430642)))) (q (q (ReplayFast.packedGroup 6 0xb6c0b5828685db00146ba82bd05da0bbc6c98753050f0fb4675802f050e239c491872d04fe186433286590eea20b429885410a7e36646c88d8f26524d14aaf804b0b3e34e410494d106b2079c5784a7789c6354a4f9cd8d09a6198c3328d89085e11642088c408e6f1bd444146ff8a6214fc2a08d8f265e364202bc02f07da0b4c14088e5114e00146ba943300ae365c7f48d2280af015c09a808687e7011430c86fe80bb3664014c82d1b2500161f680050582186401488e5114e017439c87330e6e1cb46c78d951b32364c88394d31a1233ac01a80592ae6021c041853103ce557c69c405d800a561402e914d1aa50176160802911ca229c1f98d8f007a54dc684805d0826362413e95852a4e33ac02c89f301820014151827f1b0e0bec1968a771702354c1aa823f0b4e4562ac2cd230702365c43b800494ef33ac6c786610cb236442ae853d028229da4f9c12d02a6021c29e8d9080bb354ca9b8d090052238c48a88dd11d20014160958d08aa078ca638d3913e6079c675815f2a4e348c02e925b1b260d9c6c384dd2b09563600284d91b0e4534691838110ee365aac2c2f9075d55f60209466aa6f55f4a9b5583845234e2abec6190c3e08a469c80412aeb06ccab4c1fb1aa553e630c861f008253e2a9bc02907e6363c01e88e5114e22b400282c1054633ac02c9573010e354c675853d1b2255cc06a803d04fe186419b953702e245345608d2309e25ef2a9bc3532a6d55764329620a6c71ab430c86a52ad11f2e42d8c0087e72394453955d1a124d8c30c87cb07e633aca6985530dfe364a1f9c035000a0b0430c861f00b255cc1f980831a72078c0d95573825e55ca9b1c005058201140278ceb1a7201640f383f326c655ce09d8d231aa645346c347cbaaba342401a82c11b221f2c022804f19d634e402c813d07e51f2e6c88d0911ce248c47288a70d5a186435287cb1b261d543ba85312ad34c8c28a47cb8c32534cbf88ceb0a6201643e5555d91ce248c47288a705821864025955d1b26534cbf88ceb0a6200bc02c80891f46078cab1d4c71a71557630c804b0eaa1dd429886ff905a4ca46cc402980520b0430c9562800b0b0415186190cc6199421986ff000a23ac46f955d2ac71ce43998d8f1b2a441c68483371c8d557600288eb11be198c33282a308661bfc014d57d005200bc01c8ceb1a7254a6a7f8d52800b198c33282a308661bfc6c684170582186400290e111ba54a492d82a91b261be4abe803d005e363ca98d4d319d554a6160861900020164abe828719d61ce46c994d31b1d1bfe1ee83e12d523622002cd8d082e198c33282a308660b0435886af0c3a187c1f6847b07b6362422c83b70772001437f5527807e186c30f80c12ef5541e43b8d8ca9ff186430f94f983f606ca4f9c6630cca09f413c940f2b6e36246ba841313e5534619c83231b29531e30c861f24c1530e69d81e719d9405632c86b887e70b0c01783f303ce54a4abe45bd826e16042de43bb8776227a74cd015067a0ca474c50159d660c9c80a54b1865e0cd46b8546d86360eb28b6c297080d453626e815b047e09ac37a86f104ca1a348a6887528da1ab48b64dc78b0e371aa52c44f087e2cda121c5d50486173aa36c15b10ee090c8a688710b9e21dc0ad823f0dea1754356946ca93f16146e5549d81825d4265dc5f31975526e00d80210241440688085929c8b1a3c0548e448b9f19842e786b8a8ef005c00e8120a8db51b42bb812087cb605c1f2546d80d201b4379981e9e271bd43094f0f9e1e0fbc1f683f11e2551ae01782812a4e0222237c46f2b05254e01587cb827a021a2dec7cb0a7a44144a985bca8cf06240d9545b87262b0aa24d5bf1d5950fe38487070d6615bc3ee925ea763087c9b353938fea5c6a9b5c4cb2e994d9612b947684df00f413753638056541a0f6c68303d92d6e35f8b5aa50b0754299450184ba140203cc67700f11f2e39887ca864b1ccc192513b8d7e4a12803c61f200d1b9e1a3913a87d70fac37353138f2e4542082c677020925f61fb897c91271cd444949dd8fca2772977c34b2ae51b161a8949e81a30344b7345898d8a1622971c84f2dfd4abe36d94f88d031a04b0d52a1838a587a887d84b221d48ce35396eaa35f139c9d851918c3653424d0c6751341172626485c892eb1afc4ba51418d064b8a83ad6992d2d412e11195faa00f1994ada4ffd8be25f727dfc1d1298e490a7dec03f26793ece42893129f47079c04447b58f1e02ec4999157223a264418484910f693d5639585872282265a137c739096609ba720cfe305a23efa711c6d7246531ae6358e4120ea0b8416f8e229c8331ac70e8ff905c6401a635cc6b1eaa0b241658e409eab31ac71782d1204931ae16382cf059a38ca15fcc6b057e5eec16382cf1fa931ae7aa8c6b05a60b6c7fe4f559f7e3ef41708fc0857f0afc16291ae97bf1ae4332824892731c2449c4abf8bc62afa520c27b001a008406590a093eb4ddc4fa4a3d9f5a161c7d14a138c8a1b724fac24b043a0c424f1c1dd2d3527664ec8f5906c63d224ecc36906ba3daa4e8c72f0f5e2f7c25149cd80120a945e849cb8d8655724e4d1a10cd645d24e1c4bd023650b20cec1b9004e074c4d340d98d9203640ce822c93770444b96467393a21a0c2749561032219ca0c9c19313764e4c51d49bd877e) (q (ReplayFast.packedGroup 6 0x361c684833100ba00146b5845f052a2fdc37fc4d91b15117e30c861f08be06cc571457f9b1636241dd8d870cc619946ba843108c30b1c2098b9288bf3424ac183bb1b0e34241988d8b09b22fdc1ab9569000a35ac02e83bb1b0e0cc46c584d917ee0a2c35786b107fa11f46c48cdd0c32199432c8ceb041604ec16f8ba114ea2ec4230845f04be12445d98bb70f8a4f945d78d8f0afe20e471f405d800a35ac30c861f2432187c30e86af0d62017423e83d708f612ec2108d7515c60eec6c380051ad609dc37f952706ce348a37fc0051ad601241dd8d871b16136430c861f19d61bf40db8d3903ce0fbc57a46fd8c32187c33286593005017630e861f0cc619941ec8d8900ba363422c8d8b085e0f7c2088c0280bb187430f83d90dfa01743968d0880bb36240028d6b0cc61994024805d1b1610c41ef8b8905d65f4a37ec61d0c3e0f646c486fd0c3a187c1ec8d890e5a34246c5805d19d600146b580490776361c16f8c052fa61bfa602c3bb1b0e136402e80051ad62e241758d75082630145ecc4e11aa52e2667580051ad6364c1438c2d13e7186433086590ac2158c2d0930c80bb0eec6c380051ad6012413b8a112a4e348c6c5805d05d223ae1b38d7480bb00146b5962700b91cb60028d6b2b061c9e30c861f24311bfe6c98075000a35ac33086592226363c2b0853f17111bf61ef8d8a877700146b5861d0c3e1bf467583bb0696342437f82e7073e0e841458d751b161c9c1ec90071b1227cc1ef84132ae62a32393c6fd19d600146b586ff05ce35d402c82f51b260eec14582bd06963424015834d1b2a1ac4357861d0c32187c23d847d2ae60f5c207925b11d623bc49a88a70e4e021c6c7853122491bfe0028d6b07760d346ca834b1a121bf467586b10d5e1ab43528d8b0dfe366443583f110b61cb45c78bd907fa362423e8bab08b23634ab98a7f1aa605c46c885b50b0a2f025ecc0051ad60eec1a58ae3ab063422396c0051ad60eec1a68d8b0dfa33ac1a58d0904ee198c33282cd05ca35d46c9875f0e825534a9982b700160a7c43b842f07fa560a37fc0051ad60eec1a58d092d1e560a1ddc0051ad61bfc9f58d390776591c39643bb8dfa33ac0028d6b0dfe4fac69c802d057a0b9c17a8d751b16364c02c87550776363c29f8fa3113e23a4154840f082643d46c443bb80b200146b593eb1a7200b430c912524ae14c41ee83ff1f460eec6c446ff800a35ac6cc86ff14ee0bd40148d8a94ef00146b5804d1b320a746c5874100511bfe6c586fd1a7200146b586650cb2082437f82f500511bfe37e8ceb03ce00146b5861921ee363c3148ae3059a0b946ba935d1b251bf637e80051ad61bfc69c82772a4e1cb237fc0051ad61bf403082f302ae44fc6a946fd9b1600146b582f30dfe5a3c6cc86fd124754b401446fd800a35ac17986ff2d1e36646c5804304ee1ac435786ad0c36186430f86a506960d34069886b1b2a009c1f8885b00ca1bf46ba8d951a12362c0028d6b0d5a198c33286a51b1e16dc2c38c3107fa10c46c4841318c11bfe0028d6b1a721bfc1a5872d8452342237fcd8b000a35ac4af952d0e96017237ed30d224a154c2da402f805e35d22dcc7590b710bc639f855c850f186437f4005800a362a02bc7f517b100be1b48d96800b09fc0028d7504f20fb40178d8709b20cb416980570ebe0a1c471891505e2348c1b7836b1b2e36342dc835507e6354a2dcc61d0c361cec9b743f389c22fda178c75f1b0e136430c85b9226a103c178845519d6078c0f38d391aa6531c1a9826285db04b40988135027234246758d91007e01941789520850f00bc6c382d3065a0fb41408283050e1ccc6ca4057805e361c169832d09b20fb40028d7504f209fc30c8d930e5a0a0c46f88fd00ae0d545fb8b81073a0c1409682ed1a46549c68492231aa6364413184e104a636348dd836d1b2d0bb61b58d5309c2363202bc28700ae354a143c619007a00d46c791071a11015e0028d7500ae33ac032802f1b0e0b4c1f6832d1b261cb414188e5115a09e430d86190c3e0a1c02283f30aa6451c88380271b2215ec68480b7027e038a143c05719d600bc6c3832d1b26136413f86191b1e0a1c684835304c607ecac14287807e057ca7f8d39050e14c429d8d910b4e3c4a143c02f1b0e0b4c1f6832d0e5a0a0c4729157000a35d413c861d0c365e844498d971b321d8c9b840579b2600bc6c382d3065a09fc30c8075060a2e0402b83530a7e441c6c7402f94ee0bb46cb802f09a6541a017c0051aea0bb46cb876304f2187430d802f0f2e1c8c39d874300b900be49180051aea09fc356866129a236545fb8359295e5c746c9932f000a35d41768d972a0633ac01783ed05b20a0447388970e660a1c37e87aea65f1984356892304fe53445fb8359295e00146ba82ed1b2e540c67582d92e3a364c01783ed0502239c44b8d950c32196442d8d99050e538c2bd963f1b1e158429f8c9ea2b31e5c3ee4923800a35d41768d972a0633ac16c802f0ec60fb413f86b10d5e187430f87dd10ee1e5c6c6847b29a2134c14088e3122a29dc4f98bf707b60d64207845503c6079cab142ed85da29dc1f680051aea248c6c9875f2a220adcb8e83a919d6002c02a812d063600bc16c828111ca229c6a9808702e205942988d9126c614f46c7492385da29dc6a983af0ea6) (ReplayFast.packedGroup 6 0x228e169800505121d7c1a3879d045234dc8b18a76826304c4163808306d23702098c13110711ce63c485870f610e761b78d20826308a4098431f90b6374a16bc6ad0c321a9498691250aa216d2144c27b0c3a186c3ce87470e4504c604182d3000a09ec1ee861b0c3e352c09882d70ebe351c1718ce50086019401380cb05110b5e1ee82d3000a04c40418d4b057a1bfc67282e31a8e5fd4144c36f1a3904c615e827b0c3a186c30c80331a6a0cbc16b82d51a8e3394bfa875f29a634746a180b902621ce414488e5115a038c1dd879d23ed020e4898331063e0b4c00287a304f6187430d80830ec61c8c14982970e9654748ce949081070c7c16980050f4609ec30e861b01061c8c14982970e821cb45c04083907226643ac8751063e0b4c002808321022b8a041c72d05a6001413d861b0c3e0a54185802700aa2b8c030822919ca136409d802b073a23fc47688a305521114041499985a626640024ae3845229de1b38d1c8e5b0b1c1708d80863f0b4c002827b0712035418f840d06b61cb43b18a77080a0b4c002846715c52bd61148d3495c720e41b28a838452350253bc38905a6001413d840d063e03541ad872d0ec62666a7a87cb8f960d9c41cc2291a6d1f2e1148d1c877735242c38d42863f0b4c00287a304f60e24202840d29220efc4ca831f0662263a18fc61d0c364e02169c31f04520b4a18fc3bb122620e41ff827d063e16e4114857e863f0c7c183838901aa08a43e5498f85fa0afc5c047cb9a9a1abc3528d4910d60d5c3e542d392260eec18f80bb060e0e2406a83dd1a6a10341a982d311ba44744918d492fd6116c43b8d4092471e5c3a188650f91244e1148d3e806700d40198d3491d7160ca4f4839907208a469e43bb84520eea41cc2290776117435880d50d5e0c1c1d9847d045234fc26c940f08120c7c1c48d3311d61d8c41c48eb8fe2186439688eb06ae2fac13189af04c22fb2475c61d0c362fdcc1f829726de0d5a397c23f0e5d20e61ae8d368e5f0554132472d8c3a186c9b846ff85d254422bfcd4d105a351a22fc3611a390b4e01a82d3050111661ae8ce887e737041ba8d7a87770d8c6a542ed86c63702143c363000901766d383751aed00be0988d1e805304b409880af00c23472002c3bb1b0e00146b586b10d5e186430f86650d4a196402e845f00920a1c20183fd1b3211f46c584d900520d441458d9510d6216c39682ed005e138410581b2805f117c0028d6b050e0124a944029800a35ac02e82871b16100c6cc8029000a35ac22c83f30776361c13b82eb0b7200ba22cc0051ad6017414384031b320eec6c386af0d4a365443583330f950fce0028d6b00ba0a1c2018a76850f0eec6c386ff0afe11640028d6b00ba1cbc1458bf7091e34e435886af0cca19646c582871b2654b4675820903ce0fcc4758b0a850f117c1dd8d8708b200146b5872f04ee20e414348eb88fa0ffc6cc42878ed6362c69c80051ad6199432c8ceb041227cc0f3828716211cbe2bf885508b200146b5845f00ba0eec6c3861d0c321b146ca833310b62fdc6cc8297101d15fe22c845f00ba0eec6c380051ad609dc35786a50e5e36541998d8b09b22fdc145829705da21ac1ff857f11d6364c1708bb491d7528c3af954c85db0eec6c380051ad609dc30d861f176e0b8416382df1b2635d467580652a4e571469182ed15691cbe22f80051ad61b1422c805d0776361c33186651b16136439783ff1b1223ac1748d750862104c4328c5691d734e439784590776361c6c584d90cca1964675820903ce219458e472f8776361c6c584d908be18648838d8f000a35ac36284591a72199432c8d99124618a458b898f0411116669c80051ad6117c02e86190cca19642688d8b08b20ffc6cc88eb12461cbc6c7862912261b144c782091655263e22f83bb1b0e00146b582771071244e69c80051ad6017422c83ff1b3213446c588eb12461cbc6c7862908be09dc35786190cca1a9432c886b165a0824add825304ba549c5bb8ac1020e348a397c0051ad601741ff8d9908be0f741dd8d870c3a186430f930d220e15ec6ca83330e5e1edc4c6898f12262474251845707b6103c22a82e105be54c46c949239b32362c30c81e719d6248c6c794d30051248e6a9845f03ce33ac0af81e31b3200146b5804900ba0eec6c386af0c321a9431489231b2a21ac1998c01051602ac5e58065058e35d2491c0051ad6117c0f38ceb06a2248a475cd9909a20fce22f80051ad6216c6ca83510c32441c6c786290d621abc30c84a10922354c1f9847b17d520e6a9382e911d6348a22cc05d0c3a186422c8855271d11666a9805d08121abc358847d000a35ac41c828b17b21cb435786b108fa36246c583bb1b0e198c3328d8d085e104422c886517ba0ccc6ca4839800a35ac69c805d08121d2c6c48d8b09a2117c02483dd053a0c6c2708d8d082211644cc82748e5b36246c586630cca3634217841108b2312a22fc0051ad6117c02186190c3e55d4571445f88be13441dd8d871a120cc402e80051ad61ac435786650cb233ac09d872d05160a4457183fd1b1211f441c8c9b04162a0c1f984591b1920e630c861f03651cb66848ceb0776361c198805d000a35ac39683571b162b8c2018d99005200146b582970776361c8a78907005d1cb61dd8d8717020b7c6c5445f8776))) (q (ReplayFast.packedGroup 6 0x348c69697f321fe003c53b4d2d809a5a0c694c70b053d348e4f1887d093e2eaa690cf8907be3dfa684cba913c74b64bf6845b1eb9122e1cf8ceb175234244f1887d096a122c5a04d0990fa12c42458b9e99d73e241f68f3a93c749a40ee824d13c6384c89a4cdd94c612dc5384cbd967a12dc5cd4c9b84523b3a640c25d012e080a63ac1d327c1318630287c50b65306e3e286db29c10b5616a82d905be3f5216ad02505aa3f8a602c1c111864a0c6388973025e4e7a5fdc4911751151e59f800909222e9c108854697db424c0824beb8dae4d0a5eec00b074a0a448534bd98ade489a5e1c4ef26352ee6a478202976725cc4b48971212619e4982853f106105160a293889763082410181d104d52e26427847e96ab0e4c25590e2962f45fc950819103d92bd60da9467080d2b8e18a937d0626088c35c4ad196aa2b4425884b716bd2b4660d8b569597415c3ef4a9d8626412c18a4a87997a2ee42f48bc29507206c32892769503476ca204a7989964ec253bc3ff2c4d28f6398803709f927be0658124840b08148698ade840b434c10249ad8e8e0d344af859f069a449487b82f50ac5268e383952493331b6c2da49138dae473a0c7d153211e063a47fca3d1ced237e26282572c1117de34385231096328c2fb93592da6237a47ec80d22c923ae33787ff27c5237e35986a929a9228e43f8b2e907357e457d47fb9e1e5a0c1f242f185e21e0a3e5d33d001650da3d7c00b25891ce607785b489ab0ab421941e983d212440f4849f109e305a242d05b18050cee33d87f722664cea169c1dd098627ba0cdc44d03361fec79641e98d6e07a4169937f09aa1214421873885a7210c169848509aa0cec39cc84f091231f219dc843109e21fc3d742d386760b4a2c2c73f0e7a44da19dc1e909aa212c421884f0d5221c42c2882503aa10bcb41833b0cf65d144b8909309122fd464745859086213c2448c4b096e210c42782110912312c33d925921b225bcba241e98b0a07a43e584d5089a210c427819720e607042448b648b0b07a426a87cb032e210c427873910fe324c2c28b7a8e7307a426a87cb032e1214421884f18fa2dbc2c2c683089a12d450641e9890a210c65c87cb10fe210c24284d519b2065c4258843109e1adc354941b2126122463e84c5089a1af464788c312e645fc62a873903d2312c0de8825153a2aa4217807d2d06161464047cb90862cca3d7c48919251ce622694528a2731d4289472f84ba4ee22c2c6870ffd144e36189ac89ab210c61f44858926210c61f884f09261212253c4a7182d10a62488ad0873b210c441433b8d121ffa197c06b28950b4e4218b7c84c70d4c9f88c0081075c4c3e640338c3e60ba017c8eb1b8e373a014c02901060b4c002827b0c3a186c3308663005e1e740198263065e24043b4922f08190cbe30e86192aba102a131ca8301060db41148d4a8277187430c899882631034432955881c7187430c880e806700bc39d861d0c322664014840c805f0f740988029006600bc09d828111ce225c041838901aa1ab4352835b04c60dbc19785b701c62fea197c6190e7e0cec2bd8585065e08a46a2433b8e66187430c833b0f6e1e2442a880f1071098e131836f84523522131c131005e0e2401480d506b62e0435283dd006604ec14088df11fa239c44b808305a6001413d86ad0c36186430f86650e660dbc1ce8bf7244610a4096898f080a1034182806512021394131809d2de6009c99480cb0b6e3c4c696436f84520dbc6a5439d89a21ccc5c084d909aa37041c4861d0c321e2439c87af10aa216c1ce8d2b246a34c21cec27b0c36187c065830500c2009c022809d1abe1cbc6e2432f8e7e144a09dc02915e900be197802905a60014a58831b010635ccbcc839c80530cc4098802f17020a5c014861d0c321f2c407822902751f2e48986a50d5e0b4c0028131005e2e041a3886b0fe213645da861911022f345e48229135d00be3e588ff06620a2c148808305a6001413d86af0c36187c33186650d4a228c600886b07fe10c417482ab2ff2009c0658a7706620e2406a861909b2098c01781731515228e47f82930052187430c8855101e0eec42d82291a991f2e145829100520b4c002827b0712186c30f87cb0196268c0138061060520e66ea885b1bb11f2e0418a7711fe0cc4145829105260354352802901060b4c002827b0d5a187430d86190c3e198433186650cb21f2c104809101465bcc1748027224a1da441c85b70e462a04187841307b60da61b48db48f97198435680830bba0cc414586b101aa0e2430c86651146098c1238acb14f20ba43e54a7982e62a1c68f4a779b820dbc69448ff85160a4c014808305a6001430e86190cc2198c332865905121da4174820911fe2666432880e91ff0b4c00283890c3210244808331122613645fb826309c90eee1dd8dd0915b35246eb86291b95228e228843f15d90eee6eb882d1b7d04ee6a38d4d105a34fa014c0d511460b5c01480e384520eea014c029045204ec6724029aa5a0c6c17b804301aa1a9445186ad05ae16dc09880830452352c6a48d431a661cc439c8037131a264488288ad09fa14c40148a7901c6055405c8d1c82770cc406a88a305ae020c1148d4b1a9204ec6a187310e7104ee015813b132222b41b480e31a6e02e4175875f226a3472476c4130011) (q (ReplayFast.packedGroup 6 0x5d244b9917f03da301459b401f803e0d0c43e887f09be122c1d1839f0e8602aca6b81ff19ba0ac413e87e90802203ca20884b175261241df951d0a2626e49ac8b3b024e511c5438ee08a2737fc6fc83711bed0ac623a8d0883ff080c200847513c62fec5d540ab8e86007c43e84df091615b440780ab027706b410140ab873e122c26f887d10fe007c3a1813b03fe0ac43f88343069e0d341d18cdd0156100423a89e3174e2e44a138adc81570ac43a1856d101e1fc4a078513109e612499c944d08f6197433586671046083c320842509d21c8c3de8bd1015640fc2b191530bbe01cc07f85f7111e2cdc59e94271591223e11881c103962b6a2fbd0d912de57b45e640ab8a2e184c5e095d90155144ead492691a890ac63a1856d101e612c412842b24be10ccaff84010d52197c33494410c821e0c274929283ff1d0c2b6880f06860d3c1a6848b07460e7c158923103fe3372158d0e72cfe0acc4278637002e56a20ffc2790e8615b44078389104a152c92f97032bfe1acc35b884d29ce1c54158876703fe034c07f81270bee144c425c88f109637fc22d8df8911f1244574484b80fa12445de4513974e2b742898ba283ff09e4ba88a810bba184454380ab9c0239dc0978ee0803f21f426f848b07460e7c00f80ab0e8615b440781ff04f2543ca88806524621c54b2b80b32b162a020ffc87d01561d0c26f801f0ada203c1a1834d09160e8c1cf81ff10964a140d691c5265a073c99c95a89097562cb25969d001e0104c24854b2b5107fe0ff884b1e9e0e0c76b484b83fe0e049c8456d90961f9443c40ab803e0d0c1a7834d10fe137c24583a3073e10342038189008209f4055865d0cc6199c4368825103e59fca599849289a11ec82586b52d3a17740c981ff0ada06b4c0686112646433c7cc837f1ea515b62458343069a20941a7839f0cc61974b3f8407081a0e8c66e9467306615b47348ed702663d4a2b6c3811dbe0dc476c41ff9ed63d641b98ee48157103499c88790d5e212ca5980ab250a07540ff88f12a21007e1a1834d09be122c1d1839f10e621bca81899b250a007c20681ff03ee15b4c10866d2a2614944da91588adb1874358847b2965007e245834f073e0e8c1a683431336137ca8192850f2e21bc439887d10fe57fc3a1813b1a72007c447907f1a9607fc2b64d4baab21a2436b8d4a911f1f744478713101e1a2436b81ad1a9743f48ee401f803a007c01085732eea4244c068d458a8e2f4269cc4df2a060e7c1d1848b069a0d0c4cd928510de21cc69c801d003e00840649775301a4dfc34795a927de26d40934d3980c2137ca81928510e65a740929269309207442e995a903fe19b24cdc79710de21cc43e84df0166562c05595ff0e86223c83f969d2c9649a4c2488d1008256a2447c1930fba1c4c38b8525101e2a0403187808157562c059840d080e0624020827d213a02ac0318781295509be43e84df073e35741378f9d0686595c7b08d450cba2094439967f306909be43e887f09be122c1d1839f09a229f44cd87830a6209bc82a877d0e221d7c4118f4f267221e43598bcd1f3e34e47cc860f2c025f3c417c3751ec109be7c483dd06360a5c39e873f1e763e842068f97111e20bc42d819104de238c5e793b7123a085c251499b89be3e24245887d10fe0e8c1cf8f9b1a7a20b44cd8d4b101a2f3446c8bc8933729f41c48bcd15ce2efc5e8849101ba2ea47fe899b020e2cfa6a5c4df1a7a3e2443e887f088a2f340048d39104a59ec7cc880f0c1e184c8fe961903ba2cfa6a2d3f5084a1d0c69ecf891f3620b47d04cdd87460e7c53e4bc19a6a2f32442c1cb21890fa61f483df110a0fb41f88f372d1e3e1a1f4cf7d1c320f9c1f48f012d1e3e52245c4df091522167be83ef1dfd122e1cf848b1719135e23a940908f5122e245839f09ae49a47278bc1067e11d4a6d88849783122c26b8e4f24d20fe4a6d8a7889af0e7c24584d719ba35141d18d3d0682352c5e080dd10fa127c53f4bc1893e21f45e04d4b9ce20fb47334d3d89ae0e7c2458cdd1a8a33ac6a58f331a7a0dc47984d3d8916135c66e8d45073e33ac6a58f331a7a0ddc76a4d3d89160e8cba880c91a7a11ea6a5c3ed1ebe0de41b88f931e9a3fa41bb8edc9a8f351c79c83f71e01351e1f683ef1df135161cf88850fd20e8c19f968f14ee1d2ca2690e52bb22204424881508f651a481f86b50cb6184c2eb90cf1f1a0fbc7824885afe60fe40c4833f22260134a26888499bb122c1cf8cdd07f20d2c1a6833f22263514a2692cf08f50fe66a383f907e23ce26a3cf9507da3d1a6a0c6db266d337624584d70fd23504238887d2c0633746a086ab073e135c3f4887d2c061ad410780d5069e21fc40988110a1a16bc2ef8d470d861b3c5e74d479a8e23244b886ed1799351e11683ef07ee3ce26a2c6b50d560d2cbc24d4189ae1fa424583a31a7a11ec1a1834110fa21fc40988110c321b5c28686b9239e16cca1f89df288d34f6427848a99bb515c1ac44d7891611d41a1833f068249fc9e58cdd238621f442784d7239a11e266ec48b08ea0cfc9e5927f032234841d1839f109e11e4107887d10fe4d1c691842b197a34e459c8d3d19b92ce659c9275172d34f6bd692f312e134e653e8d358be22efa691c2b5056e2094b3c43e19e7e3e341f08f8089170e7c5c6848b067e) (ReplayFast.packedGroup 6 0x3656255841a945f230c4b790d920ce2dd2516c6db145a28bc6ca84cb3092509c3f8907728461efc3dc91b126d62a7433291d69b2b230c4b790d924762da26c9c8c312e645fc62acc55187136467b784e32bcd363e25b8a0c9b1b214c25d91090616413c25d83bf06c642b48d1821f03ba476423c88f1226a4294c1e87432ccd362e25f970322124da41df91a30f460c2c35a822105624944a1c89bd1fbe4a74b364d89896e007a6c3d715260242126bacd7506720cf47454d759d920cdc7f74d739c063e3c16c8f40858b0b1470e4d6b86b60d4cbce96589abb3a144c74d53aa7a3a126a5c4c1248535160d5819c9a7b1b4c8e745cf80da198435c85cf305134e615f8c6b0086597a02bc7f700ad34d69fb856f19d524c633e89309a47348c19694b89a473f641988e8e9a431864a1d8a3097f340441918bf89a13097498b4173aa2e543c0b94ceb8016005407d4cdda8720bfa65ec65b0cba1da264dce611bca079c7544c45909211f2602cead064e403a5fcd011063a3f4a5e3cbc706460cb47ad4bc79e6a0c747994bc189d613b42ea8192977b2ef45e0831d06663f3a5e0cfd706523f125dec32d0672573a5d1cba31d520ccc75e4ba3867a0cc48134b3d878a451259dc8492f612ce69e7829c8fd721241e388030fd61fba59bcb37201a0cb47e34b3786460c747e84aeb8022008c0d9940e95934fb4198831d1d492a1e74c831d06660cc47514a818c3261421e7c7211042009c1e787ee94e71c4c41395d294e3005c00581b894c7612cc0d89eb8326490a4f4c689136d279e0d08f6893cb00fc7de97ae936f1b6492b8ff524c5265e7fa913691cf063411248e5801e06348a14725803a003c079448b801a520a18bd253062d0d8e3328663085d0a0e021829884ff0e240a081351cb500d638392a4803f12fc01a82bd003e3e744f2887d050612fc13f8f3b006a27941b18f8909ca0e7c17382f327d63d3c6ff8f030406079c575911107fe2bb42098f7e86c712fc13f8f3b10fa0f74b1d8d2084ff00d415e84bf003e3e744f2887d04fe0a0e7d0885b180202ac272427f897e007c7ce8733006a0af44f2827f0506139446e88e511ce0e7c1d2911d22ae225c3928e7306c6122a392cd5d08ae03e42bd95151f3e23ec7b09849289a5fac82580bf01e6576476f4363897e00d427283a5073e27941b1840117b50d8e25f801f1f3a357443e884f08ea470c57194932c9239cc310863d132e3e5a13fc27f19d500d625f84e5097e00d479d89e51f120d8c0558b8086c70b6c16082d91f363d3ca868dfe806b12fc00f8f9d13ca21f426884572cd23e2401a833f06963d848728e7301763e84bf5885b07e244f201ad669097e007c7ce89e510fa30041d5885b1f42525c9f5874b21ca0ffc14e84b3136e470c7cd9649207e2fe200fc4bf006a007c79d834d09c9007e01a84bf06c63e6c00f84e4896712fc3be905510464ce200fc01f110e3e241608f4e86c712fc01a8f8909ca0b6c00f403593ca12fc6ae887d109e30043e6857b06c63cec4f3879d27922b8c3e49151251e39cc2d185a90e4a3e6c7d080350fee3e647cb95d50a7612ca4f3c4bf10fa3d844f39313124612fc69e49e7897e213cb818f9f06ea0dec7a794cb1dbd0d8e25f887d109e1d1c37387c91ec21e5cb818f9f06ea0d8c7a78f7105ce439a4f2c87d097e27947ce89e70dce279c25f89e51f3a0c6c6ae8f6113d20c9c73949e9897e213c02486c523e251349a649e7897e3cec4f383231ec1279e25f8f3b13ca3e749e483371ce5279625f89e506723cea4f2c4bf03420c6c19e8e730092031418a8709053a47c49d641ff8ebe54440ff49b989864a124cdc99b1c963d324cdc99b1f1e0b047a0499b858a0b3c79c48ff80f611047104207840e073cad4488f9cfa0dfc734484b882e00222b2c4a30aca5faa245c2291e05086685681d5225907fe0ea90970f0502ae1cf80ab15ce0e7c00f84df03fe09bc10c800910fa11147c8936d17a108661cf887f179907fe0558cdd003e21f443f84df073e086424581ff15c9122e2458ae915922b6c62297488917122c2ef8d35178a17cc2b78bd100122eec92e98451791122ea78896f21b200244ab8b3e8433137c1cf848b10fe21f405585f7179a2b9c5e88ba904322cfa158c2b1085517de8d19703077e0ac63b18d2284df20940ee8513086502ae26f887d09160e7c15881ad238a080ca0781cf13d202ac5e88bfb109e6032055c48b056247140e881ad04061a2491880ab003e21fc1d1839f23ba00fc0228e2304de184c5e08cbd11fe2ce2158c0ab09be21f443f848b07460e7c1c482b1109e48f42fb8bcd247a2f2482e897b116e2f4412d8191040601d4bba969d167e041c64d81428bef27a4a0184a92ff617dcc0681bd0406500c25481910352212c4f3962a909719ec5e4825b221a2d022fbc68f2806425c103980d0322279c4f2825b13d50ac643e82b08a27152c7f4824c85632fec5e840ab90fa21fc24583a3073e29ec53f974912de43642488a7315de48f4538923b14c5007e43e887f09be122c1cf834d0686007c20680ab035a06441588513179e2e9c5e38aef30921fd465e8fa08a272f4412d8bc88157122c1a6801f081a0d0c43e887f09be0e7c66e80ab056312445e840ab83222ea4c24983b17a22b9c05581ff997a37cc5cd40ab8d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c4f54d8d83264a7c8b9869080a703ac0294d8985de335e41284cd2add335641284cd0739334e3ac945f20a90e761ce8878999b17fc83f95c101f605da663c4cb043e11fa4e1c5e51385323e6a88d5506ce347a2cac5950b4a1ae25cbc3552d6a0d5a5cacb99172a4b545cb4be98e262fa2495c1d1191e10ca47cd359024d0e1e1c388f912550c968768324991f323c96592eb0d5e23c489a4c8f899a07443b18fe9056e093c03886b12ae132362418499192532062498c1698d3120cbb24c6582de16ca61cc547179d1ff60cf87fc9553120c24c8aa8986712ac0044bfdaf1232422f3c5e7163d2fa638c87dc96eb046c85a4b55893e2d42524c493093230f2523d06700112426367975e87d70e4c34184510956071440e91e309b62d5486189251252242c4b4917f083e57449ed8be9054e1ca41f593c3121114860878521148e292412a81d11962468443d8c3294932dd4658869f158233dc2418bfc948f043c658852119a6291c5ba8a491582120c05e8bfd991a3704595caef00112926a9a84831919291e6588cd3134a25ec497896f21b20844257934b1376417c9a9849523ca50ac5608ccd037a2ff45e480ff022a028c4d2897b125e47945e48493187200245248a47237232345958df69867120c6194c4d84a256ac32d93170146075487797730346490cb0b80270842045c0394c338932323a2a2c4cb0a892dde42184cd2596070c6264b2b874257340e1828b055a41941aa835b2b0227e40b387d90bb114865bb887b14862ddc5958cd308a2230c4b790d91216148400481c5103a120c8338c8d16ea29e41d98d948a43334c2908b2b021e120c646976116ea30cc1368e4e98670a148ec80ff023630cc3e997029867230c4b789492826124c6194c559086046c626c7db0fb2093c83296ed240530de12c91a10cbe4622605c9251216365a5e5c5cf0cd92dde6f98a4296e7141c8a94af7a4a21f745c485710f2e2bda521c10f19611ea62ba87a890432084217410f90fa043a429c68f014a5bda087cc4d19ae214cace8b75148637fc6638b7315822ddc42997ad12de43644ab810e96ef335c577885296e7335c429959d16ea2ddc4298b7319ad2dde66b88531b6a56745ba825d04322dce6c4810e96b702a48534b29a8e20d52575c1d3041529160d48c80948721fc66940df8016037a4e1c0dd0d9a15a434990b690a721fc42949bd81ba3ff24bcd6010c1d214e43e8b2b12f2214c66988c312e645fc62a800892f32cac6698cd710a626f433e88c312de25cc485897918d245fc4b48bca92f337fc66b89bd10a6334c36e8dff198e12845fe84bd043e213cc248a790a92302c4bc8ac100122d6c5e44979897a087c12b89c301a22f7a429cdff19ae26f46268e4f04ae07748ec84bd10a60efc3b2940312f255941458821101e10143868d8c937b26f459546b38d661ad423c49bd99ae37fc36e8a43137a230c4b790d91b2600224decb771bfe30e425f910922222bac185830d0bee38744de870d2d5d290e5b98a4318ca3354594849f13ae30da521cdff0dba335c66a8a451486127c61b8e1d89760efc1b19109104a5c0c88891b920961e8c158908f137a3f7caff8405008e4f1a66bce1d10fa335a70ec491191937fe43f8dfe8a0303fc2804219897608624ebc4b713ae48ea70cc4c109c937fe2bd8dcf8a42334a4ebcb1711a91a661c98ac08a43275c6ff8dce839b1a644209265039a14844b04dff9bfe275a709c48d20f1380eb7d82029c0344044d24dff90fa37de2488cd69b9f120c6584c5184a2393a4ebc9d7191928b626688252216074412790a30d6202740d493112ae117060e889210b81275e4eb8a2d18a2373a6ecc09d05f5373e6e78dd89be7126466b4dd99962002405e8ac12a6a2dd26eac0bd0011314651689d718a2373e6588aef1b8131466288dc7af4e0022628d1a718a128b64eb8a2d15de21f46264dc581b63faa6dacc3904ba204c25d83f92fe62dfc02695c6945b28b48d3810e9b1309746c44a2dab3a2dd24ebcc8d13ae5c844eb8a2d1b6a32c41428dc1892630e26dac9d716561b9413488c312de43646da867d16d207049418115020e2b026dac89516e9275e4eb8c8c945f25c4ba249d790fa28b44eb8a2f189b335c24f8c3893af28b425d8b2b0dca331c461896f21b231341df911508560d8cc258db513ae213c4129111209617dc8dc936905160e7c84786b5080a5994078804f22fa362c1334db5a51603fc25d83bf06c610ac23a91152e06444482585f723721e8c92889bd05160e7c0ec907f080a06cc020966c989b2cac43e8c3916ef230c5bb819712e645fc6264b77893e2dda57bd15301da16d2517c3bf05a528b65168af7145e5c826ccc0e7242928be64680091656366425e821f118625cc8bf8969145e213cc248a790a92302c6c884e31392290486e4d91838a207422295e6945f230c4b9917f12d225bc485867d103a486c5e48a2f21112f2e25e821f038a213c53c854907662074222921b252e42243b58075179655ac6c88c009b332cac461896f21b2364e91d8b7498170e7c1459193219255f417d4b2d84ae47c2581c25713852bde57b8a2d1b2631a42798c0a95ef28b457b8b2d06762c0a516ccc710fa28b26cbc41b145f0ecc53c4a2d965600246468a2d145e10f40e288c312de242c53c83b3103a) (q (ReplayFast.packedGroup 6 0x226c4d595d10ed645fc4948199109e126424982590996087c2a4843d095637fc61f83891e06559c5e84a4b94c25dbc21e8a9e919f12445b146c1871e2ea21f5c6c10011052e1c98c6909320fac7968211045e04b433a8493029613447aa84c91c3a3e8c61f83bf15de5f149b4910905165b8c8e186b3149608841a084050fe20d0c0c881b3009e233c2db908b16453e8e264822f025a13441d78c3f2f8a364a7aad15d00110fae24c8c6916fa124c1f58db5187d0fae710845707d50e1e1c384da887b12ac21e43eb87d62cca796c14b0a413afe97095609bdb124c5a84ddda78a11ea696c483182d331e2418c80829721ec0a54bc184a23efa48bc5e5122d2a461619050872f1ad41cb46738ce62a422edcbc10bb531861288f2c84df13341374be781de31822dec0310b791a4e2f286929797130c5bf4b43909e331a55dc3fd1a5928f62c38a3c947f05347de40e38e7a038a4b5c3ff2c7501e6364807891a31a247d147658c423e92306c683147d1726a01980c8b2311b42c84577899259aa2bac4bb0ec912b626688d0872f1ab49194335866a3d52125c27917cd07be3a9896a83bf17a45a1414b893215d40ef814b1c9e13440f7811515ed07be0ef814b1c9e17241cb414b8b92077c26881ef087e11440a5976b022a425ca528833159d052e3e8868502960744c059307238a056433941ef89a2126412581ef095a1a7c5be44ad8b92077c3688bcb153e29bc8f081ad103a4574256906703961fc446a8969230a5b14325841f0cfe0b2c55d95a714fd07be24c824b03be13442bb811516ba07bc56b45778b922a7c537857714c1092e0ef923d03be052e368861902961f44342973b0c0e424412545c998d2077c6ee812d0fa21b4434286191bda3afc0ea905f0b922094ab884c925be322c306904b21393afe0ef8ddd247a12640048cf716f937b60ef8ddd09321a144ae973b092637b45778c3e9bdb077c6ee923d093200245be8cc319a2207475f90669bbb31a424c8ddd08a22cca6eed7251bba37b48dc81bd2d8137b624c8b330aee00226eec1df025a5c948698af688ff37b4c1281351bb9092e427821f1c9e4684265824b28a2076c4f7847ea1c710fc00445f7899217da869c6d10c3242440a550cfa13a158a7cbd0572e9d15de36886850af22354833425f90a25dfa0efc1df04aa12645be825f0aee3e5c004457783be13442bb8c68a187120c5b15097887e111c5a44f97aede45725e5c493152d23f682b85b08ce710fc2238a8c8aef213c12a825f254e1b4434286192f8a5c0c26488252ae207543b08c8b30120f343ff81ab086601c48a986b90f3e566a2bac4831929077e0ef8c6887d70fac00441df89a2077c0968265043e1b443428619109e132c35c92b9306219cc37a90970aea15dc5e58f97001606bcbe688fd100a46c485bd35922e93e5e36886190d7215dc2ba8685288a49e408f91db1f2d2f2e36886190ba22f2a84bc21f109e132c84b467384ca424433941df83be126456350918996087c42786d10c3242447ebd1cf1139174610f884f23b21744b81467384ca19cc5e5d45114f119ce427821f0da21a1430c91d9104a07745e541df84b2077c24c8b3303df1b44342857911aa419c5be41dfae4a002412c84c9280607bc8dc81bd03be076457b8211093219cc59982110da21a1422884af237a38741c795c51fae2f4257bc49916f907be264940303de2bda85ac1cb230e419a284c80d0a12564284bc6d10c325c3a848c6d10c32087c42786b90ae215cc265983125721a148429279004e475c03690b929422034b9a414b843e052a844c5850ef542160d78e22a0e336640bb505f834a507257bc84f20aa132430386d12372077c2fb83bf2e0613248d182ad15ed415630386d10c3215bc69e96cb04423664bc19152a09f23f43914bd7904e2f5a7e2c5691f893e5e30c85cf11fa5e1a495d1b122e9174e30c86892ae255fc41281d519aa13343b08c8b1256220c36c98091f2e1f742e9852b20e2428c87f81ab22c924ae41281d5099a322c30c86892ae255fc0d68209125602a48558a2ca023467c441500790165a1a403c80720ed3ff683291d29feb213c265821f0c321b6440590770d7261249be834320453f660ef82ab08613f5e1d0828b1ad53f3e15192009f8b178494a4fa38356388a5c4d153004e0c2c5c44f9b88ea503423d489d913a41c27cbc8e10f3d3e5603685d313dd3e36852928c9ee3178c7b894129f0f142c3224f7f872626f27b8d3090dd93dbe00482a517993d4e2eb81929e8f057c1ad4c038a1219125c2cc03054a2e1279bd11f0f913cb605193069d333a642034363877e4424215965506c60c3447894e69e2720248b64c6f98de5c02782c0a32e011a6e24a869a9dff01341ad4ef99cc210c2772c01d01e93b860cf93fa9db3120c2498c149d9f06a47674ed783a6022c1054ecf852a103275ec6db22bd14162d985b50a0a4ad2752d7fb004d3a8e14595651d3347b42024e8f8bf22062730c66d11e25ffa21ec677087a5b3a725c6d306b216dc2da8603224919de33b9404989b1a34abf81d5104a56dc26697aa8a27075441295b7099a335c128824d0a26046c0c98c4c9c7f1f0ca7d4e2184aa48f270ec495200937fe255838f2c6937de40194429be7035498d4dc183525fda6dac1dd2371364e2578f7093d7) (ReplayFast.packedGroup 6 0xbbc290854325ce22ec4858d9716f10bbe6fb8843010a078c0a584d10c32202c36c91d328461f043dd82ef28b6293c52691b1072609a408a8b78872742dcbe542ef89560214228814b1fea5dc45bc422b892629fc00489a512f624bc4b9917f12d225bc48580850d06114440e81c5095608ac94b8dff125a107c3b5807507120a8c1818b8c84e312ac04289a5162e25ca115c81d087e20da05ec7f10fea47842904085810a08441778271134a25bc86c84af046606f411591b9017a0e4a1d6c56f0bf64fdc8384393892a48b205ec0bd04e21b0c4d2896f12e2424c177808521b208442578233037a0e4c11589ab233e14848dc934b0cf60a2c74c827d09062a9c05183a10d360c14275861b106908ae11580848727021413889a512de43642578211046606f44bd892f05de08ac8dc84832a8a2ea2115cdc704e10216241822b16c602141778aef0179021661982ef017a2bbc13889a512f624bc24a82ef017a0eb4115878921c6136c1c98a6d168e1b04042478984562bda1d6c2ef017a2bbc13889a512f624bc11580091bfe2cfa177c4830926305c1d682ef109a02f446e89ab09261e241088271134a25bc86c89bb092a2f6c0ea84c9104a10cc1568b7f079a0f2c88597033096281461a95c520ca4d64147835a875b0bbc46e8493074212545ed42ef909a132424987890456052c268826b2e7a364c115814b09a209ac42688dd017a0754264882508660ab45bf83cd0796612c4d58271075a5d2c17382ef0406082c0c886890a4251f40dc89af0026013c3f890650e9e4f141ac48dd89261e24bd2827091371a2463791c6909b09c44d2896f21b2291c3c4c49304562d42360c803113512660bd86b884e3120c13880bd0296213424c81d5104a2374adb8a7f15de2a948348a1b0d370e843c444998906052c648884d017a09c4360814b095e126453f919f092a37dc2908ac301461a6c21f84d9141628245f283a114520a2cae68c5d060a1d7c8328355061a1c8c9b98f130e7e3164480902c8d37052c13886c11586213405e84af093229fc6fb8495010a2f941c59770810b028c1d0828b2b9a11b418290a72d461d7c00d906506aa0d6c18687231e261cfc48090411f1238f477b9047010a059c82144998932052c524869b158a31b41d0828b0146207421f81cb20ce3f3c17d484d890602f40a5884d14fe2bbc64848dd829632345778a48909b1b040a5970704225b7a41ad31f2d4d1e2605195cd055a0a2c18281c32cea41941ad95812b8a1c240d196f50ef51c160a58b7884e309c405e8a7f15de08ac0a58b7919ee0022360c14b04562de2339c1a307820ed2326c7f11a81174e7f4809f2145131e3b98cbe8457125411543a781f21b5ca4043859ede3fe2153d35706b508ae11582a7017a120c1c283a7134a25c4849814b09a2174c2908bf5182e144c55343a7870a0e9c640919f098e1484553825101464c5c9a88191135e1fc45f7828b074252cc182870b28c5131e004843f09561b0449643a789a22aa41d3924118c10e9e4d2897b125e12646258dff17550e162418cc71baa13345bf83c303a220942198c8b025a1b0c0a584d1072626ac4218cd5070a2fbc5118825099a442c0e884330ec62dfc1e18c8b025a19ec14584c720ca42c41ac80d5286e28b4347978924d6042c64343858ec60ebc1d38fe9056e093c00a801b0d5611dc832886b07fe0d52153c22b017a0a9c4d2896f11ee335cb8191d905461f4c57780ff18a26124183838509265cf2153c21f045602f4a9a84cb109e15241538dd500122a2c4d2897312d2207433d843f106e1dac4bd892f1bfe12ac53e933112590a9e4d584d12a6a052c2a289a512e625a44b890930cf6375433982a70a422fd4b9e8a8d095624b2153c84f2a6a087c0e886190d121b642e7866d14f2206c40f883520a64aa2115c22b054e09c2263c8432596335c3b184cd16fe0f040e8882519162ddc3ec811d2dda3b3c0134387909a1aa498a8689035a413a153c9ab043e131c8818a7e845708ac138c14b2e5508ae05e953521c600240a5945b043e02f426884cb109e15142a48a79309203fc1d98a7b057a29fc183881d0926052c26884ab09b60e1c8119003124a249c49483ad06820d0c19f8271054e220c485909312d23ae48238fe1233e106c95d822b0452391c39987890a42193431688dd0fe6139c3824a7f8926052c61d4a7b89a2052c265884f043e1524a2d83af09563dbc7fd4a61a2ce449a1c7c393071e29ea05ec49515e202f40a584d1045e09a41088a61134a25bc08a90d92696297a05ed45914c226ac56a88490296134410f954f139e29e42659849061602f40ee882525ca4b2c8ec83cb231e09b408b811b02b6055485882ff804e0a34928875905fd02f626589cf043e26944bd892f12e625a433d80090a92207421f8dff017a20dc5738a5f2cfa1dac14583a1078a3372530c14b165d292e36b94cc9357052cb93490d86762b3a44dc3c72ac9052e43d814a887b10fc57f414b98d210f444d84d10d3e052c24c843d1136084479686c90cea124c54b8aef095e2a7c40e843f20ce42d448688d3076629fc84984951d46401244dc43d093238845be443d887a12647968c5b166510f624c814b092610f444d858b16f9226e54b8db514dd10f624c814b1e5a292c599800909322df440e8f2d0cee))) (q (ReplayFast.packedGroup 6 0x2145b54f03b096421c2194115822a2aca6a5c2571a953bde2608a4514c52d0e78e90310c5240f250bc27d04f62d0c50b4ed984f64eac8514b2582222c92763c6871cc1170641284cd0ce6442c2e04e75835a376a0a4c22f02912ee60ea84c304a624845dc8e5d84a609ba72cd2370011391e9c280089c3b06bc3438f869bff5e2c2124a4b83221fc4525810e9bdb046c5ba8669049937761b5928298071a1c6014ddb8dae5d720a5c81d0295195e0888656929b07540d4809f813e082232bc51f0cfe1b8c0e5881d0cae25325b7c085197120ae0428b6e83bf147c2f486e10d060704084900103be253441586568d9714643654dd5ab6e53f44c94dc78d0a43f4056806300ce42e26cbd2c7143536564ab800896d302145b44d93810a2a82534c08514d133de0428aaa88735a4c21c4b1b99ee2c6a696c68d266910e657e8439161133de222800899bb0844a158231094a4e2a663c87b19712d7e1088b5e99771c24a1e4caba10250b2253d5c1094d32369a387dc93175c0c8ec87d324f904fe09c813f1bb504f609e8e58840b262c10243219bfa0c847c748bd8d0a1b442bc43438f3a0d0c45e956d0f92320e36d8be499030d1c87b4c6f838219f494140f98b4e03e2634c73b25ee1d648cd915898c307843c04c5d925a2b0a62dc79d068e1d1c59c4c59847a09a262ac5e50be232aa2f0d4d9197e33242f08cce98a31c941124c3385fa0bec3ac96c283af075c99f44eb89d613b47a94be58f3a2f944ce4c0b89760c4a5f2c84915c52f4e1a880c1257d1f963f29602975b0d14a9e4b778abe1a4245ec7070e1254bc15b47b7801622f23d9c31b06291bee3d986fb0f6d04a6281812896cf03141a293ac9647111457c4b1180c643aa57fc0432c4d2bde18d80f285371aac8d5429985360a6438493ce957f1aa49674abd8d564caa55cc1d1049d2abe0428bb49553021465a4a918c2258743094a8d8a6e45aa1ead4b307a92a262b794ea94ff13745074a7b856a0acc383800b053929d632e985894bb0acc15a80152a911d5e39987570403104c54841f9840207e43364a4d8f4642c4ae083189493005400680b0948f1b5c2c24a2d86360c4a50dd279049d1c1638283049417010caa54993a11e10c2091c1231416264a506c6110b5d282e034812294131e5c1a1899d109e2b8a4ddc33f0f462ce24d3c7a306830d049cc4001800213f21a7c34511f503e60b4834f01f1252e2a89126924f249c497c5f1197524b655f8abc92531d1c1a6895e924f2ae455e49258e8a4b72480c41724b523de2e590b091bb1d443998a9091772b0cb848cb4912b00fcb2543b186360ec203fca5d162201fc56f484d909a041c0888aae909b29a40858b668c5f15a431748359cba39d43148e7e8e171c2c38c87c88f773c04785882d1e0d1eb663b87f518f918be371896311a6252c317478983625414b314705807e4bd2365c5b30b621ad479b46c185060a64026820289b70c6c26d469b84ae393a29cc5fb0ade14e48e7467796661eb4590461b831251f22a1ccb90f5a329a280cc9f09e2329a070c08501b6038455644db9d0a4fc4bce911a89ab039c4d381cf03a63662268c0d50a0112be12e83a30925125630c8f96892712ec27244838356454a228c085184902062288a7501022aaa228c07d00f62eb2224c23b20f510fe0428ab2886f021463d441f8332043a20dd0a51bb90e2e224843717350bfe0428b6c85df1a24ac797d68457021458d414b88724aca042c08505de5d8417784d1029602140f1822f04d208ac24a811503821144b608a8885df0bbc1158495168d0bbe177838b092a0bfc241822b17dd0e3e41384d485ff087c6da89a5135600244b9917f12de242c40e82fe87170bbc115814b20d212546da822b010a11440a58be509560e3c1c584da871f12ac0e2881d08a2302a17fc8490456021422881c50cee12ac290841b15020ecc9be847c85df29fc6f684931a5a07a411584cb043e60c45428493134a25bc485822b010a114424a8a7917a60ecc40e81c51b2908ae1c789a512de4364042889504560bfc861422b8456209420f89ab071e0bbc0e1808508a20efcb81936909925b8c23a9225061a1f041a386cb032241cc0de9122871f10fc257843f09a2052c04281e305fe09a408a81c10422107c4d5868308a2283476391bd03221484803838e887f0bfc382441f883e26944b790d9010a225421f44a7a11e586221fc49305fe2d4220fc14b010a078c26882ff04d211442498b4f2db2045454942ff887e107c4d2814b045626ac04284510906134466a87d303ba13344128c8b05fe0bbc4218d4112de25240e182851906288c62a8c872606492c28e865318fe1e049da8520887f107c0a5822b1356021424184d105fe0bbc4218d41099a0a140ee81e304da093407f8c831efe2a9a20fc22b029626ac17f82852e550bfe115814b1356134466a841f05fe331a20fc22b0296134420f808508a2078c1368e4f09265cf4253892c883f26ac0a584d10456107c66a8ed905ff077426688251916210c10f91d91c9e11e4c24811b0226055408b815b231e0f2c186819305fe1f7220fc22b010a078c0a584d104da393c76c439388ee0d5a115c48304550bbe04282718fe2202c46c8520845708ac177827100110bbe4d5822b0012052c64884ab010a071440e84510296) (q (ReplayFast.packedGroup 6 0x84c08b83d310fa095c410836523410f4e1248117098a084c12b926910fa07a437288c312de25cc4a4896922fe0f4c10f89c923422c0ca16801f306215243e9865f037a19940c980ff26ca10e42f1846324361114306850b0bc2182c28f86811855118e6038f71181110e608781b511b206649da8efb082e4efa1e9c249022e131412b926907a610e446f811b0d6a087412686690bba11dc60b95df08c510e62f381170492095c262926907a6084c46189710cfa21f461a8439182e30bcaef8217107a35644b244398d861b7c60c8c310872085c2b48f7d1f12356423289628bcf092410988c312e645fc4b89093022e131443e82571bda064c61f8009140646fca1381ed14964d922e2c28d214d045e12484c510fa095c0f486e5104a4b948c6854b0d365324c0d87d3022e03fc2e28489093e32247b88c848b8b30d47b88c2e8a3f3dc42e2851f1851084e4b082128bc71b5c3cf8c8d289d143e2f38b26872f178c5904117b036064c0ee8c8b1a96532408b86b50d621a6c12b92691b32141c855866d0d22143c2db917d0f2e29cca3f4365837a4eca109c249072e095c10f84bd2842135c520821306c9258612b8e4f04920e5a410c8c312e645fc33e9281091213cc62544ed8912127c64a439795f61224587436597aa135a142c0851616124458e4271810a31042488c56849327b41248a53118625cc8bf8821050a09c4a118a551bee132c10f88492a9e40cc5408ffd072e208c3ed9174849320844218a53118625cc8bf824913da0d94290880b1a8213b472681ec89db09240044365918625cc8bf8960849309241b28436849313340ee8825191620844218879042e070c4f683650dca294c461827112e23504464909309da1484124819900f209b4277918d25ca0934490886b0d6250643e089c120ca4d643ac8761024a19b40308b769383021451591d1138113b641089ed10861334412887903ba322c0e18365072613b47fe4393810a28ea124ca53118625c4464882104e213340ee88251916210c43c8217038627b4372852100ee03541c984ed20ca489412444ed8ec6335a1c9c4ed1b190a9e89382a68493092412788790226056c1c94b1781de3dfa56cc08525ce313a4f6c9ed1042294c4248285043e230c4b9917f30924df45408a5592c21482529c365045527b6042836517ee123463d482186ca5c821e1c3c31041273e2298445173d273687b93d491cb4a5c03a921b0ed631aa1e0c29108190d9643e836516660f0442784c5043e4da42a4887d001220742228a7907662c5c472490f898a0e7c7cb48e5801207145e889cd1e9a107412b890f158e146c62443c186ca131443e8c9516660f045968ac7118625c4464848d18020e7c7c3800903ba4b441e1838f10fa325410b8a5314aa1234600839f05163e9438495810f861d0c56c8cca8783131443e836516662f441e08ac70722273c00489cd0962110447284e32045273e43e836516662f44563807b0d86335c7df8453126238bc1148065248a3aa21e0c4c504ae3e3c125948900110d961e0821f26d2002453c83b3109e27b409684c50a920d944e7821f26d2002458bcffb098a087c9b480091956138c7c349cf909e131410f936914f20f1cc24940310fa273c5459193061a0c2c6cb8f5295171284578436595160714461896f12e6242c8bf8c4928de4974222881d162e07b45dd810f083a0644a20837d06ca26f45df4a8b95ce110c1c882a51ea90f067b78a8b098a2fec1cf828b0922230c5118a1f12e23e1c8498009237e20940ee842f22160f041e1838f1f4a3b640874bfb9ede27b4461897322fe3b1c0048c4917f53b1e7b789ed0d8620940ee8cd71f7e12445d4839108a622fc2df8d9d18fe3b1c0874a8b8922297e2508bee93db27b410f9369001229e41d98a8b14be3fd47de8ffb873e3e1a7fac4c504253ef60e28a7d1186207422282a52ab625ba52fc4c50426297a545c9ed098a32ac12b84a1151527b626289ed165a3ef24f6c4c51fea27b41098fbc93db00242628ffb075612844f64ffb89ca095c7de4ff59f1e3ef62488aa695b32b642064d97a6e6365c495d849061a29e41e393730516103434a880d21ae24aa76ccfe11db23ef40134fe1901a06bc2064fcf8e7612ca7dfc4e304dd3ef685180c106a53e963918fa3a2f6497c3d1879706a93e1e461867d103a509c3f88f869f2f138c6554d978082365a655c9c9195661227c7ccd7098a2cb48d44f8792e625a4222921b0ed64d8277bc44d2e6131460618c509b0f13aca224d3584ae3bda5e9d7232bb52da60a98bd294c734d43db4a0b84ae298a4f4c10f16d122561748a0a829b053444a4925a33e27a2370c5ab1249073637081cc91ff17946c3419d833a06c2472c40f11fd141677985048f6b007447242079be2081a121c2430bb107fe0ff953286570cac3da4f718d7e3dc21e7c71f079d34e615e8d3894c7130453149ad935a4c327bfce3f06b5178e2f18b26828746bc0a14f6f89222c3a2bac1dd0aea47627aacf4d09c63fe27a9c4bd05160e7c85396a303b6475a796c0f11db12536347894c9e2706847ce4961a5ce002229ac617033201e44b0853503d53c2e2b785fb2eb24fdc6cc4f0783322b5a650c08518a52f7604c8bdc922b17ac65048a5922a22924f2c1d113ca4adc1014f03832604940358f0296d7) (ReplayFast.packedGroup 6 0x132c0c989ef0b92002c29388830a16508cc2d450b880231d2280c11f0996087c36d87c525923cb4bdc44f582260f3c0e29535087d0f060d483c0879f03640e28436845b03740429615227613c482c89750ad627420f7c6c3010a2fdc3818dc4828b13bcaf041038d861bac4bd88b712e625a44b889b10dbe096c3fa93a50452089c42e88310942051490b95f5176607ba06cc1c5010a03642448c2481b319ec10b81c502260744372808501b2040c55989a512e22324849848d17ee124465c919f0a4208b40c883cf0012210c27a96f3176913d60428cb917ee26944b9896912e2251451c8a350cf6487491b87290ede1fc43f986291a82329c06e905912ea15ac65b422d8d8602149db89af045a18b465387f101aa2f0a1e7ca3b146e0f3a081c11326a2036633d8217038a044c361808501b206440d685210206509437489711192424c9e6862d0fe213bc27a8501264e329c246822d1be62fda280c2170d860214555848d23a208b45fb8df3192d13d60e281cd89222dba081c11301b206b42908191038a0214081821d193e4c9c6538a291465040e08981d104a2071436180850a16040c0048a99103a170491041038a26044a06cc67b042e115c0e281130d861b9436f80850a3e5094374896f12e225cc464909312d2172ca07821d233e210c2908617156628d451c8c9f1476123406c8bf705165a1c20287f1279a4c140ca84ef0a0213d436d8c1b01aa03a407885d1001256a497e881d043620c45d991cf0d721db40a28cad0ace040c4b1883f0399174626688250ce658a22e5c1c50a3e044c3728883233e210c29086c30cf60214a1286e912e624fc4b48ab3193e2ed424689b3232e2fdc3268ca68a3f19ec0e2811303a21b0c372808504a2144c98b87830a16220c8cf85210b821ba44b98fab12d224fc3b287f10a3d17062ef92470236093412388770d6a176228fc8310c96194470197188a175e4464f43cf8d1e0744266882519aa10cc63a83ce88ef17ac65643cf83a25bd42e9820885df09f4904424996520d6a10ed721038b08740e281132b3a09241e7810f143e094c0e8937f0d5621f426282ef04990f3e0a5800884930874089959d182e092410e811304a60744262824d01fe21f4ace91c5021e32542728389154e5d2412d897b032208a445b92ed0405092610e811304a60744262824d10fa567408d819304920f3c23b814b021e287c5e04477ab3a27dcace82d3182d0876089847704a60744262824d26fe1adc0e284e50492087405594cb2911087612984c503a209349bf821d043621f4ace89e526ee278c1ed870b105241e223bc113098a21f41e783d389125f621e7c25303a2471410982d384a607441268a4513d509260e28008842b27648ad419d8016005c0ce421384fa1c3c13b8721101e101a01ac713006a52ca0e2c11304a6074426090f3309643c4126887d05de043c0e28c212b3a18320e2c2130226094c0e884c1049a43cc35b92cb1cba24845e5838f038a3c0c2e589b900d641bcace84772776612c878887d05de03fc3588e192ee617041c4860b05ce1c344de87c913ca1b2c7ed89f08427044c5e5825321e61adc96584c103a239741c781c5309643c4126887d05de043c9dd89b900d6209435a892124d2567410983d921fe4f5c10a871f079e067c5dc93cd28fa013c849917d12e2249c9c44215ab3a5f64547421382262f2c12990f30d6e4b2c26081d11cba0e3c0e2887d309656742e089c7092226fa0e2c25303a2130412690f32b3a34d4470947e8227084c16981970492071410a8bd30dca044c1368085282e12249cd8c41037a4682169c1c50455085612481e904261b940898085038a09b472792e5041e08ac33e8197118612244b98aa112d245fc27992bd276e126c63e87f118e635045fb4213849211440e2c3d3038a19f4461897322fe4a0400483d3038a065c124811303d21a04262821f306221f40ee9703104a476416983cd30922a1466b8f951fd21d8c928821311ee118c30c87810ba219b449386310c663cbc1f88f26838b147c12484c507a6230c35e897322fe25a4340821f10fa07a428581c518222e3c2a48796838b147c1e988c30d7a25cc8bf896912e2424c4a2824902261b948df810f0012577c0e2946f2436418494b881d0bce30b43b58075241a1a1c97d8c2f09de037410a4797921e364235ec681043e092443e81e907a6044c0ee9703104a476407f8cd73092494454a8c3f12f622dc4b89093237e043c2319619185e51cc616468190fa0f4c340848909e6325234dc65d103e1ffa340c2490c1b21f461f8491182d182e1cf8fbe8bcf17cc2f88c2d122230ba2f1d0330db2419440387228a3f044c1248a948a1731240044213a806043c0da881311b23c3c4fe821289af0c2c26b446580120cec59944638c32244a21cc89d18bd0f4e124887d16660d9624f8afa84270a3c20d41179842043a089c213022e09240f486c3010a044c5e98365032e230c244939b282e24c44b981bd188201d48d0821f09964f4c2a491d70ed6056c63583031725044e08b824903d202140ee84cd104a4b2c64583d3043e4764089811b0326463c11588c312de252421c97211502159c3d092b1248e262c6564439822e084c11588c312e2424c0cb86bd0a410f4e1098117010a307a1b2c1170455084e1248451022f)))) (q (q (ReplayFast.packedGroup 6 0xae10e8c95043a0654268821d00562a9c04f86c30dca02e463f88bf0a8e0e9406bcf87001102e60a18911001100ae1e784d1043a2a9c8fe84a5038226944b9917f0cf6050c01581bb18fd00ae8fe84a5309626944b790d9251603fc0e0897322fe25c4464867b0af61b0c45f84ed29e607ac06b84a1005602e403a97bd11564e345118a1d14422ea4643888d074a05f41d644edb0964a2c07f81430322376c511938d190e15bc2fd93790bae4d6433483c289a3087458743cf813e2d8c10ec67b0a025d144b790d909e906ee34394410a062fcc3028191037506fe0ea89b9104a5e4c73041bb83d6100403a91d4832b13b460b414390fa015a081c28b073e31d45ad4057821e30840df8c3f021e19c43618057028606fc375897b116e25cc4b4896f21b206ec10e84a10206204c5ed8a01140a280cafb810712ae096c9439283001206440ca84ef0caa072495d97031f6620c42b593590ed62e3414795e10e9e30b43e1929b185d040e08786710d86015c0a181bf0dd608744b7894921b212fc4278c350bd645bc08486a11506040a10ec5c9037f043c3388057037e1b0c375896f21b2255c0a18b2b037506fe21481bf028606ec5778009042250c408741bf821e19c43618057013e050c375897b116e25cc4b481bb15de213c25f800904b61fd4943881d246e06442778831167e1dacaf0919316e22d1c2f98bb3037d050e02b810f0ce2027c36186eb12de43640a1821d1832164c5a9421d843a050c60b421d821e19c436180570dd625bc86c85930286043c24883ce8287050c64a84d10439050e08786710d86015c375821d12de43646ca821d0376043c33886c300ae1bac4bd88b712e625a42688a5f09f20e241cf8a1d1752096c3fa9287020e0654941865503924aec0a1883089f3043c02b81d509a2297c26183c3179619c436186eb12f622dc4b9896909f2287412d87f5250e179c0838191032a4a0cb43865503922ea4418856b8722050e3b8877305ca050a27cd649101e4354af944d1821e19c4361928900ad087610e8429813e2df210ec09f119d06ee087867100ae06ec82e821d08522bec087905d12e2424c4b790d90ce2015c10e82110dca027c09682670d86178c27c86c3021e19c402b86e5013e04b4133905d12e2424c2f184a109a225cc4b487f5097e139472c80aa89a31b0c08786710dca027c02b812d04ce41744b890930bc625bc86c821d274d12be2258b08885306ec087867100ae417410e9101161d08764b9917f12e223244b790d9042206640e0928b306e01da0ddc1bb013e043c10e8acd169a236210ec10f0d8619c4372809f00ae04b413386eb12e2424c2f1821d212646fc2b541bb813e015c08786710d861bac4b9917f12e210a484991c103760874372812d04ce12bc268860b815659920ddc1bb15ad10a604f8f07033210a2268c09f1c262d12257c09f091a2d8a02bc10f1842015a08bc6db25f1015e2688a95021e30842688057021e045c82e896f21b2084482d8c0e845b416c579405790fa043c268860b0e5e015c0cf860c80af182c11684af04ba043c08b84d10ce231c44d796692e0626e41d297bf0d8224f402b8c008c1b097440981911a1257dc3c188911f69182e08784d10c1657dc4d7460b89a23b84087418f81d603940c795c48bcf4aec8158ddd2091045e26881170b93027c5a844f9a0b62c22268c10f0b9241744b790d9247608b4268810f09f200222e4c4d1013e29b227ccaef0bce1724108905d09f225c484984b710fa296c8df8a9e8bcf1b9404f82670ce21b0c2f19093145d178e1df84bb23464424c1c8e988b93027c372826714ae066446c88c30fe225ccc1d917f03da299a11ac25d042208d2268c22d09a2043c2e4905d0ba725bc86c85cb8422144a2e4c09f0b92097425f887d09ca2df41d184a1168d1726268810f013e172456a887d24ba2df22e4c09f159e21f40cc825b16b9134608786c30bee0efc33886eb12e2424c7519110846b34248f88191094a31c426882348b8341fc429456b813e2b5210ec09f0439147e12e82188a27416c00444f9a3fa4e1c52d43cf813e2d2c3fe8b64845b21f411683cf03de2a9c087905d12e625a44b790d9042219c427c851300121fd412d9237032234245d44513a0b6312a27cc25d2cca0e8c52f8c94879f21f4087822d20ba25c48498b0f237e3252116c10f09f20f3c82e896f21b24bfc004887d045a12445634501813e12445be44f9821e41744b790d9079e21f427ad35f09222cca1e7c09f092221f45be422d84ba59941d18e12843b3c1c56b8b5d088a505a0f7c09f16c5044e27c87f926090366344896d1b82523204fc1ef0226027c34481c50dca0f3ca9a854503a203640428a17043a08b45fb849b184908b6427821f15021b6430c85cf309219b43d38823103e178a0f7c09f038a1b948088112813f07140428521143202140e283cf022612a451d81d10dca54d42a280d9142e144ca3a81a903de1a3c04f41ef8226144c04286e5038a03641e795350a8a14840e886c30ce21bac441885512e22514c2484a909ea03fca128c9f03de0c6c280822d194d144e04286e5022607141e795350a8a148436186710dd6220c4b7894909ea03fc65685eb0a3e327c28981ee8a3f537427d8fc50ace1f4c65395970cc645d2289c68f14f2612442784a92a6a) (q (ReplayFast.packedGroup 6 0x59b4b5c95e32cce064406a867b18e1018e02a801b05160bec038806f055e1dac18d82bd28060f7429886870ef259dc8d8881b103e21cc1868b172d7e11d41a981670aba098c0c88063072e03f4a358fcb1dd20d847e94063881a1fc4361867d19f250d2029c02b032a213c59e90e70286014c1d184e300c6026c214899b016a292410e895e816b0c84250845315e1026e27183a3109e439ca018143016a01d40b7808f0136281c01395c103d62a2a05ac1430d0e492454580b508a60c82031c01f0746050c3b5878309661a1c384880d1806161439f8a470e760644a2683152b82334c99c866700c601d4b4681eb072e3eb442d8fae80c7050c34386c30aba12842ef8b810dda12dc4b9939d15d9014e0158195109e439c0a1966900a6018c072842918d60afc524952b043b1c2418a944d139a11d2072c84f167a439ca0186190d0e03940b6815f011e026c503802722a6412c23c86d70f9a357453b820683d71b0c33e943512de25cc86c917f0a2503963438c6b249202d45708adb03965f9a05ac2110d8619f40e09435070e4a0a031c21102861dac3c184b30d0e1c243a085850e76513418a80c52b823a146698b812672206c33d974912de25cc86c896920b6087441b40538dca00acb348195109e439c10881430c321b0c1bb805308ea1acc23c830d016a10a463582bf00ea05b40af804301620a5c37394a127ee018c0338abd2672178433687d30dda4024337897322fe0adc27a40b588ea0c2c8e1884f167a439ca0180a1016a05b40478a07171102d684e868718d649242b181930bbe057401386ed2b6625bc0de90d9070608c2029c84f167a439ca018619078e02d432d865d0cbe19bc99c973312de25cc86c917f03d618dc406896b0c6218d415f904b15ce4a2c07f805300ea05b428984eb26b1014e02980e483d7197499c87d30d0e19bc32f865b109e2cf487394030c3213e420682bf032206bc3198ae7209607040f5807501c913e64278b3d21ce500c30c83fd052a140436b904b27aa0394274807502da14e42898ae70a1e13e2289c21103824a2c0f8845307051406a0186e52e521a9ca26830b01ca01d40b680b127ee178415b8ae709f3402427ac773163d0ade37285e1038207c422984f481cb08446358ae7251603fc039802720b6278205ac3c7109e2cf487394030c3202d440689df12d60afc2768ae701ca1b5c84280ef0c820d4c23882b681cb070433e928301fe500c4ef84ed109e439c15f86e509a203ac0b380e524e213ac01386a70d564fdc20d85e1104614b43b487d309eb112c5ca44eda8821344075816701ca42740af856289a30d4c1ad830d0f8d02d642790e70d8602d41e1840d0322121415f807515ce122633e81c1230250d2242cc6b08532b9c10886c3286a0f3e4b790d90a250f0e1fe8a610c8902d64278b3d28062fcc70e80b5081a0f0c0b6815f011e0d4c1858a0723b50f0e1e1816701ca433a1e1c3531ad60c2c31c96f0816b38745f983c7109e2cf487394030422186436183fd052e5ca4322944d09d20d14185830d2362009c99c80b52cee023c9ac81bd18d605dc2ef86ed218a0e1e4b790d90707044482d8b9886ef213c59e94030f0612cc34382971fc2161439f873b289a0d6c185816702be42742ae43638c32153405a8c60856f145c07790f906b5098e1a9835501aa059c077814f0e8a535c9ec94cf18e2176433e8396846b2014a21421d88a62bb2103c3fd0b19069e1df842b034e006cb5041a7a2120c3418583bf04be081c2028407035e069c406910e840f44241859403052a0a5c847836283df16bc9e485b0832b00ac25d83bf08561acc88494030286027c372819504ce5d244b790d9104a44442fb970309c633747f396e305160ab485880ff09d64a740b6966c832b5994888839f0bed00ae015809f16fa07bc103819483df027c0158b7d005606540f78489187d07be0f7817d028507be0158b33134a5b440cacc95005712440f78491005606520ddc107218900ae01585d32e9100ae0a1802b02fb06b4344970103aa186498a8825098626e487d83c311e20adc37f9599081a20340dd402b892226942e98b0f134a25bc86c928b2bd625bc86c928b23fa07044b9917f094200ac361838306ee0dac1be8bef144619f4261984b104a0e8c0be8ba905160874ac095ff27ea1cec20696cd2ad5087638487111f4506fe2ff85232556129a0bec453117e3fe4806902918fe1d8c526402b80563254015817d093e305a015c02b02fa027c2808b65093e2d2a015ce01005505f60be81bf1929081e4d28e4712dd06fe0be802b1c0210a20bec02b02861b5c30c817d0d1239d48f081ad26322014a20849103de06ec33d8c7f001217cc22541bba81e130c412957113725c0487d8767304614ba0bec49103de00ac58780b98cfa0704886402b817232540be80b900562a9c33d974512e625a40dd81bf040e589400442078cf65d144b790d9042212120dfc1430d1218640df41bb84ba19ecba2896f21b2050c46886891cea06b411a8207170e0a749a983a32b2505f60f780b9828600ac33d85012e8a12444b790d925fe02e44e28a9f02fa122454b417d93721a2430c95710ece07545e584c326321b5c73a91e124620f0c1c3896b09c63e941d3925f2922098a05cc67b2e8a25bc86c92ff02861a2430c81bf0011) (ReplayFast.packedGroup 6 0x264344817d0c32139412e821d06c6003c03381910c7a277c23a86b3061602bc0f785df299e03541ad849f0e8659fc25982bf171902beba78d6a80cf139412e868906c6003ca0186190c8213a407a830b0462510471180af03a60824033869b0cd902be01380af039e082207ac36308ea2e5c1a994db287616ac772400f8dae470ca2694db0616003c07a82490e8613421b1d1132d1e589c320800f29b6470a10ed4030d12186410e830b061a08b415b87d522ca013c11881a503ea13a4013850d236219b499c852d0a561f7215bc6890dae470c11886450356414cb1b8248846308c4288804b09a108c607a82490e8a1342116c68922261f5432291c3035634a4829421da89a1a243ea91652226013c96d8353043a0d520ecc143013206fe3448619037707544128e611371063e0778345289a5ca204cc02b02fa050c04f86e5097e213ca0181bb073e139413380990f5e1e2402680410026011c853830505f60d4c1ad88252e060ab492881bf2d7102660a1802b02fa06ec372809f097e0e7c272826703b24d1c11680992be24d244ee80a7214e0bec0379676813359449a396b12806213c30c88252e06442c3ee818f037e0d6cb36964d01321b5c29c422daca24d1cb589403109e0a34b0187e512d615b423a86b308f21f741858221264a50e49cb929d219a127c1b141d9828600ac0be81bb0dca027c25f839f09ca099c427822d1e1e076411893390cba208c17886450e7e57c2118c6e5013e099c439836305f630cc7a341d9909e20948858fb304620c140aa816d013213ac0ec96b7016908c6b8194030eb208c4386873b031e0d6a118cfa527061dea116c143005605f40dd86e5013e12fc1cf84e504ce0a3c146823105e24ce415b849f097e4ce4372809f073e13941339403109e08440a1861906c60c0c0aa816d011a13ac8a980b508f2062c1e8841b0ec208b21b1c2110c325174038806f045b19b4337973312de436411682110252462a15bca11056d0bc6a01865d1046207c34d90bb0d56106a15bc61910e61d643bd8687288219148b2894b0aaa470ca26818b068a0d8c0bb4231851a213c412910b03b210bc1e580b5093e28120ecc65f03b242ec05a41bb8056213c25f817d0286027c37282b704ce007cb3480ab069e1ebc3c4804d0082003c0dd823121ce266c25b8e3b09661cf457983d707c906ee372809f04ce5c0ca80899b29460fe454a9703104a050c3c184b319a61a1cb0c852305e206f42ef81ba869f02ac42784bf01360d94873899b040e0d3a1b2c8252e060ac41b593472ca2081c3ee8d471336108ca81961906c90dae30c97f3069e266c2118e612a061a1c1b2c8911ae50d3e889833f0643513432342b782fa0e8c190834f005612fc42790e702fa050c04d82b706d62bec1b282bf06762b6a1b5c7f1093e0d9415f942717050d9657f8484856f0adc2328afa856f213c8738211093e462c63782b7057e12dc5c142b7a2260adcafe86448643050c015817d097e0e8c272940304221b94412970305620f341a7809b06425ac49a396512c06515c3ee835b01aa03ac0b3815f031e129c9fb86a711d631c424f8afb1122462c637836b204a079c719434f83220d9424f88392c090c86015814302fa12fcb8182b107960e8c272809b06ca500c108849f231631bc15b832106d6224441c902486431a1c60184ec856f444c3238645289a1a1c1a7836b11223c6a103c33f21c907ae25481ad0d124784822840d08121aa42748295078631d405a4195881a081c204417d80a65d244b790d92476050c0be800881371e0c25987070135014e372809f00a6099c0ca81eb0055098e221800884630844015966901560e7c11882110056462c637884f21ce114c1be8f4c846312948c5421d8b56609a0f5c01f025312dc00440b5a80658aa04dc4b307ea300a031c67d03822314a1a4053805612fc0ca802b02861864361940300a62f741d291f1109e2cf4031809b00ea05b40af8155011a029c275802722a6412c23c86d7078e1f3405a85db26b2203414995e31d0a06442448af0816b1b0c37285e10dda25bc86c84a1042207ac82d8aec8137018c0158053109e2cf41d29403032a050c04d8303060a532ca2e8293002a006c03880b502520eb4a72821d289a4f5423a421da6fa43742ee4129832a014c031809b0056213c1d2830328ba02d410e850f025108760ca80630d8650d44b790d9094207ae108905b271a2f8a05ac3a5060601c40a186870ac6177c05a81298cf612842258aec816b19f422580088137018c0158053074a06541088143013602d4866882301cb1d6499c40b5909e51743af80150ef61c2418a944d211219bc1e797328137018c0158053109e2cf48f883a5032a2f74a018143013e1a1c3bb80b505f6026c07f815d140e039499285270aba04a46378397218a12845ce409b999a1ddc3bc8687109e500c0c980e52b6619ac99c87dd21621c64a26809b282234842a8817681cb2cf4a01802722a611e423d83c7061e4dca05ac7770ef200ac42783a5280608440a186c329960aec84f801b00de1e0440f809b19d605dc2ef83cf0dd9026e30c86d72e863e32031c02b00a6213c59e91f1074a06545ee94030516018c0b6815f02aa0234275980506a5018e0ca802b00a6213c8c9828b23e20e940a196a305f6429c15780630ef6))) (q (ReplayFast.packedGroup 6 0x3c25d807b3096040c4128b7f094e442c1e5824b00e3050c66c400f801e052c23281e90c3201ec1cf9669097e129c1339455280650bcc2484390a920c34124400f829601c4081807b073e003c1c184e5098a00ac5bd8c6d158a08e46494071820601c461e43838206094c0388b7b090a30f2007c07b073e59a425f84a7001d052e081810f069e015c0a58c6c869f015c61e42b187ca44bc78742a5abe21decb5c964084df1acc0f78474845b0254b1941eb875a07668529153004e11e41e8841a820721fc08141a781222baa081c103005606fa081c1a7020606be25e94032b3a087c03d828b073e6124253884f14f24da48c98f53061a0f1c2a4822d03b21b5c23192b912564dcc0d78e8d14350766abe86948207069c03d839f2cd212fc427826715de0394087805723261dac34a81910d9e1fd48e089a112aa195440e90d916b24ba454d40e595de213c25f86190d1206b40f591930206203407241a7834e00ac1e741a783b201ec1cf9669094e09bc0d3424b8c32092a137c4c3309620948858143013e1864133905f04974c5434480272ae202740d593108493118c116828f051a1e2417893390fb609248668613258e361a124c6870a4642ec29b422d85fa0becc23941506b50836087849f27e6303457c8b23241d076603881a7893e30ea05acc0d096e2d3a038c07b073e00ac0a1809f2cd212fc2538267001f1a24a01861903d2003c147828d034e03940ec86ab0442563c05a809103a60c0c038820d0cd9069e3448619045a069c3bb81d8845b500c35582212b1e02d4b88820d903e46c41868f9a83b311e40ec847b061a500c8d89339041a1d8c3b081f90605083623d84792806106c85883d1016a074cb4040e5ad4a1dec33580e4834f11e40d381d9804a1c7c1eb41a788f60c3423c94030e4646c41e897110169003e34481e9001e1b5c0d381d905fa603c18241d98d1218649a485852d4a07d48b241a781522fcc18290a713ba5c420a6c40d0312101a055c10f0d8e0a2c1cf810f006a1fd4af8876b029a1a5203dc0ab17a221fc116807b015613e45e684bb028607640d38b5480f702ac5e8887f041a078c03d8267045b02ac0e28bcc841b21fc055807b045a02ac1068b3e845b094c0e28ae4841b01ec27180ab045e081c25f8067179902ae43f80ab038a336403d84e30156071410681bf072e131403d825328aa612453c8575094e213ca018b3d0a920c341e38a4f045a186412484b3083646c463582bf22ea02cc14a87610d0e2a3450d4249852e20347f09213057e2fcc39d8248845b043c3fa822d0966203c8158fff207108b614b82bf21921cec930835a841b0714118414d83222682055c07b09c602ac0a68cd9037f124464840ab815601ec133814d13722bbcb8181bf0ec60e5c40995012a2229c463a96ef0f0640ac71b82e520710536055814300f606fc13340ab829a01ec055802b03760e4427184e1041906ee22581bb16c1083601590230886108a0ddc44b096e311a055c07b09c612fc42790e700f6099c0558057072e098c25f884f21ce0e120a6c14d00562a9454d8a6b042e13aa0a6c07b04ce12fc42790e7029a050c27180ab8d12186425f9403109e02ac0f581ad101a026c63582bf052a43944b5830d238611e4ac79153236260820a6c2a514d502ae25f84a70d1208b400784d7057d01ee055860b037602ac137887f041a00ac1258ac3005601ec229814d1dba0fd4286424b8056228a106c0ab098621fc0dd826f092617dc106824b00f6114c4278dfd056e3c041a7841e84970e0c27a978f03b22a5a106c0ab0bee06ec43f8387037602ac261826f2e060ac41e585f70926050c1a787af03625404026899b0786528c0ec83f915f905366fe964b029a010473882291e0102ae43f820d015659a41038219898a1392106c501041a13140158c910056092c24883cc841b06ec280821900562d645828a9b188e0844225820c8433110c015842909e60862280c009097e213c87385008a1b2a940838b60837721fc0dd850d00560fd2286c1bb00563242280c443290d13e60158ba709222f3a10cc49116f5081e0158c388377086430c86890376081a27aca6f093e2992279c21109d5081e10c84bf109e129c873940309ca02ac103899b013656543c181a503563a92103c20703d608b226bca470965086626b849304325c0c4dc95032a0229c410144d789ae567443f805716f1135eb3484d7015513b6108800909d72074c0344d7897e213c87384d6854b0a9454d44d780120a9622182a5096e400a268c84f22a611ea253c4bf109e02ba244c14316f5121664993f918d908360e08be1041a08ca232c02b2fc9112e25884b516b110a662389d516c1108e623849118d90fd62488cd8879f127c2488c14879b324ca448c6c854f013c15343c3959a127c56b43ad8446007426b439787222b0a1c3cb31093e2be21c1ca93093e2b121bbc377021d0d8e0aa815f02da0d4c1ad84eb216238fc2eb86a71ad50ade0208788815f0084057422d8d120d8c11640af802a003400e80b4801f02bc00782b686ef050c5c5814b17350dae56a8b7916fa13cc5a84231846230ea1b2cb0500a62c22118c49f19b1087624f8683224231b20bec09f01ea19f404f86c30dd625cc4b480f5032e4e6ca0b865522822d7207ac90d15ad019e0ec802b0286) (q (ReplayFast.packedGroup 6 0x1b6430c820d043a41dc321968311e210c210ec08d0c321a240ea88270cda14b410687170e2a1c4410e835b06aa0314013905f2989087630c868903aa209c336852d11e24f7c38b87150e26467c36c814b08620c0c051821d04620694b41947b10921252118c1d50c321a24413866d0a5a493438b8715011a1b6432092710b3251ec0c69478843b1a240ea861911e2209c218838f041a1c4c388919f06ae119c4c08318841b1f1404681d50d121b6430c820d069221943ea924d2dad083643287c503aa1a2436c86190c861f5492682a681a31a2430c81d517ae034441387170e2a493433686b924e214b406791ca83e31c441ac97030631023636c81d5011907ae0f58339066e39ea0f5ce67067a3d0a0ecc31d1cbe18a474f41c586620c9c78a8629201d06fe7418e9b05b63a820cdc6d90c324fc45de80e710ca21842cd84992c71063ea14831d13cd02ae43e802b0156003c888887d031d065e0cb832d06723de20cbcf3506663d0a0c7c00f1802126c61f418b9cda0cb4733408d8d1202320bec0cb26fa42a435c40ab81562154015815d801e4442095d4912f62497a08ccd53177903d687b9410816b495c4cb40ab801e128434b409b927a525204cd82b086102360d5970480f32194203406fa33e050a007c87d001d019e5918c0c806b1b5c3ea400f801e3fd401a4063a126232403b97b500f1015e22291de806b019c01a887f00ae3364033803500c6015c43f81be80c7003c1d1966504ba130cc2585f726d246e48d19109077e42b4b81806f05165b8c1108669055a55dc928871f0026018c0d940578986612c00783a32cca00ac02b85f72372468c88490ad2e0601bc12f828b2dc619a4156925100c70d8cb3685ff140d00d6033887f00c6023401a842313ae2dec2488b60806b018c43f8b79011a018c033887f001e026401a825d161a1244598403590fe00d45828b31103a026a01ac00f074604ac01a409b801e02ac4198b2e81330234031887f09da30e2046c06300ce21fc0468b7913ae0022046c00f074621fcb34825d165d018e033808d001e0e8c06b8063134a25cc8bf89690056213c25f800f0746439c00488e5167d018e015800f074659a412e8053001e0e8c06b89a512e645fc4b790d90056213c25f86c300ae19ec00783a3139e439c8fa8063032201d404d8c6b24762e7a046c067001e0e8c0159669134a25bc86c825d15aa21fc108905b06c901be00783a30bee46e41df90ad094e362cc1e828b0cd2423cabb815502ba013c2ae966c806b0a2c419803480cf21fc03384c300de30ec00783a309ca09745a88099187d01be11884c3001e0e8c272825d093e0dacbc78b3280cf019c037802b13a501be012871f07ae003cb5884e9002607a41d19669097e09743c491c30c8e27f403780f513fd01be02b808c80cf119400783a32cd2097403387f100de03d45a78af9181a02d4830934127fd03d60be9427031501be00783a32cd20974124808c80cf003c1d1966904ba12fc0f4806701ea01bc0468c3d181a2c8c05a800f1e464124114885b1d72411c07783492c6e3e6a046c387093e113410e8b7a80df019c00783a32cd201bc02b800f074607a425f825d01ea500c0be940b118625bc4b9890b12d20464151945d011a0abc0c584452436207420e876b0766482c8bb8475051e4f120c5cb490132304208cc00f04ba05f4461897322fe19f4a058619097e0e8c0c5828d031e0a3c178887903360d5c08c830300ea07c40be84452d2602645a4418b85f60bf40af835b18661cec178887882fb2bf404c8acc80df003c1d181e9097e59a412e80f500de015a07ac7af056e17143c4406f897e07a4007825d1e1e0a3c1788879031e0a3430c83a303360d5c0c5945d05d201bc99092510a5605dc33685df0cde05f4007825d038a03d20c5c6c3001e0e8c25f828d051e066c1ab8879015e500c08c8cf5060601d4046943922a6076423c87db0ec2062c336866f03d6065c226893083d7003c12e80f50a1e071604c84ae8337500c1a393f51f36513423a85392b3d0466147828d280628443ac90cd03d642c42ff811902ed019e00783a32cd209740cd8067187a2e2c0e2820c80cf12fc02b8067038b003c1d1966904ba12fc0f490e7038a0adc11c8fcf18d5071625f81e921ce003c1d19669013634e463582bf038a05b40aa815f0086444cb948357053e1914353830d0e0e196c32e85d728c9019e00783a3171e019c59a419b854a003c1d1966904ba066c25f81e906421e2411c80eb009a0d4c1f2847120a6567c23196368643003c1d1966904ba066c31084bf1e1e026c1909113031e2cbc1c581971e32398c7948f2b1e4a127c19a419b821e06d40cd8b2e86433c3c889834706410a9600783a32cd20974124c24902fb1134a0f817c849303d404c8b3284731e240758efe838b003c1d1966904ba03bc1ad91130b6605b4302878318d60ddc36b854f0f12191a03dc07b124e2b0a0d7cf1f07da0fbc1ef8f0c82971a2488994692c4e1f52081c1c5165d037e06f9684801f21f4007407b925e01ea072d661293623e203dccbf00e317bc6644035806a0a92007c87f0206052c038800f00f60e7c0d7966880e308e4007807b0206039403841af835e099a007c87f001e08e6081814b80563362007c00f00f60e7c249814b04ce040c04f8cd88297) (ReplayFast.packedGroup 6 0x22c037955122a621f436e884f153a554cadd406f801e087480e89b900de06ee00984d080df01bc0dd43c3aa22266a1d6c16118c90ea61d4832d067240da1d4cfef06663f5215fc2bd0936224215ac4252b861e0c29285ab0b4e55ea131d037067a3ac2012c00f043a009415e825d0d82291414e8747031e0ad401282bd001e09743608a45053a1d1c384821d062a03141318ba2856b003c12e84e5043a12ec055828d110212842468c94851b1234648402584ba139415e800f043a00941598e85018a0c5438487110efa0afc15a84bb073d009615e825d001e0094bc58dff057e599415a402584ba21a4432886109ca003c1468021148a101c17796b30026097427282bd001e08749f88c1d236e1e0c15f84212a1e0092146c01304ba2194272800f043a0f741f28f0f051a4954c0993f12292135430d439f801e046410e42b18cd2197c89541b19e1e0f740d8865f009e0f9482982b10752498c1cf43a9801e1c2a158cf0f07ba0ac41f281b1008e092423883a930860eb4368839e875b0f7415883e51e1e06c4023824908e20ea4c2183ad0db20e7a1d6c3dd05623c3c0d88047049200341f2905310a219ac2338879075a003c44143a987ba1a9c78781b1009e197c89b839f873e06d20d8c3dd1e1e0f940c483a903610ece19c833d1d0d0eb686e824887530e7c78743a38566003c53f821c80d3004c332806922a6431c013439f83ea0fe21cbd24719690e4e16c8e2a8717198c89843879b3e25dc69d43858dae515c3234241a85a2f7c1209062870739f473583791ce50dde3b1915886d70d2c87b436586960b9ca9c4363867a39da1acc6131ced0d5e452845486ab003ca9e40db81b6251a1a4c34918ba17942f58cc88693333c49685f119890cd632e86670ac2167c2b14321a0260cc475043178082434217ec82504f209f426681dd08690a7e14f814a856f09ec13b967327e20872159c355177a087214fc00f043a064c14f827b04fa0acc23a849d090e2892159c29f0326003c10e872104f609dc13e84df177a515c1f2429f853e064c146c4df001e087413d8277177a09dc13e828c853f0f4c13d827d08ea287a146c86507c90a0ea11821c833b1c1ca2f419388a2003c10e887d094230fa0bcc259099639420b9c01304f64eaa012c2b302e629ec0358ceb177a169c0bc4021801e08740ce829f04ba0a0c1468849032602ac0108025056d0a0e05280a3050622443c194b6804b09e401282b2856f080c007821d00361b045de93f110d2219402386fd159616ac3ea8142853f004c1468849033a064c12e84df280611ec1118221236a008410184830285008600c808b0042080a146c19d032602ac12e800f051a1a244db829f074a0adc76b82b2856f02ac007821d056e12345c242b7801e087479883231e910a7e1468689033a0a7c0c942a3814611b4012429f8db2003c10e89b727e250ec5de8619013e21840cd8a30851b050c0c9419d8326003c9be8b3b033a022c04b829f0622033c146429f8026003c59d937d04f6454c146ca8102850676009819304f609740ce8143249e3514101419d84ba003c59d937d019e080c540848a804b097400783a51a12028c010801b004a429a0c9cc3b11021142012d6112da9008600980150339006e18196f905f5004e15183930026006c007821d0e361c343e794a7004212845284021856e13a4978828c8027003c15b819309d2004c38d80210e1a1b5c14f831701e5006e33d8013004a008400d80ab05fa285404f91a513b50a7e15b871b0e1a0a7a18bc7c917b10a7e36b829e85fb003c250821c856f021451d887f05460adc44142f1905a40f215bc143149d0a9e5de82a589c6283a151c87d0725018e03188d2853f1f24779428d8e36008418a824884bf2a1c125c357043909261ac8fdb043908c62b8911f0b5d087610e809f168e02145fb80ab234e0022037c06f005508768028bfe824325342e0406d8b9e03240368120841b021465241f1810a21f48cf8c25183e20940ea95b70db21a2430c905f099210cc8258e610556092a0a5c085146d03462f48c9e813309ec9e2408d811a186434481d524990236046814b01a20ebc106408d8296034410688270e2602340ea8689233e087426e81f1266a02648ee421d829603441068689104e138cc1641f189ba604c8ee414b841a209c38981d5233e0ab41c7843102961374c0991c68297034410681d503e2467c389838f104e0ab4218887b02960244046889b0b9a5a0a0f8c2ad19ad052e3449701266a5a0c8a691d904d5034610688270e2a1c4c04681d50d12467c06883a1055a0e3c78284312d0649542bb40d190fa467c36c814b0e2e1c5410686890c320234068864324e207c443295710a5a08741188999004e417c1d489f906b107c60b28161040503460d2919f0db2052c4138707011a075434486190492097c06880ef0cda08e43b0863d17d607c2068c08d0e0e097c8cf86d90296209c38b871503aa1a2430c85170faa217c068866d06b214b4ae2425f8db221943e285170fa909261d4820c8473210c435423181ce15cc4cc421d82de05c48b0420d904e1c4c388808d03aa1a248cf8619041a24944788433086249349ef866d131e14b410e8467062d087638b87150d121b6430c93f1177a1b843ea864110c606948cc420d904e1c4c0ea8689233e))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c4ca454d863623ea2a3c31b21ed14e618d90f48a6f0c6c85441bf837e0872297c7bd04390d461a8821c869b0d3410e4295852a0872150c31b05410d161a2821c86970d2c10e40f181e208721a3c34704390cfe19f821c861b0c3410e40e981d20872145c28b04390a7618d829c87570c6c1d5431186360c42295c31b0f9d03ee18d80fa86b70d6c10e45278f820872147c28f04390a5e14b821c86a70d4c10e451f86361f221d0c3a1043903ae075821c86170c2c10e45179a820872289c7c5043905163b5814489b7136c6b5821c81df03bc10e41098d26270c08488af06662fc225dc4bb221104a6554800f043a04a4288c87d1551143e35886b70186524c44482028a1b003c10e85018936064a253c00f043a191425340f38f6e03cc18a80c508f5073604281cd0a0213e65b6800f043a21f427c4501813e2aa4007821d2b3a0a320e6c085039a140443f8e2118f514060428b6d001e087444084f989422df20e6c87f10f6073227ac005063a0c8c6b644f386663b22276cbc514f913a65728445173513761148f1c89af39b41998e7a89ab0cf41148f0889a30cf47c144c3898612ce2598331063a378a261c4d106620c9c26144d199360c7474d81e71cbd130e80681e71e2912ce6f283271c4912be11487ba894f043c0ecc1d906620ccc7618ecd0c52399224ec835064e3d8c77e86291ed907160e28ac883b32d0c19e9448838b07140ec94488117022c1948499a02e40344169012892712ec88498392345122e00781970439121e3d1813a8027004cb64409980260262242c0130ba1120e009947a822f004c08b446d802651d206cc01301b111960098f0a88b7004c6ea4455802614e2228c0131325113600985368897004c7c6443980264152214c0131c7d109e0098b728847004c6cc441f802650e220ec0132649106e00997428833004cb7643f5802649e21f6c01318390fa6009857687bf004c9b243d380263f7a1e8c0131fcd0f3e00993bc879b004cbe643cb80264aba1e1c0130b210ece0099616875b004c9d443a3802657121c9c013211d0d0e00992c0862b004c8a9431380261f9a178c01324850b6600990a085a7004c9b942d180264d62161c013108d0afe00991da856b004c8d842a3802645ea12ec013221d07fe00990a2839f004c83541bf8026419209dc0130e45009e0098026804b1dcc6614021801e0874012802110fe00ac094c4a119b100860948021233e050c007821d004a22041464025804a09741d296688253097401283a52cca00941ee83a505450096012812911022f340a18129233e04ec01041b187d20fe44ef8d468277003c24d821c82530094007821d09422f4204bc31d203d022e81b82f1204d01be387871c804b01bc01282bd04ba003c0458a450276080c0d180970f065a7c0ff868f236e5fec3328669039e550c0d882bd2d22003c10e81bf05b20b34740833d064e3f0c0948fba837f0af4b48800f043a06fc19b833d064e385c0948e0a837f377c1608de083630af4007821d076606fc0d88de6839f004c0b48d992b5d06fe15e800f043a0ecc0d88e8705863a520d8d691001e087419b83271fca3f1c094d5c31906454204bc06f04ba003c10e81b1012e04a40df82dd1e7106fe7078323066e0ce47138de72792390a094c097036201bc12e82e505b637d204bc1b1004a137c12e806f0116080c64e82bd001e09dc87b83fd012e0b4cac3842b0f0a04a417282cf1c36387c2088008825310ac09482d11c7a38e420c8008825304a480141b1811629140378025057a003c10e81b1297a0a743848747037e073c166904d067a0ca475d83412031073e72a833d065237ac1a08e2a837f402c19e83291d2e0d047fb41b1804a137c12e806f0116080c64e82bd001e087404b81b114ba545ca8e81cf064606fc80c41cf9f9a3bac1bd8ff0837f0c8c1c941b180de022c00782bd004a097464e820309be025c708813b03aa34b428f842f080202ac26f810f001e21f40958f67001e0874191845b2e163fca04bc3fd301229ea045c097011601bc12e800f043a06fc15f825d00de080c3979587245646dc30284270362064a0dfc2bd001e087487b91e722c2562415f4097812e0af43c1872f2d2238ec012800f302a01bc12e821d09be080c8db90530cca06fc7ed916326fa0c4c18a8175253a088c8e186052f9106fe012800f302a454443281b10041025e15e87830e5e1a3cb488e3b004a003cc0a806f04ba08740b482b506820e8c10191b720a619a40e784750aba18ec3fd84a1004230fa045c06f004a0974045806f057a0974007821d0d82025c1918339037e0b6472193c9203106fe72a93c91c55025e12e800f057a1b047a0408b857a003c10e86c11aea06fc19383371f9a38546b78fe306860b347e0406f804a0af412e800f00de24a41d6808b13460f0a045c25d004a0584052806f075a022c49482bd29be131c4cd80ab2a1d022e494808b012d0eb605282bd0f05022e49482bd001e08740df899b001e5444bc586db011506fe15e8e8b1d76345419182c1037e0d0c74b4097857a003c3e689a310d21094a88808b1d163aec1608e968117003c10e8327066e3f346b78be480df21fc007821d004a0584037825d03d501be00982bd004a003c4af87072a221d2c87b9485208a058438483ad04ba137c04b82772486) (q (ReplayFast.packedGroup 6 0x138c26f8b6707560bcc31081ef10b206d431c85b70db6470c91497f3106a232419e964483df003c1d5827709be0a440f783fd295a52ac18a860a83df137c00783ab021e0d8c0f784e316ce0bd4310887d0dce211445c922908e621e433186b90b3a17aa45cc4df26cd211600786ab0d621adc238870f2c9210221b1c87d06c517166af8d330c5235a21b1c00f16ce164406785c507561b9c26f886f06c611e22f5c835067a21121b1c00f09c6243c4b582f5108a244c19e88b883df003c27184df16ce0eac17982f503de1b6c36b86e70b661d3402885191256170483f8be9101e21141b1833d1cfe04a442d85ea92571aa449585630cce21e2495c65d10f107be31081ef0b6a1e7437381f310c2033c3878a81202a19844d6490d8bbe0d2483e807a92173e447ab890b121a0b042e88f42924f5ecc19b8834893b1274087492590fa1b9a491cf6506463cfa490cf41066e39e2489c33d1cf1110633b84410011243e4878f909217242c7c8490f867a39c2486cf911eae0b34702490b9eae0b3c7d849019e7e0ce47d6483d8cca198430f883c91f7196c32f807291f30ce47718fb707023d5a47bca0f001d20a637b882891e30c8c6a748eb8dee2bdc2d680c320ae21843b348e58e8e013414e48b391663d9c73c83230d8a3d02470cfc7066e3a6a237c62108de1e3246fce9b063a3aa246cc31d1d61234674d83231d0d1e36310862d0f1a0c42467c87f2fdd23262508afc918b063c4628331065a0c7479993dd1cd523167ad8327064639b49ee8f3490b307cc006979e8b7b16f47a1482b8ba607aa317c6cd0422270c42c862e80c7084403193fe8ff71b446e343438e120d0a0bcc84f02f1195e1ee87fa8913122441545e98bd2195a012c02517a1230e0ae97c4917f531415947cb859e240207ac0a52ef102d607a80b48f931f243e5469f80421a7a189c29f062500f601e975480d709e4035448784f6121a3cfc79f001d22de0248b68915f1ecc0074353a7e20d4a177c2ef053d22aea07829e8c5f179431746cb8c3e1b2a31bc2ef0c6d0d6e742835a914b4f7c89448a3993201f458a489d800a226e18e83291b4922260d9840a90c72174229828490bb1364a77450584f61c4438c879d0a0920f603980268e030ff42f14213a0ae1c52040c213053d01fe040807e863f0c7c6b683331ae10c7e19683391b490b8e6c1885b1b09091635786ad063e20f209fc6210b225f0209bc137048a04fc1718dee827b1c0481a4137826e04f2429c85306660ce470648539c6a0cb470b470186723f4a0c5c7010662062a380c18b066e3cd21dbcec506663aba13fc0cb0c161612003d11d21c20edc1dc80070e020c22035c0c100d6009a115c031045504fe09f827f0489214631086b8908f338c35c483d9ba21ae241ccda30d7104fe13f813e890f1d6424347c189961f0241bc3bf043920ce04f8c52904f39dc19b8f3e8c9343644b788d7129e58bc324926e8fcf3d742098f5e85c704e40998de4826f04dc3f3413d9cb6050409e42d585aa0b8c16e8fd090432a2415d48078b46460a402c6610c3a1da421442e385c60b523ffc8050ffe5e6a402c1290be22aca3ffc12908ee328c653447788ee2aca2f5ccd10bd62b1a2decf451e7a3b546fa85bd1e7d14ae88f87450a551ff60d280268ff318e42db47f3810a304a251c08509451f9e13f8e5b025e3aba258c7470a3d12ae25584b118f11f963a387cc8ea71cc485f43438e2215c41a1450f8c7216ba19dc277004e108c02885b084571cac29d87532365040e714930480a7014c56a822b10fe040a029c22b10fe1f7c004850f166604a4029833b03251f7e05587d590fe04a2287c87d04550c6e18d850e81e70c6c079421daaee08723e7c31b16751f3618d915480df0c6c037401b8636006a0bec31b02f904ae18d812a8f970c6c58341198636046239cc739043903d618d80f48133026410e40b5863602d2241c48304391f2618d89cc832b0c6c0ca40af815e0872007c00f04391f1618d92d68f875e5c10e47c1863632aa3dec31b2f151eee18d8c688f6f0c6c444429986360a623dac31b29751ebe18d87b68f430c6c5f2479f8636302a3cbc31b2a551e2618d95388f030c6c628477d86362972385c31b0e151dce18d89248ee30c6c95b43a786360e9a3b7ce4b043910a6214821c8edb5b8c10e476786363cda3b2cecf043907ce18d81f28e5f0c6c59c4729863628c2392c31b14c51c8e18d8cea8e430c6cc0c471f86362b2a38ec31b29251c6e18d92f08e2b0c6c9d6470f86362b8a386c31b147d1c0eb5e821c8ddb2f9c10e46e586361c92365c31b0f691b0618d8a9c8d7b0c6c4fa46a1863643a234dc31b22a11a5e18d953c8d2b0c6c49140838636020a343c31b0f950e5618d83948d031a5410e467d8636465232ac31b2471194618d97988c9b0c6c989464586364bda321c31b12bd18e618d92568c6f0c6c724463586366072319c31b26e918c618d936a8c5b0c6cbd8462186364df230dc31b27d1183618d928e8c170c6c9e845ff86364b8a2fdc31b2181179e18d962c8bc70c6cb4445d3863626721d1c3a30439174618d952c8b9f0c6ca9d45cd8636551a2e4c31b2aa1171618d94908b830c6c8404591863643722c6c31b2679161618d93768aef0c6c9f54575863647aa2b6c31b22f115ae18d87de8aab) (ReplayFast.packedGroup 6 0x45c57a800f025613d40ba84e1027e066c38596652965045e02a84e5004201541a9804715ea003c59b815f032221fc27a812b022e05d40cd838b036105d60b487d710c21ca208bc00f025601541a981690042011c57a813f029a101c1778b37029e057c0c8887f01aa13d41e384bb0362218438f85ab17e6108c08b91370cde23ec3af82af02e906c6007812b00aa0d4c0b4887f004203543eb87bd0b562fcc89b96b90cde0c140bad4b70f0a31c426384e8827f04fc0c9416990d216b43eb413f804201541a9813387ba0f9488c8f0e8257015415940f9809e1072041cb2515a5015602a887f074a007c26f84e3001e21f404180f92d220d0434d81ea81f3003c07c812b27923d0419c8fb08257248400740f9801e03e434b882a81f321f41d28021001e213c07c81eb03e61e74a7487d7002a003400e80cf0c1a0fe412d80b1112205d420688070c3206ca07cc84f0c4209ec0b0816902a2269c9e489010bb20dc4b81865d0cd6199c3be81b10ac601cc2f08891167a108a041c055003e138c007808302d2026a041c87d00aa0e9400f84e3001e03e40b0808311ee1ef42d584250abe04ac2508024825722cc00740f9803e138c1be4083ac7a283a02ac24d0106007c26f84e3001e1bdc3d7856f00aa03144d38697068214dc3db8ca30e121c4407c9685027e4c3c2d286690cce19841d586b908e210bcb55877b060103e634b8241285a16940954055849a020c00786f70ade007c15280f90b5a01542eb93790cb6198434a886f074e1c740988f0f03250156041800f0dee16ac26f887d0e161ebc372887f003e138c06096850ee21f04099865700aa1034250834e854b003c00f82a4849b020c00f84df09c6003c34382bb141e003c27184df003e020c43f887d0d0e0aec1e8870b0f7a456412688790f3207a430694b3071702ac094424d8dee19ac436838b049a1e021e8c7af0dca1bdc3da84750376011c50787bd22b24ce432e95a51c46556215dc00f0f5e1bdc43e80c5134e1a5c1a093c921661dc41b897030e121c44025865d0576388c087955726b623e4bd9437f9aca0ce46a7408390fe020a1bec09b001d020e1bf800f0756007c26f84e307a2020c09480ab07ea096c3de870b00de5fec054837c87eb04a404183d106fe21945f9814286fb327415d83010c9a5974169425b801e026c3ce81f30a3e1834006874517e6043c57a89268107003c00f84e30106026a099c06f0d2a183431a96510a960afcad4408387a20dfc00f84e3001e1e74a74808310d216a436b869b0c1a043c1fa8921124e0644087837d0a7604cc0a18cc08267096c3fa8ab71cfe04cc77343f5801e0dfc1e880830b46138c00f882681070dfc00785d3109e0dfc3ce800f0c4221f4041861103e6033c1e8846307c7050c09443d186fe0e0e007887d0fad0dfe007801f09c607aa1b8c879267218b2120c6210d7a290429b824083df02a428c412b8c4209ec2c280cb119a07bc831800b0cd217544f7401f89c6137c00f80b502560b9c007837f06523d5c00783711e250dfe271801f0256279c007412b825602d417382f305ea0e9415e801f09be138c007887d0fca0f441bf91f9070627ec215857b07c60c9c02c8f611ec61f2c2cf88ef1eca229c2a0895287c70fd41f1442b864e3d221facde9126623a402c87cb105d0f8e7ac8f6b06e23e7a1e8c7e50e8e15ec2d380490b5623ac6b08ce71ac6357c1158d6686ff3d7c1938e7086fb3e2c4168fa8825702d41d2801f09be138c007812b2c862194440886910c20df4026804900a2153c24e437d801e23043a385f50f3619141c187c5255a24344bc8d6085330ff4b41412b816a0e9400f84e31052003a05ac4df003e1f5443e800f028600aca2687c908e901569e08646803f137c271800f0c42015409583a50a8e21f42e48299119e124c1be80b50a7211cc00f90630482197c509401f801e138c09583a50b920a6424980212a8221f402a94c11206243c1bf83a509c6007c00484b7167d0dfe220890a816b137c09583a506fa003c2e4829910fa10248e1874b0e5e26ec38c880f001e57f405a437d801e00842e4804d06fa0a7438487b3019e4d9a1bec04d07fa44e2095c7df001e04ac2e084e309be015407b94c112060dfc19e8e69001e138c26f890300aa530407b812b0b820dfc19e83f506fa395a1bfcf5707ea0df4771412b801e138c26f805501ee5304481890f07ea04ac19e884b1cd104ae7ab837f1f6d015643f800f0c42137c2718055074a151caa08c5b0b920a642db8abf09261aac36b91c32aa6043c29c83d1001a0a743a0812a87a3003c31085b70dae043c2d98605074a1ecc38487110efe04ae27184af106901560078b670256186436b836300aa1e321b1c62110b21fe202ac619001e0eac17a82bd04ee137c14883d106c6164402a43638c32412a02ac457001e1884481827709be138c0f98537121e2cf435c802708e201541b1857707ea223c268833d08223d5c7d88fb924b6445c1f143f59f3a0cf4739436389aa39cc48784d50b3a00220f7d06314820fd2095c00f09c6137c1d5836303de04ac1798c9d267107be1b1800f09c6137c1d582f30c5a04ac64e88788257003c27184df16ce240c0f785d30622243ca56812b085613540048e730b3b1044737412b86220074516871902560f6a0f7c10f001e))) (q (ReplayFast.packedGroup 6 0x4d6002831d001e1abc358847d1a3e339c6ab813508ba364a0acc28b04ee187c33086650746054cbf48072816b0f44143815906fa00146d483a7063a0a2c0078d4d0cca02d467e90991b860b7c0f384d915bd02d61e8828702b20df40028da904ee549c05a43d182b2000c330865925de0d2c2b081610ded0a1e0ac837d000614c414383871a76367c449803b127622a41e8889d0dee1b1409683ef057a029c0a98ced2a1234921e8c00f0d5e1864352835110d60f446d2428782b20df40028049074e09dc35786a5050e0c741a8828b10d6372c42d83611a56187ca93806b19e610946be43ef84ee187c33086590aba156c2e8838a850f05641be800500920e9c13b86af0d4a0c741a8828b050e21ac456862910b60fbc215952708bd10ae30f8ce5158e04d468e806b1a6e10961648bd087df187c3308659071615740b385c486fb000ca5f428782b20e9c13b86af0c32187c352800f06a20a2c435837d07160a1c560439b8ed255321c5c08f07450df600786190cc219642ae82871582059c0428d6510b632ca143cbc9073632c20acc3a7000609dc3308659071615840ac837d07f6109468583ef0b7253041438d18884b00a41148d3a87f7346c0148da886fb056430c810f0cb219841c5855d0ac20bd41be43ef8c321a9408786af10d6345c1e8c85b010a32ca0acc6590cc20e2c2b08741074e000c29883ef07a2000c1d386590cc20e2c2b087410aba0fec1c382f5083a0564007837c87df0fec1c38d1b083a05641f788ac883b55b41a6832700090fee1c483fb0052346a1fcc0291a1e0b841638d152a3e341a1c5c3a707f224a41c583fb0c3214821fdc38700520f421fcc3a700061abc30c86a510d60564007808507160dbc42d8cb319520f4435786a510d618640428cb300520e1c06e802f02de2ad21b7c36f1a2d0fd61fa858710b637321fac85b1a350fbe6e68d1b147a1cc42c3802906560e1c19f800482b31abc352886b0c320e2c1f7810f02b10fbe456833d07a334043148d1082b3186404284a11965034e35886ad0c3e023c0ac80d3004d0e9e30e8619074e1d2c40a43a78e4e0dfa1c5cd4d0452346a1bfc19306fe35341f78dc286ff0fc41fd8d3e86fb0ce40b883ae8673340c1148d328647003c1d740b586c234c2001c0030646180c30286ad0cc21a9432c837d0b6e1d1c05a856112521e5c1b280a9000a1b9c43e8338816b0dfc17a80b486ff1d1c1b2800505121e743bb872e86fb000c19186050b4e0df42e782f516ce22721bec3230b4e0124001860504ee187c33086590ac20dfc44e80c506fa009a1bfc2f3016b02d41d8437daca655021b8c36500090d9e6858d0706ce33fa1b2c327063a342a1a0c6031105000e19186030d5a1a9400185b70a26003c441402d813e22ea001c57b0a6209dc30f8665090600b40499099001e0d14002834b06a21ac435786190c3e198433186650d4a1964a3e840307fa0a2c435847d069e000c8578cf3068236e2001c73100050d3e6d28dbf19f60d0616f885c80071e3c1a08989131a447488284fd000600c4184845d19dd0d063c787b0805b0d140028351001e0c8c30186050af614c430c861f0cc219641369261067235946af8d3319ce1584398802d09fa455c4c8875310aa216c0718d68867309b413b86190c3e010c0d98d3306720d045b3834b2a4e00146aa83611a3d0d061148d028673068409743238d5a198435286590b5e16c42ae855b0ba20d42190c3ef032504be30c86610cb2340c19e8327066235940028d550e8e26b490294e919ce347c097832105ea0ec2190cce71abe198432c8d630ac214fc67b41a1864201245b381a10b1a00143a38d1f063a35541b283731aa10c8619188f106410c8e1bf81a196ce06846b24321a7920012182c8d1064e238212dc3231a0907ce12d8fc9066e07ca15dc5d3001d0a96193832084b70c9c0f9424d86623012120cc05063a3a7a103c8d91d4107ce74e83231d1107a6685832d1a0906c602a81ad801e348ca5a882d035a0cdc1988fd0835b3aa41968e868337062c0074169838a043a09fc4bf08e904ae002831d1b41045e2f3850e815706b4961403585ca501a012c12b004a1d0c4328055001e13d41a9806f0fae1ef40ba8035015641b420d8634815701541a9812b004a219443f800f0fae13d43a18175018616ac30687990f7a05a434a81290156594431a811710f21974320817b080211d208bc05509c212fcbdb95f1040d00d602a800f06a604ac01288650fae169c5fc85ab0c1a1e643de81690d2a13d438e80350c6a5584a20864120da196c32e91fb10f2138409497b70e0a13b201ac055001e0d4c43287d70b5605a49618634804b015400784f506a604ac3d5811702d204fc0cd86f70b4e16ac01a810f036223ac57b873b0f7e415ca5b883b03d210340c881fb2416157c4a080248363015400783530dee169c2d5803f008e4c442068f0f036255e43c196b90ebe37620d8c055001e52dcade920b1121066e02a8353027e003c095811709ea003c0b4819b0e3a415c3db82028337015443884e4827f0154007812b06a605a408b84f50336139409f88710e39066e08b887f04cd05d60b4911f0ece17d44309130827f10344624117827e103409f8117080e01541a98047001e13d40958175033611ac23491308337008402a8353008e) (q (ReplayFast.packedGroup 6 0x100c33186650862003c30c84d902c636dc0b58db105c255520b5c6630cca10c43af9135085d058e26c800f0c3211742128c7d18ee1fd46e995231bad040602f83a700b6003c01d83fd08061ac4357861902c6001423e810106a2375c6d28dbf1b66136422e87ac82c7017c1d3805b0516003c01d83fd068e36946df8db309b2058c2308d8282c7198432c95332a1e15820a9c6610cb215842ad80d300ca44fc6ad410184ee000c1d3803b08060ff402d828b00be0404183824b0cc21964a9985612cae0ae2080c6af0d620c1c23e800f0202058c0a9872d10b9058e35786b1060e11f430c8d9d1b8636f46d58d7b08ba0b2c5d287f517550406183824b001e16e405b855902020bb46ce410182a60d740808d0682a71abc358830708fa04e627b827082031abc358830708fa13641ae8d791afa03de6bf845d0b0631ca05bc3f3001e02dc35786b1060e11f422e80851742310427b841305be33a205bcd9b06d235e202fc3a700b60a5c145800f00760ff4201804d000614c413b86b10d5e198c33286a506960cfc1a6800508fa21ac02f80f7086202dc6df8db31a2e360c22e841318862e4401782cd0ab233ea07bc6190c3e198432c875f2a9a540c1d795330aba05c499a81b2816f198c3328431016e03dc42d8153027234340808d0682a736b46be810188ba104c62540f79b9a04e468d40b79a1e04e46dc405f8cc219642ad856102de0e9c02d828b0645016e1d3803b07fa100c330865900be03042b0892900b60cf41d3803b08060ff402f80b701831d0431b40b7874e00ec20183ba80b70e9c01d805f00b60ff433186651a1a343c05b8005120610c44768d0680bf016c01d805f11ca02fe05a8d170666342a02fc6630cb20e9c01d805f0cc2158402d8365000a0134001861f0526594c174817306ce02d41648288816b0cc419e8da480bf0e9c02d8365000a00ec1fe8403009a000c35886af0d5a187430c861f0cc2199435286590ba21d04243855d053a5304435805f0366610439b826112f2138413f405f8c32187c3048883004206ca02dc03b009a000c13b86610cb2016c02f889d01ee03141f7815302c620f42b082eb0b9d017e00186610cb24bbc2b0855b02c61bda02dc03b0cc21964472805b05ea24a42b0405b8076000c330865900b615842ad94f902c603dc3a4405b8076239400182770cc219642e885b905d61574a6088b7000a0c746d38d770702349201dc3a700061ac435786610cc6199432c80b50e960ffc060803b0ac2426402d805f06fa4bbc3c4800508fa22746ce8d9b05d60e0ca61845d086210f4585405f80b60304001805f1a160d9419e80052982369202fc05b016a00ec32c86610aba15843a5800305ea017c1d881711a060cf420e8d6480bf1964330803b0aba158417a805b0006017c1d540b786520c9c68b405f870605c46b2833d1a05016e1d3828b001e02d4332803b213203041ff86b10d5e016c1be9647000a11f46ce8d9b298611740428b0a80b7003c332803b21321964330855d0182017c19c8171259900ee060803b125234ec05b835100b502de05a80c1007624a43a580030cc2198c3cb85d105d235dc3228da70ed20a241ba80048077030405a874b0076190c6d2889d067a0df4685403b818200ec002833f06fa017e69d805b8452342a01dc531074e02d4060828b00860ffc3f883dd000609dc30a8273016e591ca938d9d1a76337c6cf8d9b1b4a34940bf803b09ce117439880bf2fd623cc4829105111a09d41de84ff09fa017c02d84150fc6189c311857d044e5a5205bc6af0d620c1c23e800f07ba14c412f82871a1a336c6808d111a2e1174042822718e60ce42c0857d016e05ac6c940b78c32003c0428c7700ea185430f81011616526404988b1004e242405b8564850f0a1c1148d42850f0dbc09cc7310b0e0cac51e40c1874e02d41ff82770d621abc30f838901820a1c002847d0746549c1e8889b05160e2c2158559074e00141c4889b001e0ffc001844108ba36b46d98d271b5e36ac2c0813909b22ab2220c3a7000a0e2444d828b001e1abc35883ff08fa000c22084d91b7236ecb868dbf0b022a8a220cba107222a82215c38907a2226c2154361801e198433186650cb211741b08d2f084a56b2215c2772a4e10ac1b08d2e885710ac217c3611a4d10ae00786610cc6199432c845d084a0d84ad6442589b20b845d043d1863a0d421d1c6af0d620e9c05a83ff050e11f400280c100520e2400186190cc619946868d0f1a02097c1b2845d09b20e0c1458c77174206641fc82e1161610c468a80932a150a1e06083a7005202d43a580030cc2198c1be8d0f1a020a1c68b8289068e5ce43cb82e9059319143b442879a2200ec1d385310c3a198432c83330e620a2c143855b1a26121c2c08d1909fa24dca8a42878666003c2ac8d15026b0b8455740c1874e00a400186b10d5e1ab433286a5213203041be8d0f1a02211c16f84d903ce530468b8333001e0a2c56f40c18d5e1ac41d380b507fe11f40028665213200a435686a5063a0a2c0608d0d1a1e3404423845d05be079c56e40c1874e001418e82950516003c35786b1016a0ffc23e8665213209dc30f8663026a0304035845108b208140accd7b1b560b2422e8ba8826b0e9c05a86590cc215842ae866521320ffc002831d02b204d418e800f2599) (ReplayFast.packedGroup 6 0x1864986874d0cc219642a381630182034c44e40c196ce02fc019c05528d9001e06080070c32000c3308659135a00cc31c8101077e174a019c0030c324c34060800704ee1874332842901ee0a2c1c784c9006503de30c8003261a0d1c3578517001e198432c81350b3e158c88389ad0182001c028874d04ee1ac488983fd11060fec4ae816f2a32055407b8da3105a36720b7c52f0c3a187c331802704ba019443b8804826b0304003861900064c3413b86af0c3a187c330865929a604d414c83d92e0205bc4d685b90302003c28b828b02d610a40bf80050ebe218c1f941818cc2186432c8003135a151c0808777051105be00380c1026a000c16b8bad02dd05fe6ce94c3050905be00182d725de227400786a50d5e21ac5b74135800601441df8639222605ac1f440c1800e1864001930d0d5e187430f86610cca1964b5483db07fa0304a699099026a003c28b828b02de05fc4d6834b05ad05be30c80030516003c33294d3213200a40b79107040a343a0b7c00302d61864986828b0aa205ba0bfcd9d29862ba4584843b163905be35286ad0e72003c1028d5b309209920b5c345068e0b5a09ac0070006030430f861d07b61d34331854705ea040423384872671040630c8005113a441c1b2405b80b63672060c0072d520ff400186650182151cb79813502022dbc02d80551b39016e30c833300b6441c6df41638cc2196430296ba82a70994a008268826b000c30c930d00a25aa41fe85470cca5bcc30f861d07b61ac435786610d4a196443589ad220e167c1b28563045a0014053846702e6093c43e8265025d040630c85210c325c7c08081430afe066443f8b308203315c2228b1c8183001cb54861900064c34357800f0a2e0a2c060808518ae110c5db40c18c32000c98686af0a2e196430f861d000e0f6cb5483fd08ae0f7433084a3123e225c0808d9d135a0d2c06041018af618640148d0f220e1bec1dd40f7aed22ad41c88bb68183003c30c8003005f4c3435686a5005d001e003861900064c34357851700bf003c5b74007800e017c05ac3330075017e00186390812151c003838900a21864986861f0cc21964883859f06ca001414487770ac602a40d9405b8662343a01dc0030a8e0e240288619261a09dc30f86630cb236fc6d9889d016a345c2d080c5004e3f6411682eb11da360a003c0030c32198432c803b000e18e402d89ad01820eea02dc0030076001c2a386191b5236746d2910706ca0014144877700bd001e30c930d0d621abc007851700b636a46ce8d9b1b4a0fc41a3800508fa117460c8c7d09460a2c48c8bab0876001a02dc6190cc219644d6834b05ae0eea01dc61900064c3435786ad0d4a1eac435805b1b3a03dc007803a81ef000c3a68639067a030432189f31a1d016e35786a50f5621ac30c8003261a1d34330865900b618e405d80c101a7190c2b18603003e220a05dc0030a8e1eac0288619261a09dc30f86630cb2227405a8d0b0b4203140138fd9045a0bac27b800880b71eac042800f0d5e1a9443580030d62016c6cd80bb05ae0d14002847d08ba31f205dcda900bf20b46d1405b801e1abc352886b0c32000c98686ad00770d2c19f876f110500de63183ae805f0d042da40038d621abc00183a707ba00ec20183fd00b6003c145805f006e02ec080802f1b3e366c0f280f70b0e342c1a2800508fa117463e8bab094610ec0038918805f000c1d3803b08060ff402d828b00be00dc05d81010f561ac4352802f01a60b8416f82c7048a0b8c3af86ff10b633f2069c02f006e02ec1d3805b0516003c01d83fd0806000c35886af0c32034c5d783f5068a001423e9555174211746db40d380060e9c01d840307fa016c145805f006e02ec26c8100805f000c1d3803b08060ff402d828b00be00dc05d8101001e00bc1a2800501a602145db40d3801e0b8416f84d91952034c6d68db119de16042ac8dae805f13643d58ca9176e0b8416f81351a2237246798559005d04d62c085871a2634542ac8ce28203003c6ce8db91b8636ac42d80d3000a0d14687858701ef021465440d3801e1ac4357830708ba11f4bb68c7c806f017c02d83a700760ff420183dd0a6209dc357861d0c2a1a9442a886b037e0d1c1a88751000a09cc0698d9d1b72370c6708dab1a1e139c39a87e108ba00dc251891b12322414882897f000e0ef427f87950f2606040c18625103a1a8c1af835d23fd034e02d83a70076100c35786a510d60d1c002827304ee18740df875110aa017c14583fd07ba034c6d48d9f1b361f84273873508ba128c48d891912fe001c3c8840f09ee54746d340d38d5e1ac41d3803b07fa016c20186a510d60d1c23e800506a20a2c007800301a6040417082df058e33a46838d791afa36042ac84d901ed04060078aae81a71abc1d3803b00b6100c352886b068e0d4413b861d037e0a2c007804d0cc219643af85610ab6034c44a81fb026a358a05dc05f074e016c145800f00760ff420186190cc619940808431017600141a38dd71b4a36fc26c955505c20b7c6e8950d19f502ee3318665074e00ec1fe81010862103c02f805b052e0a2c201804d07ba000c13b83070176058c6df835102a616e417640bb9b52366c6d287e108ba0d441dc8d0b111602ec47a83090f0e1f1a0b1c6af0d620e9c01d83fd060e11f4080805b0516)))) (q (q (ReplayFast.packedGroup 6 0x6b402a819a835b06dc02a800f03ca1e749e481ad10fa1a6a033c14300cd082e328824e83cb07ac02a800f004a0d4c12b81330dca49840f24209897a13041ea41f589ca119c3cf83d483d706dc1c18055001e07ac43485ad06a61e740d8c69b036107ae02a800f03d60d4c0fa81fb88e618b20fac1b703d601541a9879d001e00bc38741eb836e4f240f5937f004907ae0108055001e1aac0f4802506a6094c18d41e98d6e1ac435584710d4106de02a82b3036e11c4239835b018a003c18f81e9008e1dc42b5802115ea1b5c42841e99e1e07962068192836f01541cf417f82fe1a240d341ab86ea3cc201dd4bd05b600ea0d2d0f90a55067e23b81288333067c2904183802e50dc0eb4181842e2d7a0bfc1ab0ff905be66b917125d505ae412843082c704a421f8085195a170c5b640b78bca02da01ac03505a9056606790ca82ab0e4c21a401184fa00440118888827b09dc13d82b282735ba435c41358b4e1f5a097c66b0cba1edc3b88208820302142a140f7810a483c8e48b5681c704a400497a70399034e09e8333065a3fb2068c085072d03060688cac81771b44bd486850c320a7c4ae86032882140c5f981a503f607d42af83cf114a1cf42b9831311f902de36680dd122e1a4c0c889431d7d02d61268240811b023440a409398aa083202ec26b03d5016e13681ea80770b3c1728e08806f02a4180402f83d20cc419b8d6c805b124465c40298122009a00fc16528d9001e34c8cb08007001c42a800300a21864986801f0a8e003c016859f005e00a430c861f03661a940fd80d28053000c0178619261a09dc00f85470c3a00b421480511902441c007800710aa1ac4357861f0cc600a40328763004e328ca8c888312ba055472988788053000c00f9113006e186401691070a8e1ac40178c81001e001c42a86af0cc6199401d847d086204e41fc802910ba343a01dc6630c32000c9868277003e151c30e802d085200bc2ab86610ed2320435886af0c3e199443b805a805f007c001802d1902001430c930d04ee151c30e84290b3e00dc889800f000e215433086650cb2158c2dc875f07e600bc84c938f040a0efc431805c805f198c33283fd086202da016c01f006e000c2a3800f00a2186498686b10d5e1ab430f86a5005e1684077803b29a6024c01681b304da5f1c6998ce71aaa356c0a081e705be2962016c0930006186401d94d3003e151c0178345261a03bc01b9113001e001c42a86b10d5e199432c97f904165a3c1fe826b08fa0d3c01681e48127000c30c803b29a6007c2a3802f068a001498682770c3e120c07780372226003c003885500a21d3435886af12ba038c04997f907fa11f41a781e5120e0d7417140938d62186430f866503660994204809300d61d7c127954d08425472049c6b10d5e187430f86610cc61994039823f00b710cc23d83da8077000c00f8547005e0d1430c930d04ee187c24180ef006e003c3a686b10cca27cca938065012600ec09a8c8e805f000c00f8547001e001c42a8619005d00de0018547001e186498686ad0cc21a9432c89ad06d600da01dc6610cc60e6a00fc00710aa000c30c930d0cc2196400f803b05ea0bcc060403b8176000c0288619261a09dc356861f0d4a00ec02d8101016a0c0c2a980950b6a031401340b58006016c080803b003e02ec003885500a21864986874d04ee1ac430e866329a602d424382d72d5a220c65180c512ba123c24b883d029e394c2ff87ac80b700ec00388550006014430c930d0e9a09dc30e861f0516205c07b86fd00b503de356861f0d4a154c04a84830b6900ee05d800710aa000c0288619261a1d3413b861d0c3e00ec145852f102e0b4c18180a900b706dc1bf403b8006001c42a86e70201007e00388550006003c00f81010dce000c007803b003e040402d86652de6001c0288619261a09dc30f8659017e16840628027045a025405a96ad10b6352467d81e700a500ee00f800f000602ec003885500a2186498682770d5a187c352810100760c0c2a98095004e031437385b48077000c31c83fd0aee001c0c096ad10b600ec6d240bb8c32000c98686610cb20b9c17582e913e6158c2cf80bb017e003a05dc61900064c34330865905d60ba42b186031c62001a02fc22f0399001e003805f016a03dc07140b5800618e42a3818107fe0bd405a80bb1b4903de00185510c32534c986874d04ee1ac4357861d0cc61994007816b0a2603dc002881521aa100c145847d2132528caa6875f0862081467881591b39017e003800300a2186498682770d621abc356861f0cc2198c3328659025e158c02f8163001e144c07b89992a4e0d1424180e9000a08b40498a7708fa116c1028dab06c236720b1c6610cb2158c0018619261a1d3435686a50a8e190c0b1810116ce21942da405f8cc219640978563000e000c30c930d0e9a09dc356861d0cc61a9402f85470c86058c174810116ce14142da813b0d2a1da2097c0070c32000c98686030c0a154c2d0866502de100c84c812f001e09b419c412f8006186498685a10c0618142cf80bf003e09b4097416f8006187c31d80030c72003c30c930d0c0618142a98665213209b469983211ab504d61328877049d03de30c930d0d5a19843528659135a0d2c2da40d3ae6e220a060c3410ac5001e09a80070d5e1a94435805f0006) (q (ReplayFast.packedGroup 6 0x7a450641898a260af4007824901de09ac074885503122a44a4e830120da1d440eb8457040206ac7998f5f1bf23da47ae87571e9108067db8f451f0a3d647c98e070e6608020d5c20d0356083e01e842d1f4d0836471891d0945075e36d885f024d062614d8819188a075a0c2c8430a2d05ae007814a824b003c289824901de0ebc159401790f6061c0c48c45030a187c01180170a26092407480ef0566210c1a1851723d2165409294f702d5075e56884cf01a23e620b5c00f04d605ac00783af04d6210c0eb820d055a1f74107821507c23d947c0845d0fe508560cf84470325083e7c98f5f06f63b720ebc4cf28b905ae0b58ad1099e3b7c7b083731e9d04961178017001e04940fd81d683674c740d941f7830a06cc1f681f72105083613c82ad0831082e042809f095620ca104c319056a45d2014c4a9005107ee0e6826c8237046ca3041a1871a10fa036c6d31d1e01b4c0040e1841a21ec42780e1041209ac0d087210e2a51b40fd93c9032d082637b86db109e087c2a2820b239e1a1a070c20900be21ec104826b042a0384107850115de085c05497fb28da429c04a94c100a1085e1ca83b11cd9085643d826b0db6015ea36805728da02543d08050841f0214bcd80e106b10826104887b041b12845b7410182021bdc3eb8e7a8417132c33286630c62475a104c26d0f820bfc0298aa9017210fa103c00100df0794133404b8aee01bc025835282f713d438e4135818a030c27a913080df21942bb874327921f5c037860d0f9a04d427a85ab0b5a1e64118871d20ae05ec012888282f7061c2bb887f29be498420d930b0fa22cdc0bd815f2e0659b41024025804a095c00041ff82a2058447d41fb84d62f1a0fac3ab064500b6042802d18f5065e135819683d7013cbf84127a8ee049c11291ce83d31f643d4403b807652f40f482c51c1d07a616e8e4083cb027c09441ad801a06b20dbc6db06c506963a181a4803b0074310878d0a6e088435c41ad92721eca0d2c79d0a3d066e3c1874e831f51b41a9418b87b60f5c1858295004d05a6a5481fe82730ccc1948f1481f704e407d4141863a38b204bcf17063a3c72045c08b0666025a07dc0fb207904e6199831d204103ee194901681a70a9410340878b5a16ac30c9639226e1c7432d8b7480ef01243a388ea8003003c03b80010d2e0154b34400180aa003c0c783830af601dc2d385ab008e2f1c36282bd09ca034c18e8f651ec600046fc81410a7a021c7a482eb1ece08ac43b8f6a810f00c402c87e7010e227c45088e9126a0aa437c84fc80030af417b82e91ece3d24395853b0eaa1f9c3ba8983130a23a449a80010551034e02a800f031e01dc36280d305d23d2c07d870d1db503ee02a83731eb5034e007805500ee063c1c185a71eea16ac7b984e50d8a15ec06982eb10ee0852069cdfb057a3ddc11588771ef501de02a800f00ee025604a8331064e3d6a04ac8011cd901de007805500ae01440c586e7001e21a43d040579a060cc46aa405180a23de41988e7a80a30cf426b404781a6063401a8051009209f40618027001e07a435b820f0706011c38085ad2c72169c2d593dd0d8a035402a810f0f5e1c9443f8021083e03ec1ef822508d213940a78095021e003c43e87e510f21974333881b0aba050c9f1808300ae1b8c0e08077118e232c8bf89590a6a04143fa8cc080af122402b8b5881f706341df8a0b0449034e028800f006a0e0c02387010b5a58e42d5874700aa043c9e48175000a0c741c34095812a0c7477a8ef10c523b4a04aceed1dde18a4768405190fa0144270800f006a03ec1c185a900aa12c438586e70f320dc40d2818d08d259941ed4051806a014400784b10fca1e6492f4051806a034c02a84e5001e03ec2a380510706167c2d483fd008e09f425887e50e161b9c3cc8ac906e206940c683db062a087c43f93390cba459c8928c75012a099c0bb80ff098604ce08787f509125ddcbf38b3081f700d41c180d301f60ff4007804700aa043c37381c481f71b5c9ea40d3870600d400780470bce289c2f1863900aa05a442c800e808f15dc3f483ff10ca5bf431c8384806b01540078047006a019e1a9835b00971e74432860c806b015401a804b09ca4f242628024809701542458035801e019c02a83830566031407d804b0dee057c0a7831f0caa1c8c27080470fd200d439e848701a60f0cb3687a52d7e0e7c853847102720efc433881081a75a443d94067808e1fa413e8055001e019c159831f018a066c239847102661eca01ac00f00aa0ea4069815f10a6482c2af8541006a2eea099c5710265066e02a806706aa0aca099c7090d720d0c36b880e80cf011c3f48055001e21943a185ad00ce12e401284f504ae1b941ed8767001e1a5427086b724bd019e007806703d2087c0124067808e2194270800f2f861832023c1b70706015400780670c321b5c09984e10336095c0d683530b5658e4023871d226e163435b9290835b04cc0cd84e1036e0e0c03386d7001e07a40d691370cbe082a0d6c00f03d20e0c36b86190b2e1ae423982ba8337009400781fb00ce06dc1c186d7001e00943ce86190e1d04ce0db838300ce1b5c30c8055001e0864012879d09ca07d423387ed0d41019e0f5887f036e015400781ad0336139409993c9004a2cdc260820900ce0f24930840c8337) (ReplayFast.packedGroup 6 0x460088039002e00660238078802f0194008c01f0f7e00e400b806110ca218400c80230b4e16ac07680e7007a00dc5f9855f014a023c0088026806f005c01c801f0f7e21944308023007a21ec03085a70db600dc491814b08461c94068403d8c3e03940ba403781ce03b42d38165029e13d45fc817501ca00dc1289849047a00f45fe8481072d00f62d380870022361a01bc269044a2bbc01b845526f221dca01403781c60e5a011c87b002e008c0f280728047005c1a997ef00460064035801f10c2219403087bf0f7200e4a6f919f0782028c28c8279029a101c75e82b506ee0e742108037007a094404d403784f21efc3dc86db1bee47cc09d82af004d008e00b80610c0a00640358353003e21843dc80392fde029c2af833521f2008c0a5887b073a026c62c80f5006e14941e5909e8047007c03086050032005c1a997ef014e157c2cb802306ee0c02039c2690135008e722852322e6054c04d4019803e21940308039002e023400c87592d7245643dd814d05de10342b78523295e03e475e4019811a007c430886500c21ee401c801700325ae41778407039e0f2c01183c7060a00f49a880851635006600b808d00325fba011c605110e1efc07680e702c20544074883d02e900663ae87170e26007c046888710c2219403087b900721b6c16982f9029a103400c85ab00e6108a00cc01f10ca00e40468407029a1ee438b871305a61d740788023024a0062078c75b0e2605bc8ba83da8033007c3dc87170e260b4c046875d002e008c00c80f10079049600b80610072007c432814d084603c401e806b081a1efc0ea96a503fa026a00cc019013503c600b80610072007c432814d084601ac20688610f7e1b6c8f791f3004e0afc0d481e103565a92011c039003e219420680f10dc207ac8cf887b04d2008a078c00b0072007c432808d081a0be4030888710c21b6c039802302b623ecadc913715e901ce005815103fe01cc89b81f6811b007c430886500c200e400b835309ea023409a913105de039421180e90f065ae420f82af05f503a643280ed05de218407285ab17e603a4930813081cb061c07240e9879e068c072c6cb0815028e051830080c3005c0c7801f10c2219401c80170db651b40bd96390261007e1598249002e007c030408d86a6169c159406b800a0c9c12d4065854e005a030ca0f002d00f62678ad103e500e628080168047026c00b40199b1221ec1344017801e144c12482b301de03a407880170072006443d88430a2e008ca9f826d03a2019414f806124be20940f8803d26b60ebc3ee9191221605a48f44061801e064cbe8820b00c10196421800f0db6019420295a925fa06347eb406585fa12141d740238a26092415980170072006443d88430a2e06144048803001e03bc078806b0c3e008c03280e90db6101447391cf06860ad40b1887880d703c407480ef001e023413c848301ca0f6c03540e585560eba046c8ab2b520e4c299406b93c610da032d26900ca49a413c806b05b1019666b95a880c3018478883e71fb901861fb8f20807b1c1c389808c803300e400b8513049203bc007803d003208bc43d8843099a1014ad492fd043647a40fd818280331b6c0078513007200f412480e901de019443d884310ee07a4135851710120394b4280612ea2049c00c84cf2a9a353c6b28d5119ce103c46e40e58db64c3c9698529044a008c20c40658a2600e401e82b304920214007818110ee12941c480ef01aa144c43d88430ffe474c03280e5156221344e540e5894a213486d40658712003c5348b6b13d21b244268fea807b005c28982b30492003c01e817f02d500f601c8017007a210c26681930a2e5f4493f403d845e144c12480ef001e21ec0fd4039b092144c12480390566003c0bf4039850606244058457002e144c12480f10af621544558405078a0efc24181a701ca10140d980391e663d141bc8f3a80730f74007820d007a00e415e82c1040a080c285806526523d42072c00f0a260acc0c480170fd60a0c40488ab034e0494424847b043e09241ee845701de15ec42a80e5075e0af40d981b9041a00e20dcced51e76134c4264039850210b401c8f0883673c047c88f391ebe0c944be412590920b44b2795a10249069e2898017031210141ee884908ae215423481a7036647a20d3c513002e06241ee845710aa069c0d9cd331a9e3594106897c834f144c15988770db609240778017050606243f58809080a22ac1e2848308d20f74424845701e203a400788550b2a1ae422585990a5a069c43a844d02462c442de83af057a083410741a78a2609240c488490db6005c20284690d7216643f58283101222ac2258595056603bc1e28483034e202c0d981b910ee32f20dcd3950abe06aa0d9c1890686144c12480170fd603bc159800f03660b4c1d741b38506062440581ab90f61a420d3c203012245a20c4c01702d6144c124800f056661240bf4185802e05aa0bfc87b2a7d058e3e9816282d7351c0c94125856a0e7200bc125045e005c289824901e206140e681b2824b06142898249002e05ac00780ef10f603c415981b3024a06e41d7800f01de09ac074817e824b144c12480f1002e06cc0b58483001e03bc43d826b01d21b6c1ee880910061004bfd955f024a069c04886590cb60ecc0c490d706021d8c161813b0ae2))) (q (ReplayFast.packedGroup 6 0xee0008c7a804f00ec01380851c42014c00080e10072011c5598e210996087c427807d093e064c6da8549163600242df878b009a290c3b5828b0ff60c02026c001004a08140599210808f00044128ab31c42011c012807f040a02cc1c883af1c5d011e00084cb0cd6418c8eb88251566388453c86f5009a047c0048001109e087c53c8e2115661974331881b104a208c265866b23ae418c37886f50d72159c023881f309205f404c828f065e0c0403a80ad21fa290c9518052809b000401c8e8d018203f403e8052808f000401c867f01fe1dac8448a430d8e1fd4418934f133e26a427889490a36452c0238d3d1d1a030445180fc808f000456c8b128077010c42a80190996500c53c9849043e213c12c8601186e162c3e091a1285a272417892690a9203ac0ed811b21622fa40c5965702f20d6c3e1815700760092021c001086d00e60428038807f1b8c9ff806311a6215c5f640398002327a01bd093128a1eac43481bf0ea214a42ee856712c616242c78841107e259a01ac765244a21aca8d86a50d4e176c2ee816702e205b432d93110f860d6c55d8ef880571c244048527052e1d9445f85150742066a013c0011c6100960008aae804700fc021835a8043000404985f11229005e00080d0801f000400b8067001e151c00c86db10ca007631085b680330004441400f8002003c00bc25f10ca220a00ac00104d60252007c0011106000400b8621001e15dc00a82910e960adc432885f017e16dc35c878d0a32087c18a8c6300d6015a00bc00110ce220a00ac0010199003e2bb8639001e005436b8362802b15dc31c800f036e06b430d400f84be219438583852d8d0036000960f195a1ba49d781110d3a25ba000c01710fe0054000802310fa009c006800f238611d4359801d00320e942a386e70b6d006643f8027002a0004011847510fa1b9c43f8027002a000401191c3001e0074359850d0b6e151c1e98018803f3b341998eb6803b21fc013850d02ba003c02a8001070600665d1800d0042002422280528003005400780012a8203143d987090c6600341d2801510fe009c1e980210252035c029400190fe009c09f8047001e21fc01384bf002a012413b81bb0e46213c23d86b1001a513422a86b510fa04fc4b5984900aa000407d815f02ce053c08b829b22120ff42a38061003a0bac47d916710fe0034010800f003204cc0a18082803b022c0074019803e079c032401590fe015400b8015003a00640138015003a212459e800d00420d6c8e99261006a101200ec001001a00941ad8167001e0c7c1598015018a009c0068021001e00d48e186b3080a15ac2d794ed003a4982012c015001e00940d28035080d0096012800c802b005c013819300020034010800f006a470c359802b07ca06bc1ad81b50c7a487c2b6400d90fa21fc007800d006a005c000802708ea213c53c847904ce033c00a812f0a9a21e200ac00d006a009c0078055002e11d41ad879d034a06c2006c001001e00542a38073001a1b1438a86f7018e1b4c37a85ae801b01cc00780150a8e1c6c087887d001a00e42a3825f11ca18d40e2400d800201cc130800f002a151c38d887d0dce0eac087800f0a8e00340ec804d295a0a743848036801b21f4007874b2c920a74006803680e700542868001001e151c43e802700e6008c03c892500aa005c05f91c314f2412c13380ab0f661c24b24857480f304fc0134073804e09dc007804916ce1ebc00b81ba8073003c00a83aa806f22bc12f4015802e005443f8026802b00540248277001e213c07940158002015413b800f10fa21fc00a80270a1a11d48e186b314f2213c14886e704ce11e459e803704460c5403981d312da043c01c85df00f216dc277912518ea064493d812880f314340e9896d001e01545d1802707a6005430990750d1e4bec175800901b6105c2088e92807309dc2da803d261a0f3c03d403780aa003c01c803680e7107c048826680d716dc9948c6318ea099a011c87d002b009c02a804704be11cc007850d017e00041fe83bf078e09dc03987a30aaa21cc2c8870f001a005436b806b0a8e1d3428c813b090e008c3b0830303f2081a00ac055008e097c00780730b22003400a80bf0f46009c239870f0a1a0efc2aa8ba300020f1c13b86dd00f2021c14e848705a2522c18140878bbe0ffc1fe8027077e003c14987410e9a300c0ca90450162184c3378c6b04ae13a4377896f21b212845cf923b168101e602a804704be003c2c8800d0c4217042868027077e15543d183ff07fa0f1c13b803d00f20b442eb82930cb6065203cc277001e06741a485e100460a72039c017004e0154023825f08e621e4411865d0a1a0ffc1fe83c704ee129c039874d027501ce023801700aa14341fe8001001e01e4039808706621372043c03706da3aca03cc0270a1a0f1402a804704be0c3c13b801708e621e432e83fd07fe129c00785470cd62e8c1df807907c5012e307804a80f3459c06c8009088a19da039c00f00e63ad41998eca80e70cf4198903a80d7003c08790d503b1019603281411c69019619483331c49018609c809680970d2401ec03d067a0eda01ed03506623b1200fc01f06520c748134039867a0cc481740379d560ccc760402b835e012c1f2402790fa00ac094402385a633d200fd00d0666406a00bc4e10001) (q (ReplayFast.packedGroup 6 0x32ec069403d87fe186a018d1e90ade59ba00bc87b002d0086131833109e5006e00688690db21b6c018930d0036177c36a86a900561bdc01e803900b2011412f868f0042174409b8a7500a215740498098804300ac01e80390dee177c9868059008a1a3c2af855b0152148c0128021089e2e8a02cc3ab05e60bd42af403d8be601c2018c8690daa1b6c00686f700ba017c02d401b8db6006c00680da8037006c36d8096803700cc006802b014e1b5436c86db10d2219c1ad803d008a007c986861300d60ccc00d80310ab202b2018c68f25f619f43a0829d0352038a00dcead0d1e14c40f182bd0152379497d803105d63aa4071801b1d220fc41fe80591d4e0224209835680d71b6436d886906b64c34433801f0daa3acc761806b039a1444338862918e102b6758882d1d51029e36d800d0dee1b54019802b073221a402286bb0d561a9c02581291fd639b407f80992c0221dc55c40a58d0a1b4424a40a18c62029a04ec21f01c9025e00686f6805302740144093847e3e5443c4033801a00ca047d3c9002101ae1cc8a4280c70264028404580de014201fc46f0d8100de23f802a806b003405a8053011a127c0c98035148616fc0168db5016100d6a208bf3122210049688008805f0d4c01787a0805702b4006c085008a021c01f81290d7e1b7c005884301a204b404b809303ca035c108806300a6036433d89a512de25c486c90930056129443a887724b208cca158009037a193c0e481c701fe13240f8803b0a421234086800d17ea044cb5f81930072070c2f6913b006e1fc401a402b807e04a400589a512e2424c4b7894921b2079406b806300a608444218045010e03440359259046650ac004865301fe497c0f887d30a424c0c5fa80ef03261f6c3ec81c302422bbc09d803b091a00aa035c00b007e04a40f280d700c6014c035803f03ca035c25a803a80d712dc0048aef03e2064c610852080c7078c059403f90f6002e05a800b01ae009c0e680530032018cbef80090da2111440e91df0a41002e00580530d3e0062005c9ab007e148401680b50016129426493ff0012235486c896f2e92004e45e8128801700b401f852100165c0c00c80090da21a1491d857911a9002e068802d016a128424f8193007e148411a800b101a213c0578013008a021c3e982d101de15a4088938d0c92235446b812912d2253c3688fc50b8e418443980390a3a002405083932171002e05a802d007e1484250884f015e004c24f819304220344035802508a6023c9b480190d561a1400583cc811f0fac012406b8d0608440f1822f0eda002405884b727ce3e840c896dd011d004e341849f0326128410881e301a21fc405986d10d0a0f34b6e8191001600943b680090162363a005c00b0c7e13ac01c8013001100fe0168211038202d40228087007e129424f819303c646b484684a1016203542fb88250f8657fc3b64045808a029443d802c808b0294369860701a2213c02285210c321a1421c91f300d642140758009104a13241df80c7072622640aa40eb808a148405294df00a61b4c075884f01a210e4077868501ae15e446a8c6681af021427c406b80d6029203ac49f03250116052804500d721ec027c193093e02d2022c0d7014a034407880092e061324884804524a2468a022d703099244243d1936904461ad4358884f167a0efc369860727ee1f6c035846504de1b04211833b2d722824022804f043a05dc03a802481e30294a6f8053088a207443d91df016903be042808281db21ec05a40d7814a537c02986d301d6181c068887b016a1fd477b8193018e002422280d6818f2094b8184c926d20efc88486b50446109c283815529d64942052c57b018e02946e740c7810a079407684f8814b0064094808503ca13e482e8971212625bc86c80ef109e031c36d80a50a2e41dc24d87b9032617ec2e540a58c0a1fc40818105135e13bc02981910d1e029415896f3247d03be04280c70c0a04a42bd803b005a123442180ef0a2e1bb490387f109de040c6e740ed818e034494c80b2818f021409480390cf2079427c974512de43642e580ed025200e433c81e509f25d144b7894901e603c404180c72e7d03c63ec87db01e200ec42781290af6034400c80b303e20f2c6e78c21032503c624880b5091a1c0a076c1e509f203c407640f383ca1f4c04284f901da1f4c078c0ff02224e8404140ed825200e433c81e509f25d14941896f03964364004937b2e0600ea075d7df004d03a605685ef010f0214043400180020402073c001034100b6000802c81c3000407040e58002065a071c001176103660008114800f0004003405b8002016a06bc00101ed0176000805c81a300040a540cd8002067a063c001072d03060008ca0816b00045b740b380020522058c001163502b6000843e814f00042a240a380025c5a04dc001184d0266000826a812f000451a4093800228e2047c00104d102360008264810f00046534083800232b203fc001195d01f60008b1880f7000458040798002308a03ac2bd226a261a039c4b30a7e02d2035c6b308f25b2c18a4067904a07744da406592ba00e2031c259231a42f40134061862e40fa02bc917016e066202ac69324cd013643b88710485009e0008047010a32e42488026808f21ec0f24027810a009c0008cc703c9009e0008027086d) (ReplayFast.packedGroup 6 0x3000e000400240078056001c05c8052800f04a4000c0ed092221ec0068001009d000e00380d68003001c06b800300022bbc02140018012021401d8007011a00ac083821100060efc005808701ba003c00088370322474446390d9104a3372007c02b004a07d41c88edb01be39b2005d7532e75001e00380ef0006002c0f286190d0a019c013400b8006079400581dd104a0bf4013868b0a46575cb6d806724da1cfc30e82d12595002e007800b0006004c93981e5002218040ee88ab008e209401384cd19ae1a2c291824f112a49b408e90c9075a12b2009c00303ca002c00780110082519c96840118c02077434682550ce637c49189355266a091cb9d81a9282a047c236817304ee020417788650491003e0f280270d6a1aac22495a280170794001805f00120774042882510f6009cb0c868b0a42026c0da881300ce3b846a6400981de001e00381290012210c0018825010a00ac04f86c3212a13e2004c019000f21ec0018007016a127c0c98db50059001e43d80b50012003401580d700aa02dc3178617000d00260438003010a21ec0048027189a006a004c02b010e21ec00580d70012014c04681df00c9002643d800300121f4cb81802c8013000c0ea802b01ae042c043887b016a0214004803909f6254446d937b007646e403a4009800621ec4ae800b016a00b424f88c30325000e00785bb010a00ac00680090216000c09481e5019a221406b4003801200ac00780030072009c2f480d68007002440e8003001e00ac0858085002208444ab84eb11a6235446b8025128a424c4b4894f0026021c369887b016a1b3c00b8a430a060052009c0a900561a3436680dd00ae042405b891711fe064c0c8887b0d0100460e68002801f000c02f80130006003c01c80850106002401580d70422255c27588d311aa0094849896901a217f472287770ef20a8c3b580a90d1e21ec05a86cf0012207429180850922005c01d8a430da20044030864b014612a411a896d05a60b44034895a80270014001400f8006003c2988085004e00ac004808301ae19fc0838211096e08dc27588d311aa235c012909312d222d4009819310f6589405a401381da12841458531004e0214004881d0cfe0034068868d092200ec42780130da617e42b7806d017a01343ed8831015e20843b580290601004e42a800d0056021404380e901ba4e4c0a38a4307121b4405284da801f19fc09480090d8614c401380850dd625bc86c923b09f1000e00780130006002402980ed004e0344042849f2746064c52186190da2244428484910076132cc2497cb046a412c18682d10411000e00184a10169006e01a895c80270794007c0850026006c06b802b020e003c03d8c6f0181003e0158107010a072c91d97e711aa01f48bf800f27fa00e200dc87b0027021405a802b0012014c06b81cb24764e8c08397e711aa004c52140178cea1fd48e0862b106206440a24015815602ea008c6d1017a1fdc0c9400f810a1a0c0f692e72502064403f90df00f1001609481cd000a064c00c89a5184225bc29090d903e2172a002c0850032467c52181cd02524174015896f21b200142c9803a800b021400c919f148604a482e896f21b200ac0e68aef1b29000e00a8033000600141ad80110a8e1d3400780230ee607ba00ac0330006001400680148023000c019800504be006c00e8010802b21ec02240118066000c002835b001e00445d1802305420a742e88021017e097c09e800d003621ec0228091105a005442f8577007a056401485cd076a018a00ac0db003d00460018033000a0d6c3a5800300b1001600280c5001e00343db4005801e000c01982b30ba22274006801b0116217c82b87b68007000c00885d2800721940198003000a034c0068ac901ce1264416832711bd004600680e0800b00cc001800f00360172001d3c9001e0034019801b012e00442d385ab0b3601dc2e88003000a00e418e86b10d5e367c6d0853b1071003e43d8015001e003400b808f0ded005e00b8849001e0034019801b063e0acc01787a7013a1ae2017c00f00660acc18f8017003621243874017801e00cc08c8015001e003425c80110ded00560078033003600bc1ad400f8062005c00680330036210c43d800f10d61ee401f80150132194401b403f84ee1d1c15a8027000600fc05086a0807f009c00182770e8e0ad401f81d10d1e19b4292813b0fde1c04071403f80de0252018c03f0062005c01994c106e2006c3a385f5223e012c10f8049013e0a32024c031002e00cca608049007d012e018801700665304006801500931bd404a403f8062005c01994c106e2006c3a385f5223e1e6c322800d005604dc06487490476005404686f30ee601449868a752666048a018c0170066097c01880cb10f601aa018c017001a00cc015813708fe1bd412f80310d6a033c2c889788063005c006802b006604dc23f86f50c26012c29180bf04be006c84d803e802f003437b8049001a00cc038805b10c2169c57b858d00ee030c0188003002e04aa02dc071001a00cc00d889d00b2217c109405180b60142038c00d16cd01ae019835b0036097c3e7886b0aee18840068311008a080c0718099043e405202ec5d1005d016e01c9127298201ca02cc01b047101463a394c10bea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42695 : (runProg 6 (evenMask 217) (s42695,get4 s42695 0) p42695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h56 h60 h64 h78 h87 h92 h94 h120 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s42695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2978,Z7514,(R u1 Z3 1)⟩,⟨Z609,(R (R Z4453 u56 56) u120 120),Z609,Z609⟩,⟨Z1343,(R (R Z5504 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2084,(R Z6773 u16 16),Z2084,Z2084⟩⟩,⟨⟨Z161,(R u128 Z3306 128),Z161,Z161⟩,⟨Z904,Z4801,Z904,Z904⟩,⟨(R u30 Z1521 30),Z5723,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2251 43),Z6932,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u23 Z303 23),Z3553,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1039 u92 92),Z4992,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1756,Z6034,Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3773,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u23 Z1167 23),(R (R Z5323 u56 56) u120 120),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1955,Z6382,Z1955,Z1955⟩,⟨(R Z2678 u124 124),(R Z7347 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z3041 107),Z7628,(R u65 Z30 65)⟩,⟨(R u109 Z663 109),(R (R Z4539 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1397,Z5611,Z1397,Z1397⟩,⟨Z2155,Z6800,Z2155,Z2155⟩⟩,⟨⟨Z183,Z3352,Z183,Z183⟩,⟨Z934,Z4849,Z934,Z934⟩,⟨(R u30 (R u14 Z1539 14) 30),Z5761,(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,⟨(R u45 Z2311 45),Z6966,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3606,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1099,(R (R Z5032 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u43 Z1802 43),Z6110,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),Z7240,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z483,Z3859,Z483,Z483⟩,⟨Z1239,Z5363,Z1239,Z1239⟩,⟨Z1982,Z6470,Z1982,Z1982⟩,⟨(R u113 Z2719 113),(R Z7375 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3125 45),(R Z7741 u92 92),(R u65 Z63 65)⟩,⟨Z761,(R (R Z4660 u56 56) u120 120),Z761,Z761⟩,⟨Z1421,Z5653,Z1421,Z1421⟩,⟨Z2203,(R Z6843 u92 92),Z2203,Z2203⟩⟩,⟨⟨(R u65 Z221 65),Z3436,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z991,(R (R Z4890 u56 56) u120 120),Z991,Z991⟩,⟨Z1604,Z5809,Z1604,Z1604⟩,⟨(R u45 Z2332 45),Z7012,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z372,Z3656,Z372,Z372⟩,⟨Z1124,Z5206,Z1124,Z1124⟩,⟨Z1856,Z6202,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7302 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4012,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1283,Z5395,Z1283,Z1283⟩,⟨Z2018,(R Z6558 u92 92),Z2018,Z2018⟩,⟨Z2778,Z7406,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3186 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z822,Z4749,Z822,Z822⟩,⟨(R u30 Z1473 30),Z5685,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2232 107),Z6905,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u14 Z267 14),Z3491,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1007,Z4945,Z1007,Z1007⟩,⟨(R u128 Z1661 128),(R Z5915 u92 92),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7062 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z391,Z3716,Z391,Z391⟩,⟨(R u23 Z1151 23),Z5263,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1887,(R Z6270 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R Z7324 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z4268,Z559,Z559⟩,⟨Z1309,Z5446,Z1309,Z1309⟩,⟨Z2050,Z6717,Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R Z7445 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2990,Z7552,(R u1 Z18 1)⟩,⟨(R Z615 u92 92),Z4494,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5591,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2093,Z6779,Z2093,Z2093⟩⟩,⟨⟨Z165,Z3319,Z165,Z165⟩,⟨Z908,Z4808,Z908,Z908⟩,⟨(R u30 (R u14 Z1525 14) 30),Z5736,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u107 Z2272 107),Z6938,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z309,Z3561,Z309,Z309⟩,⟨Z1067,Z5000,Z1067,Z1067⟩,⟨Z1771,Z6050,Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z7184 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,Z5343,Z1201,Z1201⟩,⟨Z1964,Z6406,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3056 60),(R Z7649 u92 92),Z35⟩,⟨(R u30 (R u14 Z688 14) 30),Z4556,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1404,Z5617,Z1404,Z1404⟩,⟨Z2175,Z6812,Z2175,Z2175⟩⟩,⟨⟨Z187,Z3359,Z187,Z187⟩,⟨Z960,Z4857,Z960,Z960⟩,⟨Z1575,Z5766,Z1575,Z1575⟩,⟨(R u109 Z2316 109),(R Z6972 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3616,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1104 30),Z5042,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z1827 107),(R Z6130 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z7252 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5369 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1986,Z6486,Z1986,Z1986⟩,⟨Z2731,(R Z7381 u16 16),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3141 109),(R Z7746 u92 92),(R u65 Z67 65)⟩,⟨(R Z773 u111 111),(R (R Z4680 u56 56) u120 120),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1427,(R (R Z5659 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u43 Z2212 43),Z6859,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3452,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z995,Z4921,Z995,Z995⟩,⟨(R u127 Z1611 127),(R (R Z5828 u56 56) u120 120),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7027,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3680,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1131,Z5235,Z1131,Z1131⟩,⟨Z1862,Z6218,Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7307 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4060,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1290,(R (R Z5404 u56 56) u120 120),Z1290,Z1290⟩,⟨Z2028,Z6634,Z2028,Z2028⟩,⟨(R Z2782 u120 120),Z7415,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3198 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z826 u78 78),Z4774,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1504,Z5696,Z1504,Z1504⟩,⟨(R u107 Z2239 107),(R Z6918 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z283,Z3498,Z283,Z283⟩,⟨Z1018,Z4950,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5974,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z7076,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z395,Z3735,Z395,Z395⟩,⟨(R u23 Z1155 23),Z5271,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 Z1892 45),(R Z6286 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z7328 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4300 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1314 30),Z5454,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2056,Z6725,Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z7463,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2994 u124 124),Z7572,(R u65 Z22 65)⟩,⟨(R u45 (R u14 Z622 14) 45),(R (R Z4499 u56 56) u120 120),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1361,Z5596,Z1361,Z1361⟩,⟨(R Z2100 u120 120),Z6785,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z175,Z3324,Z175,Z175⟩,⟨Z923,Z4828,Z923,Z923⟩,⟨(R u30 (R u14 Z1529 14) 30),(R (R Z5743 u56 56) u120 120),(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,⟨(R Z2294 u124 124),Z6947,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u23 Z320 23),Z3582,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1089 u87 87),Z5012,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1777,Z6074,Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z7194,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨(R u23 Z1207 23),Z5352,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1969,Z6426,Z1969,Z1969⟩,⟨(R u49 Z2694 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u60 Z3073 60) u64 64),Z7669,(R u1 Z39 1)⟩,⟨(R Z746 u16 16),Z4570,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1410 u92 92),Z5630,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2193,Z6823,Z2193,Z2193⟩⟩,⟨⟨Z191,Z3393,Z191,Z191⟩,⟨Z982,Z4863,Z982,Z982⟩,⟨(R u23 Z1583 23),(R (R Z5775 u56 56) u120 120),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2324 109),Z6977,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z356,Z3620,Z356,Z356⟩,⟨(R u30 Z1109 30),Z5049,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1837,Z6162,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z7293 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3874,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1253 u120 120),Z5376,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1991,Z6514,Z1991,Z1991⟩,⟨(R Z2757 u56 56),(R Z7388 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3150 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z808,Z4704,Z808,Z808⟩,⟨(R u60 Z1432 60),Z5666,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2222 43),Z6871,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3460,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z999,Z4926,Z999,Z999⟩,⟨Z1625,(R (R Z5848 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z7040,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z382,Z3688,Z382,Z382⟩,⟨Z1140,(R (R Z5243 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1875,(R Z6238 u16 16),Z1875,Z1875⟩,⟨Z2575,(R Z7313 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u107 Z545 107),Z4116,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1299,(R (R Z5413 u56 56) u120 120),Z1299,Z1299⟩,⟨Z2038,Z6674,Z2038,Z2038⟩,⟨(R Z2786 u120 120),(R Z7424 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 (R u127 Z3241 127) 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4787,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,Z5708,Z1509,Z1509⟩,⟨(R u43 Z2243 43),(R (R Z6922 u16 16) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z292,Z3517,Z292,Z292⟩,⟨Z1025,(R (R Z4962 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1742,(R Z5990 u92 92),Z1742,Z1742⟩,⟨(R u128 Z2477 128),Z7111,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z399,Z3759,Z399,Z399⟩,⟨(R u23 Z1159 23),(R (R Z5281 u56 56) u120 120),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1924 109),Z6334,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2643 60),(R Z7335 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4340,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1320 30),Z5464,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2064,Z6742,Z2064,Z2064⟩,⟨Z2946,Z7480,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2998 u124 124),(R Z7592 u92 92),(R u65 Z26 65)⟩,⟨(R u45 Z634 45),Z4516,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1371,Z5606,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6794,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z179,Z3331,Z179,Z179⟩,⟨Z930,Z4839,Z930,Z930⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5754,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u45 Z2307 45),Z6959,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z333,Z3598,Z333,Z333⟩,⟨(R Z1094 u87 87),Z5016,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1781,Z6090,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z7228 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3845,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1215,Z5356,Z1215,Z1215⟩,⟨Z1976,Z6442,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R Z7371 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u60 Z3078 60) u64 64),Z7680,(R u1 Z43 1)⟩,⟨Z750,(R (R Z4575 u56 56) u120 120),Z750,Z750⟩,⟨(R u60 Z1417 60),(R (R Z5639 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2199,(R Z6829 u92 92),Z2199,Z2199⟩⟩,⟨⟨(R u1 Z195 1),Z3412,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z986,(R (R Z4872 u56 56) u120 120),Z986,Z986⟩,⟨(R Z1595 u63 63),(R (R Z5784 u56 56) u120 120),(R Z1595 u63 63),(R Z1595 u63 63)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6993 u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z363,Z3639,Z363,Z363⟩,⟨(R u30 Z1113 30),Z5200,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1847,Z6182,Z1847,Z1847⟩,⟨(R u49 Z2532 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3988,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1276,Z5385,Z1276,Z1276⟩,⟨Z1995,(R Z6542 u92 92),Z1995,Z1995⟩,⟨Z2768,(R Z7393 u16 16),Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u30 Z3167 30),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z812,Z4735,Z812,Z812⟩,⟨(R u30 Z1467 30),Z5675,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u14 Z258 14),Z3465,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1003,Z4939,Z1003,Z1003⟩,⟨(R u30 Z1636 30),(R (R Z5864 u56 56) u120 120),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2361 109),(R Z7055 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z386,Z3710,Z386,Z386⟩,⟨(R Z1146 u94 94),Z5253,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1882,(R (R Z6253 u16 16) u92 92),Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R Z7317 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4240 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1305,Z5437,Z1305,Z1305⟩,⟨(R Z2046 u111 111),Z6702,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2827 127),Z7432,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩⟩,⟨⟨⟨Z152,(R u127 (R Z3263 u111 111) 127),Z152,Z152⟩,⟨(R u113 (R u65 Z872 65) 113),Z4791,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1515 u94 94),Z5712,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2247 43),(R Z6927 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z297 u78 78),Z3540,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1034,Z4986,Z1034,Z1034⟩,⟨Z1748,Z6007,Z1748,Z1748⟩,⟨(R u49 Z2490 49),(R Z7173 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z404,Z3763,Z404,Z404⟩,⟨(R u23 Z1163 23),(R (R Z5303 u56 56) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1939,Z6358,Z1939,Z1939⟩,⟨Z2670,(R Z7339 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z596,Z4432,Z596,Z596⟩,⟨(R u30 Z1325 30),(R (R Z5477 u56 56) u120 120),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2077,(R Z6766 u16 16),Z2077,Z2077⟩,⟨(R u60 Z2960 60),(R Z7502 u92 92),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2979,(R Z7523 u92 92),(R u1 Z4 1)⟩,⟨(R Z612 u92 92),(R (R Z4454 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1353,Z5587,Z1353,Z1353⟩,⟨Z2086,(R Z6774 u16 16),Z2086,Z2086⟩⟩,⟨⟨Z162,(R u128 (R (R Z3316 u120 120) u124 124) 128),Z162,Z162⟩,⟨Z905,Z4802,Z905,Z905⟩,⟨(R u30 (R u14 Z1522 14) 30),(R (R Z5728 u56 56) u120 120),(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6933,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z304,Z3555,Z304,Z304⟩,⟨(R Z1040 u92 92),Z4996,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1768,(R Z6038 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2502 49),(R Z7180 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3793,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u23 Z1168 23),Z5340,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1956,Z6386,Z1956,Z1956⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7349 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u107 Z3042 107) 127),(R Z7644 u92 92),(R u65 Z31 65)⟩,⟨(R u109 Z664 109),(R (R Z4540 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1400,Z5612,Z1400,Z1400⟩,⟨Z2170,Z6801,Z2170,Z2170⟩⟩,⟨⟨Z184,Z3353,Z184,Z184⟩,⟨Z936,Z4851,Z936,Z936⟩,⟨(R u30 Z1541 30),Z5762,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2312 45),Z6967,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z348,Z3613,Z348,Z348⟩,⟨(R u30 Z1100 30),Z5034,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u107 Z1815 107),Z6118,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z7249 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z488,Z3860,Z488,Z488⟩,⟨Z1241,Z5364,Z1241,Z1241⟩,⟨Z1983,Z6474,Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R Z7377 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u109 Z3134 109) 127),(R Z7742 u92 92),(R u65 Z64 65)⟩,⟨Z764,Z4674,Z764,Z764⟩,⟨(R u60 Z1422 60),Z5655,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2204,(R Z6844 u92 92),Z2204,Z2204⟩⟩,⟨⟨(R u65 Z225 65),Z3437,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z992,(R (R Z4894 u56 56) u120 120),Z992,Z992⟩,⟨(R u127 Z1605 127),(R (R Z5812 u56 56) u120 120),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7018,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3671,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1125,Z5210,Z1125,Z1125⟩,⟨Z1858,Z6206,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7303 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4036 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1284,Z5398,Z1284,Z1284⟩,⟨Z2020,(R Z6562 u92 92),Z2020,Z2020⟩,⟨Z2779,Z7407,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3189,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z823,Z4768,Z823,Z823⟩,⟨Z1477,(R (R Z5689 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2233 107),(R Z6907 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z270,Z3493,Z270,Z270⟩,⟨Z1008,Z4946,Z1008,Z1008⟩,⟨(R u128 Z1671 128),Z5954,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7064 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z392,Z3718,Z392,Z392⟩,⟨(R u23 Z1152 23),(R (R Z5264 u56 56) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1888,(R Z6274 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R Z7325 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z565,Z4280,Z565,Z565⟩,⟨Z1311,Z5447,Z1311,Z1311⟩,⟨Z2051,Z6718,Z2051,Z2051⟩,⟨(R u49 Z2911 49),(R Z7448 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2991,Z7557,(R u65 Z19 65)⟩,⟨(R Z616 u92 92),Z4496,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1358 u94 94),Z5592,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2096 u120 120),Z6780,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z172,Z3320,Z172,Z172⟩,⟨Z920,(R (R Z4809 u56 56) u120 120),Z920,Z920⟩,⟨(R u30 Z1526 30),Z5738,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2273 107),Z6941,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u23 Z310 23),Z3572,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1076,Z5002,Z1076,Z1076⟩,⟨Z1772,Z6054,Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R Z7186 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u23 Z1203 23),Z5347,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1965,(R Z6410 u92 92),Z1965,Z1965⟩,⟨(R u49 Z2686 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3061 60),(R Z7650 u92 92),(R u1 Z36 1)⟩,⟨(R u30 (R u14 Z691 14) 30),Z4560,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨(R Z1407 u92 92),Z5618,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2176,Z6813,Z2176,Z2176⟩⟩,⟨⟨Z188,Z3375,Z188,Z188⟩,⟨Z970,Z4859,Z970,Z970⟩,⟨(R u23 Z1577 23),Z5769,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2317 109),Z6974,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3617,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1105,(R (R Z5043 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z6142,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z7253 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z500,Z3864,Z500,Z500⟩,⟨(R (R Z1250 u87 87) u120 120),Z5371,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1988,(R Z6494 u92 92),Z1988,Z1988⟩,⟨Z2734,(R Z7383 u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u109 Z3143 109) 127),(R Z7754 u92 92),(R u65 Z68 65)⟩,⟨(R Z774 u111 111),Z4688,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u60 Z1428 60),Z5661,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2213 43),Z6863,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3454,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z996,Z4922,Z996,Z996⟩,⟨(R u127 Z1614 127),(R (R Z5833 u56 56) u120 120),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2337 45),Z7031,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3682,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1133,Z5236,Z1133,Z1133⟩,⟨Z1863,Z6222,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7308 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4076,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1292,Z5406,Z1292,Z1292⟩,⟨Z2032,Z6638,Z2032,Z2032⟩,⟨(R Z2783 u120 120),Z7417,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3209 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z827 u78 78),Z4779,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1505,(R (R Z5698 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u107 Z2240 107),(R Z6919 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z285,Z3500,Z285,Z285⟩,⟨Z1019,Z4953,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5978,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7077,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z396,Z3737,Z396,Z396⟩,⟨(R u23 Z1156 23),Z5272,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u45 Z1898 45),Z6298,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z7329 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z587 u16 16),Z4308,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1317,Z5458,Z1317,Z1317⟩,⟨Z2058,Z6726,Z2058,Z2058⟩,⟨(R u113 Z2934 113),Z7464,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2995 u124 124),Z7573,(R u65 Z23 65)⟩,⟨(R u45 (R u14 Z625 14) 45),(R (R Z4500 u56 56) u120 120),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1362,Z5598,Z1362,Z1362⟩,⟨(R Z2101 u120 120),Z6787,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z176,Z3325,Z176,Z176⟩,⟨Z924,Z4833,Z924,Z924⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5745,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u45 Z2299 45),Z6948,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z328,Z3583,Z328,Z328⟩,⟨(R Z1090 u87 87),Z5013,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1778,Z6078,Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z7200,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z460 14),Z3817,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u23 Z1209 23),Z5353,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,⟨(R u49 Z2699 49),(R (R Z7359 u16 16) u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u60 Z3074 60) u64 64),Z7673,(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4572,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1411 u92 92),Z5632,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2194,Z6824,Z2194,Z2194⟩⟩,⟨⟨Z192,Z3394,Z192,Z192⟩,⟨(R Z983 u87 87),(R (R Z4864 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1584,Z5777,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6978,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z357,Z3632,Z357,Z357⟩,⟨(R u30 Z1110 30),(R (R Z5052 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1840,(R Z6170 u16 16),Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z7294 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3875,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1254,Z5377,Z1254,Z1254⟩,⟨Z1992,Z6518,Z1992,Z1992⟩,⟨(R Z2758 u56 56),(R Z7389 u16 16),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩⟩,⟨⟨⟨Z87,(R u109 Z3151 109),Z87,Z87⟩,⟨Z809,(R (R Z4714 u56 56) u120 120),Z809,Z809⟩,⟨(R u60 Z1433 60),Z5667,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2223 43),Z6872,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z244,Z3462,Z244,Z244⟩,⟨Z1000,Z4932,Z1000,Z1000⟩,⟨(R u30 Z1626 30),(R (R Z5853 u56 56) u120 120),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2357 109),Z7041,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z383,Z3691,Z383,Z383⟩,⟨(R Z1142 u94 94),Z5245,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1876,(R Z6242 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R Z7314 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4204,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1301,Z5431,Z1301,Z1301⟩,⟨Z2041,Z6682,Z2041,Z2041⟩,⟨Z2787,Z7428,Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z139,(R u128 (R u127 Z3242 127) 128),Z139,Z139⟩,⟨(R u49 (R u1 Z849 1) 49),Z4788,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,Z5709,Z1510,Z1510⟩,⟨(R u43 Z2244 43),(R Z6924 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3521,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1027,Z4979,Z1027,Z1027⟩,⟨Z1743,Z6002,Z1743,Z1743⟩,⟨(R u128 Z2480 128),Z7112,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z400,Z3760,Z400,Z400⟩,⟨(R u23 Z1160 23),Z5298,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1925 109),Z6338,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2648 60),(R Z7336 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4422,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1321,Z5467,Z1321,Z1321⟩,⟨Z2067,Z6758,Z2067,Z2067⟩,⟨(R u60 Z2949 60),Z7481,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2999,(R Z7593 u92 92),(R u65 Z27 65)⟩,⟨(R u109 Z657 109),Z4536,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1383,Z5608,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6795,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z180,Z3339,Z180,Z180⟩,⟨Z931,Z4844,Z931,Z931⟩,⟨(R u30 (R u14 Z1536 14) 30),Z5755,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u45 Z2308 45),(R Z6961 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z335,Z3601,Z335,Z335⟩,⟨Z1095,(R (R Z5017 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z7233,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,Z3847,Z475,Z475⟩,⟨Z1218,Z5358,Z1218,Z1218⟩,⟨Z1979,Z6450,Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R Z7372 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3105,Z7682,(R u1 Z44 1)⟩,⟨Z752,(R (R Z4576 u56 56) u120 120),Z752,Z752⟩,⟨Z1418,(R (R Z5643 u56 56) u120 120),Z1418,Z1418⟩,⟨Z2200,Z6833,Z2200,Z2200⟩⟩,⟨⟨(R u1 Z200 1),Z3432,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z988 u87 87),Z4874,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1599,(R (R Z5792 u56 56) u120 120),Z1599,Z1599⟩,⟨Z2329,(R Z6996 u92 92),Z2329,Z2329⟩⟩,⟨⟨Z365,Z3641,Z365,Z365⟩,⟨Z1114,Z5201,Z1114,Z1114⟩,⟨Z1849,Z6186,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7299 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4000,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1278,(R (R Z5386 u56 56) u120 120),Z1278,Z1278⟩,⟨Z1996,(R Z6546 u92 92),Z1996,Z1996⟩,⟨Z2769,Z7398,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u30 Z3176 30),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z813,Z4739,Z813,Z813⟩,⟨(R u30 Z1468 30),(R (R Z5676 u56 56) u120 120),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2228 107),Z6895,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u14 Z261 14),Z3467,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1004,Z4940,Z1004,Z1004⟩,⟨(R (R Z1650 u16 16) u64 64),Z5879,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),(R Z7056 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z387,Z3712,Z387,Z387⟩,⟨(R Z1147 u94 94),(R (R Z5254 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1884,(R (R Z6254 u16 16) u92 92),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z7320 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4246,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1306,(R (R Z5439 u56 56) u120 120),Z1306,Z1306⟩,⟨(R Z2047 u111 111),Z6713,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2830 127),(R Z7434 u92 92),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩⟩,⟨⟨⟨Z158,(R u128 (R u127 Z3293 127) 128),Z158,Z158⟩,⟨(R u113 (R u65 Z875 65) 113),Z4794,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1516 u94 94),(R (R Z5713 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6928 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3545,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1036 u92 92),(R (R Z4987 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1749,Z6014,Z1749,Z1749⟩,⟨(R u49 Z2491 49),(R Z7174 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z405,Z3764,Z405,Z405⟩,⟨(R u23 Z1164 23),Z5305,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1943,(R Z6362 u92 92),Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7340 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z602,Z4440,Z602,Z602⟩,⟨(R u30 Z1326 30),(R (R Z5484 u56 56) u120 120),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2079,(R Z6767 u16 16),Z2079,Z2079⟩,⟨(R u60 Z2962 60),Z7504,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2982,(R Z7525 u92 92),(R u1 Z9 1)⟩,⟨Z613,(R (R Z4456 u56 56) u120 120),Z613,Z613⟩,⟨(R (R Z1354 u92 92) u94 94),Z5588,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2088,(R Z6775 u16 16),Z2088,Z2088⟩⟩,⟨⟨Z163,Z3317,Z163,Z163⟩,⟨Z906,Z4803,Z906,Z906⟩,⟨(R u30 Z1523 30),Z5730,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2269 107),Z6934,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u23 Z306 23),Z3557,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1041 u92 92),Z4997,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1769,Z6042,Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R Z7182 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1171 23),Z5341,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1959,Z6394,Z1959,Z1959⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7350 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u107 Z3044 107) 127),(R Z7647 u92 92),(R u65 Z32 65)⟩,⟨(R Z665 u78 78),Z4546,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1401,(R (R Z5613 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2172,Z6806,Z2172,Z2172⟩⟩,⟨⟨Z185,Z3355,Z185,Z185⟩,⟨(R u23 Z941 23),Z4854,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1572,Z5763,Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z6969,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3614,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1102,Z5037,Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z6122,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z7250 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z489,Z3861,Z489,Z489⟩,⟨Z1244,Z5367,Z1244,Z1244⟩,⟨Z1984,Z6478,Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R Z7378 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3137 109),(R Z7743 u92 92),(R u65 Z65 65)⟩,⟨Z767,Z4676,Z767,Z767⟩,⟨(R u60 Z1423 60),Z5657,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2205,Z6857,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z226 65),Z3439,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z993,Z4896,Z993,Z993⟩,⟨(R u127 Z1608 127),(R (R Z5819 u56 56) u120 120),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 Z2334 45),Z7023,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3672,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1127,Z5211,Z1127,Z1127⟩,⟨Z1859,Z6210,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7304 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4042,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1286,(R (R Z5399 u56 56) u120 120),Z1286,Z1286⟩,⟨Z2021,Z6602,Z2021,Z2021⟩,⟨Z2780,Z7411,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3195 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z824 u78 78),Z4771,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1479,Z5693,Z1479,Z1479⟩,⟨(R u107 Z2234 107),Z6913,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z276,Z3495,Z276,Z276⟩,⟨Z1009,Z4947,Z1009,Z1009⟩,⟨(R (R Z1672 u92 92) u94 94),Z5962,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨Z2435,(R Z7065 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z393,Z3719,Z393,Z393⟩,⟨(R u23 Z1153 23),Z5266,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1889,(R Z6278 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z7326 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z573,Z4292,Z573,Z573⟩,⟨(R u30 Z1312 30),Z5449,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,⟨(R u113 Z2921 113),(R Z7449 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2992,(R Z7568 u92 92),(R u65 Z20 65)⟩,⟨(R Z617 u92 92),(R (R Z4497 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5593,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2098 u120 120),Z6781,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z173,Z3321,Z173,Z173⟩,⟨Z921,Z4826,Z921,Z921⟩,⟨(R u30 (R u14 Z1527 14) 30),(R (R Z5739 u56 56) u120 120),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u107 Z2275 107),Z6942,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u23 Z314 23),Z3575,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1077,Z5007,Z1077,Z1077⟩,⟨Z1774,Z6058,Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z7191,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u23 Z1204 23),(R (R Z5348 u56 56) u120 120),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1966,Z6418,Z1966,Z1966⟩,⟨(R u49 Z2687 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z3067 60),Z7660,(R u1 Z37 1)⟩,⟨(R (R u14 Z693 14) u16 16),Z4566,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z5621 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2177,Z6814,Z2177,Z2177⟩⟩,⟨⟨Z189,Z3378,Z189,Z189⟩,⟨Z971,Z4860,Z971,Z971⟩,⟨Z1578,(R (R Z5770 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z6975,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z353,Z3618,Z353,Z353⟩,⟨(R u30 Z1106 30),Z5045,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u107 Z1830 107),Z6146,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R Z7255 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨(R (R Z1251 u87 87) u120 120),Z5373,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1989,Z6506,Z1989,Z1989⟩,⟨Z2754,(R Z7384 u16 16),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R u109 Z3145 109) 127),(R Z7759 u92 92),(R u65 Z69 65)⟩,⟨(R Z775 u111 111),(R (R Z4694 u56 56) u120 120),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u60 Z1429 60),Z5663,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2214 43),Z6869,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3455,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z997,Z4924,Z997,Z997⟩,⟨(R u127 Z1617 127),(R (R Z5839 u56 56) u120 120),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7032,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z380,Z3683,Z380,Z380⟩,⟨Z1134,Z5241,Z1134,Z1134⟩,⟨Z1866,Z6226,Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z532 43),Z4104,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1293,(R (R Z5408 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2034,Z6646,Z2034,Z2034⟩,⟨(R Z2784 u120 120),Z7418,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 (R u127 Z3238 127) 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z829 u78 78),(R (R Z4780 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1506,Z5700,Z1506,Z1506⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6920 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z286,Z3501,Z286,Z286⟩,⟨Z1021,Z4954,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5982,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7100,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z397,Z3756,Z397,Z397⟩,⟨(R u23 Z1157 23),(R (R Z5273 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z1905 45),Z6302,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 Z2636 60),(R Z7330 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4326,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1318 30),Z5459,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2060,(R Z6732 u16 16),Z2060,Z2060⟩,⟨(R u113 Z2937 113),Z7475,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2996 u124 124),Z7574,(R u65 Z24 65)⟩,⟨(R u45 (R u14 Z627 14) 45),Z4508,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1364,Z5603,Z1364,Z1364⟩,⟨Z2102,Z6788,Z2102,Z2102⟩⟩,⟨⟨Z177,Z3327,Z177,Z177⟩,⟨Z926,(R (R Z4834 u56 56) u120 120),Z926,Z926⟩,⟨(R u30 (R u14 Z1533 14) 30),(R (R Z5748 u56 56) u120 120),(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u45 Z2301 45),(R Z6949 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z330,Z3585,Z330,Z330⟩,⟨(R Z1091 u87 87),Z5014,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1779,Z6082,Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z7215,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3823,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1212,Z5354,Z1212,Z1212⟩,⟨Z1973,Z6434,Z1973,Z1973⟩,⟨(R u49 Z2700 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u60 Z3075 60) u64 64),Z7674,(R u1 Z41 1)⟩,⟨(R Z748 u16 16),(R (R Z4573 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1412,(R (R Z5634 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2195,Z6825,Z2195,Z2195⟩⟩,⟨⟨Z193,Z3395,Z193,Z193⟩,⟨(R Z984 u87 87),Z4866,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1586 23),(R (R Z5779 u56 56) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2326 109),Z6979,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z359,Z3633,Z359,Z359⟩,⟨Z1111,Z5195,Z1111,Z1111⟩,⟨Z1841,Z6174,Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z7295 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3878,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1255,(R (R Z5378 u56 56) u120 120),Z1255,Z1255⟩,⟨Z1993,Z6522,Z1993,Z1993⟩,⟨Z2759,(R Z7390 u16 16),Z2759,Z2759⟩⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨Z810,(R (R Z4716 u56 56) u120 120),Z810,Z810⟩,⟨Z1434,(R (R Z5668 u56 56) u120 120),Z1434,Z1434⟩,⟨(R u43 Z2224 43),Z6874,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z247,Z3463,Z247,Z247⟩,⟨Z1001,(R (R Z4933 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u30 Z1627 30),Z5855,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2358 109),(R Z7053 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z384,Z3707,Z384,Z384⟩,⟨(R Z1143 u94 94),Z5247,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1877,(R Z6246 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2579 49),(R Z7315 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4208,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1302,Z5432,Z1302,Z1302⟩,⟨(R Z2043 u111 111),Z6690,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u23 Z2803 23),Z7429,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩⟩,⟨⟨⟨Z141,(R u128 (R u127 Z3244 127) 128),Z141,Z141⟩,⟨(R u49 (R u1 Z850 1) 49),Z4789,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1513 u94 94),Z5710,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6925 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3522,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1028,Z4981,Z1028,Z1028⟩,⟨Z1745,Z6005,Z1745,Z1745⟩,⟨(R u128 Z2481 128),Z7116,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z401,Z3761,Z401,Z401⟩,⟨(R u23 Z1161 23),(R (R Z5299 u56 56) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1930 109),Z6350,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2651 u56 56),(R Z7337 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z592,Z4424,Z592,Z592⟩,⟨Z1322,Z5468,Z1322,Z1322⟩,⟨(R Z2072 u56 56),(R Z6764 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u60 Z2958 60),Z7493,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 (R u43 Z3009 43) 60),Z7608,(R u65 Z28 65)⟩,⟨(R u109 Z659 109),(R (R Z4537 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1384,Z5609,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6796 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z181,Z3341,Z181,Z181⟩,⟨Z932,(R (R Z4845 u56 56) u120 120),Z932,Z932⟩,⟨(R u30 Z1537 30),Z5756,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2309 45),Z6963,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z341,Z3602,Z341,Z341⟩,⟨(R u30 Z1097 30),Z5019,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1784,Z6102,Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z7234,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3854,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1227 u56 56),(R (R Z5359 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1980,(R Z6454 u92 92),Z1980,Z1980⟩,⟨(R u113 Z2714 113),(R Z7373 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 Z3115 45),Z7683,(R u1 Z45 1)⟩,⟨Z753,(R (R Z4608 u56 56) u120 120),Z753,Z753⟩,⟨Z1419,Z5645,Z1419,Z1419⟩,⟨Z2201,(R Z6840 u92 92),Z2201,Z2201⟩⟩,⟨⟨(R u1 Z205 1),Z3433,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z989,(R (R Z4879 u56 56) u120 120),Z989,Z989⟩,⟨Z1601,(R (R Z5798 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z6997 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z366,Z3653,Z366,Z366⟩,⟨(R u30 Z1115 30),Z5203,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1850,Z6190,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7300 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,⟨Z1279,Z5388,Z1279,Z1279⟩,⟨Z2006,(R Z6550 u92 92),Z2006,Z2006⟩,⟨Z2770,Z7399,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3179 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z820,Z4741,Z820,Z820⟩,⟨(R u30 Z1471 30),Z5682,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2229 107),(R Z6901 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u14 Z262 14),Z3488,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1005,Z4941,Z1005,Z1005⟩,⟨Z1659,Z5903,Z1659,Z1659⟩,⟨(R Z2381 u78 78),(R (R Z7058 u16 16) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z388,Z3713,Z388,Z388⟩,⟨(R u23 Z1149 23),Z5256,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1885,(R Z6262 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z7321 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4248,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨(R Z2048 u111 111),(R Z6715 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7436,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z159,(R u128 (R u127 Z3294 127) 128),Z159,Z159⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4795 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1517 u94 94),Z5715,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2249 43),(R Z6929 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z299 u78 78),Z3546,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1037 u92 92),Z4989,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1754,Z6022,Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z7175 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨(R u23 Z1165 23),(R (R Z5308 u56 56) u120 120),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1949,Z6374,Z1949,Z1949⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7343 u16 16) u92 92),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z604,Z4448,Z604,Z604⟩,⟨Z1341,(R (R Z5495 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2080,(R (R Z6769 u16 16) u92 92),Z2080,Z2080⟩,⟨Z2965,Z7507,Z2965,Z2965⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z2989,(R Z7526 u92 92),(R u1 Z12 1)⟩,⟨(R Z614 u92 92),Z4464,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5590,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2090,(R Z6776 u16 16),Z2090,Z2090⟩⟩,⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z907,Z4806,Z907,Z907⟩,⟨(R u30 Z1524 30),(R (R Z5734 u56 56) u120 120),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2270 107),(R Z6936 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u23 Z308 23),Z3559,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1042,(R (R Z4998 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1770,Z6046,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z7183 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u23 Z1172 23),Z5342,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1962,Z6402,Z1962,Z1962⟩,⟨Z2681,(R Z7351 u16 16),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3045 107),(R Z7648 u92 92),(R u65 Z34 65)⟩,⟨(R u30 (R u14 Z677 14) 30),Z4554,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1403,Z5615,Z1403,Z1403⟩,⟨Z2173,(R Z6808 u92 92),Z2173,Z2173⟩⟩,⟨⟨Z186,Z3357,Z186,Z186⟩,⟨(R u23 Z954 23),(R (R Z4855 u56 56) u120 120),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u23 Z1574 23),(R (R Z5764 u56 56) u120 120),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2315 109),Z6971,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3615,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1103 30),(R (R Z5038 u56 56) u120 120),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z1819 107),Z6126,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z7251 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z495,Z3862,Z495,Z495⟩,⟨(R Z1248 u87 87),Z5368,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1985,Z6482,Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R Z7379 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3139 109),(R Z7744 u92 92),(R u65 Z66 65)⟩,⟨(R Z772 u111 111),(R (R Z4678 u56 56) u120 120),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u60 Z1426 60),Z5658,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2206,Z6858,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z227 65),Z3451,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z994,(R (R Z4899 u56 56) u120 120),Z994,Z994⟩,⟨Z1610,(R (R Z5824 u56 56) u120 120),Z1610,Z1610⟩,⟨(R u45 Z2335 45),Z7025,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3675,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1128,(R (R Z5218 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1861,Z6214,Z1861,Z1861⟩,⟨(R u113 Z2555 113),(R Z7305 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4044,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1287,Z5403,Z1287,Z1287⟩,⟨Z2022,Z6630,Z2022,Z2022⟩,⟨(R Z2781 u120 120),(R Z7413 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3196 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z825 u78 78),Z4772,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1503,(R (R Z5694 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u107 Z2238 107),(R Z6917 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z277,Z3496,Z277,Z277⟩,⟨Z1016,(R (R Z4948 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5966 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),(R Z7066 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z394,Z3733,Z394,Z394⟩,⟨(R u23 Z1154 23),Z5270,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1890,(R Z6282 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z7327 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z579,Z4296,Z579,Z579⟩,⟨(R u30 Z1313 30),(R (R Z5450 u56 56) u120 120),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2054,(R Z6721 u92 92),Z2054,Z2054⟩,⟨(R u113 Z2924 113),(R Z7451 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2993 u124 124),Z7571,(R u65 Z21 65)⟩,⟨Z618,(R (R Z4498 u56 56) u120 120),Z618,Z618⟩,⟨Z1360,(R (R Z5594 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2099 u120 120),(R Z6783 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z174,Z3322,Z174,Z174⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨(R u30 Z1528 30),Z5741,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u107 Z2277 107),Z6944,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u23 Z317 23),Z3578,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1088,(R (R Z5008 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1775,(R Z6062 u92 92),Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z7192 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3814,Z455,Z455⟩,⟨(R u23 Z1206 23),Z5350,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1967,Z6422,Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z3068 60),Z7663,(R u1 Z38 1)⟩,⟨Z724,Z4568,Z724,Z724⟩,⟨(R Z1409 u92 92),(R (R Z5628 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2178,(R Z6819 u92 92),Z2178,Z2178⟩⟩,⟨⟨Z190,Z3392,Z190,Z190⟩,⟨Z972,Z4861,Z972,Z972⟩,⟨(R u23 Z1580 23),Z5774,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2323 109),Z6976,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z354,Z3619,Z354,Z354⟩,⟨Z1107,(R (R Z5047 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1833,Z6150,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z7281,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z505,Z3868,Z505,Z505⟩,⟨(R (R Z1252 u87 87) u120 120),Z5374,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1990,Z6510,Z1990,Z1990⟩,⟨(R Z2756 u56 56),(R Z7386 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R u109 Z3147 109) 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z776 u111 111),(R (R Z4696 u56 56) u120 120),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u60 Z1431 60),Z5664,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2218 43),Z6870,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3458,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z998,Z4925,Z998,Z998⟩,⟨(R Z1619 u87 87),(R (R Z5843 u56 56) u120 120),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7037 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z381,Z3684,Z381,Z381⟩,⟨Z1137,Z5242,Z1137,Z1137⟩,⟨Z1869,(R Z6234 u16 16),Z1869,Z1869⟩,⟨Z2574,(R Z7312 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4108 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1296,Z5410,Z1296,Z1296⟩,⟨Z2035,Z6658,Z2035,Z2035⟩,⟨Z2785,Z7419,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 (R u127 Z3239 127) 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4782,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,(R (R Z5703 u56 56) u120 120),Z1507,Z1507⟩,⟨Z2242,(R Z6921 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z289,Z3505,Z289,Z289⟩,⟨Z1022,Z4956,Z1022,Z1022⟩,⟨Z1731,Z5986,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),Z7105,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z398,Z3758,Z398,Z398⟩,⟨(R u23 Z1158 23),Z5275,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1918 109),Z6330,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2637 60),(R (R Z7333 u16 16) u92 92),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z589,Z4332,Z589,Z589⟩,⟨(R u30 Z1319 30),(R (R Z5460 u56 56) u120 120),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2062,Z6736,Z2062,Z2062⟩,⟨Z2942,Z7479,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2997,Z7576,(R u65 Z25 65)⟩,⟨(R u45 (R u14 Z628 14) 45),Z4514,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1365,(R (R Z5604 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6789,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z178,Z3328,Z178,Z178⟩,⟨Z927,Z4836,Z927,Z927⟩,⟨(R u30 Z1534 30),Z5753,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2306 45),Z6954,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z331,Z3586,Z331,Z331⟩,⟨Z1093,Z5015,Z1093,Z1093⟩,⟨Z1780,Z6086,Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z7223,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3830,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1213,Z5355,Z1213,Z1213⟩,⟨Z1975,Z6438,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z7370 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u60 Z3077 60) u64 64),Z7678,(R u1 Z42 1)⟩,⟨(R Z749 u16 16),(R (R Z4574 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1416,Z5638,Z1416,Z1416⟩,⟨Z2197,Z6827,Z2197,Z2197⟩⟩,⟨⟨Z194,Z3399,Z194,Z194⟩,⟨(R Z985 u87 87),Z4871,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1589 23),Z5781,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2327 109),Z6980,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z360,Z3635,Z360,Z360⟩,⟨(R u30 Z1112 30),Z5196,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1843,Z6178,Z1843,Z1843⟩,⟨(R u49 Z2531 49),(R Z7296 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,⟨Z1275,Z5380,Z1275,Z1275⟩,⟨Z1994,Z6526,Z1994,Z1994⟩,⟨(R Z2760 u56 56),(R Z7392 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u30 Z3165 30),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z811,Z4734,Z811,Z811⟩,⟨Z1466,Z5670,Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z6885 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u14 Z249 14),Z3464,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1002,Z4935,Z1002,Z1002⟩,⟨Z1630,(R (R Z5858 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u109 Z2360 109),(R Z7054 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z385,Z3708,Z385,Z385⟩,⟨(R Z1145 u94 94),Z5248,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1879,(R Z6250 u16 16),Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R Z7316 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4232,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1304,Z5433,Z1304,Z1304⟩,⟨(R Z2044 u111 111),Z6694,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u23 Z2806 23),Z7430,(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩⟩,⟨⟨⟨Z146,(R u128 (R u127 Z3246 127) 128),Z146,Z146⟩,⟨(R u113 (R u65 Z866 65) 113),Z4790,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1514 u94 94),Z5711,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2246 43),(R Z6926 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z296,Z3536,Z296,Z296⟩,⟨Z1031,Z4985,Z1031,Z1031⟩,⟨Z1746,Z6006,Z1746,Z1746⟩,⟨(R Z2483 u111 111),(R Z7129 u92 92),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z402,Z3762,Z402,Z402⟩,⟨(R u23 Z1162 23),Z5301,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1931 109),Z6354,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R Z7338 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z593,Z4426,Z593,Z593⟩,⟨(R u30 Z1324 30),(R (R Z5469 u56 56) u120 120),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2076,(R Z6765 u16 16),Z2076,Z2076⟩,⟨(R u60 Z2959 60),Z7496,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R u107 Z3037 107) 127),Z7623,(R u65 Z29 65)⟩,⟨(R u109 Z660 109),(R (R Z4538 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1385,Z5610,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6798,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z182,Z3351,Z182,Z182⟩,⟨Z933,Z4847,Z933,Z933⟩,⟨(R u30 (R u14 Z1538 14) 30),(R (R Z5757 u56 56) u120 120),(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u45 Z2310 45),Z6964,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z344,Z3604,Z344,Z344⟩,⟨Z1098,(R (R Z5025 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u43 Z1789 43),(R Z6106 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z7238 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3858,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1238,Z5361,Z1238,Z1238⟩,⟨Z1981,Z6466,Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R Z7374 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 Z3124 45),(R Z7695 u92 92),(R u65 Z62 65)⟩,⟨Z758,(R (R Z4636 u56 56) u120 120),Z758,Z758⟩,⟨(R u60 Z1420 60),(R (R Z5648 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2202,(R Z6842 u92 92),Z2202,Z2202⟩⟩,⟨⟨(R u1 Z206 1),Z3434,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z990,(R (R Z4885 u56 56) u120 120),Z990,Z990⟩,⟨(R u127 Z1602 127),(R (R Z5807 u56 56) u120 120),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2331 45),Z7010,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z369,Z3654,Z369,Z369⟩,⟨Z1122,(R (R Z5204 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1853,(R Z6194 u92 92),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7301 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u43 Z516 43),Z4008,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1281,(R (R Z5393 u56 56) u120 120),Z1281,Z1281⟩,⟨Z2017,(R Z6554 u92 92),Z2017,Z2017⟩,⟨Z2777,(R Z7401 u92 92),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3185 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z821,(R (R Z4747 u56 56) u120 120),Z821,Z821⟩,⟨(R u30 Z1472 30),(R (R Z5683 u56 56) u120 120),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2230 107),Z6904,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z263,Z3489,Z263,Z263⟩,⟨Z1006,Z4942,Z1006,Z1006⟩,⟨(R u128 Z1660 128),Z5907,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7060 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z390,Z3715,Z390,Z390⟩,⟨(R u23 Z1150 23),Z5258,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1886,(R Z6266 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2605 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4262,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1308 30),Z5444,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2049,Z6716,Z2049,Z2049⟩,⟨Z2893,Z7442,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z160,(R u128 (R u127 Z3300 127) 128),Z160,Z160⟩,⟨Z883,Z4797,Z883,Z883⟩,⟨Z1518,(R (R Z5721 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6930 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z300,Z3547,Z300,Z300⟩,⟨Z1038,Z4991,Z1038,Z1038⟩,⟨Z1755,Z6030,Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z7177 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1166 23),Z5319,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1950,Z6378,Z1950,Z1950⟩,⟨(R Z2677 u120 120),(R Z7345 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z606,Z4452,Z606,Z606⟩,⟨Z1342,(R (R Z5499 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2082,(R Z6771 u16 16),Z2082,Z2082⟩,⟨Z2971,Z7510,Z2971,Z2971⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42695 ok42695)
