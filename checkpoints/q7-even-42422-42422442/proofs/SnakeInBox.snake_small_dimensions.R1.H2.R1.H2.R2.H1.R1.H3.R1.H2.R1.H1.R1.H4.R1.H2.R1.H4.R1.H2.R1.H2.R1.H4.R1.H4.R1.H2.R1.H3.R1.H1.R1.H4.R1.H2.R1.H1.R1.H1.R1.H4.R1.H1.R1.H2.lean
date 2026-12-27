import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 1098979476094484530) (lf 57349)) (node (lf 57727112241189) (lf 1008885489422041104) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 8855392031758801862734) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 9002866869972572291086) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001325703) (lf 878296495538143256) (lf 8781713156148537688168) (lf 92919001325703)) (node (lf 11879669927) (lf 1080947481506611224) (lf 11879669927) (lf 11879669927)) (node (lf 12396716465226540187664) (lf 17181409363) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419314385) (lf 129753781469226) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10035389090457605750792) (lf 1080971125167358006) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100067571941522) (lf 9371720700947792756776) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973385241) (lf 855787292420718600) (lf 5973385241) (lf 5973385241)) (node (lf 141304358953199) (lf 8707628904894762926116) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269787) (lf 7600743184681767469072) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1144008871808794668) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 103365904564236) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 8707655929791062081578) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1098982775032021054) (lf 1335443)) (node (lf 97318121808009) (lf 6346436649659320827928) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 1144037459111116896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 129752305074196) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379454317793767399556) (lf 83570937323544) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819161231) (lf 8264916051025648255006) (lf 12819161231) (lf 12819161231)) (node (lf 123709085524113) (lf 846754804398145544) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131123) (lf 114361155321906) (lf 8121131123) (lf 8121131123))) (node (node (lf 1220629) (lf 105561169854499) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 900812292504485928) (lf 105015777091763) (lf 105015777091763)) (node (lf 680011) (lf 1153055654153191432) (lf 680011) (lf 680011)) (node (lf 1157564758318907584) (lf 936849888569327652) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10551960965571011592206) (lf 9371657637358869921808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744817) (lf 927841586850152502) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 17181409292) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 1153035865225297962) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 140753864425588) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 774702706844860440) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129756332376260) (lf 14161412144) (lf 129756332376260) (lf 129756332376260)) (node (lf 17114718439) (lf 140749837598740) (lf 17114718439) (lf 17114718439))) (node (node (lf 1206988890263601156) (lf 1080971123556745246) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416572945) (lf 8855301933377975222302) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 130851011411976) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 15839232108) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691192343) (lf 1080977167783411747) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 7379517379178834346028) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 11140382732) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 8707908128071660404772) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 774698308798349328) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 9371846814931498893376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 140753461166092) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 140749837828144) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 140753059151976) (lf 13356032135)) (node (lf 11068532859376786243596) (lf 7822320290746845429784) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125297862) (lf 122607895969840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 134151425392676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671480967) (lf 864785690951942188) (lf 10671480967) (lf 10671480967)) (node (lf 16174686353) (lf 954849990474891294) (lf 16174686353) (lf 16174686353)) (node (lf 1777863) (lf 1153012773199069192) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 134155988795496) (lf 17114816747) (lf 17114816747))) (node (node (lf 1261056275853262868) (lf 1080987068958376032) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362592311) (lf 8855337969871575646252) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564909264) (lf 101166075904012) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359007) (lf 1044936279760633894) (lf 3359007) (lf 3359007))) (node (node (lf 10847144912192706764834) (lf 9371810759746200797200) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13490512007) (lf 7822347338732888768584) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820872) (lf 8560027918612425900046) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473749) (lf 8781587024572645507120) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1098981675117740082) (lf 1106053)) (node (lf 26940786647049) (lf 1143993478646005776) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 9371954909019137376334) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 9002947934765865107470) (lf 15906726091) (lf 15906726091))) (node (node (lf 92918464454789) (lf 878307490654584856) (lf 1153055660595642472) (lf 92918464454789)) (node (lf 12819243175) (lf 6715371534432717832222) (lf 12819243175) (lf 12819243175)) (node (lf 16174948559) (lf 140753462091886) (lf 16174948559) (lf 16174948559)) (node (lf 8892402629997261095088) (lf 12349472816) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114910844559497) (lf 900825489529700416) (lf 114910844559497) (lf 114910844559497)) (node (lf 3422855189) (lf 8855256902879259574312) (lf 3422855189) (lf 3422855189)) (node (lf 8120901705) (lf 140750105935880) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 846773497975144484) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302683) (lf 684626316250775568) (lf 1302683) (lf 1302683)) (node (lf 1144019871287656606) (lf 8265006136212335362102) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 101167015542796) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 1153019372550635562) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3449251) (lf 140750643200068) (lf 872488965)) (node (lf 128104447385737) (lf 7822176175558769311768) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 1004399483054063624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152620) (lf 1153011674492731412) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885804043) (lf 774708756708950046) (lf 2885804043) (lf 2885804043)) (node (lf 855780697633505422) (lf 7084369466302363254814) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 696403) (lf 1153002877594271752) (lf 696403) (lf 696403)) (node (lf 8121131093) (lf 12752191550) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182981044251920580612) (lf 1144019869408149568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 927833890268758056) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 765690004797243404) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 140749837729828) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572064459407374) (lf 7379454313390888255504) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695665) (lf 9371900852629469298742) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 1071961172301299724) (lf 16443613413) (lf 16443613413)) (node (lf 3506491) (lf 9003074050948594499626) (lf 3506491) (lf 3506491)))) (node (node (node (lf 882795696851320965) (lf 3441023) (lf 140750240579646) (lf 882795696851320965)) (node (lf 1053936882281627786) (lf 8264961083723387158552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15839396036) (lf 2097375) (lf 15839396036) (lf 15839396036)) (node (lf 1974385) (lf 1153035863748902932) (lf 1974385) (lf 1974385))) (node (node (lf 9961593097067841052678) (lf 1144021518340046878) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11216124826914660876304) (lf 7822320294045380313118) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1098995421161226388) (lf 6493992579054663139336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783987) (lf 114361960628286) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893319) (lf 1144027568137027662) (lf 10268893319) (lf 10268893319)) (node (lf 105565532897448) (lf 819749698234925100) (lf 105565532897448) (lf 105565532897448)) (node (lf 778271) (lf 1507340) (lf 778271) (lf 778271)) (node (lf 3326221) (lf 9003074047650059616292) (lf 3326221) (lf 3326221))) (node (node (lf 2751766533) (lf 7600878292670588829712) (lf 2751766533) (lf 2751766533)) (node (lf 15369576645) (lf 927847084408291392) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 1062952877964492848) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666164741) (lf 1008913528579162128) (lf 1153051259730493502) (lf 22541666164741)) (node (lf 103915460059301) (lf 9371846792941266337816) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 140751649783858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363565) (lf 12349390886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1187857) (lf 1008913530458210348) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 9371954882630858309662) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 828759097586614280) (lf 2023635) (lf 2023635)) (node (lf 25502318684) (lf 17181802604) (lf 25502318684) (lf 25502318684))) (node (node (lf 101715094462613) (lf 1144037463741677664) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 8265069181109560524844) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909264) (lf 140748494503948) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490079) (lf 1044938478783889446) (lf 3490079) (lf 3490079))) (node (node (lf 11342766215) (lf 8855337954478412857360) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 9371873840927309676616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 8560036925811680657422) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424599) (lf 8781695110963702595632) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1153035865762168882) (lf 1597573)) (node (lf 97318121824421) (lf 7084261376612771282968) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 8855446078252865290324) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 1153055654555844622) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187435657) (lf 927848735823216664) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040583345) (lf 7822176178857304195102) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595473) (lf 101164196659208) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 114361021104176) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845489248256136) (lf 954868685058244672) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 169332575715364) (lf 7600923341861002149928) (lf 169332575715364) (lf 169332575715364)) (node (lf 14564368585) (lf 9002947931467330224136) (lf 14564368585) (lf 14564368585)) (node (lf 9408965512754617893054) (lf 9002803831672416895012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579275) (lf 6715326490739862650896) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 7600959378354602573878) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315726437) (lf 129754720993292) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 140749837778986) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1062977067757174888) (lf 1409392645)) (node (lf 128105521160329) (lf 9371702677753190219800) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695947) (lf 122606552645644) (lf 1695947) (lf 1695947)) (node (lf 13503521126143666995278) (lf 9002803822876323872788) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731336846) (lf 8264961087021922041886) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728659) (lf 96766150443016) (lf 1728659) (lf 1728659)) (node (lf 16443654372) (lf 15839199340) (lf 16443654372) (lf 16443654372))) (node (node (lf 14295441557) (lf 1008916280780783688) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322675) (lf 954855488033030184) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056403) (lf 1071934784021839884) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 1062952877159186468) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552427150) (lf 8855193839290336739344) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1153027620231119024) (lf 1080963974181027894) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 1044949469739221004) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 846774598292095024) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 123158389325859) (lf 1044949475376562256) (lf 2617368583)) (node (lf 59926672416811) (lf 7379562404179991855128) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 122607895871524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 96768029491236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365063) (lf 927848736896958504) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460909) (lf 9371846796239801221150) (lf 12953460909) (lf 12953460909)) (node (lf 974931) (lf 8781388844198808289288) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546503) (lf 1080980466318344259) (lf 10671546503) (lf 10671546503)) (node (lf 105565532782744) (lf 7822284272944942678060) (lf 105565532782744) (lf 105565532782744)) (node (lf 1826975) (lf 13959299084) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 1153014974235623462) (lf 3490065) (lf 3490065))) (node (node (lf 95119098552453) (lf 819734305072136208) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295801989) (lf 954868682172563520) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 104463134605326) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 9002866888664269963312) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926082057) (lf 79172890812432) (lf 1153055658179723332) (lf 40134926082057)) (node (lf 130304007577765) (lf 927825094175735832) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523123217) (lf 134154580066420) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363537) (lf 129753513033766) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 26939175854089) (lf 864791194952532022) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030800529) (lf 6715389554328785485864) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023623) (lf 8560081958509419560968) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 846768000416923684) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007061) (lf 139648916504696) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341855) (lf 8855392013067104190508) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 792726996127137804) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 1153035864956862502) (lf 3227941) (lf 3227941))) (node (node (lf 12282290311) (lf 8855364976076177129488) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 9371900862525073948744) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 1044936278150021134) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3318163) (lf 9003074054247129382960) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 107764757495876) (lf 1597575)) (node (lf 101716168335497) (lf 8264852997332330070040) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 9372026969911710318676) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194661) (lf 97866467393556) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379382255801213173892) (lf 1080953530968047640) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040419495) (lf 9371702681051725103134) (lf 16040419495) (lf 16040419495)) (node (lf 16175079633) (lf 1098953083653816328) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 134152230699056) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 1008911876090257472) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 864783495485456424) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 9003056017858387312648) (lf 14564270233) (lf 14564270233)) (node (lf 141303419248833) (lf 9002812838871671652388) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1540250) (lf 7822131135164449013776) (lf 1540250) (lf 1540250)) (node (lf 106115691421873) (lf 900819989085880374) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 114361826410508) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 1071960076816597034) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 1071986466035187820) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 7600833261072361553944) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027415749) (lf 17181696012) (lf 14027415749) (lf 14027415749)) (node (lf 140203907735759) (lf 103366442254356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9887652990688889487364) (lf 954870333990141982) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055115281) (lf 7379562407478526738462) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 107761266884616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443539668) (lf 12752224318) (lf 16443539668) (lf 16443539668))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1080956277599633448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056347) (lf 792714901499052044) (lf 2056347) (lf 2056347)) (node (lf 3178761) (lf 8560172045895129923620) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 7379472327789397770256) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 7822320312737077985344) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1099005860212703244) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 103366442483760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 878288798419763216) (lf 140751448539216) (lf 13355786375)) (node (lf 26941055082509) (lf 8855301930079440338968) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 1004399485067329574) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695729) (lf 114360215797796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124972175) (lf 819749701120606252) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879653521) (lf 927828392710619166) (lf 11879653521) (lf 11879653521)) (node (lf 974871) (lf 846767998537875464) (lf 974871) (lf 974871)) (node (lf 1693419988264583256) (lf 134154378182736) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1253401) (lf 116556286296131) (lf 1253401) (lf 1253401)) (node (lf 172626681348122) (lf 9371810775139363586092) (lf 172626681348122) (lf 172626681348122)) (node (lf 1585320401457348696) (lf 16375513100) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424537) (lf 1153018272770555942) (lf 3424537) (lf 3424537))) (node (node (lf 8412490009117514285188) (lf 7822284257551779889168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 9371954901322555981888) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 130851414065166) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244369) (lf 9002893910262034235440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014209028) (lf 734173610880778264) (lf 8781713142954398154832) (lf 79791760605869320014209028)) (node (lf 1062946280693907620) (lf 954846691940007960) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 17181696184) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 12349423658) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44531361882121) (lf 927848737836482614) (lf 44531361882121) (lf 44531361882121)) (node (lf 450611) (lf 7822194198753371848744) (lf 450611) (lf 450611)) (node (lf 1777753) (lf 1044936277747367944) (lf 1777753) (lf 1777753)) (node (lf 14093884494345342271550) (lf 1153012775078117412) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 972878684850667668) (lf 6346364587667236257808) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140200686117047) (lf 1008900882584829996) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 1062942977795899404) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1153051258119880742) (lf 3211559) (lf 3211559))) (node (node (lf 8486322021408760414342) (lf 8855391997673941401616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 1080973869785677896) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110232232) (lf 1044938477173276686) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473761) (lf 103366442500146) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 140749837844530) (lf 90117)) (node (lf 26940786663433) (lf 9371954874934276915216) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 954876378753957966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 1153025967741452302) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370119) (lf 819744752580083736) (lf 9003074085033454960744) (lf 110511187370119)) (node (lf 12819243179) (lf 9372026936926361485336) (lf 12819243179) (lf 12819243179)) (node (lf 101553901350691461298454544) (lf 140752455237700) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419314353) (lf 134151828045866) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 97316511015049) (lf 107214598504502) (lf 97316511015049) (lf 97316511015049)) (node (lf 133053122240674) (lf 7379517376979811090472) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510288969) (lf 882808890184990728) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953151) (lf 9002776810074652622884) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2080595987) (lf 7822104113566684741648) (lf 2080595987) (lf 2080595987)) (node (lf 17114325175) (lf 7379562420672666271798) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 1062946276330831884) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 9002803834970951778346) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3375481) (lf 140750240546878) (lf 1597587)) (node (lf 128104984289445) (lf 7084306412609045069848) (lf 128104984289445) (lf 128104984289445)) (node (lf 7969930299079227113608) (lf 1144046255204139120) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177957) (lf 134150351650836) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 107212585238552) (lf 1138699) (lf 1138699)) (node (lf 16040583335) (lf 8855211861385427648542) (lf 16040583335) (lf 16040583335)) (node (lf 132505178546321) (lf 7010402333927667777544) (lf 132505178546321) (lf 132505178546321)) (node (lf 958579) (lf 134152364916786) (lf 958579) (lf 958579))) (node (node (lf 5704425491) (lf 105564055994432) (lf 5704425491) (lf 5704425491)) (node (lf 101717107957927) (lf 9371846801737359360040) (lf 101717107957927) (lf 101717107957927)) (node (lf 679963) (lf 9529573388) (lf 679963) (lf 679963)) (node (lf 1157564758318907584) (lf 1044936279626416164) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10551960982613777399830) (lf 6346436645261274316816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557171377) (lf 8265096208204882935862) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443580645) (lf 936853181466918924) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 8781695107665167712298) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 1044939579771912254) (lf 11074183301)) (node (lf 11611234443) (lf 9371720692151699734552) (lf 11611234443) (lf 11611234443)) (node (lf 13960298692) (lf 14966718512) (lf 13960298692) (lf 13960298692)) (node (lf 16040911055) (lf 1098981673104474132) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206988890464952324) (lf 89620801847326) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 62126769446953) (lf 864777997927317534) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098997070630109380) (lf 134149546344456) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800679) (lf 15973449838) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691241495) (lf 1080977167783411779) (lf 3691241495) (lf 3691241495)) (node (lf 101717107875993) (lf 7600878308063751618604) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 11408850956) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 8781695104366632828964) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 9371720687753653223440) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 7822347334334842257472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 140753863868428) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 855787295105073200) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 878307490117713936) (lf 1071986466303623276) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 8265042148516679974936) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 140752455073840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488242360368) (lf 17181212708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892706439) (lf 878307491996762156) (lf 13892706439) (lf 13892706439)) (node (lf 97318390276241) (lf 9371900839435329765406) (lf 97318390276241) (lf 97318390276241)) (node (lf 2023641) (lf 828755799051681800) (lf 2023641) (lf 2023641)) (node (lf 139654823035114) (lf 17181769832) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10330573011789929414664) (lf 123156242038880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592287) (lf 900814491527741484) (lf 4362592287) (lf 4362592287)) (node (lf 123709958062288) (lf 103365099159564) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408159) (lf 140749837746214) (lf 3408159) (lf 3408159))) (node (node (lf 10847144904496058220550) (lf 7600959357463881646096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 8265069196502723313736) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 8781388847497343172622) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490133) (lf 9002947953457562779696) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 140750106279986) (lf 1138821)) (node (lf 57727649128485) (lf 6198817661073102192664) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 1080977168320561230) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1153035863346249742) (lf 15906726059) (lf 15906726059))) (node (node (lf 110510650499205) (lf 900809545872900120) (lf 1153052362329145452) (lf 110510650499205)) (node (lf 11879637135) (lf 7084306415907579953182) (lf 11879637135) (lf 11879637135)) (node (lf 14027448465) (lf 140753864646772) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107209818288) (lf 12617908272) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 96766755192968) (lf 900827140743299136) (lf 96766755192968) (lf 96766755192968)) (node (lf 7852154917) (lf 819747499211669544) (lf 7852154917) (lf 7852154917)) (node (lf 5973286937) (lf 7674701293364533772296) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 7674638258362913259556) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 9371630615761105649680) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 103366038798348) (lf 1597603) (lf 1597603)) (node (lf 3178801) (lf 103366442434602) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1044949475108126800) (lf 1409359877)) (node (lf 101716705222793) (lf 8264898033328603856920) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443753096) (lf 103363220496392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 828755799856988180) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 878296495940796446) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176731369638) (lf 7379517371482252951582) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1745107) (lf 90169080578056) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 13154844740) (lf 958565) (lf 958565))) (node (node (lf 10268876947) (lf 1144021520621748288) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 9371873823335123632168) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 103363622584332) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 855787294299766820) (lf 3252619) (lf 3252619))) (node (node (lf 999886538786652302) (lf 7600815242275805528080) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 869299194305118384) (lf 8855446061760190873654) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 140750239547404) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 1153051258388316202) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3473791) (lf 936856487249707076) (lf 1105927)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 1004393987374891044) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946281) (lf 1153055654958497812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87420906365067) (lf 774711505823563816) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161333628944) (lf 8265042151815214858270) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 729159) (lf 828752500516749320) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 130854635290686) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282175639) (lf 1008922875703066708) (lf 12282175639) (lf 12282175639)) (node (lf 105565532897432) (lf 9371765739143089799212) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843423) (lf 1540108) (lf 1843423) (lf 1843423)) (node (lf 3162383) (lf 1153051257985663012) (lf 3162383) (lf 3162383))) (node (node (lf 3020201989) (lf 7822239221555506102288) (lf 3020201989) (lf 3020201989)) (node (lf 13490495621) (lf 9371873836529263165504) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 96766553096206) (lf 16577781927) (lf 16577781927)) (node (lf 3457353) (lf 1071960077219250224) (lf 3457353) (lf 3457353)))) (node (node (node (lf 22541666230281) (lf 1080971122617221136) (lf 1153055657777070142) (lf 22541666230281)) (node (lf 130303739125925) (lf 7822347312344609701912) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 12617973843) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 12617826342) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9346855575561) (lf 94568939716652) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030833297) (lf 1080950780041494558) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728663) (lf 846773496096096264) (lf 1728663) (lf 1728663)) (node (lf 25502253148) (lf 17181868148) (lf 25502253148) (lf 25502253148))) (node (node (lf 101715094462601) (lf 131954482544752) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956063) (lf 927836089292013612) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 103365233393676) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 1098981674312433702) (lf 3522847) (lf 3522847))) (node (node (lf 15503532199) (lf 900799098364952592) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 7674611224670521081870) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490135) (lf 9003056039848619868208) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 9003056040948131495986) (lf 1138823)) (node (lf 101716168335525) (lf 7379409281792660979736) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 1008922872817385556) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261177481) (lf 954870333587488792) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040468623) (lf 8264898036627138740254) (lf 16040468623) (lf 16040468623)) (node (lf 15101206729) (lf 103363219914760) (lf 15101206729) (lf 15101206729)) (node (lf 16846332147) (lf 127555160834096) (lf 16846332147) (lf 16846332147))) (node (node (lf 114361021636744) (lf 954870336271843392) (lf 114361021636744) (lf 114361021636744)) (node (lf 169332575715348) (lf 7822284270745919422504) (lf 169332575715348) (lf 169332575715348)) (node (lf 14564368537) (lf 1153035862943596552) (lf 14564368537) (lf 14564368537)) (node (lf 141304358904033) (lf 1153018272636338212) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12684845205) (lf 7084261372214724771856) (lf 12684845205) (lf 12684845205)) (node (lf 175926223028272) (lf 7822320307239519846454) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 134152767569932) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 936852087995236394) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 1071984267011932264) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 6715389545532692463640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925323) (lf 14161477644) (lf 1925323) (lf 1925323)) (node (lf 140203907735787) (lf 1153018271562596372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476885643) (lf 900809546275553310) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176328683662) (lf 8855256897381701435422) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1744981) (lf 12349145096) (lf 1744981) (lf 1744981)) (node (lf 16443654356) (lf 15973417070) (lf 16443654356) (lf 16443654356))) (node (node (lf 117108257235077) (lf 1080973874818842696) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 8855446054063609479208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 140747017928716) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 1071960076413943844) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 756683910288834576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620096901296) (lf 9372026953419035902006) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 1071971067906097164) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 8560090987698906873904) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 734170311808974864) (lf 1062963873886077008) (lf 9597689991)) (node (lf 24741897609229) (lf 7600923333064909127704) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 116011094540324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913457) (lf 97867541135396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956871) (lf 1008898686447255592) (lf 9731956871) (lf 9731956871)) (node (lf 11879686289) (lf 7822347315643144585246) (lf 11879686289) (lf 11879686289)) (node (lf 778263) (lf 1153011673687425032) (lf 778263) (lf 778263)) (node (lf 1144050111280365750) (lf 134153572876356) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282224791) (lf 1080980471888609364) (lf 12282224791) (lf 12282224791)) (node (lf 4228276267) (lf 8265006130714777223212) (lf 4228276267) (lf 4228276267)) (node (lf 1843297) (lf 15570108428) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 828759099599880230) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 9371765723749927010320) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369543813) (lf 9371900858127027437632) (lf 15369543813) (lf 15369543813)) (node (lf 62129454243913) (lf 107761669537806) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457359) (lf 1153025970023153712) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79790579942186610048679940) (lf 107212048367632) (lf 8707908152260916215888) (lf 79790579942186610048679940)) (node (lf 130304812916909) (lf 9371873814539030609944) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192783) (lf 134155385372788) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363505) (lf 17181229094) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 44531361898505) (lf 878307492667850806) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607889) (lf 7084324435803647606824) (lf 132504104607889) (lf 132504104607889)) (node (lf 1630359) (lf 9002803816279254106120) (lf 1630359) (lf 1630359)) (node (lf 1720444884563640414) (lf 7674593222366639472676) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119309428007049) (lf 139651063988344) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216672799) (lf 954857687056285740) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 101166478606348) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 8707908129171172032550) (lf 3309861) (lf 3309861))) (node (node (lf 15503646887) (lf 927820696129224720) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 8855446071655795523656) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461608) (lf 140749837549582) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375457) (lf 1153051258790969392) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 127555966795880) (lf 1204363)) (node (lf 128105521160359) (lf 8855148807692109463576) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 1144030862041350228) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194605) (lf 12349243412) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454313395251101828) (lf 1080971123154092056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819193999) (lf 7084324430306089467934) (lf 12819193999) (lf 12819193999)) (node (lf 15101206673) (lf 140746615259144) (lf 15101206673) (lf 15101206673)) (node (lf 16846315699) (lf 17181311024) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 9371810772940340330536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008925627771322520) (lf 1153049057083326472) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304291786976) (lf 1153019372147982372) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12617728148) (lf 8264852992934283558928) (lf 12617728148) (lf 12617728148)) (node (lf 141300197744829) (lf 9371846809433940754486) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564549) (lf 127555966140428) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 140750106214442) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 1099008063799459948) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 7822194189957278826520) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513099) (lf 14966439950) (lf 15906513099) (lf 15906513099)) (node (lf 17114734831) (lf 882806691967041556) (lf 17114734831) (lf 17114734831))) (node (node (lf 1206973497100812292) (lf 1008895937332641822) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695672361) (lf 7600923336363444011038) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974708232082422267924) (lf 114358336749576) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 13154877508) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 954876383787122766) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 9372026945722454507560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021966727823514) (lf 101165002031116) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3227913) (lf 8781532974780047196196) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 7600833256674315042832) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 140753058463756) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 1044936280431722544) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 878296495001272336) (lf 1062977068025610344) (lf 10134610055)) (node (lf 59926672416805) (lf 864774699392434200) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858267791) (lf 122607895887910) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722499121) (lf 127554355527716) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892722831) (lf 878301994438541356) (lf 13892722831) (lf 13892722831)) (node (lf 16174686377) (lf 9371873817837565493278) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038938879508502) (lf 8560036922513145774088) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693419988264484952) (lf 17181573200) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 13745439023113) (lf 116561319755860) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 7600959372857044434988) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 2097164) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473689) (lf 9002812839971183280166) (lf 3473689) (lf 3473689))) (node (node (lf 1026913085091496068) (lf 8265006115321614434320) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6912811079) (lf 1080969471739166784) (lf 6912811079) (lf 6912811079)) (node (lf 66528037642281) (lf 134149948997646) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375445) (lf 1153029268558086192) (lf 3375445) (lf 3375445)))) (node (node (node (lf 84122371432583) (lf 878288798956634136) (lf 1153051260938453072) (lf 84122371432583)) (node (lf 1062952877965025450) (lf 9371900836136794882072) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 53331750363153) (lf 104466221785150) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347153) (lf 12617859114) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 44533509398541) (lf 1008906383028650038) (lf 44533509398541) (lf 44533509398541)) (node (lf 417811) (lf 8264916056523206393896) (lf 417811) (lf 417811)) (node (lf 6510288981) (lf 1062950676256882696) (lf 6510288981) (lf 6510288981)) (node (lf 141304358985975) (lf 6494019616045590200356) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 7969822186296669536392) (lf 6715299469142098378768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 9371954890327439704108) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1098971775351734284) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1153055656166457382) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 954842293893496848) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 9372026963314640552008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992018976014504) (lf 1098981672701820942) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3490145) (lf 855785096216035378) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 855787295239290930) (lf 90119)) (node (lf 57727649128487) (lf 1080943083460100112) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 8855446074954330406990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 7674728318260832927758) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111943) (lf 878301993096364056) (lf 9003083092232709718120) (lf 110512261111943)) (node (lf 11879669903) (lf 1143997876692516888) (lf 11879669903) (lf 11879669903)) (node (lf 14027448521) (lf 140752455336016) (lf 14027448521) (lf 14027448521)) (node (lf 141303419117745) (lf 17181261866) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 114908697059465) (lf 1144014371850010678) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 7822239234749645635624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 936852085713534984) (lf 8120967257) (lf 8120967257)) (node (lf 141304358887615) (lf 1153014974101405732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080595979) (lf 8264825971336519286800) (lf 2080595979) (lf 2080595979)) (node (lf 140200551833759) (lf 7600923349557583544374) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 1098975073886666764) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 1153018273038991402) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 1044942878038360132) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 7379454317788934766616) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560226109437932765320) (lf 1004392885984198664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177901) (lf 17181081620) (lf 16175177901) (lf 16175177901))) (node (node (lf 1006739467) (lf 1144003925751349272) (lf 1006739467) (lf 1006739467)) (node (lf 16040386703) (lf 774706005379743774) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353681) (lf 7674485120582419595272) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131093) (lf 17181327410) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704458261) (lf 105561169879104) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669491) (lf 7822347321140702724136) (lf 135802102669491) (lf 135802102669491)) (node (lf 614427) (lf 738668406630367244) (lf 614427) (lf 614427)) (node (lf 141303352131776) (lf 1062950678135930916) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10551960982613777399822) (lf 6715371526736136437776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 8855392018564662329398) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 1044939574134423564) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 9003056036550084984874) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 1062953978281427006) (lf 13221666949)) (node (lf 15772000427) (lf 7379517368183718068248) (lf 15772000427) (lf 15772000427)) (node (lf 15839396042) (lf 1507423) (lf 15839396042) (lf 15839396042)) (node (lf 17114718415) (lf 140750106034196) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 107212987891742) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 9371810767442782191646) (lf 62125695639569) (lf 62125695639569)) (node (lf 972894631594852500) (lf 17180983304) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 16376103028) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 113262784872526) (lf 10268893331) (lf 10268893331)) (node (lf 106115288604825) (lf 7822239236948668891180) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 11811553292) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 9003056033251550101540) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 7084369458605781860368) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 8265069192104676802624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 81373390077966) (lf 16577847527) (lf 16577847527)) (node (lf 3375433) (lf 936852088397889584) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122313) (lf 900827137522073616) (lf 140753461805166) (lf 1122313)) (node (lf 103915728511147) (lf 8855337958876459368472) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297806) (lf 116010826219570) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 93469628776486) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13892837519) (lf 927848737165393964) (lf 13892837519) (lf 13892837519)) (node (lf 132503030833321) (lf 8855446048566051340318) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777815) (lf 846770197561163784) (lf 1777815) (lf 1777815)) (node (lf 208914994790492) (lf 130857722298476) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1261056275853262856) (lf 123158389522528) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8523358271) (lf 9371846803936382615596) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668568) (lf 1062939679260966924) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440927) (lf 855787294433984550) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 7822320286348798918672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404873) (lf 846767998940528654) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539285) (lf 1153035865627951152) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 9002866889763781591090) (lf 1204357)) (node (lf 57727112224777) (lf 6346391613663047041048) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 9372026966613175435342) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8707908115977032499214) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001325701) (lf 900827138058944536) (lf 1153055660864077932) (lf 92919001325701)) (node (lf 16040468647) (lf 7379454321087469649950) (lf 16040468647) (lf 16040468647)) (node (lf 123709085573321) (lf 140753864745076) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464106941382832) (lf 104465416306736) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 936845489248256136) (lf 927847087293972544) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852154901) (lf 9371765736944066543656) (lf 7852154901) (lf 7852154901)) (node (lf 8120901657) (lf 1153025967338799112) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099197104318) (lf 8560081973902582349860) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 6198817656675055681552) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 864791192066850870) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 140749434142732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 1062950678538584106) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 1098992670636671056) (lf 2483101701)) (node (lf 128105521225897) (lf 8855193843688383250456) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663051) (lf 1728524) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 828759098391920660) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403045515) (lf 878301993499017246) (lf 10403045515) (lf 10403045515)) (node (lf 1071953479747289230) (lf 7600878300367170224158) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728707) (lf 91268592222216) (lf 1728707) (lf 1728707)) (node (lf 958549) (lf 13960151120) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 954873085252239432) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 8265096200508301541416) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 855761998686830604) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 936852087592583204) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459926) (lf 7822176171160722800656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1008906380142968886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 936856480001851404) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1153055656434892842) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1044942878306795588) (lf 1006706695)) (node (lf 26941055131685) (lf 819738703118647320) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 1004399484933111844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946257) (lf 91270471270436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956875) (lf 878307491728326696) (lf 9731956875) (lf 9731956875)) (node (lf 91882494649641645356941328) (lf 8855337962174994251806) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 974937) (lf 846766899026231304) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 134153170223166) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546515) (lf 1008922877850550356) (lf 10671546515) (lf 10671546515)) (node (lf 101717040758936) (lf 7379562415175108132908) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827023) (lf 12751192076) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 1153055656032239652) (lf 3440913) (lf 3440913))) (node (node (lf 6778363941) (lf 8264961079325340647440) (lf 6778363941) (lf 6778363941)) (node (lf 117111478853765) (lf 8265096213702441074752) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 12349194254) (lf 15503777959) (lf 15503777959)) (node (lf 3490121) (lf 1098981674983522352) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40133852274697) (lf 79172890550288) (lf 9002947964452679057476) (lf 40133852274697)) (node (lf 130304812884139) (lf 8265069170114444247064) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412361) (lf 127555697705043) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 107763280150566) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26939175854093) (lf 107213927415852) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751733905) (lf 9372026940224896368670) (lf 106114751733905) (lf 106114751733905)) (node (lf 1827015) (lf 7231916385199915925512) (lf 1827015) (lf 1827015)) (node (lf 208914994790492) (lf 6494001601647080685604) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 101715094446217) (lf 1144046257687216240) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 9371873825534146887724) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 936839987327189004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 1153029267886997542) (lf 3178789) (lf 3178789))) (node (node (lf 100616656707719) (lf 9371846788543219826704) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 8855392028460266979400) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 8560054940210190172174) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359067) (lf 1153049059767681072) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1153055656971763762) (lf 1204359)) (node (lf 92919941079177) (lf 7600770210677578252312) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 9371954912317672259668) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 93468420816916) (lf 1941613) (lf 1941613))) (node (node (lf 110512261243017) (lf 1008895936929988632) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819194023) (lf 8855193846986918133790) (lf 12819194023) (lf 12819194023)) (node (lf 16174948553) (lf 855758700151930888) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 129754184122416) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 1008911876090232867) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460260261908) (lf 8265006128515753967656) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 15101272265) (lf 8707908112678497615880) (lf 15101272265) (lf 15101272265)) (node (lf 141304358904001) (lf 828760198977306660) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1261716) (lf 7379409277394614468624) (lf 1261716) (lf 1261716)) (node (lf 21475369008) (lf 8265042165009354391606) (lf 21475369008) (lf 21475369008)) (node (lf 7852630117) (lf 17181376524) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 1044938479052324906) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1099005864776204392) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 7084324427007554584600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663115) (lf 14966784012) (lf 1663115) (lf 1663115)) (node (lf 140203907735783) (lf 828760197903564820) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 900827138461597726) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 819742001653530654) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 12617580552) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 16376070260) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14295408773) (lf 109962102505544) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 1008898683561574440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 9932275724) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 140750106165284) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 9371702673355143708688) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 1144014369366933558) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 1098992666072973324) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506497) (lf 9002812845468741419056) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 878285499884830736) (lf 1071971073140834384) (lf 10134560903)) (node (lf 59926403964965) (lf 7822284261949826400280) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 140751649669156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856716849) (lf 12349374500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113809185431687) (lf 1008913530189774888) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686381) (lf 8265069173412979130398) (lf 16174686381) (lf 16174686381)) (node (lf 974919) (lf 6494001586253917896712) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 17181474884) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 116556286296099) (lf 12282159239) (lf 12282159239)) (node (lf 172627486720026) (lf 8855301941074556616748) (lf 172627486720026) (lf 172627486720026)) (node (lf 12986944728738600517712) (lf 15838576652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 7674638259462424887334) (lf 3375385) (lf 3375385))) (node (node (lf 774711505958748292) (lf 7379562399781945344016) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 8855446067257749012544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 114358739402766) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539279) (lf 7674728336952530599984) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605864921497911300) (lf 1144003925214478352) (lf 8781695128555888640080) (lf 79791760605864921497911300)) (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412305) (lf 17181376595) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347177) (lf 96768432144426) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44533509398543) (lf 900819991971561526) (lf 44533509398543) (lf 44533509398543)) (node (lf 8855301943827363070096) (lf 7379472340983537303592) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023575) (lf 1153018270757289992) (lf 2023575) (lf 2023575)) (node (lf 1720444884563509310) (lf 8560036937906308562980) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 828746454143238280) (lf 5829855753602429288464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 9371900847131911159852) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 103365501861900) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 8781695105466144456742) (lf 3326245) (lf 3326245))) (node (node (lf 15503515783) (lf 9371873810140984098832) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1008916275747618888) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855486620552901755048) (lf 882808890587643918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408225) (lf 1153052358302613552) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 134153036562548) (lf 1335435)) (node (lf 128104447402121) (lf 711652312061558808) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 1080987063925211232) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429734148749317144620) (lf 12617678868) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7379454317793297612932) (lf 83570937061400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583339) (lf 7379472335485979164702) (lf 16040583339) (lf 16040583339)) (node (lf 16174948497) (lf 78074452492296) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 12349489202) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 7822320299542938452008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761931) (lf 1153051256106614792) (lf 761931) (lf 761931)) (node (lf 141304291786944) (lf 103366442385444) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1540244) (lf 8855148803294062952464) (lf 1540244) (lf 1540244)) (node (lf 106115691389105) (lf 8265069186607118663734) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 129754989428748) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 1153029268155433002) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 140753327554668) (lf 10000343173)) (node (lf 8560118009301034107016) (lf 8264916047727113371672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906463941) (lf 14966620196) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 1062950677062189076) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652990688889487364) (lf 1008913529518686238) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 7822284265248361283614) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 127552476479496) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 13960183888) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080579607) (lf 1008919577168183374) (lf 2080579607) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 1144006672785539112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1062930883167813644) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 8560226089090658467876) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 8264916043329066860560) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 8855337980866691924032) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1099008059235991564) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 1062950678941237296) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 819744752043212816) (lf 1071984267280367720) (lf 11208351879)) (node (lf 59926672416781) (lf 9371810764144247308312) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967695) (lf 140752454991910) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 129753378816036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480971) (lf 864785690750451747) (lf 10671480971) (lf 10671480971)) (node (lf 12953460881) (lf 8265096195010743402526) (lf 12953460881) (lf 12953460881)) (node (lf 1777875) (lf 8707610875103090622472) (lf 1777875) (lf 1777875)) (node (lf 1693419988130267224) (lf 129757942218856) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261021641035644936) (lf 1144030866671910996) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12886450348) (lf 7822320301741961707564) (lf 12886450348) (lf 12886450348)) (node (lf 1585320401457315920) (lf 765702099425329164) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490073) (lf 1153019372282200102) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284114751620) (lf 8855301925681393827856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 9372026958916594040896) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 17181032462) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391829) (lf 8560226095687728234544) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92918464454791) (lf 756694357796782104) (lf 1153052360450097232) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 8855446045267516456984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843385361) (lf 116012436914256) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347121) (lf 107763548586026) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 44533509398537) (lf 1008913531129298998) (lf 44533509398537) (lf 44533509398537)) (node (lf 942131) (lf 8855211866882985787432) (lf 942131) (lf 942131)) (node (lf 5973385289) (lf 1071957875511640072) (lf 5973385289) (lf 5973385289)) (node (lf 141304358985967) (lf 828755800930730020) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 972878684850667656) (lf 7084234350616960499728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114341567) (lf 1080958476622889004) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 140748897206284) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 828759099868315690) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663461) (lf 9371900831738748370960) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 1144024264971583560) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 140750105985038) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 882806693980307506) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 1062952878098710578) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 9372026932528314974224) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 1008919574282502222) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 8781587005880947834894) (lf 16846266603) (lf 16846266603))) (node (node (lf 84122371432581) (lf 864780748853870616) (lf 1153052362060709992) (lf 84122371432581)) (node (lf 16040468651) (lf 6346436652957855711262) (lf 16040468651) (lf 16040468651)) (node (lf 15101206735) (lf 1099005866588143720) (lf 15101206735) (lf 15101206735)) (node (lf 9445818464107210014896) (lf 97868346441776) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 114910844559503) (lf 1144021519950659638) (lf 114910844559503) (lf 114910844559503)) (node (lf 133052920774802) (lf 8264961092519480180776) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288921) (lf 1044938476770623496) (lf 6510288921) (lf 6510288921)) (node (lf 140204578824383) (lf 828759099465662500) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 253979) (lf 8855121781696298680336) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 7822284278442500816950) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 140749299908620) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 828760199379959850) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1098986073566904388) (lf 1089541)) (node (lf 128105521160357) (lf 7600815246673852039192) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262138234951729288) (lf 1004393985495842824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 828752501322055700) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885787659) (lf 1144021517937393688) (lf 2885787659) (lf 2885787659)) (node (lf 16040583311) (lf 9371720695450234617886) (lf 16040583311) (lf 16040583311)) (node (lf 8855446076609906933904) (lf 1152999579059339272) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 991349) (lf 1540280) (lf 991349) (lf 991349))) (node (node (lf 5704425477) (lf 107215269593152) (lf 5704425477) (lf 5704425477)) (node (lf 105015777091751) (lf 8265069178910537269288) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955020955674) (lf 747675606019325964) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3187075) (lf 1098979475154960420) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777367054) (lf 7084306408210998558736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197728433) (lf 954863184614424630) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241445) (lf 1062953972912341004) (lf 15638241445) (lf 15638241445)) (node (lf 3440955) (lf 1153049059365027882) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 1098982775300456510) (lf 13221798021)) (node (lf 15771984011) (lf 7822239225953552613400) (lf 15771984011) (lf 15771984011)) (node (lf 15839346884) (lf 14966882372) (lf 15839346884) (lf 15839346884)) (node (lf 9372026984762366017742) (lf 1153025968144105492) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43432789811215) (lf 1144003926154002462) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446929) (lf 7600959365160463040542) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070630109332) (lf 6125057697579801018376) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798647) (lf 2097340) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 1144027565989544014) (lf 10671562903) (lf 10671562903)) (node (lf 864792845495894168) (lf 8264961094718503436332) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1040479) (lf 11945787404) (lf 1040479) (lf 1040479)) (node (lf 3293453) (lf 1153049058962374692) (lf 3293453) (lf 3293453))) (node (node (lf 3020234789) (lf 7379517363785671557136) (lf 3020234789) (lf 3020234789)) (node (lf 14295834821) (lf 8855365002464456196160) (lf 14295834821) (lf 14295834821)) (node (lf 16040911047) (lf 7674512145478718750734) (lf 16040911047) (lf 16040911047)) (node (lf 3408201) (lf 1044938479454978096) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40133852209159) (lf 1008895936393117712) (lf 140753864458356) (lf 40133852209159)) (node (lf 130304007577771) (lf 900803496411463704) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125265038) (lf 122607895986226) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107241) (lf 96768163708966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600770206283894702214) (lf 1008900885470511148) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751766673) (lf 1008893186003435550) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728711) (lf 1153014972222357512) (lf 1728711) (lf 1728711)) (node (lf 25502318700) (lf 134156257230956) (lf 25502318700) (lf 25502318700))) (node (node (lf 1261056275853246472) (lf 1144037461594194016) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738356211743) (lf 7822347323339725979692) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589668560) (lf 1098968476816801804) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473695) (lf 882808892198256678) (lf 3473695) (lf 3473695))) (node (node (lf 12282306727) (lf 8265042144118633463824) (lf 12282306727) (lf 12282306727)) (node (lf 15503777927) (lf 927851482454802504) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404841) (lf 7674593210272011567118) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359063) (lf 8707908134668730171440) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1153025970157371442) (lf 1335429)) (node (lf 57727649128457) (lf 6715326495137909162008) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 1144027563506466894) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 9003056021156922195982) (lf 16846250155) (lf 16846250155))) (node (node (lf 92919001391241) (lf 927831143637172248) (lf 1153055660998295662) (lf 92919001391241)) (node (lf 12819243151) (lf 7600815249972386922526) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353743) (lf 9126903816) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818463007429755056) (lf 107763951239216) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114361021636750) (lf 927848738507571264) (lf 114361021636750) (lf 114361021636750)) (node (lf 7852040213) (lf 7379562412976084877352) (lf 7852040213) (lf 7852040213)) (node (lf 15101272277) (lf 8560226073697495678984) (lf 15101272277) (lf 15101272277)) (node (lf 9445881518900173848766) (lf 8707655926492527198244) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10671579283) (lf 6346391609265000529936) (lf 10671579283) (lf 10671579283)) (node (lf 21475369022) (lf 9371810780636921724982) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 12617973772) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 1098979475557613610) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 140751448506448) (lf 4630585349)) (node (lf 128104984289417) (lf 756688308335345688) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302214667) (lf 1826828) (lf 5302214667) (lf 5302214667)) (node (lf 13503584177088541573222) (lf 8707655917696434176020) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731369614) (lf 7822239229252087496734) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1990867) (lf 93467615510536) (lf 1990867) (lf 1990867)) (node (lf 134706416615636) (lf 15570763880) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10268876933) (lf 1008916278633300040) (lf 10268876933) (lf 10268876933)) (node (lf 105015642841239) (lf 8855392010868080934952) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728715) (lf 936826793187459084) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 1044938478649671716) (lf 3326211) (lf 3326211))) (node (node (lf 999903581552459918) (lf 8264898028930557345808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151792) (lf 9371954895824997842998) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 140750642249740) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 828760199782613040) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 140750643232836) (lf 2617319431)) (node (lf 26941055131661) (lf 9371765728147973521432) (lf 26941055131661) (lf 26941055131661)) (node (lf 100948774286038799349235726) (lf 116010826104868) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946225) (lf 93469494558756) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113809185431691) (lf 900827139132686376) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 900806794946347038) (lf 11879686313) (lf 11879686313)) (node (lf 729111) (lf 8560027915313891016712) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 17181425726) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159251) (lf 1080980466318344227) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495894168) (lf 7600923344060025405484) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2089183) (lf 13153894412) (lf 2089183) (lf 2089183)) (node (lf 3457297) (lf 6567806593440074252326) (lf 3457297) (lf 3457297))) (node (node (lf 88255274378863047984037892) (lf 8855256889685120040976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674949) (lf 8855392024062220468288) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 12617629710) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359055) (lf 140750106263600) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926016521) (lf 89619862323216) (lf 1153035866970128452) (lf 40134926016521)) (node (lf 103915728511141) (lf 8855364980474223640600) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434569) (lf 129757338861676) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363561) (lf 127554489745446) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361898509) (lf 1144008874291871788) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607913) (lf 1144001175227400222) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826967) (lf 7674638242969750470664) (lf 1826967) (lf 1826967)) (node (lf 208914994790492) (lf 828753601907441700) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 119307280490633) (lf 1144046259834699888) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341879) (lf 8265096202707324796972) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 140748628738060) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 8560226090190170095654) (lf 3195173) (lf 3195173))) (node (node (lf 127004935774343) (lf 8265069165716397735952) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 954873080219074632) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 1153018271159943182) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490139) (lf 8781713125362212110384) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 104466222612542) (lf 1335431)) (node (lf 128104447402149) (lf 7822131139562495524888) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 1080980466855444564) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194667) (lf 96766955749396) (lf 7584194667) (lf 7584194667))) (node (node (lf 6198790635083801870468) (lf 1008913529116033048) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11476983951) (lf 756691606870229022) (lf 11476983951) (lf 11476983951)) (node (lf 14027399313) (lf 936823494652559368) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 130853695766576) (lf 16846348531) (lf 16846348531))) (node (node (lf 10134659219) (lf 1008911880586788928) (lf 10134659219) (lf 10134659219)) (node (lf 169332575600660) (lf 8855301938875533361192) (lf 169332575600660) (lf 169332575600660)) (node (lf 15101272217) (lf 8781695088973470040072) (lf 15101272217) (lf 15101272217)) (node (lf 141304358772929) (lf 846774597486788644) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12617728148) (lf 7600770206279531741200) (lf 12617728148) (lf 12617728148)) (node (lf 106115691421881) (lf 8855337975369133785142) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693637) (lf 107764756545548) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 1062952877561839658) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 140753059119208) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 7379472332187444281368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893197963) (lf 14161510412) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 1153019371074240532) (lf 16175194343) (lf 16175194343))) (node (node (lf 909820593553129611) (lf 927848736225869854) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737416605737) (lf 9371765731446508404766) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 104462731952136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 2097336) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 954846693886673028) (lf 109964249989192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 9371954888128416448552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 738671705165299724) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1153025969217847332) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 7084324422609508073488) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7600959383852160712768) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 140751447654412) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 1153019372953288752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 734173610343907344) (lf 1098992670905106512) (lf 11208302727)) (node (lf 59926403964941) (lf 8265006119719660945432) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300559) (lf 140752454975524) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 12617809956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671497359) (lf 1080971124227833896) (lf 10671497359) (lf 10671497359)) (node (lf 12953460905) (lf 8855364983772758523934) (lf 12953460905) (lf 12953460905)) (node (lf 581655) (lf 828753600028393480) (lf 581655) (lf 581655)) (node (lf 1693419988264583272) (lf 127557308317776) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715326495144419672198) (lf 116559172272212) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 172627486654490) (lf 864785694508711980) (lf 172627486654490) (lf 172627486654490)) (node (lf 12986944728738600517712) (lf 15972810764) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 8560081975002093977638) (lf 3408153) (lf 3408153))) (node (node (lf 1026915284316102818) (lf 7600923328666862616592) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 1008911877701107776) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 127552879132686) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178833) (lf 8560172052492199690288) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869320014209030) (lf 1144021517400522768) (lf 1153049061915164752) (lf 79791760605869320014209030)) (node (lf 846773498580123812) (lf 8855392002071987912728) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62127843434513) (lf 17181597880) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856721) (lf 97867943788586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26939175837705) (lf 900827140072210486) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 7600833269868454576168) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 9002812823478508863496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1720444884026638398) (lf 8781397866791225835556) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 972861642219094152) (lf 6198790635077291409424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 8855446056262632734764) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 936842186350477324) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 1153049059096592422) (lf 3162407) (lf 3162407))) (node (node (lf 127005875298439) (lf 8265096187314162008080) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 9371954905720602493000) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 936852086116188174) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440993) (lf 1153055656837546032) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 17181409464) (lf 1597579)) (node (lf 101716705222821) (lf 9371657641756916432920) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035209) (lf 9372026976508780085344) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177963) (lf 114359142055956) (lf 16175177963) (lf 16175177963))) (node (node (lf 7379454317793767399558) (lf 89620399194136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040419471) (lf 7822194193255813709854) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353737) (lf 828740405888663560) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 12617924658) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1080971125838446656) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8265042157312772997160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 1153052355618258952) (lf 761883) (lf 761883)) (node (lf 141304291655872) (lf 855785095276511268) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1302559) (lf 711647914015047696) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 8855364996966898057270) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 130854501072908) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 8560226092389193351210) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 140753461772398) (lf 11074084997)) (node (lf 1400875) (lf 8855211858086892765208) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 14161362986) (lf 15906513093) (lf 15906513093)) (node (lf 17114718443) (lf 1098979474081218580) (lf 17114718443) (lf 17114718443))) (node (node (lf 1206988890464952330) (lf 1080953531370700830) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 62125695672337) (lf 8265006123018195828766) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771093) (lf 129751499767816) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 15570796648) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 1008919579315667022) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719529) (lf 7084369473998944649260) (lf 106115288719529) (lf 106115288719529)) (node (lf 794717) (lf 11006148620) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 1153035864822644772) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 8855211853688846254096) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 900825486644019264) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 140753326931980) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 1098979475960266800) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 878301992559493136) (lf 1099005865044639848) (lf 13355835527)) (node (lf 59926403915789) (lf 7600959361861928157208) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 140752455024682) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 130852890460196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892706443) (lf 864785697394393132) (lf 13892706443) (lf 13892706443)) (node (lf 16174817457) (lf 8855392005370522796062) (lf 16174817457) (lf 16174817457)) (node (lf 1827033) (lf 8781397851398063046664) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 130857453863016) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573011789929414664) (lf 1080987066810892384) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 8265042159511796252716) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 792723697592205324) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522841) (lf 103366442401830) (lf 3522841) (lf 3522841))) (node (node (lf 10846928731713944436742) (lf 864770301345923088) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503794375) (lf 1144019866925072448) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 828752500919402510) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 8707800048277673082928) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110510650499207) (lf 774708756306296856) (lf 1153055658985029712) (lf 110510650499207)) (node (lf 1062952877965025444) (lf 1008889887468552216) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 62128917192721) (lf 134154580099188) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 127554758180906) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10035244958226898321416) (lf 1080963977066709046) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133602945163411) (lf 774711502937882664) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901717) (lf 140749837500424) (lf 8120901717) (lf 8120901717)) (node (lf 141304358985919) (lf 846770199440212004) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 972878684850651272) (lf 7379382255796850196496) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140200686117023) (lf 9372026947921477763116) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892515) (lf 101166881308684) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 846773498377797674) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 8855446040869469945872) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754491495030974873608) (lf 8265096221399022469198) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315742795) (lf 7674701296663068655630) (lf 7315742795) (lf 7315742795)) (node (lf 3539297) (lf 1062950679075455026) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p33851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bd4284849b22de158c57c84e50a2e12a48678a2101b2050457b854507b2136c3f3884510461a94852522d80da059284ec54906e64272915c6a70db148a635f90a8a44f1bd48db8558a44b12942b3522381ee3a6a910c5090bb21b6a90fc54b242546061b88187230148760c48376a437140c23c8554a4332be48e9c4ab23a5485e0368cbaa42b432c0cc521382a60e0484f521180da32c2907c0dd0049483626a8402a41712642b051fd8a8e1b141b786f4831f063c012509da3fa42728e5c7af0f6a21143fe87610ff6472c0d15209a35a04f43ff81a30ed71ee43b552078936158a902c31f0f3f20a43cf52038fee48064148758a3ff0e3c0c387af108a46028fec17f235d47ee0968024a3f345dc0d151b9a3720e3a8fbc38f23eb1ebc3da88450ffa1d843fd81a30a3e15628d4c369235246ca8bad175108547ce3d7838ca3e3153c1bf81ad0a721c2a8f6c14106da47b28f7c54f06fe427a8e2d1c50ec147b62838543030e473c0d151eb8dc21b7c2c651e9895e1b7c34e51e78ed246e41c851e58956131a8f1c3c70985478624584310885477e0a19196a3bb168431451db885a111a8ecc153213d475e25584c2a3ab1ff43fd51d38262131a8e8c11b0601473e85a8160a39b04f48cb40a18a9e0e1c31d870e813f027c00480a0a397133c2ac51c98c7e19042c651c7824a12e231ac2f9200918ce31986350b19470e2a391c2a38b21143f951818a8e46021bbc55106ee054c0d651c38ab21fcc42291818ec2210c8c051c180f6021c86550d982a243620c8c191019606aa8c2c501095246128dfd0a1237b0e3c8ddc7fb23731ff43da5187a30e1f728dbc7f3236b211442151b38a8e1b141b486f4a36304c40cb51af8a8e1b141b986f4a35b141c2ac51ab8dea46a64218845234f1ebc1c751a5830e15240a182f906da0d543d288390ec6068a8d1c12f025600928d0c3dd0851467e86186e8a33b20e441b519b8a0212a42a081252309463628084a90a7a46328ccd0c70971465e2a48363030e068a8c6c1252319465617c8312a3271f8c3fe883f0dd1464637490c321411f7e41487dea31f12a427d918d8972431c850518b8a8e1ba437a9189906e461e41c8846a30b12e40b091838fba20e43ab51818346136437a517f828e05e28bec6e90ab2430e8618836a2f71ff43b451798ff61ff44165177871e1d848bac8450f5d45ce0a586cf066d45c61b38ea8a2df152c88141cf8076073a8b6c511098945ae1e384c4a2d314340b2477780ea1ddc41887388b9b17342e584f6a2cf1b3c3854061837e173403050f78b02161487b5165905a458e3fe875ca28316bc8a051618b4617ca405c80b0edd457e059853aa2bb1604314515b874e0d72884c1c32211456602d84f6a2af02a412051558b82108a1e2c3b70789454e88b876c8f831fc43e05151a2521db28a7c5a90d6145362df858ca2970f840125149814e03021e1c3b7096a0f0a8a3c0a501da02e28a2c5a32245450e28884f6a283130435c406180c207e289fc695060544f63028628a27719a4314474390661d0a89cc845104544de2d686288b370edc2cd84b5078942560de9094a26b10f429d475f82ca1cde39b875ea26714d422241db837a169c0ed51318b5a44be0de81daa25b017c27b512b80c213da407c6010e4f06e4393480b90661e323c0c5b103af06f40eb4727814e187440587270f020902398c731101d44a641887768ef706f402385b303b51cae395877a88bf0eec02f845f0b8e0fa2303c6070c1214ea893c77710621e2a892c1550675448e34a86b0a2431de43c1c8330f05447e33e862883bb06f40ee511da22e1d0288dc3b9008e16cc1ea41e1836e078288cc1bd0b4e075a88bc8310f0144561dc8025086a11123a3c7f10e8d444e28884c6a2231d143dfc8210f7d443e0538257018107560de81d4a21b06f402385b303b11dc64108770a217184405a8248a213046c883c695060d44163a080c0a207143c2b15101837201440f150ff908a1d8287ec5a50be143ee29b8442a1f3070c87bc18b060d43d635689faa1e7013c2dc81e2a1e32bfc2ee8b62a1df070c865802502360652876c23b0466169c2f850eb8be2088c2d0827ca1d3063405a853aa1cf168c35750e58726438e41388290f65435e175810e8e6b435c5468acf0bb62b32399c82b105a1ccc39a87cb0eba100c26b8162a1c320ac86fc81d0f9543762a585150942158a86dca131436176450e50d981a2433a86bd0d7152e176454a50d78bba177c57545fb8d0217e62fd856f0bf143562a584ab0a1e13da869c20503fa333a868c54b090e10c423150cf831206aa20bc417081213da856d0ad036610ae0c88024884b10ac2708424a19b06f42d981dca197062c0c68024a19314640be50c78fea431641c87dca18720e43fa50c1886e11a285fcd3f043e351211cc1bd037e08e2269c4d909a61bd285ec54d07ba10c42428462a177152c2498560a1731a6c18350b782ca42d63b088450ea942ce2a48187034a42c637a817f8ed21ff4426417582fe13940ba50af81660922856c14d031e06ca855c5a30be142a617c831ea14f025421350a58a1a1b62851c6510c9a416a850c54309f614f42ac509f831206b284ec1430345426e2a1847f0a0e157284cc5070aa9425e2c28571212b010c0ee509382360c12848c1b5039d) (ReplayFast.packedGroup 6 0x40dc35390410dba168c41385f3105215e42de87f70c5240fc2aa864d20794aae5ab84c716aa176c81b8b510d4a41042d186af254715ec2f951c78a7e1af494e4c778fba471a63ac4c718ea31dc29f85070a8615643fa87fb0fee20e43fe88290fba20b43ac927716a21a9c36c86dd09b205840b28121041a13148868f28a4ef1a9425b86d90dba0efc26c85d102ca019403592a30849130e8fe86f5167e054c93b4401898e28d45ab8b53169a177c261840116a14aa609a819489872d345ab8a35098e130c85052a78a9a0f7427b52a5861e3c7294bc7a50ec506462a88190a507152c2498562a417131c5a68b55146a01c42a59207136e0bd404f82c5196146b63f1883e8ebb152c905475b8a8646b4261c7fb0fee1ff4414882d0eb24a0a200c4ab00e2143494b84d909aa05943ad875d103a1ff43e5882d08021b741df869f0985034606580d100494a8e25189b6a507143403885df25054a862a18558a53f13cc214529d8a0a20da94dc6bf0db14a6619a86e8a44f04f49135297895614342ef92970db6135c415882d103a1ff43e5875d080205741df812109894a5e28680710bbe05948b286da906f20dc3745295904a1b52949c549027a068a948d20102c94a3e09091e48ec3133c3b047c990521f22946d20302b94a2e92f8164a5131d6441487b3071d4a1e31582aaa50b133457f5283a4ea0592926c54724994a0606b8110a4ff1b6c4118769908a151c3b451c3a386133c26690b0a44b152c912527d8a0a0dc48e1527b8d7e1b6a93cc55124f1459e2a8838522cd49e61c381aca4ef15441af80d70361492e2a4924a8ec315241c987af0f6621144148761104e068c93ac4d90db549ce2ed85df16c149c61ec8402a4df1994936c82710522062935c47908e62d3485e8b4ea4670dac35e8549027a143491987688e5b001c3f8872ca41315249045269827a0582933c06b02c949960ba817702960d223f1c7fd0fc5337e263809f24c633d2668cd1719a2080466f47cf908a1f3a931c06b00de28da0b3c9b900e225e20aec167099e0572930c16124bf48043d951e38956478a92ec4ab22d5496e2ef850900de0f642388402a4b31ffc91fc7b70729206e40e881aa46721143d788230eaa0e4c36d820f02c9489e35e9180a3f315248fc48378db20cd619a8836a35746743d8518186e242c62a390b09603143491f4aff8a8e46aa57ec5d908052bee218853a950f0a941a8833a919718ec39248438a8614fc913476990861bd2263c8cb15fe131c57d854b0d4e48cc3b48b010e2e1b3c38585651dd61b7c28786b28ed348cc263925915fe1a9c465921d150e061c2a48afb0d7a0dc48c086f51d9e21144268719074e208c41a87fd15fa3a3437387690cb2068c26786d4a4b32bec263925916021c5c7635259a466131c465921d150e0dc475c52458a82491292bd1650db10cd641c882486670ccc27a8334a48b1af425484ff0d4a491292ac13d23092bee57f8afb24a7150c282853f0ab249463fa924f907220dc924c6a70dd1483690686d4a16342c40d14af382622bca919c4c706ea232a57cc5f91d7d2bce0a5851302f1288625486a50971131e5798af9150e131c5109177827a0d8c8bb9196a4331a948cd44c795f22a1c2638af315fe145c1b1838f0f5e1ecc42288290ec2209c8cb84cf09b2486436c4af9898e152c90988ca898f2bcc57f8afb0a86141429f85590fe621143b08843098e288457c91cd150d2be6465815315f1131e57f85050a8614fc2ac87f5107220dc3f988451086232c0a58af9150e131c374851324652be62a89249213d131e0c38af306c62bfc2828543071e1ecc8fa91cb1052136429e882715f21b6425581310d3e131a926c6bd06ca46aa925d1e7034545d68ba8390a493232c57f835f070a2c0435e86f4a48f0244864524589721f743f188390ffa2094423883f0daa1bcc32586e4a487432c0ca513fa18a2092578c08700f600924d1c6bd2315232e57f88cb15e21afc4d186a705f245f457d913f150e050c920c36d030e1e7289fd235069a3ad489f8e9ca2fb150c282853f22f9444e2559112a47f05848b290a4a47b1a9436c479d863e0d543ce87a590721e923cdc8450f3548ee3ee88392473209436c52379046211442191fca46b06242a881470a2e427c2b2839b033118fe31f91dea33312a429e90a10d524662918c6d9227344e43cd51c1a38205d28fbd1b510451f9e42287e709b5477e36486cd0b1945c62a791ef06fe13d43854c4586ce45dc8ef4af78d3e1b6257ac54b093e14542b049a395e22bcc57b8a8723ee0d3c8b88eb7188a268c389838893472bfc57e89a321ba2bd42fc85d91d5d31165788aff15e631148fbd1f715f6152c28b8af115e62bdc5438563093248c457f86bf246a1b642848af509420d244d15235904621143b091dea3ef2bc45798af7150e0d9c0a1854915fe14148fb52338d4a2be28dcc53d0d52463a57bcaf115e648cc1a78eb723722bdc4d1871323522c024d1c9a315e62bf417a82c71d1146e65788aff15e648cc622c34f188a28842868afb0a7e15643fd836123711ede3dc87b6a46715440a3909f2466145c2b2856309320e1c38e523395fe2bec28285430aa2051c84f835f15e614fc8de8558a4632bfc90cc69f0d4a4862917c84b0fa720743e94af78aa22bfc57886bf21ba)) (q (ReplayFast.packedGroup 6 0x4140c78b530a0e1d6c91347eb87b22bf23acca3516a62d5c91387f3236a150c3f584d9027a49ac3ac8a9a8fd704843f58ed79536387e0c4819491c3053401247eb946a2d4c01b8b57244e1fcc3e790ff0fd6100246ec6bd0de9063e09c813d153606440c781aa901718ac22947eb892e122c5a68b4f07b2211406282d902151e3e283855c8d73139486746b3a27e12da2ebc3bf255d0b36218846082231ae42b986b2806f044401b8a3522de2d445ab815b8a021a942a084b9230a431426c9238822300dc8b791f480cf0db4858403796a600dc0888a9b16ae237c4718ead1c3e1fac0ad8b50806f019c5ab840101d207ec7568cbb0462089411580931dae39647488b4d0bae00dc2ec909110160b32033cb5300ce044454d92d516a2237c4718ead02b6387a394c525089d056e86c8135025a00941a581530321044651a8507027a4b040b0406780ca10040338a9b1db61c94178928080cf4b545a8802b146a056c090806516a6141c074840103f6238446e853f0aae3b6c3f9872521fe192417892c71d2204445a682cd018a019c3c781a10306061439452d596a62d5c8ab87eb8a7a28d428387eaa5a714f43f5c6a50aae431c25c472d8e5a1faa968c6cf0e154b3e8c1815ea59b18ac965c1e705614b260f3833aa24b07b489252bfa57e1b52963c51124b94b160f3823a8c1b183412452c38d4a429294ed29d02c9433602390cca58328d45ab850d253b480494e52bf89aa0fea94ec7f70ab949f687f87f30ab9489e286855ca3eb455c5a851cb8862118a8c8c6150889463e0f38332a2d710ec29d515b886a00923b9c7290e891d1e3b987470185455e0928a34a22b00f402084c4a1e70554875c05909ed434e0a78024a167011488a50ada1d617e2422c54522d520e629f929c906714fc8c848318a8647d2414c54323951cce2858732904f15448564821830e489a40ec18724f9204e29e918e901f095c407481186e242ca0e7c59f039d20360db91569013165c1e2480384e6456a3fec20321a51ee610390f2834b15240d241df836e077a2aec5430ab9078e0db81e2848306e412043c1876e0f0225dc4a90975113e2a2844e897312a425c44b7895212da2adc5430ab51bd62a386f4835315240d441a18a9206820d3c549034d1bde2a386f68de7151c37944558a8a1152229c54508a511362a2844c88a3151422847ab8f721eaa3ccc7b90f31149e3fe85268e5f1ff439747518ffa1d423e6c7fd0f991ca641087288ea720843a9473b90421cea3dec8330f791dbe419876e900320cc406474f903a1d3a26dc82909b51fc641488268f2b20a43ca479390721e4a3c4c8390f111fa642287e88f4721143d147ad8f5a204a3f7c7ad10111f0e3d687c28e7b1fc439e456d906215b23f6c83110211d2e418874a8adb20042b647eb900615b2293c7ef0a4d1fa63f6852689b71fa426d472f8fd6136a003c72f000d1ca63948006a57b1af48c0c18723014aee2dc81e5836e079290dc54324354ae62d186b0a56f050c0d1c5490345481e28385578a86155a8f4c01b060d478e28891e2a3a306248b6c14703591be62a386f8a14b1afc852510b8a96481a883c1c323a1440e255916c8b3700e42cd50d98aa24362867c551219d43060e19106a177153486050b9838642e21eac3b907a91a76257869ca15f070485741d9837a07620fcc1bf03f1159e2a585668acb152c2b245638a96158a264c4ab0991131625584c488c7153423145698a9615a21f4c3bb07d109260e0824888cb153423244618a9a1182233c54d08cd11a62a684688e23153c38847098a9e1c22386c54f0e190c1e0e18306860b070c182430183860c02181c1c30605424e0e19092836315440d841ab8aa206aa0d6c55103591c2e2a7870a8e1f153c38750998d9247a266fc1c1221531de28a90ba8f9700948d1814502ed158684c8b548803100451a84c716ae158466f89b700d6482c04f8cc519be26dc9058b4d0bbe14342a5871316b21af436d8825105620e440e87cb24b62d3c247910316a212a42a086a518ed482e2a58515093e158a66fc50d0a9643742528b4d2206177c5a884a90d4a150436e8825107231da2b0cb570a9628d42638b550bb6482c95a89b705ea01ac1628cdf19ea3fb428a841f0ac14ad62a5849b0acd482e5ab84c716aa176c51a920b136e0bd403582c52506027c2fc8cf0a507145494152b38d4e1b72958c0db21a14abe87d8194a41728d426390dd169a01c42fc8b5716aa176c65e920b09c2157c76b846f169e43448f080d500820272905d0dd24154ab60208442a557062493bc153070206ce2a881b2a4271544909509f8aa2427a935c13d02822a6c2aa8b3ea3b304840ca516b83421494227509988e649ac06d8b4e98eb005409b47fb82821f76283854302ca480c84c475f886211123adc75f0ffd1d662618b58835f15440d7440186a210022acd1f70db115562a7838523b110062638a3516ae2d4c2008555169a14fc3ad4555898e28d45ab8b530a222d442aa87dd255515562888b5116ae2d4c51a84c70fba1c92200c4c7146a2d5c5a984010aaa1c9429f87dd16a21a9c25585070a8615643fd87f70ffa20a441687590db213640b0812122d51f76254853f0a0e42843fa87fb0fee20e43fe88290fba20b43ac92768aab131c5ab85070a8614fc63a8b550bb6) (ReplayFast.packedGroup 6 0x1b14902539582824e4e35f91fd06de0be4902d20510914e465428a4d06de0be49c7d00d072e40223c1c7830f194e3635f855923f94e2e6918c9d01ee372a881c47f0ab520c61b3814310620e3a398c0950686052c86443cd879a04d4881461d8e6218729c4c7690fe54e1e07290bca70b05043569184a59b03149665383801602629c0d19d0dd14b1616b92c4800f1f0c003537f815e009289bc60b226d4df63679370a6f718ec3865379891211929bbc3bd0a754dd629f86bd25421fdc9b9c7f124554dc631d870ea6df01bc080536d877e110a9b5c53d0aad18e631c8460a6d3471485053678d5a1ba29b2c4f503654b7635e92dca35f21248d751c3830e0dc48e153638d7a1b629b0c2d70bdb079c11a45e98bd217b42c6535f83d208ca9aec6a716e51f7603587dca64b1914158530580d64d0441692f1a2c605928abc2a5067544fe06381a0946b061c51a4ed784123f025abc6bf02824b723fdc13d0fb91dd603587fa8eb31f0c3ba4037806e4c143ac4b5187d213da033c14300cd2d3606391b6967f44fc36a4759967e2d443ac854125062d3427e8b55a5e21f7c3568b4f90761ba259fcb510eb24a0c5a680370a2e158c2438b4f07b2151424c8b5509fa11ac25486ad1dae00dc3ac851716ae17649ae8b3f029605dc0bc806522ae4c929aec14325671afc397d2b30e5e20b29adc143235e4d6636284db10914c4e98981a08f570d543d58840a6af10d422353558ed620ba3acc0370eb24c160989304a6a7475495053518d261ac29a7c3d109894976289813124b94d363f886d8a6970f3c2625349829605f29a3c3dd08c14d160409343829205da9a0c5db0db94cfe8ea855aa67b02440ba533b893a111299cc4e309ea05da99bc4f502f14cd629b8444a66716bc1ea4b53818e06923accb530eb24c1206ac0d500494cb6218812f23c2111431183d48eb304845a8853d09f64cb43ac84b8a6634784218932f87aa16ac222532d8d5a2d42995c0dd01c20092994c5df24f5431e2448431218d4c9e3f886dca64b00dc36e86d90bbe1afc2638343167d4c8e043807b24854c860478174a63f051c0c890d923454c7622980f10cc542ae3e487f121554c6e2188468a633051c867531789ea05f298ac7d30ff14c4e26b844ea6230db40c392b6a61f05243e5530d8c5a114c22884d70a4a0682985c62d0de61354229530986da48a2978c12125e14c0e02b8234a6030efc34f91d6a5ef13c423452d7870a06b28abd0e108052d660638810953748ec25c4a3586e24a4a4dbd1ad0dc900de51a8a9b08d600dc280850716a245bc5a94037a2ae2d542358037136e4bdc5a9916f2416158c2b38b51169a2d5c27087130a8211c43528b59169e1af421884610c5619a43798441108e0efc96b52f788d600dc4db847b08ea2d345a783dd086218f4230515788d600dc4db847f08fa2d4c8ab8b4c953728d454d850d16ad2a6e54d8b5126024bdc9818b53260f12648b75303946a14fc5ab86a726054c0651a8b5525ee4c0429f8b5325064c1a980d2f716aa28d49809307969a4c140908b570bb21ccc959528fa4024a3a982c35d03394c06941930125ee28d45a98b572607155c3fb87f10db213643ee52f7a5ee2d4c29f8a35006e26dc0368b4d26022a6c5a8851116a6155c3fb87f124022d5c973812124b94c063538b56a59f13d40d651578a2a158a54dca3522ae2d5c352926b167e484c5ab86a522ae150451a8a9b027a049496752ff87b2031c97e928ea59f4b3c25c52fd8f92100a97dc09902a2014c86752f9824a4b3c97a45ff8bfe1cb28abd15716a64bde51a8037136e01b49418b4ca5eb150409292f0a47348e41fe52f38a6a111a978c6ad09714bbe36783850e212bde57b91e480cf061c03352ed80a60262971c6bd25c5211609e80c710894bae3e98766a5d304948c2520d8a0e4832973c16125cb136436c5157a2ae4b4c5ab52e38c5a1bca8c1d18302b94b86219858ca5bf1b3c1c1870aa5bb1aa40928b00a5b7143c2b448018bfa16442f1861d1002201296cc6bd0de54b5e86284b6a5ab47d48b2927aa58300f404c50d38d9e43cc86952b18c8a1192947c7650fa221128add15b0a7549ae8fa9165214948e626b8164a44f1a7c947520d824a4b4a8fdc435088547d60a0816490871af442151b787b2113a869d115013142ae3528afd8bb24832471c6a5022241fa46fc5a90c5115861df84b68803055486940378ac200dc235840122de442c2b38b5109f22d5c47182f10e262d642a086a511be1af43ed90c50fbe46d4412883b0de61b54372862b0ba2185434448e3a21613849418b4d16aa11bc9588b4e91bf1a942a084b90baf12dc09085d68ac310042b08b53006e11ac46f88e321562d342368b4f05e2044c03e808915f9431e31e8464a15710042b08b5716a600dc2358a35012617bc21283bf078e2d44283853d0d4a428486384b68ac32d4c2b0803695fb10c48f090cb088a043c0ca8623019e47ec1ea480ba36e4a823acd0c50fea4a820c7c79b245100de01b849b031d150e2d190ab098715ec358418f946a2d4c5ab92270fe61f3c8da818f0272135c26c8141027a2cfc54d84c316b20e1436781b1035a031406c8539169e202c38844c38a86130a0c7ca3516ae2d4c28392270fee48040b08b57006e100451a88df11c61d64032807d0112))) (q (q (ReplayFast.packedGroup 6 0x3a7c1d28ea48f2f02ac19f8ba7234a2b82376d29706a905363568812815747b429e84fb0f2e0d1419f86ad022202ac09292f50fca1f7c3cc883b232a390c18b86ed07460d6c718825b169102ae3568a4d015605341cb839f20cd05360c48a4d05f206b40d7900d09ea05341b78301150a4fdc804921901ae0e94520898901420afc54051ed824e0d1419f91ed175a29fc3d08c12a7371d641e053738946044a806d09f201a0534180521986b64e72377c6d9066a1bba8f6c127068a0cfc8f68a7514921aa490c86c1143148669b98111276947b60938797067e48649cd8add23da044435393b59d463b1418083972767053484f539b8d524e6a9cec189032d4e6e09281111c454866093833f027a48649c7c6c1174538be12c825f1c5d4dce17c8a48a613178c03a873d100d2c0634f8b008d8342c43609310a4ab14d438643ed87da12da920c141276923860a888e0a477035c0d7522989fe142453051f18e2e159427184e523e146163529184a33318ec3434aaf8d4a3baa2ffc0e5035d049e5578127200a17fa8c2d23b096d42c60a19308a00b1afc450c4ff0a824eaa3d0c125276517fe55781270f2e0cfc2ff811105f21e8435390048f430e9495a45ff824e2abc3cb938f068a0cfc2ff82f91142159427187a115c604443539005072e1c2c36f830327e940160cb90091f67062c1804ba98bb23eca3d0c3450f2e4e3c2ff8a1713322abc09388a118ee2b2403681410a1a48a43d0916323e9228650b850d0d7e1c5c9e28ae2913b0be41b690048d8345ec3d045ff955e050c09386bf05f24902093caaf0f2e4e3c1a2833f024e29e457085ff18ee15945f784f90d8227ec988806d0eca48048fa46c1824e0d1419f92b50bff1c5c9cd4127868a1e5c0938aae86230df4387412782221ab49c792550155048e0c58196815712a49ee88a1113a287417c818706da15242a086ad06aa1e9c3d487a30f2a1e7c8bd8527106a4654188831b063e06a4376812702461b0436380ab00a216642ff4aaf867e2abc5d38345149a04943cb938f23092abe3cb938f067e466455790b1073e0e9438b8ba902220dc43539046a1630cfc1a28797271e46649b993b706be0df4557818717524efc5238aaf027a42c29b9c56509c64e3c557839702221a9c9b98ba9032a14e4385538f8312065c1d2939ca6e70dc483551998f2e04448cc5255824a388a8ccc6a9033a362e1d28eea8f2f4dcc6c58797068a0cfc9ed938f27f64664507854127424bd28ccc33f068a1e5c9c793fb27b604848cc8a4927c2150492a53fba4a62e8a9c7c3450f2e4f6c6c58111067e441c09086bf27fa4fc49fd91ed0d4e4e3a9fec6bf27b64fc456e93fb8a7e4eaa9fac6a727e94e3e1b6938ea6e74dcc38b87970d4e4fe60888eeaa7ef0be480483a31f694fd617c9014a7e70df41d751cf8286473c95b5193a32612e29f8c6bf27594e46124829f0dc21c428b8cd8504a63e0a7d8c7710e89362e1a2937306fe06248f7814d026e010c9c88045007a004400784e50f2e04449f1833f220e04849f283a522e2159437082491f624fc429f854116de47b46c553f18d4e1bb441d8795062641ac1a98faca3db0be45d14fb1874a45c429a8615088d1e5e1a2833f0f2e29349d88ba68f2f0be49b98111067e441c1a281211f624f743cb8a7915c2061c1b691ed06aa304c3d38717240229e42b284f902c11e5e2a086ad232a40243cb83970fc6403425c836d0a0228727d8c1891f624e461ad81989f6304841a28fb114824ecc5b94fb1868a4dcc8f7814d026e010c022803d0022003c19f91071b170b5c9c88d8b1f62096478b539183120dfc0d782d723de13d41d291710e1e14d432082a523d608dc2d08446a6e70d1419f937327214ea62f784a308494dce9b98121068a0cfc9d486bd275a4fc42868a470f231a9c3c853f182424ea435e93ad0d4e1b643c88823236a1bd41af8371155e06249f281ad074a13942b253ab8d4e20da9b9c33f068a04849ed93a926e6471e35391c6a6e71af49d591fd26e621229d5d3e127562e8a9e2c36f27894fae9f593f327e23dfa9f9c24d04b235d29f8c2531b014fae78493eb1dfd4fbe126825b1f2d4fb612a8fc8a7d7093c6b14d7b849a09646bd4c75801231d29f4c04327cf16c40ee53e5831206629f1c00b003604da9f0c6a917454f6e28293daa7bf04f48e79292a7bb050c0a08a1ca7b713fc2868a74881b107420684f6a7b317042df84f6a7ab4f5423153d794f2141c60953d5854e11829e9c48508854f46833900b06163cd29ccd3991d894e269c48556a79f14f454d53cd828205829e5c11b026d46165269185174d4f2675c839f1d8d4f1e35e93aca78b2b8c9e1c6a72783156437a53bf8d7a1afc5d453bda3aa155a9ddc6d9277345e42ab50938d32424a9dbc2d7075d4e160368cc2a30b15043569385230a4ed609e8ab4a76715049c25399a7323a7a247c48f0acd4e661858e56a723441c088939914f21ab49c85399a7324ec628093af8a821ab48c992f4a75b13fc35293ab8a822a6a3c8d19523fa46d43c853a9a74a29ec5d493a78d4e42948ca8799105d4e9627f86a50a824e8e25c93a18fbe20ec924539f8932159a914c36f24514e762b2839709ca06b291bd23721494e6e9cc8a78a40b47f4362836f24094e665d38c1b272f47f41b7814105f2) (ReplayFast.packedGroup 6 0x140497c52678a1a499a935c50d24d553462869340a5ab143496a54cf8d5a20caa29c24f28a54fb612693eca7af4f6c9eb54938a1a49ea8fac50d23e9506e2d79492a5eb00fca0d52298a1a48a296bc15325ad073e28092f4836b06d40e74809806a2022922c5472489533628784c4a9970d9446e544d8682052ca2654c98c5a1bdaa63d1e70349531640d8664a28712ac8a148378d7a20daa61c05908160fa2a58c3b90b0e15d4a58523b831248eaa28c18928a1530616e8112a97f0b9c13f48a7877250ec2c385750d6e52f41ad88a6a97b160c2ba94a1297218a2a5dc615294152e61dc83bd093a110aa5bd3bd107d312e3569192914f52dc16e80110aea07748978c4b068a023c1d983ab02260df433d8159289e229aa5bc58700460c1c9cc4c4b802215d4173835b04f609fc8978345011e312c1d554b58be2336c8414ef78a1e475a68bc3b9077615f42ba85150942108421180930be5334668b8cd1040e083477b54b38772161c2ba851329631ac48eb54af8936110aa56c6e30a7552ae27e850912b526de35289b69e1b4944a2048a78772160c2ba83bd0c52110c235835b033a048430a82e7092e3c344b488a7127250ec281895d0d5a26da786c1990a5a06742c3857d0e360ecc1d78f0d06be228c44b853f0a0a1af49c454a187720ef4223549ba0e63f743279074a86b125c2214f7584420762786c17129413bd645185d91119345e68b8f7503fe3d0a66dd43512c1331e251949a8ffb331c78687fd1dea082466d54a987720eec28c8426a86f50dc7c941a386e21bd426c81a2a94f0714a1554a5a9463e3412d8f7ca947093412a8fbca94312b41dd834102d21b4c27b50a78a320ee41dd85ef214d527e2a784ad07765256367949496a70dc45a9543b8a2650eaa4ec1890a75526e1dc83bb0122146421154999afe36441288d72a92f0ef41dd86389eaf128c04b4f0d998e33c478681ff1ead52560a584f69c330be474f4e139c320c2c70949b78a8226dc25c549389820f52a48c2bf0c361982969c50525a52bde1b68af6a4fb141493e548f96321a94589548d86da274aa45c3d508851ee60db87b8a913317c1298c3898970a6c085478598c20974637473b8e761e1210ec21d1895515e1279456a90f153c2a586850e4152162a7854b0cfa1c82a41c2a90b92191aa40c5c303f151fe02b8053055931662a7855128fe31641b78c5b86da2b1262cd47f0a9e15445548371171d31366308c5b03fa3142407c597101d312e2e18c2980ae07e2613c6010481207629e881c984b309462c8c2903fe3132612cc2703fa080c6124c27984e082462546c5807a026a033c6c500cd51fe1b2854f0aa20d841b18ab6a8fb3ec405c547b86e22c6aa3cc36515311e0e3008782a8ef013ca3454758c02514aa39c76f0f1a0b22a38c04f03c951be3018240a8db0144a34546b80a2078aa34c5bb03c5519e310858ca8cb017419d54638b72078a9b5c4fb26d5518602980e6a2a7454c120545f8a2e159218ecf27206a082c7df431b863a136418d545d806a0f0488880baa8b700b48485457814e515aa2cc0332121515e301878385921e0c120545580a216e4164912703c51cfe3e1873ea8a7029c120545186f648eaa27c517221549f6063847524fa0692a26c51702f1512e16e83aaa89314142818bf8a88f0f5c3158468a88b106c2d2804107a9510e281846d0aad046608c80ad00495106281855ca62b11cc31694410de6133426a8557262a1132a20c84b109a1f4c8ea844d0996155aa1fc131032950f66c08f0904be3f22772c5db0bb22c7a74bcee51d2e196476f51f78d7a47daa1dc1310989335640d87f899930fac2f84cc79992082c102820f198d3326664820d04023352776d43b1f9d33267768cc8a8773cd412c8da0a4e732f473781ff1cb543c6263927321e22df2a1cc03d013950bea178f34a86f3cb41298d98a85750dca158d7504aa358aa15c257285550de6ce8f3104a63e5aa1ac9650bb224c2a19c0170032477aa18c4870ad150be6d082531f3550b62ec9060a857097c77f542981560d32a13c24f1b113d267818f4904a23c42a12cd671e92097478854238616392aa10cf131ad209747a5541fa15e14ea9dcd3b90db5507616b83b09ddb081c776541b84420752a0cc2f9175938d68008e35061e3c52a0bc5ad03ad50562878564a827138c05054118e1a1c3c36691eaa81f1394a06c37b213d502e0df81bd046d502602184c8a80f010c02384c4a44f1fc49009226a80b14340b052278a1a42949138160a8071a548a7540186061a6c34c870aa41f4ecc70f909f031206bc09a8151241d473e35885af09892bde35f850d2622061c3b291cf0fe2048457b50978b5a18a42c09097087e1ac426451f78db247dc37953ff88ce1194279853703654ff665883f71d1d4fee09a819ca7ef01f49fac0d3021503469d980d108574ecc0d881af02a210aa9f0d1df0e1d4f1606680d300494efe0c6818b276f022403e8024a76b125c08953a9a3d618fe385863f0e194da628392a0a56f3f9407b8db6a52f0364087521989ca13cc21351eda6d24ada557c111155d40362c086b49c3b024c9d441279d3e38741848e5681570d1409380ab27b647b4721c6a70fcb14fc8cf92a08f2f1afc9d540ab81560cfc5d3879705f21f941af839727911f969d983010f33)) (q (ReplayFast.packedGroup 6 0x48fc4175621824a056ab0fc713273d58763679572ac3704f48cd5619893645ba927c6a7071e1ecc3f892e5249e147c8fc52e5899e4b92b0bc45909ed585632295e6a69b133c9a646dd8bb214243f886dd09aa4882b09c5f91dc255dc5f685df165d20c62828830ac231b045c1560f8a12176493f55778bb255dab06c5db161d582e31d8645180937be6c38cf501d637ba3b0c2c30ec14afe28492be82f7052c1a1817aac131afc37742b7856e26bab03c389201e391c1848f36ac0b061c1b19605099e47e2b02c363030e0e3c8fc934d0f652d6635e8b58ac071cac3a2560183ce08daaffc2cf07064b2aafec18706c6531aaefc6cf0706577a95fc4b70fc2431486f8825257d57ee2ed86d6abf3439436c55f7858e0e52afac34b1d4d4d3626c934cabe70efc1fd55f1a35a1b9a408c6bd102157be2ec9492abdb143c8f2514b8776452aaf5d19d0dcd57a635289ac80ef145403b5301845a0d4236ec7f10f921b7498083faabcf1b3c1c18710abcb1b3c1c19370abc71434af0c6bd06d64f02aefc71326e15776389848eabb7079c16d94f8abb310043679588abaf193c22655d58a1a01b42ec816522ca1b5aae9c34b2ba31b3c1c1870eab9f093479a55cda82a45bc252871cab971c4c91255c98b4217c23b0c5db0ec11dde3dc804f0eed571e35286e8ab8b1c2c4658710ab870f9c2e7431f8d7e14343d787b30f361fc4900831f214a0c340b055c1831a14ea936c6d724da197aadfc36306e22f62adec5772b77162435845b18b624d42adcc01503da0554860833cab6f01c40b244c38ade130aadac5df1d5d56ce20095888f571eac37455b18aea161c35855af8afa161c36994f0a95b161c2c183bd295956b62bb857f0be156ae2ba857d0be156a69ec85f0ab4f15dc2bf85f29e3f071c78f55a58aee15fc0df81bd0be208d254dc4ff15354b260a592c90256079cad1c33b06661b2c18352c982964cdc96455a1819a00929b9c09126e5567e514806f130549fe35e837124fd56762b885790be5566e021912eab330f94012441f883e17e2acbc04301a956561be871aab2715c42b986e2ab23046c18352578a1a495cac5558f86e23aa2ac6d03b1f7e196481a558b8a1a04f40b1558987c2450aac3ccdf0a7556167729088ab07182c1245581837a070413b557f867e08f2abec37106da2ebaabdd0a526ab4d5498855798bb241daabbc5db16395316a62883caaeb0ecc1d583790e3555ce0f8833caae3044475a4a2189fe2882ab7c0ab2ad555b610982aaa64f14242ec9326aad70b5c1d55569a7ee0092ab3c5a3098617caab2c043026d558e4108a76866f138c2728336aa631394271833929e654c2ab0c6930dc5557e0f48236aabb15c42c086b0aab7031c22755598d261b8c2b89350a91b0dc4a46555780a6025aaaac71725a30de496855538d4e3ad2a8ec6bf2a39053e0f383330676053c18350399f7a40c43299038a27f04f489f55518d9e1c3a81fcfc1207e194c81b554f89be14eaaa6c5a90b561322a74c54929d1552e27f850917d5552638a9040aa8f13fc9e1554587c210a2aa1c1d527a1550602980cd2a0d0dce1b993c281ab16b40ee40cf819e0352a9fc0db021d54f62d8912ea7871af49e1553b87463adaa9cd16324d154de2d486aeaa6b0f9423455338d4e495c0b251cfa39e4792a98c1ed004954be41786d8aa5b02bc158552b81c60092981d303047954a61ad819caa4f0d6ca5f55178d4e545c37455258d4e1b5a981d3030131548e1b888dcaa430dd41d552c580ca4b129bec3790e2a4df29f9c71527e5547e35392e6aa3b1af45d952e78a0a4a843fb87f124024b9aa8dc7f125354c3e09590b9261d54662d886b0aa2f20d41b89515a36a2372a89c6bf24554c960f382d72649544634f91d38a26474a962c33f25894ef623593bca40749a49019368aa1f44540bb526f866a1b5a8c0c13d2301493e1c7924f0f6146861c691ab0dcd123628a848d23411d860c383630ec2492a36dd26f0db554361b591a7236a5412a85c2bd0729492e0c3836324955426183833caa0f04b409a80248ed31af41b583930ed21ebaa82c36b11b9540e1b29501a2ea532aa7fc50d0db553f60e09242a9f7179c2f591eaa9f318ec1c182b0a9ef158c2708466a08b06340cc5007a08a3e5c1a99006a9e30eec25684f6a81715dc2bf85f128151ace27f86b2a61f0a3414487109f5313949874f8381a607c4a784f499e923e0c12d824d1f513e0e7f882551f0553d62b885790bed4cde271933680c705240314d3d8a72065269cc533219613dc2bf83e8886f063421b80b69a6f34f469b825b1a7153ce0e181bf067119c6170810f0ce20abaa78c3e100c5534e1b194d2a9df14640bb8179012a0d22a76c18b03860c142c390caa47b13fc91e54eb8a3250ec098841502ed01e642387a506a901de2b28563093e1c72000c077000201e236bc6d7099a1b725c9c6c117251ace35986dca9d3061c3f452318d7e48c485854e78296023c1a1817c936f13fc4db54e587061b3c0a583432591538e0a4808302ed40362b8900ca9c31b3c3648304906f1a9c41b54df836253762728562a35b46b425b54db89c2158aa6cc2bd0719535e2bf81bf0382161432382aaa9ab176c2ec8a24a9a70d841b28ab6a7ef0b649fb5455840a51528cdc6ad23354e460579390a5f3) (q (ReplayFast.packedGroup 6 0x22c222844321960f2484bc5850c512466353850d1232186c85b86e7024a20ec9938bea980b176436b47d185e61f42497d3af18211f4629b849d2676044c08784430c2a014c02086e7219620fc4a587e3039d149e17e80890a4e04843e88c05125e0b9c176909723c6125c1e3955d11be112284bc6a71dca1b5c412882d233a458cac586e70c36131c0388b5e925f022417e8527180a1f4409086a7212e0d6c0cc85372d0e4494032958b0e6e20bc36b8cdb0bb23b9449793bea24b022417e8527180a425c1ad81990a6e5a1c3e881350d4e04f408590ed224a502c06990cb0d8223f2892cee50bf20d3480d50ed822611ac08580c506b6066429c8537030255d419f8ee50dae208c87f81a906be0ebc38d86cf0e2218ac9368615297e1dec2235097824242dca5e9096a16f1a9c286861b0dce20fc41d91630f2a1fc4ac583170dae42949a08065038a17442ec93b5172a55fc58f509782421a9c28686c1122a2d1c5bd909700ca562c39b882f0dae4d042ec84c701262d7a84bc6cf06f2239c09a93b50216246429a8537086a1c2c0cc950708020e94a324c0585ba1f443608bab0a1a245460f86cf0a9e257c4b0812d026a048425586a7180a0d6c82292152aea56cc19f8bf3166617e42ef807120be341c25f90f2980b143448a8c1f0d822eac3538b77180a0194ac587570f26467418b86e704b6097c0e38d7f067e2cca602c6cf06f2257c4b093b50216301419f91252b41333e30a949904ae09747be4c0597e62ddc59985f903aa177c0e38071199d1f4609086a7093a52e41798113021e019406280532b16495c3aa87570e6e135435e87cf233a20bc36b85d124921b9c28e861526761a243478435086218ac38a950708aa251a293c08905fa1a9c2869529032a4b1c69e819d297a14dc29387d10d82246430d86e710761fc436b85d10bb23b945ca892f277e0cfc75882ed047a425c089491996be176436b88251056467486f86e70c2a1114223846b09160efcb328b688fa31a9c4af8bf30d8224545d58c1f06f21b3c3858711074a0e9c3e893bf166617e4ada47d18c562fcc0858113018a11742358c0507b2114c3e887f10dae190415285df21da2cca293c1950316063429b9529297a4b1c24e82f32676044c08784432a9a014c29383d121de02742c486b10d82479447d833f2a6124561b893c28a4f0414029853721960f4422143db827a42dc0d042fd811214fc9b487f724021fcc87f850d027a480c0b2812100ca06540ce81810342031408583a3074e3ada044d62305fa295c282808914aa59f4b3f8a508113588c29f924910761fc441f91d5106a1a9c444888710721b5c26894e9085a5a1c528921b0bbe29640448a2285fb588c286968305fa4ebc5e642fdac465a0c3608b890d4e061c28685490a4e1474b23872517aa5a2c09083db0dce0bf41a88b152082176c2619161206d0f6e41f883b22c61fc4ac586d700ca17442ec8bbb092e593217ec1fb0242588c35389151232186c30b8619006e0b8cb46968f0dae208c412882d0f9e1e4c8b18313062e562c17e802d212201943b6810b02264ed42b680c509162eec1ed844f17895a3e2ec86591776125c7f2568d8c2a11ac32d844922823fdab45d6230d822e2469e92c71776176493f95c517b1591e48d891701120d4458a9653026a591c898862506ba00dc0e38f1cac8f594cb23849d089245048209689ab8a1c7ab29c49d2ca5149e353891b122e4eac92484d1107e20ec29387f1085a1b5cb438bbb0bb2177c5ea808916295a1e24b9685878e110ab41c53f24a24da28c8c2d306b9456602f9158936f4b4c4db846b2321482629f9208ad031a0c392567f8d4a14fc28291b90dd2048441f91ad23aa11aca20567d94ae295429f84970d4a46b409091b8a35b46b40ca52038a7e480a8d6c53708861ba41df91acacf734f4ae25679821e044c06680530049573686e95cd09364ad40ca871d0a6e4cec22186230cfa0f540208112a98b531437353298a124ca2b3bc49d022559d631594daa65f4cbc22156738d3e174436b54f983ce53e2ae3c5412b8d59c624e8448acdf15d401255c58d9e0e0cae25667893a599ab36c49d021d57aeaf587f4acd71edc1c856698932158a5a9c18716a5599e1788195277e044ab32c3d907f54eb609093acacc7186c373566183ce1b3c1c1833aacbf1414b13565d824228862a08a20acb7177c36b56558a2e517cb2a8562acb318f4a6d5657a2de5054b2ac4990e391ace35285410dae1acc41283bf218a110c510853723b14d0ea1f8513026250ec0c6818b07a200945789342aca706540ce85372c5d59463608a48ac9f0f1c288914b00fe108ab26c3c708490cd630d86d7066a1b9ab25d6472c49592687286d6ac8f127429a85392c5e0662b22c0910849590e1e392c723f656ca044c49d05e2044c044807d219606640ca9507086a58bab20c09105a64ed2ac2c5f92b0958fe41d87f12bf558f62a086e8ac7717e48215639abae1b9aa6dc48729b60b32b1bc2c7018e531ab1ac4870ac558ce1e78ef6ac633ad42a18eae8d8b05f40bc833b03e21b12ad9c3cd2b66541ab15c1110a6a4d441e7962aac5f0d74b16c625088958ae2d48440ac53147492456278a7e4a829ddc53f0a0a4eeab12c63b2bcd588e3539604a9871624a6192430292435291fd5fb0586) (ReplayFast.packedGroup 6 0x478c0908b0081bf037ca95480587821ef440256138a0a589c3fb87f12a2557ce1ec95f2a64b0de49924afd80da2bf2af8c61b057e1992ae6c55d2b931fd48ce9584ab771a9436a55b58c8a56862188485268d562e9c882aaab0b14fc924557f8d9e0de43875313818e4c4a31cc431091218e2abac2f9170d449e8938278aa2f11e4a8b4d0f9a1e3cf40ff8f6eaa930b642935543aa62211a59fcb3f097155062398bb6a92714dc0ca53178aae45e4afd527b89c64c5a8d7c5db24f544e691391aea16342c489c9492aa631e941ab552fa972247aa8bc46d178d08e6ad68238a8cb4374a3254e983aa1dec09a84c8898b144c9a284c507a20092a5fc0650805522e235810ea8cb126c0cc941b8a6e4cba9d1c04528354e863918ec6a71f097c74a536d90520e4299ec5b307a9449e14f868883bf0b2489381dea6731eb43bf53318ef609fa996d3530f694c9e02181d4a567122c99852ad998a398c0ff8e72a4db070c0df833ca46313fc3549230a3970b0c3b44cd599aa198a2acc6bd0ab2532a8d6c2c30bb659228c3c1552c393e0e03f81551f054616021953ca24b0c9c38546b3811e044a044c6b309fe1a942a080890936449409093a2a24b15048d646b38d66513c04446b38d66588c52a9619011142de86f9270a16701740fc4e4b8b5616a48eb4c158e3e3ada3eac7d50ed606825f9d5c90b422c925c9c2d3021526de2d586288d67022435996232c36442c287928309362f3c5dc85d902221a9cb1896131dc208c411681129297143495946b38112587c9cf84a522de04f4b11894b0d7a143435987370d4e54ba4a5cbd32b9a04840ad47cb8916472a359c49d02c205940908065032a044c29b867d08890fbe251842887c317642ef8b1682530db49044089811204a41f0918702221acc1f7933d248e04840a593a5271d0fbe044812907c2461c08886b30d4e1f2c2a0894b136e229c8c381112a524c840ce91c111ce0fbc1d38577037a07042c2912492971504aa588a70d4e0bcc24e8113264e42dc04785770afe06f446985f706391f2eaa586b3114e1a9c4a5938f17d6470409587cb1822176493f8c1506f245cc18385730af617c477047cb914e252c8e0812b05e61274089808f15e22cb48fd85df288a40d2359c6a706820d149c78b93093a4e9424b812107de0e940ce43ef8bf256148448bf30bbe2cca1f0d623025202241f784970122146448d891726862f342a084ff0d6617442128429077e0f2c1e484e709da0f841ef91850f96432c35e843517b247ac29d43efac4604a4044891712364d0c5e6854107de47044dbc12124d90fbe09496231776022448d891726862f3427f86a5022215042548549136e392c3928bd52b0a17640478343257e1b5c6908b8910460fbc35f81430fcd392e48d891726862f3424e86b30bbe0bf458a49b79236245c9a18bcd0a8213fc23586b307e2177c8c28b150d7e0d0c5c44129811204a48c381110d4e26dc28c8091092e4ed45c982f305ce0bb499e9247025613cc0a4842308520f24ad385f321662c962bc8628936f04a40449187022214fc2828b251c9626dc95651258c523d224dbc8a708d64c9c09089b6a16f0bcc089812b15e210d485b4e4b8d4e14fc2828b9308d64ab25c9c3450682392c097816d220e044c17383a30752550a592c1290112461c088853f0a0a2e4c95688a708d64c9c0978b252662449423c846d180144965f6847317c12c96453846b264e1a9c29f82f3265a044c047933908da449459253398d4e545caa48bf0a64f06540ba91c10a6e021c2bb948a97271a9c8c381110a7e14141a08b93255a0d0423584791c9605b4883811305e60e8c1ce889d1749392e1a28341032a067429b818b074a110c1808e4b202a1dec1848f4c936f28843ed84a90a7e53a421689b6a38347040ca52ada4a2155a3a9c8490fe21b52094c0890ea604a217ec08f05f91d4e090853f0ea649b69d08a208ea7461c353853f0a0a588c36092492a2e2e1c41f883b17a647543f885570ea61cc458995fb2c962f3a3a9c46b177211e42368bcf265a2f0a094c089230e0444353853f0a0a03a4b1181951a7a067429b818d03160d74b29824b0e4a392c6e1803101861d143a9812905f620fc92442fba3aa1f8c2ab84b708d64db2094c6a71c960564489891102522bc4360951705f605d499c8b8717a64054190870aa30f50ec8e994b326860f3cadd5125a492177c93750ed8c1642ba85bc49d2676110c30a83bf2be124be46e918714410cd641f91d52cbd0bf617881128113022416e82fd24a65944044892f093a125c53e8a630bb242dc1ad8335147942deaba833f15f10cd62ec86a7066924be17e9253112a225c089810f00a61f440ca8121125e4f6c48c8a74925f225444b95408fa314dc95690ca8d1f14dc0cc4527a78a042a17ec0890a1a0bf4353852702221f44090868f05e60b9c176892f224a186c373883f10761f8c3f88a2126822cb2347c52701120bf4088850d0fa20484353813d0d1e24bc85b912506b606640c58137008600f413b93b502160a6c8769429289544965b789198a82312a347c121093a044c032958b24ae1d5c39b86bd218a46744178a210dae30542e886e70e2a185434747d18d4e1434a948195033a52f43e8892f12320e8c1d3904092331a9ca5e87d10a6e246424b93b500fe))))) (q (q (q (ReplayFast.packedGroup 6 0x48160a49242a2a31ab44ad50a38d4e1ab460b5063829653ac5798131268604cc1a1967f02ed3cc628b94e6882f16fc20b85f89dff3bfc85190510c96414a77fd05520ba195c8314e399c724fbc9f68f7e9c733c2479882511dfd27f635e87532a4527ee71c92a5203927e678e830b1ff127de111911893cb0de4367917321721c2a016c02d28e2454484849d984de4bd24e5c59904be51624ccc4870acd260e38c939e8e63272c4cc89fb24a627ec4fb8731130604f44ec92bd13f927664fd973d13b21c5c08886a7208202ac63b8b1d25d51cc64fb973d13b21cc44fe871728bd1cc64fb973d13b2517c38c928313f2279428487309397272cb9e921d13b101e61b78078939748144e589992e7a26b44ec5205a40a26644e5c9cb0d8227ea902c9cb1306050417c9745240a27f2ba2c9cb2e7a27648f8974480f30be403c91fc908714144215353899a4d4ab9ed74b2e7a2664ba4818925ae5d1aba4d7492e7a2662ba6c4872cc95d26ba689f9243e5d22ba6c9fb243e272c90589e50a12587c4fe836927855d264e589fb0d7e5d1cba4922125062792ba4d749105d5d2e4fd924d13f95d263db96d513954cb629f8507265a5b52ba3c9cb2e8b27dcb0989faae870be43d55741870e4742b9fc5170ac55cf6b1189faae77054c84f572187025c824d6c37b23a11cc693f86c10bb617644e589e50e6226b2041c149010643228ddc50723760e3a9b2d3650e215ce61b596b723e5567e311858c963b567c58e807100d62792acfd59f14c15cde2d283d4ae6b0fcc1e044818c9a112c240573386120c3473057319d720d4c73d5713ae26398ab97c5790be95cb6009800b01355cae0778d449bbb3a6c6ee80ed1ab5555eaab805323a2039a20ec41d0bf100163bf878703c6001412053ff870e191407293fe8233142c916407f8226043c0cc819d011601fc08c564f892e0f3496383c723f604b4b279506ae530d6c9f245ff86f617fab93c49b28ca06640ce8537008a110aa32d61928c95c96090944cae47386c8838e9cae43054c07281b0a30704948c181ceae3f0e048e8571d858e588c4d9571b872e0d2ab8cc32106015c5e720830920055c560ff82091eb15c4e71283091d495c4668483f7209d5c3e1ef8426ae1b0c04883811d02ed4eee47e89650d8222f29dcc50527712d4635393ba8e7f2d4472a40018b260fdc000873f0781007600f801d00265b22b85d13104f60752b84cea91cf20d4c74e5707907e47549b5566f837a59bc897550faa1e3fb43288fe4aa1f195432990768267144c099950eae0b1a541815703830e050c1b681a8ac5b10c4244962cae03164cb7387b8adff1ef43bc543da87a0a6c13b543d808644c414d827a9ac750f46b144d7899e135c201552daa5a0922b7ec60f04915a460ba817d025e13ac27781492d212f9623a8be4a6ef15440c49376adf704bc0ce56f98a0a15720bfc36b0dee05fc94956f78d4a578ab7ac71728295bce1a08af2a2ff47449ce839722fd5bc601f81daaddf3c1c79182051ddd389e713830d1e4d06be0c481aea87b5bbca1e82591b395bbe12f825b1b01358e7988d6328792d46744820b1d5d17362e68b50a6271f3c87f9312addb205440f87cf23aa156c2ae851d0996113235bc4ab095e1adab75c6cf0e215b1e23184f303551be638a96c68a471bd4424884d09b645ec29181a888ab069c0d284d709b2149422a922f0df15ba62d184c30bed5b9e3bc87bd07815b96006800b04d209242c08306adc700a42c883f707815b8613580d4adbf016c02f84f702e20d2ab6eceb71d125b6e1d38ea6adb303a4b458bbb08fa2f52b6bc36922eb45d48d956d586c20e3a92cc2c724b2440ab69c71707595b460c3836303495b3e0719534ad9b14fc2ad47d588ea1ca639487f30fa95b2e29f9646a85350a41a5537b86fa4deaaa5c5052a95538e28c94e2a63b11dc98e53058a1a4c12855c4fd2155441601a9104ad934fec90a53cf89fe4f3a9adc54726b52f9623f847b17c926de4db8442ad8f0df49bd863b05be4dc4370868b0c46477a97bd2f70e1d5b16346843f0d0d5b0e26a86f88c2710cc30956bda33a4d9a975c09f1a41068e0c391b521fe068a3eac0c708ea5af42ae851f0a3a132c0d292eb2ab5114606387d508a159aeb3587fead83189422356bf88f65102b5ec4750ab61ca43f956bb8d0219d4224559987765662b5cc47518195ade8da86f6ad6b09ec89882769ac709746b156b38d5a598ab58c023002204da58ec9ad00da2c72b57c5a721295aae26096aaad5b1914b3e5541a3f6541aa9ac4312a69545eaa095171779550623c9540a6f71c549bd52038a0e480a99fd33f10995aae46f84468e531f3c87f80c7034e069426b8728ad5304f40d356a78a0e589ab52c121222546ee8dd855cad4740a41fb9036a97f1764a5f56a18a32527ab4fc0eb1a195a76272833cad3710d405b56998a26473a9bbc4ad26ed5a5e09e924aad2b14fc375569386d60e3ab48d0cb0a755a2eb4589d508fe2ef2b47cf051e96095c6b4568d8aea161c35a568b88f611e44ee56878a7e1ba2b3fd0f3013559f606d848b2ccb10c42325653827a5012b28c53f2c4e592e86186eaac8f186c3755631857a0b04263561d8bde10829bcc43126f12bee2a68afaa53b11ec036929ca61b031c986552ba58e44248f14b01a58e) (ReplayFast.packedGroup 6 0xc4e2fc822d045e05d20b5c36d2e8501ce28b945f0e2e0f5c00087132e7e121c039816b124e2efc18d811117a2150427e83130242464a189cbbf17b60f5c189817702f208ac2fc8b190bba3b82189c14b06250c6e28b831a87af1a7c8e992ea86272e345e489df05f25d0456180c706da5c0c0c386ec82d7145ca2f87130e2e5cfc2438073000211ac353857f02d627745e38bbd07b20c4c5c58521158247441af873c86270f644ee846b2e8253945608b17018e1b1c92d416b80e611ac18986a7056a11aca7283e10dae0f5c412882b176e275c588919d21be49240378541080a05ac5e143e187c258321ebc6cf29ca5d04a4f86a708d6153c36b88251056431440d86650cc6185431595e70a6214d469e8e1720c6111c09083d7077e1e5425d87308f2b20948ce88230f9e1e5455c96292ab51b160a586c48f2b208c41587cf21be206c92d83fb0cca2a2c1df861523b6556a36dd0e124b50c4e353831317062e141ec85d90dae2094415919d21be49241fd8541077e50ec5c34313856a1afc3cb929b0a8220ac86f83130a6e14e40c6818903161e542ec86db0c2a111ca5083bf080a0fec03283d92d222f0c1a4813109891e563608ab88aff145c27f850912162ee418dd43b02624a941e8920502ed01ce00b81c30aee15fc0de85891212248c48e95ad0d620fa428485d90d4e321c8e990131e8a385c488830911e2150435f8b3e80034a0ca27807300025cfc235945f0e2e1c4c243974106350c4e94d88250f2643140ca812102620c4c51095748e7b2ef45c585090d7e0be49d5851f1d1d0c6e18d873d178e2ef43ca8ac08a43151435f81432536208c3e787e70a42556a3cac3d913ba031c36086c71716496ca728b168e7b0c6c353873d1576264c55c83d9058a142454594e515521afc94d93ab1046209428e87cf233a58e23bec64f0dcd1cf618d86a70e7a1df4a7282c50bf22c3c58885090bb2031c1ec86c7080603dc6a9477d93aa275c28483d929ca269c9a08823104a1f3c8ce92490dce1474aeb473d8d4e1b044e28b83170a14242ec80c707b21b1c1fd8403077e03dca1d81111ab11b1e3e287c70f9e4674b14844e8637277c5618bdb17920b140638b1929ca2e340c3970306da0be4376416b877e50ea039d44f00e6000459c82c710de588cba0885680e75d04000944f1672517c389851702d60b1c03994e5011a063eb118990811b0d840c7407385860b1c0ac899f10e653941b189d1030e0be40a183550f3a1e9c3d486c70f2a1e7c8bd831b2e060144a35877d0e7a3a1c0ca93450316432c1808027011a01cc67b818d098933de08890f519ed3a1e090813121ea465259cd7411671063e35382f90d7e063a59cc00128be1c4c0b594e51d0e588c9f68ab316721afc353818f9d1e147c92493ab106a133c0c74e8f8d7e0d543ce934d0f4d3a1e57591a5176138c6460962312d534e638282ac99e72df4b118aa296730be455948ab91da588c455416b82d62ce44c682c71529310637e82aa96735c74b118b3882d70b0c1608101940a02b6b11899c800302b4a388000815b145ca2f871302020004952808f012a0234040973f0a9e0654620924329fa06fcad2816b090e02b469c870305513106088858721f21d1c7188fb51f7e08941848f108e8f1a9c8a8417b9d323a1c1858e5080030404a2f87170e26145cb9f854f0926502c000818923a2051c0d5819525ae1c0c37f817d025e04aca788c412dbe456a000d73f0926517c389800102f6150c8e9417b82f6044474c417b820253945d486a70d5a46945d34001a8be1c4c080973f0926502c243944f03f61c5c28b815902f604bc0958131000251746e581111d323a4c6208d450e8e32c25d4c6a70d5a2b823a3c0290e8e4cf474783f72e02399c109805d054a0a840f5927b1d4e039c388835d003e074c8f547478a9e08dc11e8e5100ba05a418585cd29c23a1a000c11121ea36147f58cf3005200047ec843f07aa3fc42d98f1104be1d1c4e5417ba8be1c4c080973f0926502c243944f0e2e145c0bb9345032a05ec0a2818d015a0c046e5945d175221cc4e884c505f2044487a8fb4975352544ce8991132a0be45d45495ac461b044e2545d9a8a03ac65853ed86c22aca080d45f0e2e04041a48e88a4cb4444060445b87ee5172080c5170202310470b41018a2e517c38b810124ca04c408892831d16064c96b8e9902965cfca2784e70d9e153c87a8d45196203ac6e5805f08be116c07385cd015e0e0c1554101a506040270bc54f2929103e0c488b1115e432a080d73f020204142078dca8e9f052487541019c2e04840ca8189030234f4b9f945f0e26107c032846b0e2e3a4c39a840f1b96014c056809b08ba579c01f8e5102021c441a493368203372c1af82a1298e0694733876704021d3c08089a6881f385c09081950316103c95281111d323a24b8c830d1d0d103ea2f8e17024234f4b9f93ed032a14cc28b854f0e223a240b586450c82103a9f6c0c527d94a96b9f85170262474c8e784c30d22121c9524e179c2e51c60b68e88a7db1c0c367870127d902b6056818901cd4fbe9f78e509df7095c77d4b258ade2c929f7ce7504a63512806d00d11bd103e20784f6a7db1c4415885cb185143d687a92f58d521cc2975c6a70d5a2f42207c40f00b20fa2952c517287652c48e791152985)) (q (ReplayFast.packedGroup 6 0xf0e6a1825704a249541258e77078617843dd8d4513ee354a3ddd28d1ca1178693d83c31d5e350c12b8615049627dc84143c39a86095c128925504960f0c1fb85e11a7e1eec0ea803f191d1eee10f822519611a8628991d68bc349ec1e183f71cee350c1288e8913b232ca1e1cd4304ae09446a28d431cee393472f8597076e095c30081b90c2a092c92581d513b235640218c8f1a6a0f0c3dd87c12252201c3dc8d41051a355c32585b70bc21a842b64e5f9a86095c92a8d3e9c9b350c12b92551c9a00bc69f8e5f04a208849774e5f84a24bdc6584e4d9a86094492a8e4d0b724cf472685b91cd2495472685b90b6e397a726cd4304a2495497d933d25f639a492a910125f637241458e4ca20307ec98585971a86094492a9101100a07ec2cb85e30c964c7c99ece511cce084c744531f9cd2397e726828d1cbd39a610f82111cd14c2e2cb96e6a5f7464c6a1825124aa4bbc97b8221045649ea97bce51044a3a22977ccab1962087c659519387ee00bcb804e778c2a456a727c68505e90f0e01c83c29c2b092c8664d43a4aa393c97b919325ee4954727824b1a8627dc73f4d43a4aa393c125932725de32bc92a8e4f0496443473e8e151a865b8c3dd912903aa00343c081d71d0615cc73c830d1cee0c1418c83231cca079602785b9040e079297bc61521c3438484152efa4aa393c97782251cf14bbe12592ab807e0752952c28f2aad495612a825b1cea1854a53824b24aa4a361d1835ca4f7395492ac2551cf1492e12587812496438410f8eb104ae39e2925d083240b087c6a4515ba2b6352a8f9c22b02da0d427bac03f1ee9476eac890f90329465e73d82531cad464e10f8e78a2b73b0412b8e7aa2a7454c6a1824d1a7d454e12c824f1c9d45461f58098a1c3438412e82571ce94386740824f1d29420e6a28d5504a2350a831c1f10b99135e26b8118863f050418f50138e3a15927f5c141244d3f6627289ce91ff0d8c0c388fe9f530dacb5b4fa58ed6213c3b387d3018e4c2a7a2c8470ec6134c8cb47598eb206d2773c06b09b213340b24e8fa5820652743c047281136e696b853925dd343e06b92aa98970d04367833a97670dac0d191f297630f6423884529757051c4e74ba58262144c8bf4b978aa2484cad74b8b8d4a1af49e04b09a4be0572559d25525ed2a6e243844294971914ba649cf81ae433a480c147219e0a3c8e848ff824a4f7a420c54109fa312a2a4d45f00021c721f6c3ed1756494c5d843ed8a922acc1f68b8b11fe240454d8a4b139e20fc42087e30f6e073c1c78ba506be483a4e7c3ed0a922acc54d8a4b03122ec41a586a72c7a2e94b0c9283139e2e5c0ca806d026a4bec6594a9b831223fc4808147219e037407091a303291d463a887b48a930fb45c5836322ee292c2a48bab000247fc5d9454987da2e2c8bb8a4b0a7e533c5d291d30d3e148e3748835107e43fc8ea9197099e589a1f6c52314960fb45d585072c4e1fd48ce958517610fb654d89cf07da2ecc38b92b487db148c5258bb10a1a2a6c4e790dd172e2ce4559813d0a921af4b0c8ba52a4612a42a086a5108e21244fe90c507da136a54dcb391566148c5258a9b06be2c245d98a350ed6213c46e8bb099ef568415390bc973f061c9044b0986fa2a6e59c8ab30a46292c09e8cf717662a6c5d596f5173e2e9254dca9b16722acc2918a4b027a141cb1387f724022ec49338b0895372ec467b8bb30a462a6cb7a871728520ec267bcb391566148c525813d257a2ec2584c2d716112e7e8cd8a4a96732ce45d5853f06f6427c09c85231496141c95087f50fee43148ce9201039e1ba45d2869f02ca51448f189cf00da2e5a59cc90111fe148c5258bb10a1a47c4a8e8bb327864eac1af8541241e2e92291c52306362ce45d5431b8636474a59cc52324ba2e5c8e9869f1672273c281847b0aba1fd48ce96868a472e944d68ab31672273c5d886a509fe33dc5d5973f2506121c5cb8b9f07b2031c1c580732a3a2ecc2a4952306e221249a6852299ef533c5d24ca58a824d9a643cfa902f92cfe0c4931f03292ce65d8944f1537494c5d5480d8d1e111a208c4f7082205f23f3d129222e44042b5880c8f8f08b42fa47c58f8a3bcc1038d0e8f8b07141068d0e8f5332941fb8e048f3f0e1c07287110a6a14e423484f303651e76995829b27651e5e0f394f90c76562a39ed28d254115fe3548a9a8977337c305941e8393478c253400189760004a2f871706363b14401835d04ca09bc773824b0e7a3a0c7308d590c0207242bf473d84963b14401826504de3b9c7418e611ab21bb630089cb014e454a25dd44f0d3e474c189807300025cfc243974117521a7c8e990f5056a0d8c0c394c7018e1ab4601431387c212ec0c4831b23a62ea4189431b8a2e0444ad88131063616248e743138a2e0f84a2f973f0e261c5c00084930976062429c86ed03260d741898ee1059e1cd2376d1d3033a0484097873d0bf256ac376473d8e7a2b3456f87958a12246239ed05f0bb24e9456444bba8be5cfc38987170002513c0ca83e1092612ea376d5ad045a08bc0be9691086a3ea225dc13102225d0425d82f50bf21cd4125819904de200c1328ba91b723d148418fa500661996300857f814e030488e824089770b3c1ae819887c3588c03941438286492a1ebc4af060d01cea27928300e5) (q (ReplayFast.packedGroup 6 0x1444a58472f8aaa23ca207c92705a2103c431872f11121f3448d8f2707723874485846d2b923cc61dc936b2876244a793c2d1081e218c39788890f9a246c48f8473124e31b628295cc8f9b249c2a585171e62022445881471eb656ba397c40f10c654bc4938f2711e6050435f87cd0c9214340ac840f10c60b442a28ffb2b56242c1ec872f069631b27fdc649124e0b4468b891b08e614fc9dc4f27881e218c4939213108b022445847f9a99a4fa477b47cd8c92103c431892705a20ee41dd85d10bb2242c68b80931236109c23985111e4d103e168840f123e01dc2a787f91eb6222449383b907761f342e885d91216145424984208f9b249c7da89130d4a150428684770dd2211441f883b0a2a1f343f88afd1215211628686e91e3220d435d84d50d7e43fc3e794f1108a23cc0a988b09f6b143ca584f5b8626249a78cc6e9233a4a523fcc40f123e246c03b82d107721fe43158f19122650ec444909b0fe643fc5aa88b1070e1c94a5884e30e1d3c6648f8927123611dc9b587f30fee43fc3f88f1911122d5445883870e4a4b0caa888f29e335394ba088f31162031cb8147f9923e249c48d82d108ee3c64489936b0fe61fdc3fc87cf0f92206c5cb890b1eb6222404a94a90ba252ec32f4f5b85a2249c48f847712363c64793d20d12253c66493891b08ee0ee4a1d888921365bb43f987f70f9e1f245cb94b10a22242a03bc2d1123e11dc493892b0c5a4b6442691d500ee5be448d4077923e0b44493892b0c5a4b6442487c910961f4c40d8b9700ee242a5cbc4770a1217641ec9254881f249c1688b9712563c645ac854b002212b400c840f29593c66493892b0d7a246c282871f1256160c2c38e3f1e32429c44486e323024ddc4584f198b06007c124803708ea03a41dc80110aea00644858f190a7a244ca1d82db111202640ee806d19a633d41268ce69e334e24a21835f06de1fcc47991b505b6079c94386f29c7f0ee41de96c09c6b0ee41dd8e34972f2e5c57a891a9c6b145424f961c95eb1c4c07482d100220064a2f888915ea242c04c847100da12646894e27a82615925cbc2d108ea14fc5cb90a712163c344934b978a7e22241688475124e49449034b39a43a2ce23b3c0c708ee1d9a5aac187227d257671f8e350616389a4a4c3b9077a50d24a2c4ad295924fe0c9853a916f061c18c8067116d24ee99f91fc921f0dec8b647678ed6213c3b387d30c5a0dc4b618452920f447461342c385860e3247cc5830b0e1b8c9bb48e586ca5322414c829071d23460a0935923f922de4b4895d23da241a448c3b9077a110241cc2f906c23fea168c2d1112223449d8893a85a30b4448788e51292251441c950d116d20e64728839127e145c0a38b9691cb20e4000893e907325141dc943b12760b4448786a52c4622dc8e8835f1072210c4a4483985a2243cb1188b70aaa23e435f883885a30b4449d88d18b0e15d4358894507723bdc929893e85a3008c2c38307128a00442be8575003212cc354968d16aa23e417c9001015623440fc912f1eb63c640fe81c71f6a0b444724b55928a13fc0118587060e150497d8b5509665a344a286a9002215d471f81dd06b6407271fce351c7e0c2479352fb928a13fc1a093af112108a611496f0a5ef15440a994f08117022c0894d739ac235cc12a8d90a5df09bc3c0529fa192146494f52cf844a54f2946c60128a549ee29f970726cd498e28a8feaa4bf13f42ec95baa4ab4c74938524581da323a6bfcd7f1ac209346b95227899a1bd289cd451006d42a692f81189f4b10a421283cb22953b2e8799115012d3b2603685d908fa4884415882d21be458c26b494b8242594a254c4a912952e2e1c3923a96c305048544b5d8d521afc9e74b5b86824d225a0c5170e321592557c13d22712a7606c90ce937311dc4dc4a37a36a5322148d283052126e61b5845485232d8c148945f00025cfc5b2846b146e00dc91a8719153a2d84a278487063626e45ad8b5d1f4a031c9228121289a5c0c5a04a378522145c51b966916c128de1c582910c92152222ac62d1f4a031c22a4291a5060a445b0961f25062d941488b61146e2abc01b8b630a1a1264b34916f09ca2d745c5962306be427c54e4291a5060a4454e8aaf006e588c5b14291955e00dc941925513720b1c51b926316c614347658b5b08ee0a443158db916820e1c0a086bf06c23b241c98ecf2bf2157c3d986a5244e2d72765d263090e4ffa148d283155e495401b89b9058e498c1c3829106c215545a042919d1a0a447655263955e00dc941925513722d945b182c72a0549569418aaf22162d8c0448a9d2c322d7427c92b50c921a9438e85552c7a2d04a8d883aa49713fc352960885230a4c14881ae8ddf1a9c377512bac462832557d283146e2d8c5578a9d23e248745b2939516812abe5b1813d155e1c5c95e8b64955f2d8ca0a8aaf16b94406063847107b204f49478118a17f501c9f345cda2561732841c6c90605418e1bc833a9cef3d841058f529cd3125c2224e5f8a660662726c03d026d355e1bd920e81430dfc9bd80a10a724b3a6a1c57b0bed34d60388b62900f0cac19690628f8301ac0c383da8f771e04a744167a4c6059a31ac3610c69199ea0a80aa8bc3168433386288787397c2f083c31c2a3aaa2f0c3c31a86095c1289255049634fc6a790bf2219) (ReplayFast.packedGroup 6 0xc4c1bf94b106f602acab585870aea1abc011830500220d6c0ee96b112b90dee2ba857d0be6001c189837b23de0ee40088019081e025c90c84a71121103ea28800686f7160c2ba97290c510c4e003921d06260d3438d8eb686270c4c09d94b08627001c38d80ab06f6507209dd40f000d01de4d680078b3604ec003807705a20c4c20780e90a8a067c06396d10ed6213ca6592830f525a844b44545800e4a0c189859b0e51103e2cd87cd000d0c4e2cd83130276001c03b82d1081e15143978d17188a217a397c94910d115162a286c107d915160c383632c6d103e2cd8007081e4a0c47e440f8b360c4c09d800700ee1afc1b0840f1182258428a872f1136469c3cd8b60881f01dc003813b0b361f341b086bf0f2e1ecc3f892830a8a48f427c840e8f9b252494188688f2f0b1c1c9477588ea11cc43543138276494ca5c83128e53484c45e4313800e1dd418987290f2e14444a693b1112d1ea600387970a22253403b88970276143447f88bc8f2f01dc434813b05a2007c00c924d12d2153c36792f729e222f40738363018e37341948dd08eeb1ca409d800700ee12b41dd85192416429c6638e1711aa21a44b482c12a051ca609d800700ee166c39485192416429c66388fd11aa21a4160872f028622f2397c551028e47441c395ae8e530c4c47e88970a1a151635f83b92daa1ecc3f8929b247a1a7c2a2894c86274374189459ba4a604ea2a2c51123ad127e3528f1886270ee400883bb0032145471a849f062504ee09d896505a2151423a847310e652e44b545458276259400387cd085f49ec4ad413ba506001e003813b0e4a0b44217893312d62584236853f1e1910be168842f12ca24dc2399441095314fc3fa919d29761baa217d5ab0d4e56c4844917d19b504ee2a584ad027610bc229c189295910be09d800700ee0b4421788c112d625bca65884d22f628d444d944f16a621aa217c13b00ee0b44217893712e623141ec846f11ca18b4425884d0fa645ec2298a35018e228ca278872885f160c003857d0276191cad5807705a210bc45a88c908de1764a65862d1092212c83a87c90fa6206c24d8b9710b110be03b8583000e15f409d86472b560b44217808905a2007c00c80e70bb23b7c6eb862d089f031c43b442f9272532c425884d0fa645ec51a888d289e5cfc432846b261904ee03b813b0002223449b850d1f6a24b48bb86a52c7a22d441d85550fe24a6c47b413b800e01dc09d842387720ef4a57413f9e9636fc1298faa82770b441ec80012b5615140088019013204ec9098fb5070e427c09c813f10aa228c44d8893110a0b1c77a86a506c2592209fc13f10e621ac398885f0bb212a209fc06d197a32dc1b083ed0bb2240a09dc0010022006404c95ab05a2161c00f857501ce3ed4357813b22ee231442c88c1117201b42ec86a51a3104ee2c385750d5e56ac42a88a310f6226c44980c71dea1a94707400780ee0b4400f8019000e04eca5c813f07fa039c00087130b0e15d47da86af08462154451889310f61a940638e108847161c2ba8fb50d5e52ac0088019000202641dc842310e62314238806d027a031c24c87a925fd108e008801900020264389917710b222e403686a51a410ff63898e26827f161c2c186e326ee3ed424c8e3f2e7e22ac09f88a32c4621ea09fc13f10e625cc46283b5857a2eca09fd177119222e41b295468277001c03b813b116a1264b9f9177111904ee49b921311ee0d8409d8713070e3b3a09dd24d1271001e003893124a624da01cc1530361001e1688077000e52e423685031c7e00e42ae813b0fee1ffc476885b0f921edcb6a925b11b6131c1c186cf05b61e5a09dc583003e38fc12482d108da04eca5083b9077a19ec221413b87863b6c7428ee90cfe3a6c08cc24f1ab500e671f871f06ba3b1a003d4b912ca0b4403b8869000e00e43d787b3236a1fc43e494cb24b625a446a94e511fa1afca59923d129900e64348119117a0d8c01c411988460d9401c400792ca21441da889700da04643d787b3000e46d43e49201018a532c92d91f512d22354aed88fc823338fca8588e88073536471f88e8800f01b4238850907b21ebc3d987cf0fe21f24900844f07fa04640ae842f027e04ec972859b0072001a211d74112d1103ea58894c8627025c21140778e521cbc431840f124e0b44189891b08ea1dd449580770fba3cc43f991b511ba0d7c8e847dd90c611d446680110032222404b806b2df21fdc3e4925b1216125465d4775924e0c4c48d850505a21cbc43184750e52154420788cd077614fc2ab87f70fe21f2492d890b102222243ee87750272136447986cf228648f44894811ae821ca2189c92710220c4c408840f119a1cbc431888900d6249c00c8011012e1ca42be857515ea155448f85f3069e176c67c481191f21ca63978863081e233449382d11162031c3e088890e52246c4228811125521161f089268e53031c3e08889095a0eec23a87291e620dc41b687f7125623cc3e48e1724b6146448547c18a1a1f02397c40f0e5e246c4228f27119a249c16892b50e26247c68b8d0f0bb6242c479850908de4ca441590df24e201c4a278888908b2114493472f924e1cbc422c8f910891cbe4938505081e23341688e1d123e11cc793853f0aae1fdc3f891af0e5d3c9e4588089124d3876324952e8f9b)))) (q (q (ReplayFast.packedGroup 6 0x5d268cc71d0acd345e68c8d169cef0bccb3b4e4d83124aa271fc14702ed360e4648f0f1f02094c6c14e358a821af43529299247938a61b183611569389e32c880e9c3b5c8c72a830b1d69383e85795869c0335cc12b825f1df935fe7df8f0706163eba414c18706c620a26bcc3a51d35359628587c9240248e26aec597006a0f02400c64b1001346668c80f501fa327268cccb101e6372a68bce91197603dc6a84d0193da2fa40638ad099d316b41388f75087e09c488d910d044610a2629c25318a51dde103877699b3029c0ff825304811dde014877699af0f0c6aa8e8104a639722f9c5a7044617ca667c0072752191a663c5ad04ea4252636d3d727b613ec2808a7e98971b7c37091c927c12ece4fd95910fb12e5eb988e9e96a741245a9900a96c306fc0e082aa96a70d4c7cd4afd82da1ff257ad1a507d9247e48f8cd8946b1a9cb1f958492770de449d957e93f3592c2ab49e588fe49ea4b9c33f26c1053e19f814e92df41ac81083a5208d04a60c3812892d30cfcb3046e5a1861b924a6ce4b0d0e25262d285a323ad24ee1a088a7051b0a341d84939801a026a499c5fd0c5d247e48f8f68925b079c19e492b8d4e1ab45d349278086076a48fc20d1de1244e7b28fc303fa08141018f2b2086340401f88fe87af12c41eb49038d5a3ad23e1c2f91ff11eb61b2838f15fe4d4c3da47878a6606522b5c56b28a507862dd81e08c07180ca3786530b6e1e1c3d6862e8e931f0c3a480c291ff089c0ed48f987d6027a47bc4ab096205b472648f3895e12ac87348e58d5a4d7246dc4dd2a9d120607984808c6316eca3693390c61235e7e48d8104ae3dfa467cccf2932093c7c648cd999e3ef2464c8c904b209741278f00919323246b2824d1af12326128825b1ab923062d486b6917b12ac29d489b9ef642241038d208fb327e480e402d8b7600b2120c60328ee4484120448191360fcc3df87d9090122e6365914c916f35fc45b8f07049e3bf245bc25904a63df2458d15327dd22ae972916890c7071c59946f990c61be2408c50b253900ee01d8810914f052c625489b8b2e5cd2428c9492c9d167e2cf8850912709ac89b45e18c0a1782446c3210605222634892b890f70e0c8c34877807e4b3a435c26d21d9218ea4b800690bf142457e42fb89f60bea42dc50d2455215629b943e90a300ec1e246f38de648bc5d8484586820eaa40ec1870a7e4db2408c59f273606d23eec5170e49047e08f90c08f9b071c6658f23040e3bba3d4c25b04ba34fa3cfc309061a3d323cdc565094d1dd63ba879b1e16081479e479b840207f47ee47759ede3d541058ef28ed73c9412e8d608e5f1cbc66b8f53041e3d82397c72f0406081467c472f99d2081c7dd47298e5e1ca4b77472f9cee3bba394c1fd04023eea275c5510a7613ac0d6455ba84638a22a2c1d703aa15c40058248895b1664a2d44a99d2e12a432786531db912a674a864b1d25115613493e8885f15cc951440f8c8a1e7a1f0c3870c8a0394559879f0df64d92189c0892c46218a168c6a523ed069642492e2827711dc22a4077a38a5b32039c5dd24e1007e74e83091ca9001e00f800705a201cc4b2853f034a04ec462921d12065144439807708ea24ec4b9413b834a007c0398965000e0b440c3853f0276228c8e1920912e60db4189413b877250ec09d842e834b0b4400f807312ca25ac239853f0952156a039c01f000e0e2c16885830b0e12b42a583e1168201ccb9f896b12e61b8ca56849b26ee060443988c5018e1d9c1b881a486274df4481413b88ea11b44398cc7126d0286352894c80ef1c54050401f800e0c4c4c1813b24a6225c03b8007062620844b485450e2a067c168801f003252e40738869018e0df47014313881e0c4c929896086270b44189840f00ee04ec44b800705a21ca42e885db19b6235439780c70ed623f4353957a8ed7061c962850d07b51ca6003840f00ee04ec44b813d257a25a40c382d10022006485888fd06f21ca45aa81a110d21cbc06294bd05ba0d6c08583ab067e0272394c7650fe254922cdd61307d9114e22985d90bbe235a229c9330bb6233a227c6a512a5103e09d83e1800e3ed40088587004615d4183968d2d621d1c7518e232e663ad4055912e8277001c453813b00ee067c00382d1003e006407383e106820ee4a1d85870aea1abc3a38eb487c30f841dc943b2d1a103c2a585172b5e1d1c09c8ddb257a113a207c3e1077250ec207836d116d103e207885e87c30ee4a1d83e108a6067cb4693bb0e8e1dd42cd80c71bb5166e93d873088a7161c011834106f20c1c8b9413b80ee001c011813b08a61ca445388770e2a166a394d4b90d82217a2cdc34113c915161b6937d11f9114e00c8077033e007c07480e705a2103e06383b928765a343a38dda8277001c5a083b9287601dc0c3819f05a2007c00c83712972039c09d927d018e0dc45a083b92876161c2ba894d0d5e1a947008e11073637ea09dc869103a1cc203bc0770276001c9298983117901de09d800700ee0b7c0c48551095a52b490e91ef06fe1c5427283b1296250a21bdc2272b3504ee00384ad0276152c1bd91f108a50dee003813b1f6a0b442c185870afa15d446088b90d5e1a9494188b52b56176484487170c8e2324316908482770b4409d88bd11820c4e2398c6c8277001c90e80770276) (ReplayFast.packedGroup 6 0x1d2601a825d0e92357206ac24b01a94af60b6819c88b7164422d52b9814a03ac05c42b7ac620adc4de51ab80561ba48d5969285eb092c17a52b7ae224182954c97d14a201bc5114ef19de2284c0378a0a9de301ac77852a5828242a41c752a393be2efc8808bc8a53b46945c45299932a267c2ec899ca1ef43dc29d52958d5a419a937c6a524dd4a4e949929506ca2a644d0806b22d94a569288a10a5270d8c928837114b94a46948837106c62f72948cac106ca2bb288ed11d28dd200640081872a6145762b9915c8c1f183c371449f8d7a127a741ce831d32093c6ac528994aa1a9452d4f1d84b2395a6c7cd8f1e3a094c7c5417d9d8205f472b5287a22a08da93ece4b216d49c612e8d48a4db080c77c4f0f84b23c3a85fd2ab03aa010c0ba42b9838e0ae47284f998a26433485f86a092e717444b94f339e66367c1298f98a4c34f24753517b8a2645ec8f2525b84e613d292ad7211789494692889a700e22752928c06d00d62c3a925cec909b25752922d63325c148e62cf8eaaa45f0ea476346db8db6596a379c5d90a1211f435e86f3034a0f6440a87c901e2100a915c6a50bbe3c6222ec64708ba0aa27dcc39f07423ee290cc3a91f850fbe04883ee8c5f031cb0545bb8b76078c99c862ea42f093c6a5520d811a2732904c681047947d600591f4a40f10342f851af87b227c2871c46f102b176440a42c3a35e438c16150e5a1ca4a6a8fcc47d215547d621a932e88831a942ec847d257e0efc2208615298920563168663102a46d497151edac0a284a8f4c46f07b246dc966844c903b0d8c40e4d79874635e2376c2550dd912060178480a3cf0ea4b4051c985364e427e7c3791f9d040e08192a488231464208485f88fa217a17dc53d05f547162a0924a9e8b52e4b3347c580ca1f12400c3711e891e760e0879c8aff04942bf45b78b6e20028ded62312e917362a592832c6a17328d3d38b28ba03c49225187871657d28bdc6952d3145d62388cbaa2db0d8c50f4631889618c28b4c0ed194d459e4a495a88ff343343fc5153870e18fa8a6c9490be144ee3e28cba98973f4c0768e028c671b3c0a9838524da18ca31fcc4b0c7d026e205809aa26f479c9494af1827a47e2293caf10a4d3b2e2558ecaa20b11f490b5103a132418a876caff071e136426692608ea3142c3a850e786c21d42861c69f0fc942de3038628a1630af452050a7800e4f123a5c5dd167905f612f8d4a8293052403d817c81931d2c0644edf88ee18b451b8edea137121c166508581ca59923aec7130eb941d6313946689eb121c3af442b870e103c9d980070855103e1c3840f01ca13d40d8470f8e4a1c3a831c645000e47223e5c0910219036606c87ca80e711bc0394751a5124f3207fc06b072a1d4407f50438f66136494850418b3e41ba3f5c47d034a1f243f54db98bb6499c26c94fe8fd7143403687ea88bf0e140a986cf0a9e124c96b8db9036214cc29c845f22ce157c27b502188de2b4a7fdc4d525f93fe60a4817c9f9f0d048b943db80da0f6a7e4c6511f8d1bce31686f293f314fc4fc4fbd81224ed20c1c18322053eee29a8442851b052c1a086cf20c60de438a828d2aa13ea607b8e889f2f0d947c646338bd653ec31996ea843b08743944f8f8c3e567a396d117220911a623480068d871884122827a8d57141c8d9917502822124426920123aa059407e855c830b0b1c1478e9a83070b1cb35402b827a0dacb4986a30d561ebc3d887b315fe47e487f8fa9233a480426686c303060614b5486eb02ca49a42fe804d00561cb27c6c5071f0f46f4b134f818a12177cb2d8071216e20aa7bfc64b1f753df619585cc8eb30dc4a6440738a1601c4039459f8eb2167a7bac5850aee44ea792cd091e6a08348304e2d84ae33ea700ce2d1f7e0c347d7473d8a0e1cf26b9ce011f1a35cc1298f249edf3fdc7a682091a413d867b090029a8715cc6a14f65868a4c82712ceeb061e38927b0cf29061641027adc04f0b724c227aac4e109c6173a76bc3f70eed08767948ed7043a3f040fe8f629daf3b5c67f4d9d9f36573c7e74d7587760ef4230800691af02bc087469d91ae1a746ba824f1b3935d67cb869d84ba09446ba42ff8b121b2c01282ff0d393d4e2bd86d12a113c060ea803f021531866308f009e2b3ebc78a825b1ffd3c1e1e18eb088574cac2154f019e023c1a7a5c1c705763c1a19dd5a30676046c99b4d5f83aa4c9c74b4d4587863a023d4cd450f52397412c8d549a8b39449c78d44919323246af4f2b849e38b2781c03f042a0752715ce2b1f1e0c347c34efd81aa2332467cf0d2dca0772466c8cf11993bee85f91d69b07093412c8d7c9ae33cac7894d5f9b06357c12f8efa9abf357c12a8d7098c352946304d679ace093c7814c619dfa09447924c318f0a31846184d91ae2e3ca2637c25b1b213186630825b18dd17de9ec85f69e633c1c71683091f5d3cae7c282531b0d3c9e7f9825f1b0d3c8e6b48f13049e3c123b5c76b1e0d3c3e12e8f249c834104720830f1e513c362b8857323d20922785cfc11f22093c6ca4217842e4462689d2b71a253c06a518f7c9deb0ad4a10825b04b236fa779c24304f124ce2db8932914f0de4453407788fe01da778c06d15193b967728b329ddf5054a2f81369dbf20543304ecf808656442b9912e9d3f11fca5b4e97810e)) (q (ReplayFast.packedGroup 6 0xaf490847d78c62120402687132c461f5c24689a08faf482c24087132c462b4450f806d23061ae69838ae28c631264b9f4481809a1204246c4a502251206026849922de04443538e9919863b6407e81a79c6a1cc20b3d24d143e45b492740ffaa1a25d2026c7190d0a03fc026973f22de2f449d88a5a809b013434281a702cd0bc635e88dd10921fc442d41678d0a03fc389871902ce0bc486e856322de022427c8a8b158a2af42408de882cf03fc026867d0e320a1416d82d5006e1234905925102cd123616d86852e7e03fc389871914ba288c35e916f2416120452a92892452150478c40ff809a1a1433e87130e32123407f81a7851e19ca07fd73f018a0ad414282db05c20b5407f8631170103fe0d383950f5e1ecc87f92010d720dac54b899f154a0d4403580ff1c5a338a35cd6a915fe2a5c773899e834f28741b583910f5e43fc8da84d3034d17f6ae38a7a891b1c6438982b50d061a14026828b05b60b5414786730cfa0b842fe973f0d72588c54c8a1f154e01ac224910d09191ae6b9f950106d60d441ca87b10f664674ae387d70d7228323ebc7f10f9b1af442d46b99416285c3fc87cc8ce7537484f4631889244341a88d728bfb45bc3eb404d85b60132241c6b90ac5013634286830cfa19cc389804d09065cfc324920b29ee158c27290cf13c626a416a8cbb098e330465f8c9d0bfa0f0c31882811959278e16a8cbb198232fc64e844b16d6303c56c83c306d60a0c65b49a99976330465e8c9d0896177c5f48a5f24662b1a3ebc7312c4638d44d044838e321a14241973f144645bc9d88b1289071a1438c87130ce61a0c02682e1241645bc6ec8cbb090632f225ac9e1132620844be448d86a2332c67d825f1921120e9bc8481177e11c45e444818bbe36ca0b3c3c3197d032671a8ac8809b1a14341867d0ce60ad438987190c920b5424680c925de443421282e1009a1f5c241404da21a1094993973f009a0d440b3404dae7e1f14af68b1d0aa6158c27084e508ce433c02684811c12371c25a8e048f8b1f14035806f14cd1f164f58071131112062ef8e351a0101361fc804d1ba6371425a8dda809b01340798d012e7226520b3d02b206637c481884812049032624682d50d0a1a0c33e8673056a1c4c06482e102ce120e905856313521394867848301e6375a0b3d73f2416158c270846702ce1f146f080f313c6112c66890811e860a046f54b0f86be551a064c48d0d0a19cc15a871301920b8490587d78fae26a6b9f856309c2139423390cf09063bc46ea80c716521da459547d787f226a45918b212e7e5b5c3b48b03243e3bc2241c9b3136a1da44c640c9891a1a143418673056a1c4c10682e101920fe42418cd11bc60a24079920b13d627b43b494df1329032638c820d0d0a032479044838e320b84106848d0d0a0ad438986490aa60fe4905804d1bbe0326b9f8350809b0134079844b13d627b4241876901921f5a246c2d50d0a1a0c3898719091a4bbc993910d2bda10941708dd91b9235dc58c8b1b16262c3c2848de98a82127a6bbc06f17722f046bb8bbe9b933724a478b0f07f20fdc8364dc980de36ce5dc8bc11c6a2efa246c2e1091935de2a084ff093d12366bb82d50e321a14341867d0e2612346d980371bc237243e2d0731e7a1f1412a82811f3d37866f08e0d03fe09546f482811bd93726079844b1f61123638c87130d061a146bb848d1b6759549059148891b08346e4820d1cb203cc22583f913ae12344ea4d7785c20b5434286830ce61c4c38c8db325de4c9c88695ed084a3764698cd771a6203e47034dd9934e277c4f0873113aa1af427e8541245536ce16a86731bb21c6438986730cfa1a0c34280371aee269c4ef89e119a24b6435e828110921fc46d990811e8637ae12a8fa29b67177c91e89d52c9a1cc26bbc0f301d636ca694cdeb1aee03cc6944deb81d603e46f54d058d9e4492681cd031a091ef63de878ca4cb0cac932531d89c62532967d2cf19254afe2e481bf0c8a4afa984c645000e0704984504b823a0c02682d0511a0a0fdc82552cf99ca094c6664f95807e44ba6c0c0132705314ea948199007a4b3261fd2cf19d6360407c8fc4986f30fc6298c369e5f3cbc6cd82531f29431e8cb8d4a9f63431c4eb4f099f623c24675820d1f8d373e6e78cb48b7717f42dd530d878e43f2985c06d19694b861f9803a9b9f352c0758dcea1d70154875505b809e4b82829c4152e593e4e65a8d4b01f23af2234c587077a418c2344d039f2641341fc8d029f270fc41f98d069ed33e4c82d4f2d9e5a414a48fcf69123d3e4e79782551f293da67b48201040e33327b4cf2f1a0e07fc7b44f2d9f2609547965309853a18fa04ec0130016027297dc3f70e914b3e97d92cea5ff12142f848e191c2433a0d9c8e103654bf6b7f83c4a5f703f407b8d98867322f408840c388020ce205fd09b09c250c2001c0bf0006030a962c0af225b039c962912ca5ef13a42988708a5c300a403a49e39356260403889e2a59f324c07d8cbaa45b04f491652cd831604da962c05b01cd45269288a229f633ec4666820f1e5d3ec610582091a0d395e72b825b1d8111a61dd84688c3b18747d894588c3b00cc8a440c1814e447406040058c02187400252c382da50e295fc2a3199d499619684f69abb16e42f187ef00090f0601a92650781) (q (ReplayFast.packedGroup 6 0x5ccc751830f1ca5371e14b87fc98b732c4749820d1ca12e3e7468d4d01ee32da4a4d47b15151d9e3b38b54928b4ec455e4903996635240758dcc907332cc7d48d48846708cc62d8b8e89d712ac93e43178e624ec44be404d82a20132119c37110710546015854b07360e9c1d2871712060c5c1198189213e2ce44a281510572252427595528573308c9cb8a80846700ac1cd83a7074a1c5c18b835b0a96371c25596190ff208cc6eb8dd916fe281c15c8b3a9bb31a9c75a955d2ab2237c7078c612b1e2a8a6ebc02b07360e9c1d28717062e37262a18ea89b8f00ac1cd83a7074a1c5c18b89498222428c75a477d9c6a29da2a1cc2306e22baa18bc35b1b8e3ed418b921d213e05442a184eb835e0624ade95591c3e541c05884ea8a871fe4af681211c390c5e1ad8dc704661fe4b0c84ab1206152c2a1877d12921a9c75a955d2ab2237c7078c61062e270a4a4ca431e9628c23bec35b1206371cb0c87f90466150c35e89490a1a1a9c42d8dc923ee2094aae84c322c218ac8ce88df20721df47bf4dc98a1a1af4353885b1f7e47dc6b2cd65104925261ad89031b8e58643fc82330a8612ac2a595532aba556446f8e0f18c20a44b078a0c8a8725246e48317141108ce3fc916f0a1e12ac2a582330a8608f26e4cdc9062e0dc44d98f1f138137265528f4b152d25263ca8ea88a87252477b86b12aba55642a1915d1c1e0fac46682909b8f240c6e394510222554c6e44dd3948629a430d85d920762fcc81a4dc9920604446e4896f0f2a4ec4570837118351e563ca8a1c9b932ea4356958f1835371e1ad81112aa6044475a90f50d5a0c5c53c490382ea04c4088851716b64744aa9890315c22e9c0338c1a8883143422092c7105a0484a9c445188ee4c4c41192e508a21b5a5a7d16f08d64a0c4ea86dd169d114632584509b8b4674ae34db3a5d655c2220d1e32ce6110218bd6dd062e32ca6b2d19d0ef9291e23e85d900da1ccc91044138c364712119c23d0466104c2e190fc9353126c08948db93120afc5204317857e0c5a41cc36f15511e561b88a848d8f3fac3d996d48883124cb26442b8a82110218bc06d0521063e0c78317071626a41ae4317831e062418b838b00561c742a492d706964a0c0ca81210856044436387951206023453c4795949a291c3ca8a448d8f0444607838b06ba240c6b2442b831e06241c5802b0e3a4b5c2a48195220e0d2c2a5916f026a35dc77b8439117a1bfc3638839110610aa363c18f071600ac38e854903124b5c1ae88db1aee12cc0ca910725060d2c18b8d650d8d35deade8d738312065409a842a8d8f45bc235928303124b5c2a58ef7077e10e445e86ff035e031441c89d1138e272428685d907b21b1c1fd4d658242092c1638e89196609bc0358e1d1caa4e8c91c418f871600ac2a4838b031e340624d91910225292e163818706c6531cb1b80c5149629c2331cae1258e533456783bf00da11f46b2418f871600ac38e83172506063c4aa82c706ba340450e90db1426023435386d72c92142423e8a0f104a20ac1af86cf233a437c40d86e70cc6185431584f50e222854af992f29a0325541639623030e0d8ca63963728ba496c5384955a37a26220c7d283071600ac38e831706ba25543eb96230d4e4a644ca808d0dae4ec40c78823104a20ac39887cf233a437c28796292c6a265c039898d193b0e0c16791e892ab4a0c16383950f6243140e7917712aa45bc0888ba9270a2b224aac2c7072a1ecc3e487f10f6246743d787cf04964a0c235848712aa1a9c42f923f2c52216c36b86e7158e13542dbc5b70899255656c8acf00e601b454b82cf19611d5e8958a40862f00ac4aa8317071600ac3ab871c963b023454047578716062496b834b03124b5c1f682f92e463a740909705193a3ad218bcd73071600ac18b90dd093658646658cf30226044485182e309ae0d442fc80890e6a40d218bc02b163a35cc6bb838b1c62332c0808d012506135c1a583512c461a9c0fd88bf159a01b49d88cc315be36cc09093a302ba32e43ab859f0f260c5a6d9c50f032a4d3c08f887b219535de541917715d935ce1c5848c9a034a0c0808ccb196601b45668ce3ac462fe2665ca1b1983588c54048db8862121cb1a94db1a321bf446d4c9d8d3e57b4851495986d62562648c38b16352e4e316847729212c761c5802b16371bc438e4af1a31232924d4c0d7172525668d5851f15e125561c585488faf45dc4cf44d7a2ee2baa246c24b06b912062ec806d08fa135a026c71d005700ac38c804d090218c452d448180561c640268499276245bc5e8404d805601343898719090212343188a5c891b12642468c911589123624c961b22de2f4a015c6310e261f5c015804d0e32482c5fe8955091a28224aaca8500da45dc6598b1d15dd00ae318804d00562c6c01587d7009a255424c848322de062490587d7009a25648d489e31352487c5a449a99352487c5cc49598fae46a490f89d092ab262424c916f0906482c0c48a790222278c35690b11d3100ae3eb9307193a00ac9d88ae080570dac9d88af12d2625644aa851f0f6200ac9c04c9d943a29e42a09367034620d23ebc7d7009a1c6424c8c918312482c8b7848313c60d72607d3b10e612cae7ec8562965332cc58ed21f06952c6e252928093c718942248195008a446cb9b91269353) (ReplayFast.packedGroup 6 0x25ba26bc66309ae0b1c3be84a500024a0c4558a4b94962872455c6a7072a1ecc3f886d70bb247b2331c4d70efa00ac03295f70f661fc4900815d0242049445591770cc522ae35388aa89af129400084410efa332c252800108821df401580650a96460c94184d72c461a9c9358adf07da12ac28790d292df1d2c04c477d894a000401586b9a506175a252c81b088318c415c844121ba12948b7896e88831c4c220802b13c61df435c877d0e261104983917714f51df6015877d13c7482c2eb477d8e26110401580650efa588c8c18a848efb2bbcb108a1e89af135c54044418efa1104252916f057243744b7c35d05d6435c312933513c522de0ca85370fa2003c997483d848610da40dc2b90e391df615c8b1a8ecf520c15744418de20ae438e863108811b56249964288831b54926802b06ca11048ff8a1c88830d9403284408dab00ac2eb82b90de21b523a5c05500b2435236ad20b0e391b1677e88b68baf06242eb80191d1d175e0c48e8f1b02002400b805311c115fe28682d08a871434ae388a1107e13649784441a50a110224fc50f0d8d11061c7904315fd0ae622087190e2e0e6c015849f057258644ab90a30222150c36290dd2c3248a42bf8adf06e225ba2bfd5c7107e1f8c2eb454395024ec460b42b9893e110438b871906b60e941d3839b00560ae42bf85430d8b30649d88a828aff152c2bf45438a862ce49cb877c8a8738d4ab18ade85731c6438b82b9243a372224fc4410e2e1c641cd91d10636127c6118aed18321b0427f83ed2e4a246224fc31b02221c6422090a30736474424f8e3515be0dc4766449f8636044438c844121460e6c8e887170a863b32220c44106b61c5c24f86d50d8a4374b0c92290d4e1d2c30d86e7107e20ec3f187f10ece175e24d85d68ecf30145f845d78a82175c510474b94864ec45ba46c58daa0d6c38c83a5074e00ac2a5857f0daa127c220835b0e321c5c1d283a70056019436286a702221d2c60782bf1f7d1d2e94181110d4e374a362c291138611f436246d5893e11041ad87190e2e0e6c01580652e7e4744235831b0d4e0444362874b0c36437404786e70daa107cabb8ee08e975cfc235839b23a2127c220835b0e2e00ac03286a70d8a186c3739283107a206c36a873117e21764af846d5907e1f8c41d90ab14422b440909231289a2e6a362c29116ea42ac41d95c6893f11041ad87190e2e0e941d3839b0056152c24f8a852762306cb0c857f8a1e1fe49418b56893f5cfc8e8846b15de0c6c24f944f1411127e5c082bf1836044435696b31fa220f41b6881b176a4a0caf892c90e962ff2220c35b08825864015839b12ae1d9c36290dd245215fc35e83a70936043c24f86a72cc620ec3f886d510b61764530449f81b6127a2bfc6bd052223942ec8f190a8215fa3b3c6c50ece11024abc1af020a19ca3b3c4232c320e941d3839b0056126c885810f09f2014c3b38a7912ae4e5c3e88ba7032a0cdc46dc03d27951d9e48c93b10242227c3e881948d8b513c220c35b0e320e941d3839b00561b142208e352506152c58c876724521cc4088857f057e236c5d48fbe8aff0a444728a9f0bb227f2220c39b074e0e94362835b00561c6438b854b25062c64220857f0ecf143c3fc8b568aff29e43b393970afe2e9a58cc189213e0154747444189664ec422046c586b61b148e88517250658d418d849f02221cc458c82bf0d4e3a6258cc2910de62d9a362c35b0d891d6615f90f48d8b474428b96350d8a0c6c3988c0316e62b8415f861b06e23b7a362c5172c6a4a0c2a08b192c8e20d441e91b510361b145a7899e8d8b47f41b887590dea2e8435d92c90d892c661488b192e4a21025abd1150956027c04c930300aa459a24fc54109fe571c24f88350bb246d49719523158d2d3e5c98ad891a3151c4684b19954a2a2e0338b488ecf4ec43988c030ece2b8215cc2b907d9236e35e86a72a46211c424919d0fe2598c91082908aff58d4a6d84e109c613948ab90d0888304445408a790f2a236c3568fd082a32c640448a8a805700ac0a88d00862f296c0448a10831f20943c99195009b048470f402b805601342aa800102a2063c18b89df12fa27145ab873106961a9c17c8d772bda441c80044398a8215fa18bc02b031e054402680010aaa0d2c1ae8db322de06242a58d772bda3bdc41c91070872099445e86ff2e1100ae026800102a2063c015831717b629644ee8ac12c422f3c2878441177a4404b1a8bc6969b4ec45e849039b6a344407b8fe290074bac925962117710c5e0c78151009a0004401835106960d74941890313be275435385d9062e1b5c287916f104658d45a7846b0f9e275c28e83d9236e1134062862b2bfd240e0c78151009a0004401835106ba0b3c941800106961b3c2a591a7120612ac28796351efa44b4962818d01620e0c620853a92074bac0888cc31ab203dc74c44f594b628444be86a72506294423e85d90dae208c41287cf233a4924373851d0c2a13d45a68a529007063c0a8804d00020d746ed92831006264c4ef89d50d821a9c2ec89c5062e1b5c287916f104658d45a7846b0f9e275c28e8f81193a269a401d28302a200ac0c7835d1072240c40182cf052617e49288cfb19f2192c67e4ddb94b625f435392831072294492d8a53059e1b6c5114dd98bb2375e93795c69b9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c44d4ba18a7e01ac3ad4b93858a29ea182c3050fb11d6e283813d0eb64da25abc5df14c911a600380db08d1202e4058aee8ce30334121867090174a843f981a310162ad249cc0151271100e23f82c508052cae35f925e880701bc2ee8b2b288e100a5a7c2c526dd11a62ba846894d729ac80f4b4d88ea2f1a595d21b08f2177466a4b1d858a2c6e6bc8a7a9633192c7f04b0fa87a042a364c4e30d92473a53dd22f1d151aae31d92be8183093c060436986d21aaa24fc2df093d29ce01492b894d70e6c7dc43ef8a320fba525c02b0e4928de015946493c7081c7ad499986864b220a7c375029d255e0158e8a85ff161c17f492d9af6359a016c1ff0059238eb1981c891570394003932a90374facac18d628c1b4b2c0f3860d0551202e40591fc89471434adb408b89460b840459678902b1a943f247b1849622c4ac187a88efb0e9c45846fb9dea3c9ca1046f99ae2360c79146b99afa097c782408b8946022a0d5c1ab0722001a06cca9d09e603622fec38523a116de29f96cb08e652da2bfc3850071150e34f96a489eb14fc74f96ca89af3a141d38e7487870f0c774449f8c760df45b087150c760df49b8931d0c7d117e1be86f90c762d82220c3352d9510ae35686a714f10e4632295d0862f286c9d88ade857f127c39841ada2d2326a0c2c20119c1059e08890f51dd500ae015945f00564ad40158c7702ce260c1ad94150222061487a81ad131225fc4c389790bb2186c8448bf321190ae60369182830b059c4c1802b282a0d6c26b802b282a044477588e5057e35e475b416782ce06144c4802b18ee25fc2b385650932143c4c38dd90e6106b640d8c0e830b00ac0b385650a1e303a0b3c18502ce06b40158c7714a2296c2ec881b1bae29520d6c167030a00ac52c84990882294c96d8a5518ee15fc5284167857206140b381ad149600ac63b81850572059c0d682c7115506b601585650312139493c416785720b1c0c2802b18ee06b40b38317072213d4538876914e50e4650e8a15090e10c496d842b142d0c5e5348a130ed2299a0b3c2c7005631dc23b8317072226e40b38a848723287c40a8a1c862f29a44dc8a12835b0ae40c2802b0ace15940c4848709ca143c0d6835f062e29c4539954714d50c5e1af82c707220d7c3d787b1146e46742fe8a8485730c5c0c2802b08be0ae42db8543198116de0158c77143a284c50d8a15093211c496d88e3142d117e2b3856508be126428783ed1502401453b4317805650540c2802b062e1bec24c8a8315024a44aa38a768aff0444238802b0d5a41fa18bc5670aca062424c84e50a1e06b45418a77161e2a020d5c3830c7d06160d58185005631dc18b806d09ea206c08892eb1a42027c6c094611c220d74167877d1b8513d60158998862f00ac63b8ab9177e14344108bc10572206c2bf41ab8056159428786b9030a06ac036811125d634820d5c02b0aca13940c481ad0a1e159c243818509ea31dc5df8bb717720c5c1c38bc0830b06ac0c285b709e9206e01594148b6f056c03685b7027a01b4285928b2bed16de015941512ad056e036850b02b506ae27a802b18ee06140d582b9058e0d7412596972bee1ecc90087f10f6246743d787cf159e2b1cb148db910b61a9c23b84d50dce16dc36b41ab830a13d4163802b18ee57dc3d987f12d2e2b443e68ace830b13d4015856509ca06240d6818503550ae601582b8900738443bec0ed1fed1bee01585668aff2ae45df8bb7177204f435492e9024a147c93490b5227d150e015939e8467534c11944f58056159c24c85650a1e135e85193f8894b1f24039448f827a01b497c44418056123a18bc62d0afd0ae632280be82b711f4afb8ec90bb23fec3d9402b8882056c15c802b289e126c59583168057110415c815b09ae000401584a514b21ae427a44d790361296220815b05721c4c24c973f14b629749838e3514a91106220815b05725864252808916991296220849b2c320ae40ad8b2b12891106220815902b60ae401580650a961c7425284d70a1e4454a58928301324bb400b80590e96434435d86fb0d9a1b248e792a30242064c92b88bd0d3e491226bc15b057200ac03284d713be150c39844d7894a04f40ad82b90056019426b92f917a1135e01580650572056c22084d72506200a26bd183179d129601581590d7211040ad82b915822b0c4c986a72506492c55c4441805605644f1871302b60ae4032930708822d344a2813d0a1a1af4a99444197a6586c562415b857211042a4815b09ae129438e802b14f64374885849b0846586445b84e309ca04449f1803d18ea50e487792b3125a0d2c58c8a7914ce29c4356877c9633437404486a714261df450a4a7b8a921c746658555163a0fb2496c38312591df6237902c82b70ae4252877d09ae437401580652216126c211961909f222dc0888121007a4acc0ad8957027a057c3aa90ff2399255e8c18ae082b7437404486a702b63b648108ac8916f065445b853700124cba252c4d7171612923bec4d7088200ac032877d2306586460b477d8056110426b82b90efa019404491832c322b7a3bec0650312255c1af838f0f6648048ec815c89af1294000877d09ae255426b877d0fae588c0158065094a00043be84d710b2215c046854313221cc4367850f222a1d2c04c86d58a961b52331c50f222a) (ReplayFast.packedGroup 6 0x30745fa84a5180d033e03b8341041654a409082e706b656045408a7f029a29e49fd801d025a216c067815514ce549c281861513f10d361a683af08d228145758ba1183911a653d82c51402267c283853f0eb61f943e2869f23c50ebe5408b9313110d361a693b1182e1cc46098ae100d611fc29f87fa869b2a0453c898913ca29fa105c20b069a54a41738077067e0d04251420b84160d34a94812105ce0d6cac08077067e0ebc9d8846910b617e4442873524063b92234cb2d24062a421d7c20b069a54a409082e706b6560403b833f049620449fd801d025a0664b5a853910b617e40aa952706ea0ebc38d96eb08d20a7c14c96c910f6430432f80e90d4e22147e68dfb28aa3daa32fc5db0cbd0556096833f0ef654f4b378ecf23ae055427183752ae5197e286861506ea0ebc38d96eb0c560a7c085810f00ca11ac32f881f1032458c3f8927502c52216353905f20c256c4884871b10f65b2242dd58110a120461a6807700ff0d04a948c752d620b9c1ad95811cbe0cfc0cc8c5300fe14b486581130a3617e4021848b0f33201c3fe420b869a54a41738077067e0d0410584a3ac32437463a92c31351082e1a6952902420b9c1ad958100ee0cfc1a0820b145628b429f9585107e46e48ea8a2924362144512420b869a54a409082e706b6560403b833f0682082c2518a7d0d4e561441d88510fe2596c53244a38bb6214457c420b8682082c51a91b914ed0d36251850d069a01dc19f834106b61e64b7a941522de0ea4408885b110a2a5454c86a723ee18b42438a8e910b208459d92830d4e492c591485b931a24544da48118a1e204442d86a7113a4a0cb1a8acd0db62b5a42dc06b0a1e152c09e92670e6e20bc42d8cb50d763b2a408c50d110a26744d086a70bb657ec8fb8d651021221644285db0bbe4a0c4f448858a1a49fc941809f0bf227b40388d068f330d6c08886a71d89128e1a68077067e0d041ad84a312ea286c505889d0bb60ea46eb9415142d128e1a68077067e0d0418c835b09465bd4a0a839f07521e64456889d110a28c2456c885150522762ed82c5102122169418371013e2e3a408c6a718811e6667d89871316176c94183712c75128e1a68077067e0d0408884a30f3229dc516928316ae375a3ccc33f06821e64514928329aa375a3ccc35b058a1a9c833854387523f32251c33f06820c643988ccb19f50d361a680770a860cfc92984a315ca266c58e8a9289470cfc1ad9253094627fc59987c114f603b46a544a38d4e04f419f835b104229ec15a84a3260a492c46988d5166e2c7c2a786cf079a4b1cb5a82432b65128e4d794d1105a458ca0284a302424b1c4f3454380ee0d0418c835b24a626145838b9314f90d3603b833f069a494c353854318062a4a2a1d3b1027a1cc4596930518210d36929820b86820c645838a7518b629f203bc35b04162b8c3cc807705ce54a49fd801d2c325604090812d220e0d345268ab524062eb21a6c34d05f233f41cf889d118a55a203bc79915c6082c1ad8077149a2ad49208543175a5bd466a8bb48a8729344e885071022480c5cc81212186444a03bc79915c6082c03b85432dea22149cb8aee910b50541cf835b024622722a1d6f5143a019c54240778f32082c9ee8ae300ee46945758ae7133e141c29f847f10225b3456787f50fee467490081610a861ba203bca1d1502262453f807726211e66571820b06b61e641739529003a5864ac08121025a0d3450788850a1a23f455888ad0a7e56149db8a4e91fb082c3cc82e706b62b8c00e96192b0254a4096834d0242283c442920311fa4fdcb644885910a2924ac293b70a0a14fc527c83f277a044a507d3a716151e66571820b0f320fb458096f522de11ac507850d149e2adc35391f70c5618b4a6d8aac949f143494186a7149e20849258b9a949f52349e189d2941f143c5078a4f2a46212494186dd14892c063cc8b0124a62ac2580c20b0f320fb4587813d0a1a2b8c35387e5139a20849258baf172a4b1c58095b5024213545ce8161018e11dc9474b0fa4a629223ccc35b02460be43cc4b0bac263402571c20b28511eae6e3810a80ff125c03f40cf914611cca4580cf14e1082e1ad820b02620672211d4e32195082e1a2835b04160004a2f9045073e0ea409187ab2a525bec2119581151304ac29347ab82221eac5d189d116160fb449582c51f99048e883812306011eae3d586a707da3f348238ae313220b145444ae3a91a0dc41628b0c8f571afc36084cf11422b8a105c34506b61eac68682e72a520484883816d161e044c235820b174649ec5d34ba385f2044444e8ba92011082e969961307da2c1429f820a8f572e8c5d6941915ce304c0c3836d0a821ab43d54ba382b2359c58383ed18b62e8a6b3c6bf0d82228456e4d1182420672686c11106b6494c686892b1d8934368d28aeb133e27945704d01943229243608a7e99fb402c8838e44960f2c1c19f834514912c1e5158341160d33ee4bb8341134933561b892609997261c4c48c5b8bb6375a267c36f2726133c9e14c419f9a559c7e3420998b60824655820f1cb5306e6208c1b2e2a49b2168c4ff05a132767e98d0d01ee36aa620cc1b19a607f46704c1b99ea5c547894c0f887e09fa601c99b15ba01ac8c14bf3a2ca1f32105c5050d4e4c5a104cc5b0416082465e489b9ede)) (q (ReplayFast.packedGroup 6 0x234c4288b5f122a2dec1bc86cf05ba4df4b568b7716d211bc7c084c7067e25a40a7918f09ca15ec8ae8695229a5632068c0cb0d822a82065c38f056e28f470f80cb00ca0484286813902a6058c5a38737105e544a065c38f031206640a98b471c3e048406593f111a5032e0a98b4711ce23a40c789bd056e28f470f90d90a1a3934a8380d101960d7c08582b5073200dc35390e4871f427c1af82b7147a0bc45bd855523de2d1c0468036856f063c4de88e711d22cfc5bc8aa1031e26f447388e901124d0c469923109fe2d1c48c8341024247020c7c2b7031e00dc1b08535168d0ade0c78037056e28f429a8b47071e0c7c5bc42b7856e5d0444e4535856e155444e42b79542238c5a3818f006e0d8c0c387f9113a03a41c194e5056e531c06280c716d20e4432296eb0a6a0d742328e4f1f85238e0c78c45006d22765bd818f006e49345bc418f91c628f444e8b4716f2143435386c12a26063c550489d91c628f490e8aa116f220845bd93b10d4e234c44e88ef25a23bac36f9351229e0f3c97948efa43a2a844108b7b06ea04f438a83a516ee4c1492584c716be54ac8c7489d96f2238c51e921d154220845bd8ec71d4e1c5419f83a916ee227426348e391c62a845d2921d06b6234c5a38b7b15e247f2471cb790d822d1c1a096f30296234c27f8ca5123220d441d8121236a05d40bc952300ca14645bd8b5f127647e438a8b7682d7061c0b548298d3e1ba23fcd17714791faea8a87552ca51e6608888e51dd51d761b8954311b91b7629f882886ab147c1aa415b9226056a11cd0d92d91056e0ad88d283db5414af188490d3e48044a595ec82b7056c2878291282a45bc235849b2cd258d44df898f1376588c01b86dd0e2e06944e1415b86360a4411c96f5047207b401b815b141a15540468a3282b700dc0ad850f00da08e41f581ed01d21e643ae8aa28f3300ac3fc423987d607b4074802b04721e6403687eb154e1fe62eb8cb48fd707b411c87eb15460b9c92680368fd708e43cc850f0fd6404c2678b388fd70b9c03683eb01d2175c5944799a60e28fa11cc1ed0a1e192411c8a0d20261bce440887f1aad08e62879635000e1924a0a871d03da235409082390fd623bc6ab8aa684732db435e8a4683db143cb1180372dea0a440f6831b2c6a08e42ec86f300da440496a8b428de7290c3798a388473588c01b831b03da0b9cb7a850f147e2dfc55783ec83db588c01b829107d61fe48b782e70a1e1594074854b09565bccb1a81ed098e027c2fd90f100de33e41d4879883db588c01b833f2de60a441f587f922de0b9c2878565296203a4015854b095658d446a812d026a0664347818d11fa238c0f68017258208e20f6c33f004a10040f695a92b460e8498148fdaaba5aaa46ac02b0339234e47e8b7511a6235454f836b249e2dca46ac8d516de244e01593e491a700dc47e8b7511aa2dbc5b986bd0522234c398898316e21bcc5b384872e7e3b2451d48fd91aa2dbc47e803723e21c5c0008291153e159c51d88d30e62121c8808b6691fb23545b7802b000228ec47e8a9f03120a440cb85550a1604848738b4491fb23545b7800122ee28ea46ad25316e5234e5b788ad80565c9a405c2b510162042442c1312739216e68d81ff1eed1fee3fd8cba8c9b19443268f411ee607fc68a481faa1e3fd4843865d20f9206640c8fdd1fce19347f448199032195c3288fee90332c647ef4811a936195432d90809017194c32e90788ff73e8479f8f7120fa33646db47c5a912315a219c4330889046608c8e848f4f0dd44cc460d80ee0b5c3064795861639523add41721c11d4e19f956a8e6b395c58d471989ca25a2380d0cd1df5197e3be90c68b9b398c774825f1ab5150eb5c8a06892314fc3ad433b892254fa199c14b06760cca061c00d0046046c06144a581b6429a251c3ab2b2a0eca234c3b923c2001a215c5130ef6501ca9e86a08847073c56f437fa76230420d6cca50e61033e06791b081e337bc0d680f101ee34ca0cdc19b0c4a4cd21adc37f23a101de1ad80771d4d0ebe35386ad18250d3632b8fc6865b045c27b42e9810a5512040c0811ff1082e01596d282ab11f45a7407f8ea6237203bd72900ee0cfc03f407780ee0ba41ad807f01560d1410593f302aa0b9c5738ae9099e2ac20aac53f02aa141c929880a8417082c03f80ab068a01dc1ad832d05ce55f4930432d9a22480c0aa42e78e325052105c35b00ee0ba49f941558a7e494c50e91c31509033e09883cd084501fe03b82e906b61894998880c80ef5ca403f820b00ee0cfc1a0835b019e2a5c517813d23362cc4b7a8cd51679033e03f820b00ee0cfc1a0835b019e0d6c17395292c324374ac081992d6231d42fc90cb2586010c0858dc704ed033e0678aeb1d8e498438b83711845033e1a080cf02aa50541d483411cbe0cfc196899f00d60b14941809f19d50cb658e941507520e7cb7a850f14120dc4489832b065a17320aad3b1163a1cc2067ca8113120b1406796f5282a1e541cf9218819f044453c842b0a864a5203fc20b00ee0cfc1a0807f152e2cd45179203024254a203fc20b00ee0cfc1a0835b069a0b9ca948e5f019e01fc9fd801d03325ad442d81810a5a08fc0aa85f92a4e3c2430a92c300ae0dd40698ec70562043c38d87010c8a11ac43d90f305ee13e41ac89f90f4e) (q (ReplayFast.packedGroup 6 0x6944ad82fb107e1b9a0d2c5870aea1abc2be85f1034a1c948448dc3014214fc28284530aae07ec3fa919d04c6571c4a94263877241c42c9824b0bb2242c43283c100760b1c0538f4d1fee098c7d640a1a94206942348869123606444b082c712ca02842c385750d5e1c947fb85830afa18a41338273052242b466d9088834b06941ad8965014201dc2c385750d5e001c2c1857d032218a4448848529690d6e03b80370c3606444b041a580ee52f403b85830aea06443148037112211ac0d2861b12d6254c9b58dc50fe9069629f81a512d6254c22786e526d506961ad895b034a21ca1adc53f0a0a155c3fa919d2d950d564018dc285a70b4c01b42c58a7e4962148c00707720ef49e9428d8056066213ed4a108861224314427b8d3a08e613d8036839f001c1dc83bd1535069627d84f48323001c244863d1ae904ee73d92171d15034629b84930885032e13e942b006d01362a795d8806f0134068803701960d04b79811111ca3ad2065c0d1006e013409d80cb24a606441ad8b808323032c9298291154903461c5835d01a10136068804d06b90586282807186c25b5417c87af0f6a1e8c8ea83552541013606581910196141cb1387f7240201c49298b4905220504552804d02c101c690e80cb0a0e589c3fa90c5039e234c3fb92010fe643fc92987e5154a1a7c09e81870922068403280c523c62d8c91680711382131c176810a8253129408540d181a204a44698239287622141dc81a5051a00dc09488d30472474c34f818f01950a3609488d3047204c4b7981230519063e29f852282531ab40658d1110250346094813b019603440c4853f058a290c0c791b10fea5af446942c581a25d0411c417f86c21e5a068c0cb02fe032c0689253052346945a4428d9f32049a068c23901960a3406886cf29ca0e0c26382c5103a00dc0ce8fcf114e4c3c422428d81a20a4414680370dba032a148c0cb24a62df211cc129019606469298a4081a3032c0c888d301a206720c8c13b0252290c06591d324ba1a7c5b285030fc9063e09d80cb21425afc469925d16c904a606585072c4e1fd486281910196063c9298377027a04a411c80370522032c28396270fee48041bc89c111d623b4a2596c9067e3e0c0b28d35098d063e0948239006e0a4406585072c4e1fdc3e487f321fe063c09e8b55030e0e3c0d080c526fa032c29f8b6b16fa4c94ada8431098e100c5b1438f827a032c2838129047200dc14896270fee48041bc92670ea6131a1bbc129047200dc0c7d21d031d0a4609d80cb24a62e0211cc2391f1a032a11cc36306be04a4b9d818e825304a492980ca825304a49f28aa482532d2409480ca8323073c469413b8276032c0adc53f238504ee0ad813a831f032c0bfd2531549056e0c789cf1c3e0484065815b0a0e589c3fb9201027304e40b0415b831206540ad88d3031e436472680e9033e04c4096888110fe00940c88153146605fc89c418f852200dc11c815b11a60e3c0c78376871f08e4065971f2e4225e451c847514821af45a84377a35228ca148c23902b6234c5d286f284730a4490e815b11a608e41b4c1890bfe001c6ab42918522032c2839374852300dc2a8836502b6234c06589c111d623b41b491bb16922bfc235847b0d76590c5b14239a72e23620d2c8a92686263a0c7c35d110905fe1c5815b11a646cc423919d02fe220443f8a0d12f20d7411c417f819614fc0ad88d31052474a0add4cf019501ee24e8e7723ea01ec8d188b68277032c8e38aa481a304840a640cb819604ec0ad837702424f1c065817f006e03440c7898316fd063e065813b02b60ddc0908a21218a20943f090df0d4a06940c7817f006e0a44068847d1656217c92f8b4b1486135428b94bf16b50dde46a80ca85cf0dc4aa3413b819605fc01b80d117020b9c5528377148204eca268a8a8277032c0bf803706ee29045a08b7d0a2e0b9c552813b11a615040688b81034a063c148812111ca12e43ed87cf2c6a2dac063862d17610dde06582e7154a04ec469818f091e0a42173c13b11a6032c0bf8037031248d41bb8a410f422d2209dc0cb02fe00dc0688b810636290409d8aa503120ddc9cb8b4882770e3c0c780cb02fe00dc1738b7d22de03445c0813b08990e3e06580d1170200ac9f2837115490696065829109fa142428588d3063629020c7c0cb02fe00dc14880d1130622b44e189c1137e1af40ad925f10461fc48da81a525b259d44dd417f8196063c0bf88ad138105fe0bf80cb031e0e3c3188a40871f14d4292838f027a42a4b4945258522032a0bfc0cb052214d40c7838b019615245208b7d01a20e3c68c846b02fe11362438b6a82ff0dac31683d90dee05fc42585250fa6113229ac18f154a244c0654481a76622ac0d7438f831e03445c0418f831e0e3c065815b01a200ac8bb95c7154e20fc0c487e32cba065a0c7c18f01950e3e065815b0a8213fc41b838b01a2032c52182b78a2e59a42a4418f9c6a056a068c0cb01a200dc0c78713056e33cc0008757071e45dc552438f8522056c35296230bb21b5c415882d115a437c8b18481131d0ade000802b03121554148819702420adc5a483610ea2290215bd3a502b5063e065802b282a2394088906681a3032cb7a87170f31032e15b8b7901962a843fc8037031e26f451e850d11ce03445a393b10d4e) (ReplayFast.packedGroup 6 0x31e210bd68b03935b644ed403b9e5200ec81440bb989e31c41858c64803301dc264801923ba182c1cd80370cbe178410b4019803201dc01b80bb0efa132205dc07722ba476c00c84c7006e331ca8c8e831c560e3424740a380560eba00cc0770c1618a42d5858f11be21ac44984c90736131c5928037071600ac38d854f2b06337c7868013014602bc8fd80190966392c45e84e1066e1bf485d952d039207e407481fb1afe13d412c84eb059613f401a80bb22220f1227ecf390ca63cea275c78d0e8602ec01a8eaa803301dc30586292b06132443581951e1a0e6c015871b11be224c2638b25006e073c9f1917309d600646bf84f504b239843ac90a289eb35846c9830b1b1113aeac180130a9e182c0fc952d0dfa12ec6bf8c4f04b230ca264c07722ba453c26444d78a762bec2a7864689ab315c61c825918c5132603b84c9098e457401b86f910d613540ca44c9898e224c03b80370233046474d44c780ee131c16b9416898f01dc8ae84c72a6e0e9c7b095911c81131e03b915d098e55342488629219a182c25c44c7874e01dc8ae8037198e131c26484bf09ab56447b044c99c9613ac314860b0f89131e663886b09730e9c15a8077006e356c731825309ad12468a784c8871b0c341c6448f9e5634ea10bc9f7042e0aaa244c3d721ed12169388e8888d30c3475a435d80ee0d72229ce3d1ffe0c3481d444f852e042a226d7051c81100e7178d3684bf1e1461a425b84b6097c7f8825904b50ef62968194877701dc66b803687730964637425b9b7a096c6c243a19afe3c547878d93061635821c6d4271f5d0d7616b8544862724b48b88f1084fb1a0410e424d85aa0d720e7c27d049a248c126827d0626221c0e781bd038656f429f86a7071a4b9a189c24d04fa073c35395bd037a070c8e98911071a204a13ec27d049a0d741d0831284f309e401b43a1838206f431282d504f10e768e98730872b1414af0438dae663a8a189c39d039e0c4c1c683950a7e2e2cba088990306214a1c6c39d049a073c18983950a7e154c0e081bd037e070c39083a1011a0be44b88f891e363d748fe8847109e46743db86eb071a36340fe86ec87430e740e783130742484c44143a1873a051c0e78313072a14fcb8f83ed139e060c42e439586be0d841b2839523a222921cac3772e82220a189c53f0a0e4cb4b1392530f5a3e1c3ff89710f6e0ddc1ca83ed058e0c4a1cec1cf0dba073c92988c2871f052c19e435b9cc63a941858eea86270d7c1b0923b10b9073e18981cf06b60e3c45d837711f602344b1438f86c6493c4b143778d9e06fc0e1838502a60cf21adc24d122e0c4e015827d8b1206f42bb81c30d624e620e7c24d0626073c13e835b06ee22bc15a89230d7a460444385172e7e58d4b348493121a2474871890886ef24041268887272e487c4784313839e09f4189835b122609341bb838f10f25cfca2f86850e390e3e17888c286ef09f41ad8313039e0ad41bb9697056a0e3ca2f9501113d0e3e342838e86ef073c15a9697062609f41bb838fae7e493c44f437784fa09340078377146e1524429437786b609f41bb88991372121c4474377805616240de857703864e6409381310d690b3e167803686b709f41ad89050056070c70c435b849a0c4c13e81cf243e231c49482b5030e44dc45285172e7e517c342897112da022443a96352c6e251a189c27d005609340e1835f062624a431a8363120a5cec463431384fa09341b2836f06e223c490f88ae84fb093448b896706ca259c0e782b5049a245c1c687af236a23744b141cf849a09f40e081bd06b600dc13c86150c4a259c48b83650e42257c1bb82c710ce073c18988fb07124e5c5d5889486ef06f40e18f131f6e0c2c8d0435b838206f44584313a426258ca8688ba85f71e7c2ad427d8056098e0e081bd2b020a42126c24d04c60e6c1d38077038206fc13e8f75055509f61268263074a0e9c03b8037038206f463041cf838206fc0e7426384c601dc01b81c1037a1be2131d53b049b01dc01b81c1038609342c281bd0aee0bec131827d16a63c5c12a911f200d0bee0e081bd00ee0a469f58036849b01dc01b8589038206f40e182911c7209341cf914f0fb10a461d0824d80ee00dc0e081bd1e6a3e6c6ce824d073a29aa13ec26306a6405c1d4904884c707040e18f8b07522d4a0e7d4d701b60aa20d2c02b273906466a48eab1d62203c73c4181800e07049bf40a1a82e09ea047c0072645008e003807700f62c9200cc0071eca023c095812f2a91004603c8181121d001e2ba857d014252c428881910be209f41dc800723c252cc00880190132139413181a50046433c7718ed5198a0fdc48596231169008e05094b109f23ed413181a50046390c48d4023839e064413e83b9000e478413181a50022008c2c58e9b115638c4163831310b1073e2c38023039e0c1cad894a104fa09cc13893d084fb02847da8263000e0eec39286390e3d098e131807701420ee400885830afa15d400c943b29623ed41ad88970a2224c4a5e819110d2026431485f119b601b468a4263a4a606920e7c00707720ef42c1857504f9069605083b92b6213240908fb512ca14fca588511126e1394a1d88a3000e480c39e88c500da2a7443940a1839e06442c18575294218a430a80a1000e0ee400883bd23c20a44997846b0e8e)))) (q (q (ReplayFast.packedGroup 6 0xe9c1d2870b2dfa1be21d3c58307da1b3c267837900ee00dc00c88cd0ed647243068862803b01dc01b801d00f6206a1acc359183a0d0453e858307da133c3539621182201dc01b8ec51d4e557446f833f0f761cd21acc4cf00ee00dc1ac83a5074e166e00c858d890a3ac21acc4cf0b062ce4572834114fa27fc1ac8c1f104230721acc4cf0b060fb41ba834114fa1b3c385957f0dbe18bc60e814f0f822cca1a0c58307da133cb798c11243a2b941a08c1f194a20d48da952318390d06267858307da3f3c60e86a705ee229c03b803706822b940c396f31276304408884ff2b8e246441a81210f4606740ba835900320e9c781823f1e91160e267858d14fa26b42c1458d899e257c3d08c1106d2160a2c5c37d098916261ba83ec899f133c1f68bd5011a30722c1d1a515c9133e2678c1f0b061554572458397aa0d8c2c1458791561492267c58714fa1624b8f83ed099e30722c4cbd506ca160c572458797aa0d941788c1c8b07493c60e457d829a26b40bcc5490e4905360a68ae500020c6c5768adf1c6a2baa0a6c57d1582008c4ce8aeb0b062b7cb0983ed02960d040a6927b024211ec0bc85191599160eb79859a8afb15f4000838b0e4915f6648838b15da25b498c8721034a15de097812b115515d603b8037116230bc61684ba8ab701dc3d480368a8b441cb82838c8a6b0e34860801e809b061c3ae4007800e0132067c007019d037e00380de8117001c045449f800e127a294c0070da9149e00394108a4b001c47041b3800e06ca291c00722a5145e003863289fb001c83a44c9800e3e3a262c0070c7d128e00388b88827001c6434401800e1e721f7c00709890eee00392428767001c9df439f800e1f421cdc00729f50d1600395068667001c2004313800e5b22179c007241d0bb600385e88577001c8d14291800e477a13ec00723d5096e00390ca84ab001c41340a1800e1632012c0070049021e640839f18d5020e00388ad00ee00dc0e78083010e02841dd81d70df21c6c24e966d1cee014c3e8819503f21a9c18941f9800e073c08884c12a81075e17981d58746131a09fc13f2d1e095435c40a1800e020c0e788ad004601dc86691e1014211242239671092e14bc2948537086a1c6c0ca9327212a010c176856f0ae64fdc012950707d2045c055851b09ee0ec41ba86d2814301dc86681cf198e505c7a2801922ba1244055408780ee337c04390cd088e110c24e8892810f01dc66f88ad006e0b74043958326761c6c37d4087800e073c456802300ee00dc009800b0036033492181372cda12ac38d86fb09aa12ec8ae860e810701dc01b8199031a01ec16e881a80f70674acb90cd1019008e011834500f5008e0e7808f0106008c03d8b3102221ab46c58ec48107020c011815900ee00dc0e7808f010e01ec1a08b0507da24ac27f96b30a8238d441f883b161a47543f187f1000212dc36b8b07077e17442ec936b160611acb224087a89e008c04181cf011e021c0508077006e104c59640a196662cbc000923509fe2cec1b98a94810f073c04780830046021c59780a124622a52050c007167d021e03b8087006d023e0039342810f141435f861b0a7e1bba041c1cf000e0bcc9a180a080f7001c043812f039e023c90a8007010e073c098808300f6023c16e83ab0766052428b9594811f0b74003808f0026021c0e7812f1511023e00382dd010e073c8d18131086a023c050d37300f5023e043812f026201dc01b80191cd2111c88d83d52746232478683a0810f001c0e7934300ee3d9485f81110719008e16e802280c315dc84b402380ee01840fd80a1282e008c1a08087074a023c01b86f90c1621ac314819503f22bf2050c061010e0e9403b80370df6008c0308341010e01dc1d2808f03f600dc88687811e024aac0eb86a10ade42cc44d90a3057633d47ac82071fd9023e0fd808e810f008c0fd8087011f3ef42fc408783f601dc04396fb03a9021e0438061257a1eaa043c1fb00ee028414840618046513c251800700c20e6c0e781fb00ee357c0118037268613244648cdf0536111c08594450a45018600381cf03f601dc6af8023005600dc1d8801900c21ca49a188c919be0a5c2238e690216021c1ea81f91e1a3f3c38d4061804600641d881fb00ee357c03b80371192337c2228e690bf5008e179802306820dd41d8808f0d0201820a2c25b2849023e03b8023068207ec17990bf0e7d0186011834105e601dc1ba8333006e044c0878087052e1b12011c1cf004601840a2827d074a0bcc1f78c1b02da023a1f7c2972cd907e62b785710492004c0fc427d80ee01840a282f3006e008c1d286f8828b01dc17981fb006e15143ad406185e607ec03b80610a8a0282030c06105e601dc776803680c30bcc27e402385e6073c0118175021604bc09584a48047001c0fd8077028a018413e83ef217e073c179803718524d0c2bd84c300460c0c1d0427d800e07ec0e782f32902002400980150a4d051600381450a32144c0e7807a828b01dc0fd90bf05e61ca462681cf26e609f400394f505e601dc01b810f298203340438527049212c40a288c90b4217da291c2950e5113f603b803727d6358c305867b11ae092227ac02b0e4113ae1f585f4891f545c5dd8bc508de2f521d7c7211b210e3670d8eb5061e395200fc01f1c350cde015854f0e42) (ReplayFast.packedGroup 6 0x31c315861500562ba41b286f7108e467437386a715cd035e0158ae90c4e280a01dc21d0c0a0924323857b0dc6092410e80d70056007430286470b9218ac13682730c2a0cdc153803b073e11d450391c714090e7e60691c718150cde015801d05520d7ca45853f0dd620d48da86f70a85035e10e86050492191c01580770e4211ac13a827301ae0a9c08782a70af6024c1c083032632130cb8d8f6081af087430282490c8e15ec03b826d04e6073c3b3803b0126154407080dd0312035c36184ab068a44d424840d788fe11cc4f991c713e9024e0158671018e148c23f8473132d00ee124826d043a181413987670c8e17242e385bd005601dc390846b04ea073c06b80d308da0cdc26e84df007610941e5825b226900ee28c83eb00ee024c20c83510e5200ea19bc0d3039e108421483cb01260244252835109620cdc1cf9134843b01dc31d8a4b04391b160158a93018e2c52361c02b00ee148c8e886b908ee1cc49d889848d7300ac5ff93b114d919c63388bc508ee276a338c47f08e6275a291c67108ee0b0210ec1630c7619140e7802b00ee06ac291821d0d722bd4015929d08e646945c246b9957e2aec2398ac0843b01dc322863b039e148c23684c5054e06ac23582730056031c35c86c30ce211dc160821d021a024404983468d8711ac23f8473132e2ab40868091265a285235cc46b003a0fb456b8475265a26743e5808288db00ac24780c70d720074566846d15ad1ae601586b90ce211bc56546b988f211cc563421d8c0a09b413a8273039e36547c881631e5200cc7e081ab098a1aac10e82a71ec637cc3f38741228d19c60158ad5018e2f12160c02b1336031c4ed424d80561c8cb8940c78dba0d8c927802b0d7200ac0e791a5175a031c04783630d6a044476683830ce1031e01591a5175a0e2c50080c705822cd41a194e51829031e0158363030e0e2c50091a5175a531c0638c070ce200ac36783830c8a3a34126870e8d7345dc53f46718ce2308235ac69f23a6028a357c1312d311a761c482b08ce30d8c8ff42d585aa044a32fc2bb032918feaae81d28c7354443984635826a4d3a319c69f23a62ea2317c5910b72081c2f145ff8b5a17fa314c81910161964408462781ae043a310c5cf0141164e2c983f713c502de12180b68107020c310801c8107020c4898a1a8c4b428435695ea8107188400e86250c4e0fb40418a832aaa14e414646278d822a02312ccc114b11836356815a8107020c52c924d1501020e37886210105056e378815b003a020c2a48a770a1e404a0adc60d14ee056cb8f8ade8c1b18348e9869f24ba51243f24621a4a62a02306d1c71501092e12588ce8bff092c89e40618496018203dc24b00f500de41e80368bf7092c40d45f78ce200da0cdc19b006d17d6607803680ef01dc01b45f184962c922f4c24b22b913f627e80368bc3092c85b45d78d8600da2c4c24b1e19160e77980368afb092cb5745218496383a25dc24b0975142e12591dc8a13092c4db44e18496560a26dc24b264d133e12591188873092c4fb43a784961e021bfc24b20190de612596fc86eb58b401b43738496237a1acd641006d0d061259416867f092c9f4431b84964252175c24b22190b9e1258cde85cb188401b427584ea00da138c271006d07460e8803683bb092c0ee427384e600da137c26f006d0b8e12590ae84db09b401b426b84d600da134c269006d099e1338036848b091401b426584ca00da121c243006d076612581d885ab0bac01b427f85ca00da13bc2d5006d0926312803683a7092c12441a784fe00da0b1c627006d053e0e98036828309dc01b4101849618a2066c2e3006d021e041801d0e3a4ad438e89dd140e281435e8a05020250540d293ad0e61020e00e88ad0106281c5028087130e0c6c0d34087803a2814043916f0e621af421c4087803a4a0c4f48a050056121c4f883d912262674043850d003a00ac1b88c7b0199021e286837507da021c9ad4083803a020c0a0816305ce286c0a78a8285cf15f4a2f416395d648d45404141a50605045fc8acd17f6053e59c81a502421e420a0d28300da053c235848705ce244c5768ad7028238d456f414180da142c0a083ed00ee143c46a870102421f3435386db0e6625cc54a4141828223540908bf302c50b9e2858159115a00ac5758c2318162ce42eb83d9185623420a7c06d0ac613948b7940d23062b7a041c2e7003a053c2b1973f00560cfc0418c22867f1454270916f067e58845f6433f827a45bc456806d22020cfc60692dd18010cfe8b7802b08624f54ab7809f19690b9e00e814f22de5cfc54082e71505053e00e814f06820d64235802b090e0cfc541831b18321a9460683d90a121b6c2908b3b07da0dd4ab7433f867e2352173c2e714ed0cfe090850900561a9c420837307da0de418d8a6f0db628b416b833f2a410de653b8c010db61e9c5974359803a124c5328bfb063638d45f64341803a053c1a0849310422fea1a0c01d029e440424388211819053e611802b01070dc40c3909d0105033635e8547003a04f4a918849090e46bc26d40838b123ae200ec359099e3074041834114fa160c1f6807712be0b741bf801d019a0de43dd87190e01033642882dd0d9e153c009800b031a033421a83bb117a042c36f814f28710de62c183ed0d9e133c1bc8077006e)) (q (ReplayFast.packedGroup 6 0x25dc4c689b3136a07b4af495e287633a2c78e8d4a874f32b465881fd19550d66270826a867f138cb4e43399ab63ba412e8e9a85c70b8c19f819485c738541d3853705c621aca8c85e9088619ec335848d067255b41d84339872e3c2a171d55d05c64382194cc7306163142184c2df098d0bee17d86550cb6422a17dd07b0c9e41f2176c27d0e210abe3b6945882db05b4089427581ee02e210dc21b131909cea3e909084db37347098e228437031c4d3421987ae31a462a830b1915085e0158a5524f6295a0f5c3d7017506ae75a87951d39045e09782bb0e9e104a02ec6992b2101268fd8344806f09d40e780770492058c172804900ba07ac21f843b006e00f40b688f7022e04dc2598a4b06960d440d581fb05da24fc37195610d360d6a08bc24900ee292c024805d006e23dc0b681eb08760b940b1827500ee045c10d95d2822f046c1ad9561189224fa01bc1eb087e045ca1d805d0092045c0b88037042e07ac21d843f05ca0924136827504e6073c0158077043204ac097803b2e1a04a415784fd095e0c24253842709da24fc36f956105f50c26097812b2d9e037c21b82ba855f073c015970f094e0f8c06f931a843309d4139826d006e0174291807700560924392811106b5045e02e80770696085c02e827504e601dc247403780ba01dc10c835104e609d410b8219022e1ff402e804902d205c403b824902c60b940f5821b09ea10fc01b81cf06920c2427e8647095e1b2c157430980ee190c261970f0d421e6c687846c85db315c2cf8c82855f1534b0b421b8876073c2a790630c8209f4257893e822f0174024817103d60b940b18249039e01dc15185c909fa045c257854d08b249941a44219842e07ac02e804905ca058c124827504e6073c01580772c0208dc15185c9054a13f4257821902e205a439281b10d56333c2a6845909ee1a6434883588433017403b834a842f092403b816305ca012402e8a4b042e07ac13682730432086c1578523220d086e52588c11112130c8b0821b05560c240b482ec86130d2c19482ed9892481a157c24900ee292c13a835a843316f497f8646842f073c2a781ab220e0d241a5813102e205a4088910321324bdc17695a883d700dc76d824900ee292a08bca4b199d017601b8ead04920124172803704ea01dc21d81eb09ea045c02e8f60822f13d44609109022d07ae21d804904920b940b1827500ee292c0c981cf035613148838f610a9e13743838338822f31e408b405d83260f5cac8869b00ba13d463c916b205d01761eb854f22d63ab2024c24900ee292c1728163049209b413a8273039e0c2421d80492e26448c720805d0af612bc34d81eb1f66135a0f5c32303560c8422e405d82c601dc13a824900925c4c89181cf20c6085a024c163049209d403b804901ae1ac434886930e120932024c309087610fc136827504e601dc0f5857b095e1a6c34a86990e123904291854305560abc10e805d21660864024858729da14ea2c3c07718b1150e1c48551293907ae0b1826d04ea09cc0e7807709fa1ac47208523111a07ac155430982c600dc13a8f3f1c920c3c184907f22464042291c32306420aaa0f5c1eb0691137e119960689bb073c14893510e11124601e8f572871123eb00835088f7029c3014475928a2842236c6c508da031c93d8b1288db49ec548439f8d9e0cf21acc27500ee0bee27a833681af0bec78d80d720290cde119838920d63cdc185900e843b41ac79b830f1c8d085e27a81c99c4a398a0d6ce591d420c2c76c41179b223d84ab0893e81b34c641a540d7861e38da049ce911aa203b46ea403b8312072201bc0d701260364063803b006e11ac01580770492007423e8477022e148cad08aca822f00ac8428be3039e062408b81c90d71035e04980d9018e00ec01b846b04e600ac03b82c104920074842802b00ee0b0423589ef08de279c08b81ad0d8620d41af8387236a532406b4117839e144431a83c7258e47ec096858681270364063803b00ee045c10e8217012609244ce421d8c2a11fc23a824917ca1894600925d2ca2141c0414217822e00ec30a81cf042e11cc0c49695107e4754b5381c91301085e1248615039e0624b4a883f23aa5a9c04181c9a632038406e865e822f00dc235908501b2031c01d8037049256840e440d980ee00ac01b803b0492085c06c95a101b719c45a689dc81b30074ad08670807700dc139802b00ee00ec06c82492cfa123c03b802b039e21447de8bcd2762295a06cc03b006e11ac13981cf005601dc0638627049259f423688511f7a2b749d88a1880770924139846b0c4e185401d810f039e01dc06d846d01b221441ac831681b301dc06d846d039e031c4288625179d00ee0e7827308d6189c03b8473021e036c236803b018e21441ac8bc32762294a01dc473039e11ac313885106b22b4c9d88a14806f087401d863d00ee036427a864308d609d413981cf086213f4221953f022e5a2c0638037032a06240e4c1c908fe11ec56641c9932a11e44ce403788620114997812d01be00dcacc8462822f12bc21881cf217a33dcb4283cb054a038c06f825b15f61a5c34d86931ec2065408b812b067a50a206cc07708d600ec015821d0c7a18ac30a833717b2036455f95bf0dee211c8ce86e70d4e2f5a06cc0d9270e072219bc431066e03940c496c6866f) (q (ReplayFast.packedGroup 6 0x4600889e0871f0d241c78350875700444d0436d80561c7a19ac7ad15dd0b7e13b82df09190c4600889b4857f38a4561836d1719092e777818b0519082e14383108273026409c8c451226267c35f88a1057d04e604c813922ee244c4c841398132487c105824b2bbe1b3c4cf838b0d4e4ec439883352bda048428784ab133e143442b802b0a9614a4b1992990dae417c41695a922c604e219ac50f2bbe1b3c90f88570056130c19a8529229a4a6480d4335a43e1b3c1a895b90a1e215c015863508b1092e1c5802b13420d94024871d2091082e8bb8099841625f44c480991316214c4aa8555070e25ec17986bf11421cc2105c09913160df4125898500561c5c10585670aca31dc3338989009210744bf942d0105092e03b8099131626241258731093e1104041424b9312141429f80770132262cae3883f23aa155c235824b010616dc90d89812b6a25fa04cc09912fa01dc19a861b01060dbe024898524a6262219ac36f0756260441a91b513124b64315833529b626121d5c36f107e475441a91b507562614b2f89888757012404192e313110dbe37386a7131102668d4897b06de02621cec3ad07520eaa1b8c8130e610dbe03c921f13090da629981a9a1d6096a03cc38b0aa60044378871f1d8d019e34f86ad07390046033854709ae00441b8818700f214fc5cf897b06de20d441f90ff236a475437a86f709b21334268862b035215743f480c5089611ac21684651391004626b801109a625ec4c88067039e4ec47cb873106d22712269c4d70022264403391d106be210c4e84011a72e47f403c88470a3e4674008897506df134c374401189b600441b7939709ba019a008c0110919136e9cb84ed00ee47f442691d500f2147c1b784d700ce073c0a3931901ca038406e82bb29de136c4f9944313d5136e421806689af135c03384db238e019c7cb89de89db019c8e3898889b7019c29f925323862624b8f899e89af487426b87312de6019c26d8371173e1376421898889b7019c8e3899e89af533c033c02b09ae019c39886ad2c7a20d48da848d23fa273490e899b2a462802033c02b00ce261426b848d272e273490e899b06e20bc450040678056135c2898131091a45fc4cd80672de6273226bc02b00ee276c9268a0089a7329431c41bb895612c4ab241b98b2200162dc80048193180432c80c8836f06dc0dc81bb1e9d133e4fd811b0fb10c2e6ac8d3f0616351a231c3a9116201da1f2c3e501c6118a263c60b0201126626d819c88e3010c0ce445f833a066401e825a87530ea4b6d445d8b5a010c0ec445984b60662209c539076b431c25d817c86e7133c1a08686864b0f5c27b425386c24a920b2cb09072501961c987af0f6646d490084d300ca489c0b240c384a6187200dc01b01850ba6b85814084a300bc2c9424b85be117a11cc48d006d081634d860e83f3092c13441a7919209e20cdc373006d05760e9807682834fac0a040ff864a424a002c251000903261028d5c80ff358c0d340498932587c02480c9130622b44ef89e101fe0124b0f8983019222b44f089df00fe20844c940c9915a012424c80c9034a45bcb3481210e6213e448c40c9819201240ae887110da01fc4ac899e82bb032402484991c6a45bc39840ff834a19cc8b7812106be24bc39840c9ac3e012424c8a09019206948b781210e621a9451087df10761162064c0492c3e2824b1189a080ff22b4318898300fe0124b0f898b1312244c07f409981fe262203fc4992e7e0124456897c8093244cb2c961f093200acb9f841305b6066c0fc807f0092482c22e82bd1f8a026423880c915a1026656d8e3515a5012624c973f0826143c04c81cf0091026624c807f03f2587cb9f819b0132493450f409980fe07e4b0f819b013201b49268ad08133066c0fc849900fe1a9c286850f0c6a587cb9f80e90056026436c93630d762b444b7917515b50266416882f22c61edc0ae950b098d01fe0fc84992e7e260c0cd841305b603a45088abb115e08e4287863500922ae4036847119763604a30809903d21d2c353961f158a1af428688af093249ac55486cb0da2132417482b10d120d7c2e8807e85d31434b0f8ac50c5647da024c5ef05d2012211cc4992e7e066c0fc89831422588455e41f9833607e441084992e7e066c0fc950d13062d6452941f98336588cb0f84992e7e260c0cd8413179624a452e9101178214542f782e9009258845e94049878e0124963419b89325cfc20982db1306587c01581f915862bbc11c8a1d033604841b290ec83f31264b9f89832c3e07e45ef9177150908e615e895683f307e424c802b1d7907e624c973f08260b6c4c1802b04722f2452d8471177e14542f782e927622f448f181f9258d08e61b583b5049208e411f8800898f04840cd445d8492109c13f911b034d104e24c96690a2a143c209911b091e109e12484488827244c4c188ad0056131cb34851509ae027c287849923ea17ec15a84dd0cfa138433c9437259e1174792842708260fe407c8d9a89bb1114173942a89af59a428784e3130600ac31d87132bca1c241a786df02222eca263c24904ee069a247c2eb0682112222ed25125511166b1e87308877356421bced901f63a6207ac0530301024e04980f51a4603ec6e540f581ea5caa11ed601069608f2213cb23151a1da45904413934e) (ReplayFast.packedGroup 6 0xd2a0bdc0fb022200ac0a287250d0203f642a962e81f705142e8825f01f606b48e980fd03261cc40bd80c7058242820d6c0fb001a051412f81ad06a103f6006814500561c94340826d08060c2c03482291206326407e8d8484db0514015871f001a15541a481ad844e0c2a07dc1450056097c39286810e3e01a400680fb05420c1c0d68437080609b42aa8227069106b607d800d028a06b412f43078542051401587250ba2064c87a8731231a05ec850836f018e0b068df87f506be46748e895c7133d0a8607d800d028a097c8e981ad86a2089c1364193801a00ac0a2825f0e3e426439285d10582276c500808d1bae2734398851723a60d420bdcdd713bd03ee0a281c704be05d4015871f0e4a003484c8193006e01a41bd8279060e1a040bd82a101f606b2150c25f038e0dec0c98121028a00ac0ba87250d021c7c15082d525ae0b02183c54f039e474c1a885e70736028430888bc85ab43d41b842a186920d2c0fd82310bde474c097973721ea134a12fc1c7028a00340e7802b04be426439282a105aa02842f3892703550b560a2802b02ea1c94337854f00d200dc00686e1017609a430942a1828a00ac392800d04be42640e381cf054209f418380a0854300340ba895d05aa09a4715803708a619242f3877b05410c1e0ba800d12ba09a40a2802b0e4a19bc01b86128543203c18640bb806e02ec13c8611127d097e0a2836c838f00342d385a3038e00ac8f381aa838f168c2d3800d0356097c0c981210b460514015871f0e4a1a042f5834906a24b5c8e9816d080610ec0e3425f8b46169c006826c80d305140344175891a05160068077074a0ea41508145034e0e84618832905ce168c4799351127d051615083a9074a01dc00682e30afa0e2a006d145001a01dc1d283a9054205d40fc82e707ae051418395910d36097c49f4307861e1daa0bac00d05420ea48708076823b524c223400d891a0032034c02b2d0100361b6914500d2474c006811d080647441c291070a8a08a40ba411d823a00ac39286812d02451421d411d801a01a41b6802b0e4a19bc08e839f060e491c6a183032b2234f4b124307873e0034034836d00561c94337811d07ae153c26b83070d3210446a1430787ae153c18183070d9e104449c44d7a19205d46a19590873f01a401587250d025a04359836d00561c940e7839b00d219bcba095e706030fbc0638991011a267a006d14500d2474c01587250d020e7c1a483010bde0034b9b842689a73b4c76c8cc325c239821cfc02b0e4a19bc1b68321073e1b7cac88d3c880718cc06392ea80d300ac392866f06da073c034835106960c841cd839e80d345141b6802b2d021c94340866f080601a40898229071901a6324838d045207e441c8e8919663acc73c8d49097e0dbc03480c08807100c88344bf90723a247598e7928ae3522201c11b2172579a197c02b27622f3208ec11d20960cbc85c96ea861f0c3c201449f8b2a00b2220c2910e210f1601b83511cf235247588eab014e1cb4613432f865e412a1cfc7112dd6420a186d0271c760c347fe4275805209d21c5c45305aa09747004329873e3cc216ac38b1a750a861d28675003105461948c668253164432c802f07ee2014317409da7ee489403b8351182a12ac004801705a60054094854f0c765794a3f8301048a027487587090a7234f40cc84bf04d206aa04ec4e3129a0a42045c2d30116034cb36408b8c7619240e782d301d201dc1e2834b02a204d40968345011604a4121809d1d1235247598e7903f6515a0a8c077078a0d2c0e783130c762e2c16981950d9234f40c5825b0e2211040a8803f0a6905461af82d300ee0b54085846b0d020a8439786c502a2031c8dd8a0a88830ecc0e8920905a90f16ae581cf00ee0e0cae285f7068a34f21dcd6190e490eae13b8724873f0ee43b5438b9b260c346c44333815e069a165d3090e110736199839e838f0dc4160419b8216469c008c011018e0eaa076c4d101da0d441a581e703364504088802b026a071ca8c887711fe1a4cb12871f0881071e0768239038d072e199833c838f03b401584d106960d440fd819b04ee04442599141039e069c3d4910904860d1443d871f09ad03b60cd82770c92044425584b32282557403b849f05c6558403b838b0f521ec44588575015e12ec61d8c4301da30f46218c47039a071c0e582cb0f7a0f120cdd55d0336134c03b83a305c61ea2269d55d033613448a0811100561c941a8813509a617340fd87250966135e76a859f1cc5134e1a581e70e4a21dc47f844089a304448a0943a85eb09dc17a424b8056092c0ce44cf85a604a2261c2050a7512d66d48da50c96369a1f7c9c5019e0fbc24cc02b00020d2c09187c287df276c4e2961313bd033e2618731096a276c4f0801110c2277c24c8505110a46c409880cf23a6264c0c6818b13aa1a7c1f789fd0bbe269a261c4b5299e276a25ac0490a92126600893e5096a277a244d6fb08b10ebea8f809885c300ac1d742db8696364213bc2e105be09dc16d849888cb15c40e9444b869e3a9a220ced51dc633148c98e7285c309dc16f84410cfa122433f866d05c20b6c2328da11e6a419482c8dfd01de071c22589aa89130a14a1744658d1e1192220c2df02fa09da182c4cf06090806106820119b910767a38ef9040e334a1d6c4890a41))))) (q (q (q (ReplayFast.packedGroup 6 0x36e05e8724816b15c40ae80b3016a14ec1be95928193032432d834c8193414432c8fc4817b0ea403b800d0276003403b83a901260ec4058c199031a0d62049cec11d1609746a5408b8cea19a4ae184c880b3066429c852d0a6612ea011d0f90331003602c83a900ee0e942cd8059074a0ea403b800d0116331c2c6400d801a01641d4855a801b0164231800d07520e9438a867b0c3e21ac058802300ee0b9c0e98443032a002c057914102624cbc94f8095017a024c87a40bd88760c7418840b180b2118c435861f0cf61c541d283a900ee003417381d308860654009800b015e4f8c1e3810f1d1e4c0c8d382090621022e02c83a5075201dc04580190cd2192405882e3068203540a481fb007e07e425f40b1871a500c00f408b80b20e941d480770f520b8c0a481f91e0d01c65dc812514a1016624680db04d20164099800d00561c9438f863b0de23a246a48eaf1cf211ec759405981b6022c02c802b091a053c038871f26a2064a038c0db091a09a404581d1029e00dc112821300e204cc02c800d016203241f580bd01f64ff432c811b020a39b208dc659020a39f46a78cb9251a44843dc410587ee323c4078cae81f73a4c73f8d531da2029c396928c8193036c24682690116089410981fb026600340648e931cfe354c7378cbd01ee4a3439d905a8193036c24682690116089410981330b2203ec6588caf019232b207dc59101b61234134808b042607ec09980fb1cce39946a08659014e03dc3c140fb811607ec01587b90b721dfc3f7826d0bc502f6099805900560f548f287250e3e0d2c31d83830a460cfa058ce811aaa03ec7108edd006202f2038c02b00e2046c85c9689220d01c6015872500e203b406d8455198e19248a0819080e3036c663808b026602c41098eb100e2121413440718116036c0588cc7026643840a7808b01b6085410981fb026601c40e781e702de04147548233220612fa082c08b01b6085410981fb02660a8c25f40b1891a036c02c81bb198e022c0998071001a00ac1348a4b0e3e153c31d82ab055a1a241c186ff069624fc11d80b108ae0414a30416f8266073c006802b0c9212a4881872081b7036c090848d006e022c006802b0e4a1c7c0b7817b1d62387472a8eaf0de219240fd91411d5606d431d876d1d661fb4499417b801a04cc04585ed02df01641a5802b0e3e0e0c24680370266036c13c802b0e3e01641a58725011600340b7812d026a073c121962503ce42e40e6416f839e4f8c11e81e7007a236c0e640db80b200ac12f8d3d0e4a1c7cb12834a8117016403881c706da04cc006848d006e0a840458c7501b618ec344835108d612447448eaf1966083c236408b891a01641b6802b02de022c392416f838e073c24680370266003402c817b04f2090c1a2816f06da153c10d805500a6027c02b95890e060ac210dc05900e204cc006820904360d4441c417b806e1dec134835102f50a86015826d8c921c920e3c48d038e09a43bd80590789071e0e3825f803e0e34100c11f0329076e54a80c7162d071e02c8350835b0f5c261417b9d123abc7588d491cf2389c7554177864a0cf20bad27319a2192c1008e5c81b7020c06d80c7062d04ce13b8a4a8147139c257862080e301c402c9213069501c6015871f00e2073c6b94071822201640c492d71d6a00ac63692eb014601c449540dba7622f3a04dc0db0ce2007202cc02b0e3e5d04015809b0e3e04cc246802b018e2b9c07e8037011a2ac402c8add09fe1504b1e883f0fc612dc1df92f32b8901660e7805882df00ac465871e8267026c07e917d022f031c3f284fb0a06045c92e8ace81fb1a7c8e984028137073c015871f01fa0164975848d013620cc08ec541006e00ac5eb86e909fe246441f81210fc6158408e409b80562f449298bcc80b3052c255813128762bcc289808f1c2e04cc1a1817700b2026a07ec17b00561c7c392800d01fa12cc3568111091a05d431d816e81fb00ac07e929d157d03f629f816d23a61a7c0e381ad08d603f20e3cac302d62e320d6c53f0a0a467c2ab417b80561c7c392800d23a21554382848d02a20444975816f02ea05b45e64175805649ec5eb9005171105be01b846b0d1209fc1a48eb482db2f44b098b8682a30624a1f40bd9d6235540538351069607ec1128213063232fc738804f25761de43a180bc82933a742348e1a828b0a04227411795c2031c5e840fb9d2a355407b8cbe81832524063947881770b9c1d640a1801a3ada034c1cf11b605bc08b400d805600340a2817500d2030407d81490e3e1c943408113045202844ae808b022102860348175006e03040a2802b0e4a1a040898229021e0ccc029871f029203ec0e3800d039e0d1408880a10bca179ca1c40a1a13205444ae81cf04fa02ec050414981f605140e7802b06a20d2c38f87250736571207dc0c100d2051401580fb0e3e1c9434082fd02da59ec1a440fb8292030407d81cf011e01a40a2800d0fba044434082fd0226076c0b7895c8293030407d81cf02ea01a401b814904b6065415d817b0452160a0bdc0c100d2051401581130d021c9207dc12f1d2d03060bd8145005605d407d87250d020034060801f2282109a060c145005605d40bd87250cde01a411482691d1235246598eb31cf200a4060417b81f600ac0a2871f038e4d440bd8193ab8a) (ReplayFast.packedGroup 6 0x39449289210a7e09a4132800d077e0f1c5df94410a061fd43fb89f9233a1f2430c86170dd21a7c35191d314b6046c32c85d30bba361c789856d055d046e20283fb00da0f644ef848b179103b67f2907b05f6196483b84490b7a4c32072c46b08e61d7c5e440d9a4a60132052c0a1009a00b4059803700ee2f6c28295850a7e20fc8ea855708d61d7c22483c72a2d0286026802d016609a401b826500ee003408892eb211a02749298bda813b3d342cc8dc31fee1964327865b2112423c83f829f1c220d54052809d03f6107c7b7404d816601dc01580a114ae01a45c4802d003a08fc5eb86a70a1a03645ec804d23ee2afc316925481b302cc03b802b0142295c1978069171200ec01b81cf001a1b3c38580d7a5e60f3c26240a1816601dc0158069171200ec11f800d23a21ad45eb8abf009a2f64367870b0dbe1abc08e8bcc80d300ec0598077005601a40508a5723a22f5c3608abe80d301a4050c159063202cc1348077001a0d2c0da970505f2400a034c319016601dc03480a12c26296a050c03b016609a403b81cf001a47440b6813123a645eca1d811b0b5e1312034c319007602cc1348077001a12cc03491d102224bac83580e5057e50045ae812101ad01a629e84b3063200b4059826500ee020c10b86ad02d611ac23f847308ea0fbc94b8a52807700ec059826904ca01dc00681110432028406c80ed18f23d84909833104860a6c1c18069033503b6059826900760444050800d03250366006815d1c81028601d8111005a02cc03b826904ca00340da80a101ae223414a85730d361a6414e82cb053605bc34e40a1816609a4006910706b500ee0598077001a0a7401d95d1014204c405dc34b02090286059807704d2003436487090dbe0c0cb4c82da807702cc03b826502f60a6c01680a10076066c1188351085e1aba01dc1cf00760e04b8d40b9806a202488880b8813b00cc139403981a6014c61292c4805b03b406c91d3017619240598269006e099403b800d06a20d2c0fd81e706320494016829d053e00e40598077001a474c1a595e506a20524059824304ca01dc0e7800d033602741d981ab868a06520a4c0b304ca01dc0068ddd002100b60fd86490d0e08c40168ff31e2633d47ac849f1fe900b60168ce11ef23be46b784ad01ee51ca016c14903c244a43c582c9005a334c07b8d68805b167401641499b82347c02780f703bd00b601681e119361de43b79458824b42346e18f4d1ef605244e5829f0eda423c89481e081b303b405d80b304d200dc1328077001a03640928319043205dc7fb908d1e9a16640d5829f052e1a1c345908f1ef611ac01681fd1a4208c423641ab801a02cc6e182691e9a00cc01b908d0b3232341328ff72bca01dc7088355014a004405c87450ee251640fd8f6f03fa0d440b980911ef60cec4034177a5d6031c5d441499c223fdc1aa8f7b00a2077a092c0bb01b203b40598245006e099403b81cf001a0d241a5840301ca46641cd863b0e1217ac14840e5801a0e24119906a81b302cc03b818901ca49dc06c40e58aa202cc122803704ca01dc0e7800d00560a6c14f80e1052e03948e8868706a20d2c2f585ef0bce128c0a9851b07d205da076c111016600dc132800d02921a1c14c829d017603b4121826900ee049410081cf067e473c348838f250e072a092c0b304d201dcb8281250695052605d80ed0b46448c00680b304d25c4a060c11111120d44b7483492876052c20491428177028405d80b304d200dc1328077001a1a1c8cc829f05321ca411a81af0182408a05dc0b3006e0994006829d01421a1a059c1ad016612341d18308816712340d580bb035a0e8c16e82d7038e1adc31f82e70166091c9ab8445032a052426093a320a613bc86493e2838f15c42d7935703a506ae0d6848d07320a1414382e7039e0034105870d0a4e2acc27182df05ba0de49ab844507921e6a05dc1ad07460d740f5800d035631e410280ba835706b41d1835d035506b624681db038e0734435819501da138400596e105ce003426a81ad06b5076e0e384e1039a21ac0ca80ed072e00340e784c50b12002cb70835a839b071c0e7800d0032188c2c581cd038e138400596e10c160814ab081aa839b071c00c84e100165b84305800d26f6073446084d5029107360e384e100165b84305800d03d6135429041c78f520b9c70a84468377003419c41b5801a3d848838e40832301dc0e7800d03220d2c09885131c7e474c04786c926964d443858709054e03c4180419180ee073c006834b0262144c71f808f04660e2464e801082f700dc0e7800d04d20a7414a829b0486064434381350a4a0e240bd800d01da064e190835a832300dc006829d0d0e0a6c14a826902de0e240c883210499064601b800d0d0e05ee2f68729207e076a0b7c00d26320e04b8d844d05c1057619080d6829f3f147e48fca8293074cab082e722bd008e01182b6816b0674966819880f716a426340238056397c01180770a9606740cc831b0825008e015802300f601da011c0b50ae600ac01140b5816a16a40159398816b02f40a494150056397c08885b5009202d20a4c3d3049502d605e941518ee01dc015854b0bf202ac1ce80b5285504ce0068ee8824b00dc00680ed04ee09e43439199053e4c6426f411b801a137a082c00d1d6d03ee6df86591b75)) (q (ReplayFast.packedGroup 6 0x4560029058820b001480f40fd800a342207dc005209102f605e809c80b3001402c40ed886a5702051d063014503964a4836328f103660028ebc81af0014a1b40d5800a0502063c00527310306002813a81770634b4d40b9800a431a059c005091102ae668864d2275028e148870e814300140ce409d800a3b1a03bc0051dda0922034c6c7132101460028196809b01442dd403f817a1c7201dc72b03c100de3a18a72806700147604031800a4f92016c00500fe19d47764029800a3bb2013c57b229d006627480a28023001475f400d82fa00160088005004e001403b800d07460b8c014400d801a006402680048033001403b80190681003601f800500ee003406a824f1f8100a60dd802d00d20d02013c4b9007500160068d5b004e02ac006800522823baa002c00d01563bac0068ed5001a004411c8037027e00c42cb80050782029c7424005801a009c008803709a20014014803b006204841fb83f500663e9c9808f908067443c3a287bf12322022002c00d002208e401b813f000a334c01980e4806f00140068cc5001a12341379223091a09bc0188027024202ac008800d1dd63a1474d9141014e3b543a480b907ea2462018c2390265009e0028011001a123401b80d904de028407680271a3a3eac7f98f790176080c02787450e821cac88b856b03c5009e07680a10156041424680d901ae09bc008800d013a1deca9e95190062009c34a80b301ee031c62e8f511eda0304053845b1eed031e24680d904de028407680ab020a02743bd803101ae54f401395190d2a02cc008800d018e03ec62f80c0816700440db800d1f0a38cc7ed8f591f6e029c88783b7009e04543b9409d84de00440068227013a00c401480fd1f0a02cc88740fd8022003407b80fb1ea23ddc7b680a708b503ee008800d018e3e740948fa6818f00a43324031800a00440068030813b0014008800d013a00c66738ca90062199204ec26f001a027474d40b3801a00447c280370e82445c059409d844e0044006809d018e3e9a04ec0f701ae004400685910cb202740638f50813b00a40e8826f000a278c1f5809d266503b6050848d01b209bc01b8105000a00440068c9b1afa36fc6c38d6f040603b411380fb037236ea076c48d01b209bc0068d87000a326c0508d6f006e36fc61c80ab020a035c3bd80c11b5e04a46dd40a1820a0364008800d04260d241918327014235f46d583531b19028608280d904260d24055848d01ae0c9c195800d0b623414a9e802704de001407280a1054a06c40cd40e5806e0014008800d19ce199468e40a18156041424680d901ae084ca9e80270ef609bc01b8011001a039462f8fab1f0a3e7406080f70141039605386651fe6422c88e80ba81af09bc06b40d98156003477582012e25035e01b8005002200347d68d211fee370c063908c81ab00440068f90815704140028011001a123401b80ab04de33147428ee91ab63a6c063c0a7120e02ee05382748167361ca3a8ff28157123401b869f000a004400681c91cc63a141ad8ee9220e356c19192ad0dd902760c88319013a000a050d2fb1f4d0276b0181e480d33a1c055401985de0062026c011001a0f0c03b4005800a00fe0068d5a8077004400686f9007d00160088005007601dc01b8279020a47cc008803b006e001413c81050456013403b81cf06a204440b984ab239e44540ca83bd0d2206a2026c011007600dc002827900ee003408291f3039100ee006800500221be413b800d000a004409f8239001a001400886f9007604fc026822b003101360ea82f48077013401b800d00763ba2026c0050022003437c813f03ae08e201fc03704f100ee00280110c2a069c006813f05a5001601d800d13b208a401f802d006e0014897858f1d363ba477186010cb21c9a01dc011001a3a12002c9d9044a0012016c0d503750016008800d1f823e44127803704f240f411490370cb200143bd880f2051001681e85910cb207ec10a80051ec500ae1128f94802300ec00891d1005602cc03b80ba805700ecb9d8011809a00ec01680b300ee0284015853f0022027406b80690d4e031c19a40d7818e003457692911f2e1834835409d80560134063802d013a02969298aea813b0284367803b001a1c2c008802d016600dc03b81cf00d2035c0bb4069816609a401b8265001a0272008c0a1007602cc01b800d01b200b402680a100561a7c08884b3018e0294008815b15d90046026802b0d3e029401d81110a7e02cc03b81cf00d2023c92c8010814b141c3f240698a7e031c059803704ca003450f86e906ca462c41f8fd320d213348ea865b0aad00ae050804d007600b4015801d014a1a7c063802b15ce0394574836500d2268a072c0b3006e003406cc6cf0e164d442d792f2814b0134063802b005a00740598269006e09940068ae70d4e027604e908c81430134063803b001a00ac0508ab106c20be480794012e0a0292050c04d007602cc1348077001a02841a581b520461a7c8be8e28814b02cc1348077001a0874883833681430134059807701fa45f40598077022d01a628f80b3006e099411f800d06ca3f4c83483570c9e1e9442386f6809b0294050804d00d200b4059803704ca01dc00680d9171a0394076853f016600dc03b800d02364bcc223842d08624b7c5e4931517bd046e0598077006e) (q (ReplayFast.packedGroup 6 0x2f416040fb88624d1c00040c3847219ec13c40bf86c2045a044c47d2af101c62ee85d50185000605f812300e2054407d83fd057e0624000932d2762494c5f78b990afe037407081aa800303ec0c480010112048c03883e1034a299a0a8c123017e03ec1fe82bf000201c41bb888b265a23d207dc089159e02240388123017e0b24aee82da800302240918001057e03ec567850502a22b2486191d282a3048c00082bf011203ec5678505102903eeba08122817f048c07d807101122b340c482df17f1022607d807119c601c4b11807106c6022402482bf13d61f5440e81ed057a0dd2044c0bd017e0224038836300920afc5cf8a66817f073c170808f017d048e09182bf03d603ec0248bfa824707ac091807122ee29a40c794cf0d3e474c5f8412383d62b445fe812314d201c499681a52e422e6a091c1eb02a2533c5f840fb824603ec48982be81f701c409180fb05420d840bc853f265a060cba0897e824703ec03882a106c2048c4ca817f057e14fc0c1417f80e203ec091899505420d840bc800114262b3c18f817e81f702f4150817901f60adc24c82be856f048c15b88b3054201c499682c91426023c17092b2854303ec0918aab05420ade5c5817885430a8415f807101f60b144e342a181f6048c4898aaa824702f407d82a10246271c0448b9882470a8403882b71062048c53389eb126a023ca678bee856f05e415f80010542048c15f88ad01310a8603882c7028603ec0389623173105e60f58179054227b20bcc179115a0afa150c0bd00e207ac0bc82bf056e29a415080fb17360d9c1638393063e2ff2150c1eb00622b420bcc0bd0c92154c10040fb81f607ac0bc921315a105e605e807101f607ac8bb86dd057e0adc53440fb80e203ecb11807101f60694324855502f2284c15082bf27622b242879634854302f42a982ca82f302f403880fb034a19240bc839081f703ec2aa8ace81f703ec000812314cd03ee05e864900e21c941b1838301f507ae05e86f103d61c7404e41eb817a1bc402482a083430e0407d4123a2ee01c605e8071057e494c5df40bf83221274a0d4071817a048c55c8bbf2c2202f415b8a5102462ae409e81eb086202fc24392b1018a191484d818703421d949008bbf07c61434484961504fa58acb19807124d102fe05e804903d60b4438e80be85a318ac05e8bc103d6121c0248bbf0e3a4b6c1688bb883d702f45df81ed02462ae415b8a51115a27540248bbd030e2d543b1919d0d4e4924373851d08a1048e05e82b714a2048c5e0939724262e0a091c0bd056e15545c1834b024607aa170c12f01410b7e1f081a4857f02f415f8acb17760d8c16f42bf817a2eec15f8b95011a2fd215fc0bd17760b845fb819f17ea5c8415f42e1817a2eec9268bf485bf493c5fa42dd86d61faa164cacf034b069416482dba4a62b2a164c1a5057e0b2416d8bf706ca0bc453142db857e069416491c72d0629a2164c15123a2552c1af82db102a0b2216dcbeb2a8e2fda164c84317e10afe0d282bf02a247442fe954b06be3e1c5ca900517d50afe0d282bf0aaa0b2216bc0bd05971c9404e42c9972a5a0c52242bf817a0c641a5813a834b0afc0d2891327622b220d2c0bd056e48a45308a130d4a069409093c7144229a48628555104a4a6c52242bf817a0afc15b891314250b06024871c857f02f4b2b8913011a2aac36780bd1226056428784ab0a9650543898191077206344ca8663225a082a0f6c0bd176e2f9c0f68be9057e2b1c2aa808d172107b605e8be705822f8c15b8a5f176e0b2456396f703da2f82164c0bd0de20b045f180490e3a2f9c0d28121282a4f1c5f042c1a4a62f9a15fc0bd176e588c5f342af817a022207ec6750cee03f2156c0bd03de07dc1a741b98486035207ec1b901fa0fcc08a42a7817a4c640c49277068d06ce0c481b2853308d414c80d4854b02f41a342a3817a0a8638f809c852b153c97b87090c0e0a4213dc5390321053e2b8972e800b00140a74279800a340a058c0050161032600280c88127001404940b5800a02d213ac0051e6509ce002830484df001448f426d800a363a134c00508b10996002844a84c70014797425f800a117a126c0050769092e00292bc848f0014967423f800a3da211ec0051e5908ee00284708473001495b4231800a4112113c005261508960028262843b0014347421b800a2eca091c0050245086600285f4842f001461f4213800a30da107c0051f25082e0028dce841300148ad4205800a461a101c0050bad080600293a083fb001417441f9800a09ea0f5c0050f85079e0028b9683cb001472f41e3800a465a0f0c0051019077e0028efe80ff001403f4127800a049a0edc0050625075e0028d6a83ab00146cd41d1800a415a0e6c00518fd072e0029046839300146cb41c7800a37d20ddc005203106e6002904e836f001475d41b5800a41320d6c0051ecd06a60028df6833b001482a419b800a41720ccc0051b3d065e0028ec2819700140654195800a33320c9c00518f90646002819882fb0014828417b800a417a0bbc005203505ce002901c82df00146cc416d800a324a0b5c0051a9505760028de482b700147354149800a3d7a0a0c0051d1504fe0028cb4827700147534133800a33aa094c0051bf104960028d2a823b0014672411b800a328208bc005202d) (ReplayFast.packedGroup 6 0x27e007809f0126085c07182d7019e255a04fc217026605b404f8259049e00cc0ca811d1126038e21f86770cf6038a07fc4930001038e24a82390001034609f801107ee06da067c0f702d5030e0e4825103a9027e099825d02d900e609d803904960af201cc225014202f401c813b013e15dc152409f819e00e405e829b2e7500e609d8039017a089405080cf015e038c15d82bc807305ec09d80bd04f6027c11280a1025604bc0b88169019e0a6c14f80c3094a0604007805f171e03fc38880d10072039207fc4e905fa385c15140d18e220cf41194039852e03fc1eb8ecf0071033e0fe823b01a902fe9fa800e817b042c05f409f851a033c03f80bd00460894050803d04b6014c0888023087e0344456809e8223043c2b18515013d02f614680cf031a244c05e88ad01aa003c8d380e7053e536a061c145052e02fe8d3800e817b033c03f8023001202f42d485ab018502f6112828d017e062c00484cf019e14cc29c8913031a008c0508eef001e03542a591a705362e3c071829f052e01fc30580bd225a1c4428a80e506160e9a05ed433017903f612280e1a86600fa067c0a104764614897823b004616cc061cef7016902fe0c680a10f6208ec22e81d908ca07e2056c54f056d0266148811e811b03f40614085884a09e400040799ba203ac6a6401f87ee0002003c3cd0462001c0ed400f803e0234007807901c2264203cc079011901ce042800080cf09c4224401f811a019c039808d003e019a046c00f019e0ba4033808d00460264b1081390e610236067830d032214e4181400f801e0c64186800f00f30234033400fa4260bc448989cd001e01e44e9400fa4260bc4007806681370f74000407380e60124007803f282a059a039d62313361554151400f80e6003c90696230aaa266a039c91300e605e2007c553001d007e2a9809b001f003c1818539003e0144a72853f02420eba04dc553054501a609880a0801f01a41c3809b001e0bcc050812105a9026e0348387035e120420081c303cd01a603483632c0a46fc31c820480d305844c8401f803e1a7c034873123a605ea034c6a9003f007c034809b00465d04100409b822202b400f809b02e6026c05682a5013201a4088801f247e02fc1c39237140d01a6088809b015a007c0a982a502e648fc4ce883106ce00740438069022d054e08880ad003e026c0a98173a47e0fb20a9c0230222007c04d8153003a266c1b391ac82a7044400f809b0a0a20c44ce83610585044608889b5015a26940a98023135e14149c64153815a269408889b5246e0262088c09b003e26c405689a5022226344899741081e26bc04c89ab08e642948bc878e822326944188367135e008c03482a5022d02b604d80ad0046487c04c811122ee2632088c0ad0046487c00f82bd02e6559c08881770bb6067c4ce40ad803e026c0d081ab04021b3c18380ad0312054cba0830924ed02b600f809b034248fc05641ab86be0e041c191ad010e281c1ca899c8343068400f82bd01b604120d0c09b2c465c7c4c6414b818e092200fc14b05fa05cc0d08111085604c48bd801e834309940a5c14b02f70af409d414bae3e026c024814b2c0a266c4d085050ab1052eb8f80490706589436f86af0222072c1b192531335026e04d804922fa0bba04dc30d019e1b3c17382e30bb6153c0d081cd02e605ec15e85f90296008c28c92a7081a026c0e841a185ce0b8c2ed95670021067e09c80e1019d04e60cf807380ce1a9c0d0882510561e4c8ce90df027245bc235850f0966019c01180990a1a0124b1182fb05c618d4249848711aa0004162812104d2176403983d907f60c34b31859f10f60bdc18a41a1a2de012403381392c460b8c2498c05000104e609c82e882f3008c03387312c42026209cc50f009204e401f85648273008c034813881c3588c033406981c2019c1c3838306be493c011809902f21cc4287806882f345dc0bc418f8a2a0002070c04905c6008c04c8067070e0e0c17482f101c200049aa95ee81c3008c04c85152af62bdc97a406780ce008c04c82f90fae244c033c1a1013203844cf8a0105f2019c0c741a181c2267c8bb82f881c3280418989d101c20be404c80790bfa2822070c31313a2280417c85070fca038408f8a0906ca0682070c31313a20624437857f01c203740d590f48627280417c932d013201e4ba08a0886230a7c14980d4817b092401f40a3817a028a187c0bd0755033e05e80ce861b02f41f74265817a099204dc0bd013508ce05e823281cb02f4072430b817a4a4a184c0bd150d0c1e05e870e840302f41004305817a5a02181c0bd2b890c0605e948685ff02f4a4242fd817a0d2217dc0bd10c10bd605e82f485f302f44ef42f1817a2712177c0bd13b50ba605e899285cf02f44d342e3817a2772170c0bd17850b7e05e8bc685b702f45e542d1817a294a165c0bd16210b2605e8aba858b02f44eb42c1817a2f1215fc0bd14450af605e8350856f02f439142a1817a2b02126c0bd071107b605e8bda83d702f45ee41a5817a0d2a0c1c11105fe50a2093c67500ed047e05e871e818f047c70a80c7030612bc34d81270321060e70a91db018d049e296824c823f38548a08051023e049a048c091000105fe2128000805302f439281190672224c0144179a00a264204ac0950001054694180008247)))) (q (q (ReplayFast.packedGroup 6 0xd42e786d1034a04ea01ac04b0af615bc2e29063031241dc7b88db7190a1774a3190eb22b21de465d80371c15009e0138131026a048425981850af615bc0e784431dee47ec8eb8431068a048c025804d01163d5431b800701b6418c0c490771ee236dc83785dd0baa518c01a92fc811715ec0f782ad03ee44c4139404d839e47ec1a2804b004e475c09184e31dee110c21885371f7604c409084b3030a15e42b785c30b7a060404580070202036c0b3804d052a07ec114818920823cfa045c5bd0b8615ec045824900ee179c1b9404d8302001c08080db02ce0a540fd81891ee236dc83e8d13009a51a20c4c47908de00c456a82c11812301c16e8a6c830319e418280070202059c0c0827104ce08bc3fd4027804e06120c3c18f0a1e05a2042c0850a2605a20b6c56301b211f40c740b7896214bc29980b700490246048815382a6003a08dc16d01de046a0a0c023014245bc092c0450169047e092811e814b08ac10d4001814a000209fd15901cd033e0a080cf027d058627284f302c1043e112800f021e014c12f4185843a11120c0c64908fa059c66485f1019905ee0c7856282f318a4344800682571fc49008db8817f0924003409b82e602fa043c277000d020e0528160803b026c233400780620b5c003801d03da04ac0118083010e0b7c8808150810f021c003818703da04ac2868487086219149588461018a0f6c04d40e981d245420b5c0e902d5025e074809681cf03a4073417781d223e2089c0e905e9003e089800e821f043c007415382a6003a048c091001d05ce169800e82e31274007416f8936003a066c0cd001d01f603e800e822f0b6400740d381a6003a064c1170191022e00b808a804314b41b4401b8042006a0b5c3eb094d05a61f583d482cf0fac2fc4001885200020b0c4210001057620a800082b70f1c0004159879600020a9c4970001053e2058000829b101c0004149879200020a2c41b000104e620c80008247144400040a587be000200ec023010645dc003c0a5003a048c052801d0046020c150800707da2bac35f82532daa228400087b324c62b7a003c2d7000e048e456800e800f001c041814d0139001e04386cf117e048c0008007027214a456f4139ac422baa003c123000222fc043801d2d4e1fd486280070845048e04386cf05722b7c16b83eb01d205643318226810f021c15180232762020a043c08703d60a8c0118083054220840f640878546008c0418139010e25444a789591831021e151850f0046020c2a98087028a048c63b9431000244044a0894312b105161518145249e308a0a2c50f0046020c2a9808706d600fc63b943100024404606413995be0a8c01f9414811f023c0074133883a216c1068184825f192406d412b855e003a094cdab2d3e380a092c125192a03bc651412581e603e4696411f9bfe368c0758d0a81930324019410d852e042668b80e3821a003a016c4250002038c084802d19dd04261f883f919d9038e21280e30001041e69c824c81c73f7467883f31fad01e603c8cb681a30c1c15b40c38212088417a401f9b5a325c6d88425003d027e63b800080eb091403a408d86be08cc8c780e4810b14640004075916216142bc858109fa069a027c1bd047609a2017c2bd005d0136b018002805f5a8c67f402d9faa0fdc7ee400d801a01640b5802d03c50036006802d813e00b4026802f025501360168085240a0bd2017c46b005a0ad40e2804d0c2a02141308789102e04fc07181d7009e027c0e4802f01d2041c092808d03aa030c1fb820700ea1ce4894946d0cc10236016822306810216016813f01c6023421c809f005a021406882f5043e05240bb9193037503460748107038e04a476b815c811b04fc071808d0272056c07587770021023621c802c809b04fc071809f025e00b40198209011a047c04e80d1009a07240d681b5028a03a43bb404d809a03a409980111dae056a099c1d52326075a026c2f5050e0a140998199024a07540eb864b009904ce142800f026603ac8c9815c823f027c0978085041200b40a780010942047a0a7c12f0271051600780eb050a071a09cc09f01a104ce00780eb050a04a2097c02d025e1a0c04e412f805a088c17a809f025e088c2fc85f3094214548aa412f841200b411182830b4e06f404e80a3885e0adcace80a281c700b414080e3041104ae21c808481c700b41088340813f05ac04f802d01c6047e00782850415027e04f803304ae3512026c1fb009a1bc415b411d81e603e4092410b9976042c0d440e3805a09dc07141178066077c143823d0cae08fa088c0450141038e45682d6813f0444071809f011a16ac0168101087e0f1c1e8811d05b2045a08ec1dd048d045e00082eb029e035c1fc82628223003c21f820e81c70234071409f811a16ac04f911b087e131c000802d01ae091c1fc85f104c61f1c136409f887e027a085c0f301d605ba04fc5ab011a042c263809e821714c429585390bc1027e046809d005a042c17f809e82170f2c0c6818b0bd201848a580db115a145417a8ce91f4a08b41bf821a813f38541099134811b09dc016c093018200b4046809f010a038e2d584c6813f027c046849b05ad0236016809f011a038c086829f0d190236016867b018e0212016c60b0a160234000809f092e00b42f7848e811b031c305808d0a15) (ReplayFast.packedGroup 6 0x52401a803b001209dc0038173003a11f423b847f00260a14147800102220b3c00780cb05ca03ec593893d006e006415b803302662b5406e8102806f003c0a780db026500d6004827700260a3c167809d2b4e028a00ec009061e00ec08a4013807603640098037001209dc00382cf02e600ec23e847708fe00741608ad5164e1d84603403384ee001c23f8477058230248e58c06802700cc01b8111001209dc00382cf02e60ad401d8039002611f423b847f003a0b0498c81b1006a0d7c1c380651811004e0048173059e044401980131202025a009c009059e00ec13b80370222004c00b81b3070e0a9c15b902e807301540a38096806700e401b8001001209dc00382cf02e600ec007803308fa11dc23f801d164e011402580f91a4a07fc693404b994e479c64f404581de03cc65991e7193500e601b8001001209dc16781730076003c0228267009632ec89d8d311a5200e412080a9014e34ba025c00708fa11dc23f801d04de2c9a022c0370002002413b8007059e05cc01d800f01560114019847708fe2c9a022c03b2cc900e66f380eb1ad900de0198001001209dc00382cf02e60ad401d847d003a008c01b82b306be120c003847d08ee00e4168815b27620b8201cc47700722a3cb4b8a26807300e450a876114e100e61c987af0f6643fc09591cd15b100de01d8009050619cc004828304ce09140e0802304ee001c0b9847d0076007423b82cf006e0b2416582d10292056c99a913300d604f417080510882140409082db02be068c3aa40378076002413b800702e611f400e802308ee0b3c01b8a8f22ee289a01bc0090506099c12281c1007609dc003817308fa007423b82b5006e28540a49335226601ac028844102422b6c1b28164806f11f41b1811f028a12d407795fc8003002413b8007059e05cc01d828b051200cc23e801d000200e40228c29004600da022c03900120a2c14081bf022207c405d82bb077500e60048277000e05cc019847d0222056c05a4037800e11fc23b82c1006e0d8408f400180120a2c01d8277000e05cc019847d003a0a240df8111059e0ad40fa85cb03e600e40458001031e03441528104807300e40a382548073001c23f847700460b0456a8143006d00ce01d80d880330a442e7805c8013015c00c82ab00122d841588039001e08d411b824b008203d40238078801300ec019805700320aac5b082b10486002406980a1008a0d14a22816902a50026004803b028a085a004c00f00fe00c402b80190556090c158803b0066012c00482490b823322025c05700320ac45b081db00a6033a004c169059a0024073401980ae012c007807500d2003c06a81c1007600cc020944502d205e400c8139049205ec0bc80410066013c06b82b70042153c37f9134809701a4020800f037201d41128047004a0894007807f007600cc124804b25b6013606b874a8097003c03f8249000e015401d804d00fa012c002404d800e056c23e804c8097001c0ad84ab007600cc2758417015a012a034c03b001e035414d810880af003c01d806900ad00062e1800080d30104031c10d01a9015e0df803b001e035414b80630776015c0844063801e06e40df803903d20d1415d807880bb0a4417640338b5616940bc401180220174019403b801e086401d815900d20a141408081038200ec0a6815d0322096c03180b4810300ec0ad4069801e10fc065403b807601a40078277043101a6034800f02d610fc10c80cb03820b3c1408283050a0a1ca9a931b032214e412d804109e21c4427981b101b60202034c43f00d200ee0b9803a8103059c094813301c901a6011806900f3049405040698076003c03483cf00f20b3c0b340798196244c0e7802304f60a1ca0a80cb000e0b3c1408283050a09140bb80d700f21c440ba80e480d31a14a0a403b801e0862002c03b000a197432a819a80bb192c0cb404fad8a207c003404b990a318c32a8c88808f005409683ba801f0284040804f0b66011c034877b18ea130425e815b001e10fc025807d0135012e0c8804b059e033a025c1fb037a08840158053004207e402e804b01fa1592025c031037a05aca9a9103053a03f4046804a801f01a4027819118ea056c04080070ef64cd4138800f010b11f406c400f80fa003a040c04f00d2028463a815b0b66011c0b4877b04fe013c00a8081049207e407a8191266a033c0b84081897a09243bd827f03f2012402780470b6606f40c880bd004201f412280991bb901a604785b3008e02143bd81bd00d205a405980950102087c067408f8ef6011c2d981bd011e03340b4809081c70ffc265840481af0a4401f408b80ae025a038c03d0041013606d8eda8097312c6d5403b800a05f4329819c806f11dc23f8b9c806b11dc23f8a6c804f09d4131865101ad000e0c280270296009c001814101b5000e0c285790ade0404003802702b6000c2e185c9103e09c4133803520ee36dc79f80711f4100d623e81728007009c25e8569030a15e42b78101000e056c0988135025a12ac01a85c10b7e16f40b382cd030207ec001847908de00c456a82c122ee29b2001cf7120fa321427b800321d6456468980e2800736dc01b80310006055c3a28319007500de0748d12806b009c25e818502b610f409881350956073c1348569030a0f9c2bc856f0202001c09081cf07ca)) (q (ReplayFast.packedGroup 5 0x42a023c00b1976003406a82cf000e00a400e806f000e00640058a2f0bb205f201bc025000e0064005801d013e11f40bb8029197601bc0448a2e804b02740978007801a002c04380068037006ca798024802f0a4c000400d809200740238113001a021c0258017006d012e023800b003a044c0068221010e00640644049808e00740058085010d011e060800b018e47ec2708092808b06e4012403f807a004404b402f8216047408d40298016441400e4019813a0064014801d001605b2014c12f0033021c00c8087007e021c005802f005202fc8fd8359023100fe0058339000d00ee005800f04d61122008c649002100d6324803e800f00d400340198032001a004c649001100e632480d6805f052c0034029824e001a00bc64900c1004600b80d721d5002e01480ff003a008c01781770092004401d82cf044a080c005855f03220784050816301ae01c2005c011005203fc00e8023005e05dc16784871226377402980e90016039a017c029008a00e402480ff02ce004401180ff007600ba022c0291226121c024854b002200ec00e855f03220784118853302c60b94105803f81ce038409f40398052244c24380490a96004401d801d039e00e42af81e1046207940b182e501ae04fc16780bc807300e401480490046244c24380ff00220074167807f01aa03c40b180af05360a5c073935f2abe005402d81a51ea6332201cc1bd0052008c0248011007606440f080a10476062c12d816305ca09c405e805b00be3bbc63a80d721a900de039825e8053027406d8011007609240f040118022024c01b8011044a00a4146800d031a016412f87b10bfe51fa014c011005200de008867b00ee02c408c40118022030c00640118172016401b830105060a1c13b803901b6001c07f827b0e2213a436690e903a615c46648010807300dc13b803e806f09dc00e85cd0bd201ec08980a50019007600e817102de0b5a01ac249002500ce0078066804f14bc22140138026112200ec185003a043c0b9811704ee142c2f885a10c1213ac221814500190076087811702e609dc003801d004e181410e8508804f043c13b800702e6045c00e8027043a110a013c0070b560bac2638026803b112417580c8803319d4b5d80c70027003c03f4009802e0104026816880070b942194001801205cc16782770222004c147828500020544007800302d216ac0654003800e11f4007854b018a00ec1df84ab079e4b6c28780cb05ca0064011867302ee32ec036887d14160afc06b804722b2037c01283bb144e03b400189b904fa28c200cc47d02aa1d3403785dd0f92038a000c00904ee001c0b9801d08fa) (q (ReplayFast.packedGroup 4 0x4401a803f0056085400d810705510006005800d004a000c2a58007002e070401480050002010418882870026058c0c38569007200840288009029e00bc02280b7065900be002800902b6003401280290082002c00b8001050e004c0b181870382000c00385690072008463a805080130094005800500520104006801700020a1c0098163030e15a40018007003a00240744005805200340058025000600742248027255e058c01e8005002b03a400a802f0a1e04da017c0250a96001c00580110ad10016002800b004a00a4957803d001a005c224826702c6009c7dd82430382000c2a580070032027c0c78083002200fc27e834503060a62002c0190016001c00680170892099c0024029802e001c0068019001600740178001089205fc133847d005200b40318775058e08dc15f402f80160c441438108802f001c00680190016007406580d502c6011c23e803702fe005c0174037804a001c00e847d031e003416780370016000c2a5803f0082056c04b801118ea1e1a01fc0370016003401280030a96001c01f801c808f003406a82cf006e032c0b1800b004a000c2a58007003a011c0bb818f009200fe013803f255d0126012801d02ee063c01b800b001a000c2a580070082025c0c98010808f003406a801900160074023817f002e) (ReplayFast.packedGroup 2 0x4a008c003800d0032002c00e8001001e00cc002847d000632ec01680f7003d000e0028001004a002c006800f255e010c2248163004e000c00a801c800b000401880250016003400792af008611240b18fbb004e43ec57d91fb007600cc0de80030a96001c00c801d013e063c0bf81610072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33851 : (runProg 6 (evenMask 217) (s33851,get4 s33851 0) p33851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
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
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h62 h64 h70 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7695 u28 28),(R u1 Z3 1)⟩,⟨Z993,(R Z4895 u124 124),Z993,Z993⟩,⟨Z1861,Z5839,Z1861,Z1861⟩,⟨(R u49 Z2688 49),Z7150,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z175,Z4064,Z7843,Z175⟩,⟨(R u87 Z1175 87),(R Z5051 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2072 u38 38),(R (R Z6597 u30 30) u64 64),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2883,(R (R Z7328 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z378 u16 16),Z4500,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5326,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),(R Z6848 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3242,Z7419,Z3242,Z3242⟩⟩,⟨⟨Z618,Z4744,Z618,Z618⟩,⟨(R u87 Z1615 87),(R Z5507 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2515 113),(R (R Z6973 u30 30) u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3517,Z7574,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7746 u28 28),(R u65 Z31 65)⟩,⟨Z1027,Z4937,Z1027,Z1027⟩,⟨Z1884,(R Z5867 u124 124),Z1884,Z1884⟩,⟨(R u102 Z2770 102),(R (R Z7184 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z193,(R Z4111 u124 124),Z193,Z193⟩,⟨(R u87 Z1191 87),Z5217,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2093,(R Z6739 u30 30),Z2093,Z2093⟩,⟨(R u26 Z2950 26),(R (R Z7347 u16 16) u80 80),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z459,(R Z4577 u124 124),Z459,Z459⟩,⟨Z1387,(R Z5387 u124 124),Z1387,Z1387⟩,⟨(R u45 Z2306 45),(R Z6883 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3314 u126 126),(R Z7447 u28 28),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4783,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1660,(R Z5690 u124 124),Z1660,Z1660⟩,⟨(R u113 Z2549 113),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,(R Z7622 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R (R Z7768 u28 28) u64 64),(R u65 Z65 65)⟩,⟨(R Z1065 u23 23),(R Z4963 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z6246 u16 16) u80 80),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u87 Z2831 87),(R (R Z7256 u28 28) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4240,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1218,Z5273,Z1218,Z1218⟩,⟨Z2201,(R (R Z6776 u16 16) u80 80),Z2201,Z2201⟩,⟨(R u43 Z3015 43),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4657,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,Z5445,Z1445,Z1445⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3372,Z7479,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4810 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1754 u38 38),Z5760,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2604 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R (R Z7651 u28 28) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R (R Z7790 u30 30) u64 64),(R u65 Z130 65)⟩,⟨(R Z1121 u30 30),Z5023,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2043,(R Z6456 u28 28),Z2043,Z2043⟩,⟨(R Z2864 u64 64),(R (R Z7305 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z343 87),Z4331,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1237 87),(R Z5300 u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2228 107),(R Z6805 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),(R (R Z7390 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4696,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1573 29),Z5477,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R Z2482 u110 110),(R (R Z6936 u28 28) u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3460,(R Z7526 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R Z958 u23 23),Z4867,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1819 107),Z5796,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2649,Z7077,Z2649,Z2649⟩,⟨Z3712,Z7675,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7703 u30 30),(R u65 Z19 65)⟩,⟨Z1001,(R Z4902 u124 124),Z1001,Z1001⟩,⟨Z1866,Z5846,Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z7161,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z179,Z4084,(R Z7848 u64 64),Z179⟩,⟨(R u87 Z1179 87),Z5196,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 Z2078 102),(R Z6708 u64 64),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2889,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z398,Z4554,Z398,Z398⟩,⟨(R u26 Z1315 26),Z5359,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2250 43),(R (R Z6855 u30 30) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3258,(R Z7425 u30 30),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4748 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1621 u93 93),Z5667,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2519 113),(R (R Z6982 u28 28) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,(R Z7587 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R Z7753 u28 28) u64 64),(R u1 Z36 1)⟩,⟨Z1031,Z4946,Z1031,Z1031⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨(R Z2782 u126 126),(R Z7201 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4194,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1195 87),Z5248,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6763 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2962 26),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z481 u14 14),Z4586,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1392,(R Z5400 u124 124),Z1392,Z1392⟩,⟨(R u109 Z2319 109),(R Z6888 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,(R (R Z7452 u28 28) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z750,Z4790,Z750,Z750⟩,⟨Z1669,Z5697,Z1669,Z1669⟩,⟨(R u113 Z2553 113),(R Z7013 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3595,Z7628,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3883,(R (R Z7775 u30 30) u64 64),(R Z87 u70 70)⟩,⟨(R Z1093 u93 93),Z4997,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R (R Z6292 u16 16) u64 64) u80 80),(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨Z2840,(R Z7282 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z325 u23 23),Z4252,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1224 u23 23),Z5279,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R Z2206 u110 110),Z6781,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3037 107),(R (R Z7371 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4672,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5451 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3380,Z7484,Z3380,Z3380⟩⟩,⟨⟨(R u26 Z897 26),Z4842,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u102 Z1769 102),(R Z5771 u124 124),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2614 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3654,(R Z7656 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z155,Z4032,(R Z7814 u64 64),Z155⟩,⟨Z1126,Z5028,Z1126,Z1126⟩,⟨Z2048,(R Z6530 u64 64),Z2048,Z2048⟩,⟨Z2868,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z353,Z4352,Z353,Z353⟩,⟨Z1242,Z5306,Z1242,Z1242⟩,⟨(R u107 Z2233 107),(R Z6819 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z594,Z4708,Z594,Z594⟩,⟨Z1579,Z5489,Z1579,Z1579⟩,⟨(R Z2486 u80 80),(R (R Z6945 u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3465,(R Z7534 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R u87 Z968 87),Z4872,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1833,Z5801,Z1833,Z1833⟩,⟨Z2664,Z7090,Z2664,Z2664⟩,⟨Z3719,Z7679,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R Z7722 u64 64),(R u65 Z23 65)⟩,⟨Z1016,Z4927,Z1016,Z1016⟩,⟨Z1873,Z5853,Z1873,Z1873⟩,⟨(R u113 Z2726 113),(R Z7172 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z185,Z4096,Z185,Z185⟩,⟨(R u87 Z1183 87),Z5202,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2085,(R (R Z6721 u28 28) u70 70),Z2085,Z2085⟩,⟨(R u113 Z2921 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4566,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5375,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u107 Z2270 107),Z6872,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3263,Z7432,Z3263,Z3263⟩⟩,⟨⟨(R u109 Z659 109),Z4772,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5673,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6997 u28 28) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3563,(R (R Z7596 u28 28) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7759 u28 28),(R u1 Z40 1)⟩,⟨Z1035,Z4951,Z1035,Z1035⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6044 u70 70),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R Z2810 u23 23),Z7236,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),Z4216,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1199 87),Z5253,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6767 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7358 u16 16) u28 28) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4604,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1399,(R Z5405 u124 124),Z1399,Z1399⟩,⟨(R u109 Z2323 109),(R Z6898 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,(R Z7457 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z775 u80 80),Z4795,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1676 u80 80),(R Z5702 u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7022 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,(R Z7634 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3954,(R Z7782 u30 30),(R u1 Z100 1)⟩,⟨Z1099,Z5012,Z1099,Z1099⟩,⟨Z2020,(R Z6312 u28 28),Z2020,Z2020⟩,⟨Z2846,(R (R Z7295 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z331,Z4288,Z331,Z331⟩,⟨(R u87 Z1229 87),Z5284,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2217 43),Z6790,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),(R (R Z7378 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4679,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5467,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3397,(R Z7500 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z921,(R Z4846 u124 124),Z921,Z921⟩,⟨(R u102 Z1775 102),(R Z5776 u124 124),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2628,(R (R Z7060 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3683,Z7665,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z161,(R Z4039 u124 124),(R Z7832 u64 64),Z161⟩,⟨Z1134,(R Z5039 u124 124),Z1134,Z1134⟩,⟨Z2056,(R Z6562 u28 28),Z2056,Z2056⟩,⟨Z2874,(R (R Z7316 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z359,Z4474,Z359,Z359⟩,⟨Z1246,Z5315,Z1246,Z1246⟩,⟨(R u107 Z2238 107),Z6824,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R Z7402 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z607,(R Z4726 u124 124),Z607,Z607⟩,⟨(R u29 Z1588 29),Z5495,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2507 113),(R Z6959 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z7556 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z979 87),Z4885,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1849,Z5806,Z1849,Z1849⟩,⟨(R Z2675 u124 124),(R Z7132 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3756,Z7683,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R (R Z7734 u28 28) u30 30),(R u65 Z27 65)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨Z1878,Z5859,Z1878,Z1878⟩,⟨(R u62 Z2745 62),(R (R Z7177 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z189,Z4106,Z189,Z189⟩,⟨(R u87 Z1187 87),Z5207,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2089 102),(R Z6729 u70 70),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u113 Z2934 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4571,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,(R Z5379 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2277 107),Z6876,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3310,Z7442,Z3310,Z3310⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z4778,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1653,(R Z5677 u124 124),Z1653,Z1653⟩,⟨(R u49 Z2529 49),(R (R Z7003 u30 30) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R Z7602 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7763 u28 28),(R u1 Z44 1)⟩,⟨Z1039,Z4959,Z1039,Z1039⟩,⟨(R u102 Z1970 102),(R (R Z6100 u64 64) u70 70),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2821,(R (R Z7248 u28 28) u30 30),Z2821,Z2821⟩⟩,⟨⟨(R Z268 u14 14),Z4232,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1213,Z5268,Z1213,Z1213⟩,⟨Z2178,(R (R Z6772 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7362 u16 16) u30 30) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨Z1410,(R Z5412 u124 124),Z1410,Z1410⟩,⟨(R u109 Z2327 109),(R Z6905 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4804,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5755,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7029 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,(R (R Z7643 u28 28) u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R (R Z7786 u30 30) u64 64),(R u65 Z118 65)⟩,⟨Z1107,Z5017,Z1107,Z1107⟩,⟨Z2028,Z6356,Z2028,Z2028⟩,⟨Z2853,(R (R Z7301 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z335,Z4322,Z335,Z335⟩,⟨(R u87 Z1233 87),(R Z5295 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2224 43),(R Z6797 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7386 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z565,(R Z4683 u124 124),Z565,Z565⟩,⟨(R (R (R u29 Z1491 29) u30 30) u61 61),Z5472,(R (R (R u29 Z1491 29) u30 30) u61 61),(R (R (R u29 Z1491 29) u30 30) u61 61)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6930 u16 16) u70 70) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3434,(R Z7511 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z932,Z4862,Z932,Z932⟩,⟨(R u43 Z1789 43),Z5782,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R (R Z7065 u16 16) u80 80),Z2645,Z2645⟩,⟨Z3691,Z7671,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z167,Z4054,Z7837,Z167⟩,⟨(R Z1144 u70 70),(R Z5044 u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2066,(R (R Z6568 u28 28) u64 64),Z2066,Z2066⟩,⟨Z2879,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z366,Z4488,Z366,Z366⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5321,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2242,(R Z6843 u28 28),Z2242,Z2242⟩,⟨(R Z3236 u64 64),(R Z7410 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4736,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1605,(R Z5500 u124 124),Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R Z6967 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7563 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z986,Z4890,Z986,Z986⟩,⟨Z1856,(R Z5811 u124 124),Z1856,Z1856⟩,⟨(R Z2679 u124 124),(R Z7140 u30 30),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3761,(R (R Z7688 u28 28) u30 30),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R (R Z7696 u28 28) u64 64),(R u1 Z4 1)⟩,⟨Z995,Z4897,Z995,Z995⟩,⟨Z1862,(R Z5840 u124 124),Z1862,Z1862⟩,⟨(R u49 Z2694 49),(R Z7151 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z176,Z4074,Z7844,Z176⟩,⟨(R u87 Z1176 87),Z5053,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2074,(R Z6652 u64 64),Z2074,Z2074⟩,⟨Z2884,(R (R Z7330 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z385,(R Z4504 u124 124),Z385,Z385⟩,⟨(R (R Z1302 u90 90) u93 93),Z5354,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6849 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3244,Z7421,Z3244,Z3244⟩⟩,⟨⟨(R u45 Z631 45),Z4745,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1616 87),Z5663,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2516 113),(R Z6978 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3519,Z7576,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R (R Z7747 u28 28) u64 64),(R u65 Z32 65)⟩,⟨Z1028,Z4942,Z1028,Z1028⟩,⟨Z1885,(R Z5870 u124 124),Z1885,Z1885⟩,⟨(R u102 Z2772 102),(R (R Z7186 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z194,(R Z4112 u124 124),Z194,Z194⟩,⟨(R u87 Z1192 87),Z5218,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2094,Z6740,Z2094,Z2094⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7351 u16 16) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4578 u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1388,Z5389,Z1388,Z1388⟩,⟨(R u45 Z2308 45),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3315 u124 124),(R Z7448 u28 28),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4784,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1662,Z5693,Z1662,Z1662⟩,⟨(R u113 Z2550 113),(R Z7010 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,Z7624,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7771 u30 30),(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),Z4965,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R Z6248 u16 16) u80 80),(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨(R u87 Z2832 87),(R Z7263 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4242 u124 124),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1219,(R Z5274 u124 124),Z1219,Z1219⟩,⟨(R Z2202 u110 110),(R (R Z6777 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3016 43),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4659,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3373,Z7480,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4812,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,(R Z7652 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z4012,(R Z7791 u30 30),Z139⟩,⟨Z1122,Z5024,Z1122,Z1122⟩,⟨Z2044,(R Z6492 u64 64),Z2044,Z2044⟩,⟨(R Z2865 u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4332,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1239,Z5302,Z1239,Z1239⟩,⟨(R u107 Z2229 107),(R Z6808 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R (R Z7391 u16 16) u64 64) u80 80),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4698 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u29 Z1575 29),(R Z5478 u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6937 u30 30) u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3462,(R (R Z7530 u28 28) u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z959 u23 23),Z4869,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),Z5797,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,Z7079,Z2651,Z2651⟩,⟨Z3713,Z7676,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R (R Z7704 u30 30) u64 64),(R u65 Z20 65)⟩,⟨Z1002,Z4921,Z1002,Z1002⟩,⟨Z1867,(R Z5847 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z7162 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z180,Z4086,(R Z7850 u64 64),Z180⟩,⟨(R u87 Z1180 87),Z5198,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z2079 102),(R Z6710 u64 64),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2890,(R (R (R Z7334 u16 16) u30 30) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4556,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1316 26),(R Z5360 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2251 43),Z6857,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3260,Z7428,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4750,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1625,Z5668,Z1625,Z1625⟩,⟨(R u113 Z2520 113),(R (R Z6983 u30 30) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3545,(R (R Z7588 u28 28) u30 30),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7754 u28 28),(R u1 Z37 1)⟩,⟨Z1032,Z4947,Z1032,Z1032⟩,⟨Z1889,(R Z5993 u30 30),Z1889,Z1889⟩,⟨Z2787,(R Z7217 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z207 1),Z4196,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1196 87),Z5249,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4588,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1394,Z5402,Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R (R Z6892 u30 30) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,(R Z7453 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z772 u80 80),Z4792,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1672 u80 80),Z5698,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2554 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3596,(R Z7629 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R Z7776 u30 30),Z88⟩,⟨Z1095,Z4998,Z1095,Z1095⟩,⟨Z2006,Z6296,Z2006,Z2006⟩,⟨Z2841,(R Z7292 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z328,Z4254,Z328,Z328⟩,⟨(R Z1226 u23 23),Z5280,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2212 43),(R Z6783 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R (R Z7374 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4674,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5453,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3382,(R Z7485 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u26 Z900 26),Z4843,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u102 Z1770 102),Z5773,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2616 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3656,(R Z7657 u30 30),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z158,Z4036,(R Z7817 u64 64),Z158⟩,⟨Z1128,Z5036,Z1128,Z1128⟩,⟨Z2049,(R (R Z6533 u28 28) u30 30),Z2049,Z2049⟩,⟨Z2869,(R (R (R Z7311 u16 16) u30 30) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z354,(R Z4358 u124 124),Z354,Z354⟩,⟨Z1243,(R Z5307 u124 124),Z1243,Z1243⟩,⟨(R u107 Z2234 107),(R Z6820 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,(R Z4712 u124 124),Z599,Z599⟩,⟨Z1582,(R Z5491 u124 124),Z1582,Z1582⟩,⟨(R u49 Z2495 49),(R (R Z6950 u30 30) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3467,(R Z7537 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u87 Z969 87),(R Z4873 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1837,Z5802,Z1837,Z1837⟩,⟨Z2667,Z7101,Z2667,Z2667⟩,⟨Z3722,Z7680,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,Z7725,(R u65 Z24 65)⟩,⟨Z1017,Z4928,Z1017,Z1017⟩,⟨Z1875,(R Z5854 u124 124),Z1875,Z1875⟩,⟨Z2731,(R (R Z7173 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z186,Z4100,Z186,Z186⟩,⟨(R u87 Z1184 87),Z5203,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z2086 102),(R (R Z6722 u30 30) u70 70),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2924 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4568,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5376,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 Z2272 107),(R Z6873 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3298,(R Z7433 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u78 Z703 78),Z4774,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5674,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6999 u28 28) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R Z7599 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7760 u28 28),(R u1 Z41 1)⟩,⟨Z1036,Z4954,Z1036,Z1036⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z6062 u28 28) u70 70),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2815,(R Z7237 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z237 65),Z4218,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1200 87),Z5254,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2155,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2155,Z2155⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z7359 u16 16) u28 28) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z500,Z4608,Z500,Z500⟩,⟨Z1407,Z5408,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R (R Z6900 u64 64) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7458 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z776,(R Z4796 u124 124),Z776,Z776⟩,⟨(R Z1677 u80 80),Z5704,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2558 113),(R Z7024 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,Z7638,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,(R Z7783 u30 30),(R u65 Z115 65)⟩,⟨Z1101,Z5014,Z1101,Z1101⟩,⟨Z2021,(R Z6314 u30 30),Z2021,Z2021⟩,⟨Z2847,(R (R Z7296 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z332 87),Z4294,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1230 87),Z5292,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2221 43),(R Z6792 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3047 u124 124),(R (R Z7381 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4680,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1477 29),Z5468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2435,Z2435⟩,⟨Z3415,(R Z7502 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z922,Z4848,Z922,Z922⟩,⟨(R u102 Z1776 102),Z5778,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2634,(R (R Z7061 u16 16) u80 80),Z2634,Z2634⟩,⟨Z3684,(R Z7666 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z162,(R Z4040 u124 124),Z7833,Z162⟩,⟨Z1136,Z5041,Z1136,Z1136⟩,⟨Z2057,(R Z6564 u28 28),Z2057,Z2057⟩,⟨Z2875,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z360,Z4476,Z360,Z360⟩,⟨Z1247,Z5317,Z1247,Z1247⟩,⟨(R u107 Z2239 107),Z6827,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7405,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z611,(R Z4728 u124 124),Z611,Z611⟩,⟨Z1591,(R Z5496 u124 124),Z1591,Z1591⟩,⟨(R u113 Z2508 113),(R (R Z6961 u28 28) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,Z7557,Z3495,Z3495⟩⟩,⟨⟨(R u87 Z980 87),(R Z4886 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1850,Z5807,Z1850,Z1850⟩,⟨(R Z2676 u124 124),(R (R Z7136 u28 28) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3758,(R Z7684 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7736 u28 28) u30 30),(R u65 Z28 65)⟩,⟨Z1024,Z4933,Z1024,Z1024⟩,⟨Z1879,(R Z5861 u124 124),Z1879,Z1879⟩,⟨(R u62 Z2749 62),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z190,Z4108,Z190,Z190⟩,⟨(R u87 Z1188 87),Z5212,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u102 Z2090 102),(R (R Z6730 u64 64) u70 70),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u113 Z2937 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1381 u28 28),Z5381,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2294 u124 124),(R Z6877 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7443 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4779,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1655,Z5679,Z1655,Z1655⟩,⟨(R u49 Z2530 49),(R (R Z7004 u30 30) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,(R (R Z7604 u30 30) u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7764 u28 28),(R u1 Z45 1)⟩,⟨Z1040,Z4960,Z1040,Z1040⟩,⟨(R u102 Z1972 102),(R (R Z6108 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u87 Z2822 87),(R Z7250 u28 28),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4234,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1214,Z5270,Z1214,Z1214⟩,⟨Z2179,(R (R Z6773 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2999,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z516 43),Z4652,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1411,Z5414,Z1411,Z1411⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6907 u28 28) u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3353,Z7471,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4806,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5756,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3632,(R Z7647 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R Z7787 u30 30),(R u65 Z125 65)⟩,⟨Z1108,(R Z5018 u124 124),Z1108,Z1108⟩,⟨Z2029,(R Z6364 u28 28),Z2029,Z2029⟩,⟨Z2856,(R (R Z7302 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u87 Z336 87),Z4324,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1234 87),Z5297,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2225 43),Z6801,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z567,(R Z4684 u124 124),Z567,Z567⟩,⟨(R u78 Z1559 78),Z5474,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3436,Z7520,Z3436,Z3436⟩⟩,⟨⟨(R Z933 u90 90),Z4863,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1792 43),(R Z5783 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2646,(R (R Z7066 u16 16) u80 80),Z2646,Z2646⟩,⟨Z3707,(R Z7672 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z172,Z4056,(R Z7839 u64 64),Z172⟩,⟨(R Z1145 u70 70),Z5046,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2067,(R Z6569 u30 30),Z2067,Z2067⟩,⟨Z2880,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z369,Z4494,Z369,Z369⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5322,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u43 Z2243 43),(R Z6844 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3238,Z7411,Z3238,Z3238⟩⟩,⟨⟨Z615,Z4739,Z615,Z615⟩,⟨(R u87 Z1606 87),Z5502,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2512 113),(R Z6969 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7566 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z989,(R Z4891 u124 124),Z989,Z989⟩,⟨Z1858,Z5813,Z1858,Z1858⟩,⟨(R Z2680 u124 124),(R Z7143 u30 30),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3762,(R Z7689 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R Z7697 u30 30),(R u1 Z8 1)⟩,⟨Z996,(R Z4898 u124 124),Z996,Z996⟩,⟨Z1863,Z5843,Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z7152,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z177,Z4076,Z7846,Z177⟩,⟨(R u87 Z1177 87),(R Z5055 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z2076 102),(R Z6672 u64 64),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2886,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z386,Z4510,Z386,Z386⟩,⟨(R Z1304 u90 90),Z5357,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2248 43),(R Z6850 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3246,(R Z7422 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u45 Z633 45),Z4746,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1617,Z5665,Z1617,Z1617⟩,⟨(R u113 Z2517 113),(R Z6980 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3521,(R Z7577 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7749 u28 28),(R u65 Z34 65)⟩,⟨Z1029,Z4943,Z1029,Z1029⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨(R u102 Z2776 102),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1193 87),(R Z5219 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2095,Z6742,Z2095,Z2095⟩,⟨(R u62 Z2958 62),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4579 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1390,Z5397,Z1390,Z1390⟩,⟨(R u45 Z2310 45),(R Z6886 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7449 u28 28),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4787,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1664,Z5694,Z1664,Z1664⟩,⟨(R u113 Z2551 113),(R Z7011 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,Z7625,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7772 u30 30),(R u65 Z70 65)⟩,⟨(R u87 Z1072 87),Z4993,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R (R Z6255 u16 16) u28 28) u80 80),(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨(R u87 Z2833 87),(R (R Z7264 u30 30) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z300,(R Z4244 u124 124),Z300,Z300⟩,⟨Z1220,Z5276,Z1220,Z1220⟩,⟨(R Z2203 u110 110),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3018 43),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4664 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1456,Z5448,Z1456,Z1456⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3375,Z7481,Z3375,Z3375⟩⟩,⟨⟨Z883,Z4839,Z883,Z883⟩,⟨(R Z1756 u38 38),Z5769,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2612 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3652,(R Z7654 u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z141,Z4016,(R (R Z7795 u30 30) u64 64),Z141⟩,⟨Z1123,Z5025,Z1123,Z1123⟩,⟨Z2046,(R Z6494 u28 28),Z2046,Z2046⟩,⟨(R Z2866 u64 64),(R (R Z7307 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4344,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1240,Z5303,Z1240,Z1240⟩,⟨(R u107 Z2230 107),(R Z6809 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7392 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4700 u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1576 29),Z5480,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6942 u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3463,(R Z7531 u30 30),Z3463,Z3463⟩⟩,⟨⟨Z960,Z4870,Z960,Z960⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2660,(R Z7086 u30 30),Z2660,Z2660⟩,⟨Z3715,(R Z7677 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z7710,(R u65 Z21 65)⟩,⟨Z1005,Z4922,Z1005,Z1005⟩,⟨Z1869,Z5849,Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z7163,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z181,Z4088,(R Z7851 u64 64),Z181⟩,⟨(R u87 Z1181 87),Z5199,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2080,(R Z6712 u64 64),Z2080,Z2080⟩,⟨Z2891,(R (R Z7335 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z402 u70 70),Z4562,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u26 Z1317 26),Z5362,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2252 43),(R Z6862 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3261,Z7429,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4768,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5669 u124 124),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7757 u28 28),(R u1 Z38 1)⟩,⟨Z1033,Z4948,Z1033,Z1033⟩,⟨Z1890,(R (R (R Z6038 u16 16) u70 70) u80 80),Z1890,Z1890⟩,⟨Z2795,(R Z7228 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z231 65),Z4208,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1197 87),Z5251,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6765 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u78 Z492 78),Z4600,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1395,Z5403,Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R Z6893 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R Z7455 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u80 80),Z4793,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1674 u80 80),(R Z5699 u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2555 113),(R Z7016 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,(R Z7632 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R Z7777 u30 30),(R u1 Z89 1)⟩,⟨Z1096,(R Z4999 u124 124),Z1096,Z1096⟩,⟨Z2017,Z6304,Z2017,Z2017⟩,⟨Z2843,(R (R Z7293 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z329 87),Z4276,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1227,Z5281,Z1227,Z1227⟩,⟨(R u43 Z2213 43),(R Z6784 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R (R Z7375 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4676,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5464,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3394,(R Z7488 u64 64),Z3394,Z3394⟩⟩,⟨⟨(R u26 Z901 26),Z4844,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1772,Z5774,Z1772,Z1772⟩,⟨(R u113 Z2617 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3658,(R Z7658 u30 30),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z159,(R Z4037 u124 124),Z7821,Z159⟩,⟨Z1130,Z5037,Z1130,Z1130⟩,⟨Z2054,(R Z6549 u28 28),Z2054,Z2054⟩,⟨Z2870,(R (R Z7313 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z356,(R Z4360 u124 124),Z356,Z356⟩,⟨Z1244,Z5309,Z1244,Z1244⟩,⟨(R u107 Z2235 107),Z6822,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z7399,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z605,Z4718,Z605,Z605⟩,⟨(R u29 Z1584 29),Z5493,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2505 49),(R Z6953 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R Z7551 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z970,Z4875,Z970,Z970⟩,⟨Z1840,Z5803,Z1840,Z1840⟩,⟨Z2670,Z7102,Z2670,Z2670⟩,⟨Z3733,(R Z7681 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7732 u64 64),(R u65 Z25 65)⟩,⟨Z1018,Z4930,Z1018,Z1018⟩,⟨Z1876,Z5856,Z1876,Z1876⟩,⟨Z2734,(R (R Z7175 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z187,Z4102,Z187,Z187⟩,⟨(R u87 Z1185 87),Z5204,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2087 102),(R Z6723 u70 70),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u113 Z2928 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4569,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5377,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u107 Z2273 107),Z6874,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3299,(R Z7434 u28 28),Z3299,Z3299⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4775,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5675,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,(R Z7600 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7761 u28 28),(R u1 Z42 1)⟩,⟨Z1037,Z4956,Z1037,Z1037⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6064 u28 28) u70 70),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2818,(R Z7238 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z4220,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z5255 u124 124),Z1201,Z1201⟩,⟨Z2175,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2175,Z2175⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7360 u16 16) u28 28) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4610 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1408,(R Z5409 u124 124),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R (R Z7460 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4798,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1678,(R Z5706 u124 124),Z1678,Z1678⟩,⟨Z2574,(R Z7025 u70 70),Z2574,Z2574⟩,⟨Z3618,Z7641,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3976,(R Z7784 u30 30),(R u65 Z116 65)⟩,⟨Z1102,Z5015,Z1102,Z1102⟩,⟨Z2022,(R Z6346 u64 64),Z2022,Z2022⟩,⟨Z2850,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z333,Z4296,Z333,Z333⟩,⟨(R u87 Z1231 87),Z5293,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2222 43),Z6794,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4681 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),Z5469,(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R Z2456 u64 64),(R (R (R Z6928 u16 16) u70 70) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3432,Z7506,Z3432,Z3432⟩⟩,⟨⟨(R Z930 u90 90),Z4859,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1781,Z5779,Z1781,Z1781⟩,⟨Z2640,(R (R Z7062 u16 16) u80 80),Z2640,Z2640⟩,⟨Z3688,Z7667,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z164,Z4046,Z7834,Z164⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨Z2058,(R (R Z6565 u28 28) u64 64),Z2058,Z2058⟩,⟨Z2877,(R (R Z7320 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z363,Z4478,Z363,Z363⟩,⟨Z1253,Z5318,Z1253,Z1253⟩,⟨(R u107 Z2240 107),(R Z6828 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7406,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4734,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1603 87),Z5498,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2509 113),(R (R Z6962 u30 30) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7558,Z3496,Z3496⟩⟩,⟨⟨(R u87 Z981 87),Z4888,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1852,(R Z5808 u124 124),Z1852,Z1852⟩,⟨Z2677,(R Z7138 u30 30),Z2677,Z2677⟩,⟨Z3759,(R Z7686 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7739 u28 28) u30 30),(R u65 Z29 65)⟩,⟨Z1025,(R Z4934 u124 124),Z1025,Z1025⟩,⟨Z1880,(R Z5863 u124 124),Z1880,Z1880⟩,⟨(R Z2757 u38 38),(R (R (R Z7179 u16 16) u30 30) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z191,(R Z4109 u124 124),Z191,Z191⟩,⟨(R u87 Z1189 87),Z5213,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u102 Z2091 102),(R (R Z6732 u16 16) u80 80),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2942,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),Z4574,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1382 u28 28),Z5384,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2299 45),(R Z6880 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7444 u28 28) u30 30),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4780,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1656,Z5688,Z1656,Z1656⟩,⟨(R u49 Z2531 49),(R (R Z7005 u30 30) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3574,(R Z7617 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R (R Z7765 u28 28) u64 64),(R u65 Z63 65)⟩,⟨Z1041,Z4961,Z1041,Z1041⟩,⟨(R u102 Z1975 102),(R (R Z6236 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u87 Z2823 87),(R Z7253 u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z270 u38 38),Z4236,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1215,Z5271,Z1215,Z1215⟩,⟨Z2196,(R (R Z6774 u16 16) u80 80),Z2196,Z2196⟩,⟨(R u43 Z3005 43),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4654,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1412,(R Z5416 u124 124),Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z6913 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z7474,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4808,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5757,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7032 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,(R Z7648 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R Z7788 u30 30),(R u65 Z126 65)⟩,⟨Z1111,Z5020,Z1111,Z1111⟩,⟨Z2032,(R Z6400 u64 64),Z2032,Z2032⟩,⟨Z2859,(R (R Z7303 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z340 87),Z4329,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1235 87),Z5298,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2226 107),Z6802,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7388 u16 16) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4692,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5475,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6933 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3437,(R Z7521 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R Z934 u90 90),Z4864,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),Z5785,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2647,Z2647⟩,⟨Z3708,Z7673,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z173,Z4058,(R Z7841 u64 64),Z173⟩,⟨(R Z1146 u70 70),Z5047,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2068,(R Z6578 u30 30),Z2068,Z2068⟩,⟨Z2881,(R (R Z7325 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z372,Z4496,Z372,Z372⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5323,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u43 Z2244 43),(R Z6845 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3239,(R Z7413 u28 28),Z3239,Z3239⟩⟩,⟨⟨(R Z616 u80 80),Z4741,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u87 Z1607 87),(R Z5503 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2513 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z990,Z4893,Z990,Z990⟩,⟨Z1859,(R Z5815 u124 124),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R (R Z7144 u30 30) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R Z7690 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7701 u30 30),(R u1 Z18 1)⟩,⟨Z999,Z4900,Z999,Z999⟩,⟨Z1864,(R Z5844 u124 124),Z1864,Z1864⟩,⟨(R u113 Z2712 113),Z7160,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z178,Z4082,(R Z7847 u64 64),Z178⟩,⟨(R u87 Z1178 87),Z5193,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z2077 102),Z6682,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2888,(R (R Z7332 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z389,Z4512,Z389,Z389⟩,⟨(R (R Z1305 u90 90) u93 93),Z5358,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2249 43),(R Z6851 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3252,(R Z7424 u28 28),Z3252,Z3252⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4747,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u87 Z1618 87),Z5666,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2518 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3525,(R Z7578 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7752 u28 28),Z35⟩,⟨Z1030,Z4945,Z1030,Z1030⟩,⟨Z1887,Z5976,Z1887,Z1887⟩,⟨(R u102 Z2779 102),(R Z7192 u28 28),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4120,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1194 87),Z5221,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2100,(R Z6747 u64 64),Z2100,Z2100⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4580 u124 124),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1391,Z5398,Z1391,Z1391⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6887 u70 70),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3318,(R Z7451 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z749 u16 16),Z4789,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1666,(R Z5695 u124 124),Z1666,Z1666⟩,⟨(R u113 Z2552 113),(R Z7012 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3593,(R Z7626 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z7774 u30 30),(R u65 Z71 65)⟩,⟨(R u87 Z1084 87),Z4996,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R Z6268 u16 16) u80 80),(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨Z2834,(R Z7271 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z309,Z4250,Z309,Z309⟩,⟨Z1221,Z5278,Z1221,Z1221⟩,⟨(R Z2204 u110 110),Z6779,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3019 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4670,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1460 u90 90),Z5449,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3378,(R Z7482 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u26 Z894 26),Z4840,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u102 Z1768 102),Z5770,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2613 113),Z7047,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3653,(R Z7655 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z150,Z4030,(R (R Z7796 u30 30) u64 64),Z150⟩,⟨Z1125,(R Z5026 u124 124),Z1125,Z1125⟩,⟨Z2047,(R Z6496 u28 28),Z2047,Z2047⟩,⟨Z2867,(R (R Z7308 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z348,Z4350,Z348,Z348⟩,⟨Z1241,(R Z5304 u124 124),Z1241,Z1241⟩,⟨(R u107 Z2232 107),(R Z6817 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z7393 u16 16) u80 80),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4706,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1578,Z5488,Z1578,Z1578⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6944 u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3464,(R Z7532 u30 30),Z3464,Z3464⟩⟩,⟨⟨(R u87 Z967 87),Z4871,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1830 107),(R Z5799 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2661,Z7089,Z2661,Z2661⟩,⟨Z3716,Z7678,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R Z7711 u64 64),(R u65 Z22 65)⟩,⟨Z1008,Z4925,Z1008,Z1008⟩,⟨Z1870,(R Z5851 u124 124),Z1870,Z1870⟩,⟨(R u113 Z2725 113),Z7165,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z184,Z4094,(R Z7852 u64 64),Z184⟩,⟨(R u87 Z1182 87),Z5201,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2083,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2083,Z2083⟩,⟨Z2892,(R (R Z7336 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4564,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1327 26),Z5373,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2269 107),Z6869,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3262,Z7430,Z3262,Z3262⟩⟩,⟨⟨(R u109 Z657 109),Z4769,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5671,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2522,(R (R (R Z6992 u28 28) u30 30) u70 70),Z2522,Z2522⟩,⟨Z3547,(R Z7595 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R (R Z7758 u28 28) u64 64),(R u1 Z39 1)⟩,⟨Z1034,(R Z4949 u124 124),Z1034,Z1034⟩,⟨(R u45 Z1905 45),(R (R (R Z6040 u16 16) u70 70) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2809 u23 23),Z7234,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4214,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1198 87),Z5252,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6766 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7357 u16 16) u28 28) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4602,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1398,Z5404,Z1398,Z1398⟩,⟨(R u109 Z2322 109),(R Z6895 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,(R Z7456 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R Z774 u80 80),Z4794,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1675 u80 80),Z5701,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,(R Z7633 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R (R Z7781 u30 30) u64 64),(R u1 Z91 1)⟩,⟨Z1098,Z5001,Z1098,Z1098⟩,⟨Z2018,(R Z6310 u28 28),Z2018,Z2018⟩,⟨Z2844,(R (R Z7294 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z330,Z4280,Z330,Z330⟩,⟨(R u87 Z1228 87),(R Z5282 u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2214 43),Z6788,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4677,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1464 u124 124),Z5466,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3395,Z7490,Z3395,Z3395⟩⟩,⟨⟨Z906,Z4845,Z906,Z906⟩,⟨(R u102 Z1774 102),Z5775,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2626,(R (R (R Z7059 u16 16) u30 30) u80 80),Z2626,Z2626⟩,⟨Z3680,(R (R Z7659 u30 30) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z160,(R Z4038 u124 124),(R Z7822 u64 64),Z160⟩,⟨Z1132,Z5038,Z1132,Z1132⟩,⟨Z2055,(R Z6556 u28 28),Z2055,Z2055⟩,⟨Z2871,(R (R Z7315 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z357,Z4366,Z357,Z357⟩,⟨Z1245,(R Z5311 u124 124),Z1245,Z1245⟩,⟨(R u107 Z2237 107),Z6823,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7401 u28 28),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z606,Z4720,Z606,Z606⟩,⟨(R u29 Z1585 29),Z5494,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2506 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7552,Z3489,Z3489⟩⟩,⟨⟨Z972,Z4884,Z972,Z972⟩,⟨Z1841,(R Z5804 u124 124),Z1841,Z1841⟩,⟨Z2673,(R Z7117 u64 64),Z2673,Z2673⟩,⟨Z3739,Z7682,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R (R Z7733 u28 28) u30 30),(R u65 Z26 65)⟩,⟨Z1019,Z4931,Z1019,Z1019⟩,⟨Z1877,(R Z5857 u124 124),Z1877,Z1877⟩,⟨(R u62 Z2736 62),(R (R Z7176 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z188,Z4104,Z188,Z188⟩,⟨(R u87 Z1186 87),(R Z5205 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2088 102),(R Z6725 u70 70),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u113 Z2930 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4570,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5378,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 Z2275 107),Z6875,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3300,(R Z7435 u30 30),Z3300,Z3300⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4777,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1652,Z5676,Z1652,Z1652⟩,⟨(R u49 Z2528 49),(R (R Z7002 u30 30) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3569,(R Z7601 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R (R Z7762 u28 28) u64 64),(R u1 Z43 1)⟩,⟨Z1038,Z4957,Z1038,Z1038⟩,⟨(R u109 Z1931 109),(R (R Z6066 u30 30) u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2820 87),(R Z7247 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z244 u70 70),Z4228,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1212,Z5257,Z1212,Z1212⟩,⟨Z2176,(R (R Z6771 u16 16) u80 80),Z2176,Z2176⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4612 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1409,Z5411,Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z6902 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7467 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4803,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5754,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R Z7642 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R Z7785 u30 30),(R u65 Z117 65)⟩,⟨Z1105,Z5016,Z1105,Z1105⟩,⟨Z2026,(R Z6348 u64 64),Z2026,Z2026⟩,⟨Z2852,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z334 87),Z4300,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1232 87),Z5294,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2223 43),(R Z6796 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7383 u16 16) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z559,(R Z4682 u124 124),Z559,Z559⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),(R Z5470 u124 124),(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R Z2457 u16 16),(R (R (R Z6929 u16 16) u70 70) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3433,Z7507,Z3433,Z3433⟩⟩,⟨⟨(R Z931 u90 90),Z4861,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1784,(R Z5780 u124 124),Z1784,Z1784⟩,⟨Z2642,(R (R Z7063 u16 16) u80 80),Z2642,Z2642⟩,⟨Z3689,Z7668,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z166,Z4048,(R Z7836 u64 64),Z166⟩,⟨(R Z1142 u70 70),Z5043,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2059,(R (R Z6566 u28 28) u64 64),Z2059,Z2059⟩,⟨Z2878,(R (R Z7321 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z365,Z4480,Z365,Z365⟩,⟨Z1254,Z5320,Z1254,Z1254⟩,⟨(R u107 Z2241 107),Z6837,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7408,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4735,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1604,Z5499,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R Z6965 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R Z7560 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z982,Z4889,Z982,Z982⟩,⟨Z1853,Z5810,Z1853,Z1853⟩,⟨(R Z2678 u124 124),(R Z7139 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3760,(R Z7687 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R (R (R Z7740 u28 28) u30 30) u64 64),(R u65 Z30 65)⟩,⟨Z1026,Z4936,Z1026,Z1026⟩,⟨Z1882,Z5865,Z1882,Z1882⟩,⟨(R u102 Z2763 102),(R (R Z7182 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z192,(R Z4110 u124 124),Z192,Z192⟩,⟨(R u87 Z1190 87),Z5216,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2092,(R Z6738 u28 28),Z2092,Z2092⟩,⟨Z2946,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),Z4576,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1383 u28 28),Z5385,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),(R Z6882 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7445 u28 28),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z724,(R Z4781 u124 124),Z724,Z724⟩,⟨Z1658,Z5689,Z1658,Z1658⟩,⟨(R u49 Z2532 49),(R (R Z7006 u30 30) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,Z7618,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R (R Z7767 u28 28) u64 64),(R u65 Z64 65)⟩,⟨Z1042,Z4962,Z1042,Z1042⟩,⟨(R u102 Z1981 102),(R (R Z6242 u16 16) u80 80),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u87 Z2828 87),(R Z7255 u28 28),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4238,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1217,Z5272,Z1217,Z1217⟩,⟨Z2197,(R (R Z6775 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u43 Z3009 43),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z521 43),Z4656,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1444,Z5444,Z1444,Z1444⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3359,(R Z7478 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4809,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R Z5758 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3635,(R Z7650 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R Z7789 u30 30),(R u65 Z127 65)⟩,⟨Z1114,Z5022,Z1114,Z1114⟩,⟨Z2041,(R Z6448 u64 64),Z2041,Z2041⟩,⟨(R Z2861 u64 64),(R (R Z7304 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z342 87),Z4330,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1236 87),Z5299,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2227 107),Z6803,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),(R (R Z7389 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4694,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,Z5476,Z1572,Z1572⟩,⟨Z2478,(R Z6934 u70 70),Z2478,Z2478⟩,⟨Z3439,(R (R Z7522 u28 28) u30 30),Z3439,Z3439⟩⟩,⟨⟨(R Z957 u23 23),(R Z4865 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1818 107),(R Z5787 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,(R Z7072 u28 28),Z2648,Z2648⟩,⟨Z3710,Z7674,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z174,Z4062,(R Z7842 u64 64),Z174⟩,⟨(R Z1147 u70 70),(R Z5048 u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2069,(R Z6594 u30 30),Z2069,Z2069⟩,⟨Z2882,(R (R Z7327 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z374 u16 16),Z4498,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1296,(R Z5324 u124 124),Z1296,Z1296⟩,⟨(R u43 Z2245 43),(R (R Z6847 u28 28) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3241,(R Z7414 u30 30),Z3241,Z3241⟩⟩,⟨⟨(R Z617 u80 80),Z4742,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1608,Z5505,Z1608,Z1608⟩,⟨(R u113 Z2514 113),(R (R Z6972 u28 28) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R Z7569 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z992,Z4894,Z992,Z992⟩,⟨Z1860,Z5838,Z1860,Z1860⟩,⟨(R u49 Z2687 49),Z7146,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3764,(R Z7693 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33851 ok33851)
