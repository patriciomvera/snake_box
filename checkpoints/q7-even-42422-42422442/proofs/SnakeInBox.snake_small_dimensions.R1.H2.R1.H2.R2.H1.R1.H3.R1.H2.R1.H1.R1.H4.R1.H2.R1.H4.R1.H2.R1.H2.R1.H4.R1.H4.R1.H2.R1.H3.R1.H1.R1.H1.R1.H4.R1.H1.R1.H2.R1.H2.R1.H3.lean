import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s32907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 7600833264370896437278) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 950356287794053132) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 129754184122416) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292645) (lf 8855301938875533361192) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 950360688256548912) (lf 130306155323589) (lf 130306155323589)) (lf 15906726091)) (node (node (lf 1712265) (lf 86871619387416) (lf 1712265) (lf 1712265)) (node (lf 102816485367955) (lf 139650057355316) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728707) (lf 8560117987306438590472) (lf 1728707) (lf 1728707)) (lf 62129454063665)) (node (node (lf 10671579275) (lf 11274616860) (lf 10671579275) (lf 10671579275)) (node (lf 94298575369917379513745432) (lf 8265069196502723313736) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1007691) (lf 129752305074196) (lf 1007691) (lf 1007691)) (lf 17114816699))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 8264961087021922041886) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 1004396184921784334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 129754720993336) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (node (lf 401451) (lf 139649252048936) (lf 401451) (lf 401451)) (node (lf 100949364644900102929465414) (lf 1044957721445335096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057873069)) (node (node (lf 99516071190675) (lf 8855247886883911794712) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 116560447045686) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 6789194529629104635916) (lf 134704470204565) (lf 134704470204565)) (lf 132507057856689)) (node (node (lf 12953313433) (lf 918834384642424860) (lf 12953313433) (lf 12953313433)) (node (lf 11585104749883086422042) (lf 139651667968076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1663131) (lf 101166076067876) (lf 1663131) (lf 1663131)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 113260301500446) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 950373880517230612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 130857722298476) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 13087752250) (lf 13758472331) (lf 13758472331)) (node (lf 909351) (lf 112161729380396) (lf 909351) (lf 909351)) (node (lf 1712209) (lf 950373883738456132) (lf 1712209) (lf 1712209)) (lf 8855504637150434525356)) (node (node (lf 3691241495) (lf 7600959361861928157208) (lf 3691241495) (lf 3691241495)) (node (lf 1098979476296319124) (lf 116560715481146) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777863) (lf 90169483231246) (lf 1777863) (lf 1777863)) (lf 68727329169461)) (node (node (lf 1351717) (lf 1008916274136809500) (lf 1351717) (lf 1351717)) (node (lf 532511) (lf 9372081013107238862932) (lf 532511) (lf 532511)) (node (lf 14832804045) (lf 97867675353126) (lf 14832804045) (lf 14832804045)) (lf 139654890127584))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204834) (lf 9297969753449839362088) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928820162635) (lf 950356289538883622) (lf 59928820162635) (lf 59928820162635)) (lf 132506789404873)) (node (node (lf 9597722761) (lf 17047249022) (lf 9597722761) (lf 9597722761)) (node (lf 132503030833321) (lf 105565196386356) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573321) (lf 76974940848136) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762366017742)) (node (node (lf 10330573028832560988168) (lf 756691601501437980) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107986675685277862) (lf 8855365002464456196160) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973385241) (lf 6494019607249497178132) (lf 5973385241) (lf 5973385241)) (lf 17114783987)) (node (node (lf 8412490009117514285188) (lf 16912449564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526449) (lf 1004399483054063624) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 114360618450986) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408153)))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 7379508364282998194206) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 14966423564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 8707800048277673082928) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3539325) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 7822320299542938452008) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 950367285326413872) (lf 130306960629957) (lf 130306960629957)) (lf 16040943787)) (node (node (lf 3422724115) (lf 7379454317788934766616) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 102266795671606) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 129751499767816) (lf 64327135043605) (lf 64327135043605)) (lf 13577312605488242360368)) (node (node (lf 837756402512576650) (lf 900814488306286620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288719529) (lf 123158724870216) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 2072701))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 7822257243650597011486) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 14966439950) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 8707800052675719594040) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 878301994170105896) (lf 13624270987) (lf 13624270987)) (node (lf 3288653839) (lf 9297969755648862617644) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644899552838074382) (lf 14161576004) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104396091621)) (node (node (lf 117108257235077) (lf 7527091320773662916632) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 9298167919530025418806) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 97865930522636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175145137)) (node (node (lf 15101075615) (lf 864793387331960860) (lf 15101075615) (lf 15101075615)) (node (lf 137451504287914) (lf 8855446074954330406990) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321749) (lf 114360215797796) (lf 6510321749) (lf 6510321749)) (lf 17114783983))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 123155906297886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 1004393987374891044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 8781695128555888640080) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758734477) (lf 1135014321366990912) (lf 13758734477) (lf 13758734477)) (node (lf 4362477613) (lf 9371900847131911159852) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 1044951125986181200) (lf 53331750412361) (lf 53331750412361)) (lf 1957999)) (node (node (lf 12282175639) (lf 112160387203096) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 9371954898024021098554) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 8781397854696597929998) (lf 2023635) (lf 2023635)) (lf 134706483601589)) (node (node (lf 88255274378863047984037892) (lf 13690830876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3959873567) (lf 139653010145376) (lf 3959873567) (lf 3959873567)) (node (lf 794719) (lf 129753513033766) (lf 794719) (lf 794719)) (lf 138554573062336))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 7600878305864728363048) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 14966636582) (lf 59928820162573) (lf 59928820162573)) (lf 132506789388457)) (node (node (lf 1171593) (lf 900803493189877784) (lf 1171593) (lf 1171593)) (node (lf 12953460905) (lf 7822347327737772490804) (lf 12953460905) (lf 12953460905)) (node (lf 16174948559) (lf 6493992579054663139336) (lf 16174948559) (lf 16174948559)) (lf 1144046262788341966)) (node (node (lf 12416393365) (lf 900806791724777500) (lf 12416393365) (lf 12416393365)) (node (lf 1107986125593821334) (lf 8265096213702441074752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 9002776801278559600660) (lf 15101272277) (lf 15101272277)) (lf 16577781943)) (node (node (lf 100616656707719) (lf 6715371534432717832222) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 1004410478170505224) (lf 1614019) (lf 1614019)) (node (lf 1843409) (lf 134151828045866) (lf 1843409) (lf 1843409)) (lf 3391773)))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 8855247890182446678046) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 1044957718492545036) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8781713125362212110384) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577741) (lf 112161460944936) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1062965522348212272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613)) (node (node (lf 12013723795) (lf 6715389545532692463640) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 9371810780636921724982) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510599237829) (lf 6789068428839538032652) (lf 121510599237829) (lf 121510599237829)) (lf 132507192107217)) (node (node (lf 1279072873654468628) (lf 11543085084) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115288703129) (lf 8855365009061525962828) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 7674611236765148987428) (lf 1810587) (lf 1810587)) (lf 1711436586065690716))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 7379562407478526738462) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 950349691261059092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 127556503011396) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 7449485327) (lf 100067101294636) (lf 7449485327) (lf 7449485327)) (node (lf 113813078204559) (lf 15570985064) (lf 113813078204559) (lf 113813078204559)) (lf 139104396091565)) (node (node (lf 954846693886673028) (lf 9371783742546483036184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573477) (lf 139650191573046) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 107761535320076) (lf 729111) (lf 729111)) (lf 16577896691)) (node (node (lf 123158188507288) (lf 1080966172666970140) (lf 123158188507288) (lf 123158188507288)) (node (lf 1126002723126591642) (lf 9298239990318203011150) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 134151425392676) (lf 6241820749) (lf 6241820749)) (lf 17114833089))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 9298239963929923944478) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893214411) (lf 14161313828) (lf 13893214411) (lf 13893214411)) (lf 15503777959)) (node (node (lf 5301854223) (lf 14228676692) (lf 5301854223) (lf 5301854223)) (node (lf 7583834161) (lf 138550008840236) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418185) (lf 1062977069569114216) (lf 62127843418185) (lf 62127843418185)) (lf 8523735119)) (node (node (lf 12282224791) (lf 113259898847256) (lf 12282224791) (lf 12282224791)) (node (lf 3691405351) (lf 139650460008506) (lf 3691405351) (lf 3691405351)) (node (lf 1826967) (lf 107761669537806) (lf 1826967) (lf 1826967)) (lf 134705544077493)) (node (node (lf 95119098552453) (lf 1144027563506122780) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523309087) (lf 139654889193596) (lf 8523309087) (lf 8523309087)) (node (lf 1843423) (lf 8781587019075087368230) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 3457393) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 9371765736944066543656) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 1004399485335765034) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1080992019110461608)) (node (node (lf 1712271) (lf 10200776728) (lf 1712271) (lf 1712271)) (node (lf 1080969475564863656) (lf 116560312827956) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101206733) (lf 6789149491433807593480) (lf 15101206733) (lf 15101206733)) (lf 62129856946257)) (node (node (lf 14564139161) (lf 1134993975837704220) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813337) (lf 131954281152576) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272217) (lf 7674638249566820237332) (lf 15101272217) (lf 15101272217)) (lf 8389615675)) (node (node (lf 819747502366670982) (lf 8264898036627138740254) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 950337596096102412) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 101166881374256) (lf 1892581) (lf 1892581)) (lf 3522845)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 6863008537417445982238) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 1099000914021089292) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 130853829984306) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 1335324) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907596) (lf 123156577386536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 14161428530) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68726792233005)) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 9371864823832450269238) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 90169349013516) (lf 134704738771093) (lf 134704738771093)) (lf 16175194321)) (node (node (lf 10671579279) (lf 1135006070465789980) (lf 10671579279) (lf 10671579279)) (node (lf 864792845495894168) (lf 123158993305676) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728715) (lf 8560081973902582349860) (lf 1728715) (lf 1728715)) (lf 16980549869))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 9371810767442782191646) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 950360686377500692) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 130855843250256) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121271134789642) (lf 12215148598) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 352271) (lf 105564659515436) (lf 352271) (lf 352271)) (node (lf 8191291231262545068174) (lf 15973638254) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 130307497500845)) (node (node (lf 954862087250813060) (lf 7822284261949826400280) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025301) (lf 9371810782835944980538) (lf 134702591025301) (lf 134702591025301)) (node (lf 974871) (lf 130851279847436) (lf 974871) (lf 974871)) (lf 16577880243)) (node (node (lf 1351843) (lf 12885426204) (lf 1351843) (lf 1351843)) (node (lf 8523358267) (lf 123159530176596) (lf 8523358267) (lf 8523358267)) (node (lf 6241755165) (lf 96768163708966) (lf 6241755165) (lf 6241755165)) (lf 16980517089))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 94569274638376) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 1044957720103157796) (lf 13893197963) (lf 13893197963)) (lf 108807456308923179341512744)) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (node (lf 62126769446953) (lf 100067638165556) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 1071986467847127148) (lf 114912858317001) (lf 114912858317001)) (lf 132507192058063)) (node (node (lf 31337759285257) (lf 131951596797976) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 130851414065166) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1103514964915290292)) (node (node (lf 99517413499013) (lf 1135030259721961500) (lf 99517413499013) (lf 99517413499013)) (node (lf 1040415) (lf 1004392885984198664) (lf 1040415) (lf 1040415)) (node (lf 1843297) (lf 9002812842170206535722) (lf 1843297) (lf 1843297)) (lf 3326217))) (node (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 7379562412976084877352) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1044957720505810986) (lf 130305886871749) (lf 130305886871749)) (lf 1925227)) (node (node (lf 1450125) (lf 6715326495137909162008) (lf 1450125) (lf 1450125)) (node (lf 92487031319405306755432466) (lf 9298167918430513791028) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16175079633) (lf 6789194527430081380360) (lf 16175079633) (lf 16175079633)) (lf 62129856716849)) (node (node (lf 1946378259) (lf 900812289282998300) (lf 1946378259) (lf 1946378259)) (node (lf 35737953542185) (lf 7600977402648716738632) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 97866467393556) (lf 761931) (lf 761931)) (lf 16980599019)) (node (node (lf 1035927981061849222) (lf 6641602572536254922782) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1004392886252634124) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 9002839867066505691184) (lf 1876131) (lf 1876131)) (lf 3473695))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 8855211861385427648542) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 1004399483322499084) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 130853695766576) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292621) (lf 105564391079976) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1004403883784994864) (lf 114912724033677) (lf 114912724033677)) (lf 15906726059)) (node (node (lf 14027202697) (lf 9297870665461944008728) (lf 14027202697) (lf 14027202697)) (node (lf 133603213615283) (lf 9372080995515052818484) (lf 133603213615283) (lf 133603213615283)) (node (lf 1990867) (lf 107761266884616) (lf 1990867) (lf 1990867)) (lf 13577312605488510992464)) (node (node (lf 12550660251) (lf 1134999473395925020) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719541) (lf 8855365006862502707272) (lf 106115288719541) (lf 106115288719541)) (node (lf 614427) (lf 130851816718356) (lf 614427) (lf 614427)) (lf 16846315707))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 100066161770526) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 1004399483456716814) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 130854232637496) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 3288686607) (lf 7527082324569524437036) (lf 3288686607) (lf 3288686607)) (node (lf 100948774286038799349235726) (lf 1062965522885083192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104127639757)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 9298113876334496874550) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 96766418878476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16175177937)) (node (node (lf 15100797081) (lf 12214255644) (lf 15100797081) (lf 15100797081)) (node (lf 102816351084699) (lf 8855392031758801862734) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 8560118002699601379364) (lf 2056347) (lf 2056347)) (lf 14093884496544902529118))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222793) (lf 116558836432926) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 1044951121959649300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 134156257230956) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 1144016570873266234) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449403407) (lf 113261241024556) (lf 7449403407) (lf 7449403407)) (node (lf 44535523156041) (lf 1062965523690389572) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007368015970476)) (node (node (lf 10268893331) (lf 109961363914776) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 9371900854828492554298) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023641) (lf 7674584203072756809742) (lf 2023641) (lf 2023641)) (lf 13724904574675183108148)) (node (node (lf 29140078370853) (lf 13422362652) (lf 29140078370853) (lf 29140078370853)) (node (lf 1040449) (lf 131956428636256) (lf 1040449) (lf 1040449)) (node (lf 16980353237) (lf 101166210285606) (lf 16980353237) (lf 16980353237)) (lf 139654890127552))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 9371756729744811786280) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 1004399485067329574) (lf 42336231399437) (lf 42336231399437)) (lf 132506789404841)) (node (node (lf 1171597) (lf 711652306021744664) (lf 1171597) (lf 1171597)) (node (lf 12953460909) (lf 109963242962996) (lf 12953460909) (lf 12953460909)) (node (lf 132505178595529) (lf 6272532570977943535624) (lf 132505178595529) (lf 132505178595529)) (lf 1144046262788374758)) (node (node (lf 10330573028832560971784) (lf 774706000279355420) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107986675685277846) (lf 113262583201856) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510288969) (lf 6567806583544469602324) (lf 6510288969) (lf 6510288969)) (lf 16577880247)) (node (node (lf 8412526037914533249156) (lf 17046683676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581241) (lf 1004403881100640264) (lf 1581241) (lf 1581241)) (node (lf 1585320401457315920) (lf 127554758180906) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 7527082316872943042590) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 950367282910494732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 8781587024572645507120) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125901) (lf 8265042157312772997160) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 950373882396278832) (lf 121509793800333) (lf 121509793800333)) (lf 16846250155)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 9371783759039157452854) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577312604388730732592)) (node (node (lf 15944730714125) (lf 927836086473162780) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719513) (lf 131954818023496) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 7674593222366639472676) (lf 1810643) (lf 1810643)) (lf 14020088513050675347548))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8264979101420431556638) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 1004417075643023374) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 8707908139066776682552) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 864783498371137576) (lf 11476885643) (lf 11476885643)) (node (lf 7449485351) (lf 9371756731943835041836) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967751) (lf 14966882372) (lf 131405666967751) (lf 131405666967751)) (lf 132507057823949)) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 9371954895824997842998) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 9002812825677532119052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16174948529)) (node (node (lf 1581209) (lf 900822184887795740) (lf 1581209) (lf 1581209)) (node (lf 137451504287898) (lf 123159127523406) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321741) (lf 127554355527716) (lf 6510321741) (lf 6510321741)) (lf 1148555360443678942))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123428) (lf 9298167906335885885470) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 1004396186398179364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 8781713142954398154832) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 8855446056262632734764) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434569) (lf 1062965524495695952) (lf 62127843434569) (lf 62127843434569)) (lf 69826572574799)) (node (node (lf 10671546515) (lf 9298077831044803428376) (lf 10671546515) (lf 10671546515)) (node (lf 3825655859) (lf 131953878499386) (lf 3825655859) (lf 3825655859)) (node (lf 1728663) (lf 93468018163726) (lf 1728663) (lf 1728663)) (lf 139104664461525)) (node (node (lf 88255274414891845003001860) (lf 1144026463994478620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523309111) (lf 138554572243056) (lf 8523309111) (lf 8523309111)) (node (lf 778319) (lf 130853024677926) (lf 778319) (lf 778319)) (lf 3227907))) (node (node (node (lf 22541666164743) (lf 3342701) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941055131685) (lf 8264961092519480180776) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 1044951123167608870) (lf 59928551661581) (lf 59928551661581)) (lf 128108474212521)) (node (node (lf 11879440521) (lf 927825091356753944) (lf 11879440521) (lf 11879440521)) (node (lf 132504104607913) (lf 113261777895476) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085556937) (lf 90169080578056) (lf 123709085556937) (lf 123709085556937)) (lf 1144045712696983758)) (node (node (lf 101715094446217) (lf 954849988058529820) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 6567833605142233874452) (lf 14564368585) (lf 14564368585)) (lf 1144050111280365750)) (node (node (lf 127005875314855) (lf 6862945487022662680606) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 6789203556619568693296) (lf 843877) (lf 843877)) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 98966650126366) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 1062965519932293132) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 101167015591986) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490266249) (lf 1144021517937393688) (lf 13490266249) (lf 13490266249)) (node (lf 130303739076749) (lf 8265069178910537269288) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1071972721602969648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727060930637)) (node (node (lf 12013756563) (lf 6862963498122637312024) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 81373255860236) (lf 134705007239381) (lf 134705007239381)) (lf 132507192107185)) (node (node (lf 1279072873654468620) (lf 1144008871808172060) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 101716973658265) (lf 113263388508236) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827019) (lf 6789194542823244169252) (lf 1827019) (lf 1827019)) (lf 1711436585663037532))) (node (node (node (lf 4630618117) (lf 3424585) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 8265006123018195828766) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 1004392886789505044) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 129755526299716) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 12080930868) (lf 42334217805837) (lf 42334217805837)) (node (lf 352295) (lf 9371765739143089799212) (lf 352295) (lf 352295)) (node (lf 131405532717199) (lf 15571083368) (lf 131405532717199) (lf 131405532717199)) (lf 132507057627309)) (node (node (lf 954862087250813074) (lf 7379562404179991855128) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573461) (lf 7379562422871689527354) (lf 134702322573461) (lf 134702322573461)) (node (lf 680007) (lf 114358605185036) (lf 680007) (lf 680007)) (lf 16846332147)) (node (node (lf 303139) (lf 12482723868) (lf 303139) (lf 303139)) (node (lf 4362559543) (lf 138552290541646) (lf 4362559543) (lf 4362559543)) (node (lf 8389369941) (lf 8560226089090658467876) (lf 8389369941) (lf 8389369941)) (lf 17114734817))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034107016) (lf 9372026940224896368670) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772262603) (lf 14966620196) (lf 15772262603) (lf 15772262603)) (lf 9076870068535266164902)) (node (node (lf 10671480971) (lf 1144030866671910996) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605737) (lf 139649520484396) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1062977070374420584) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735787)) (node (node (lf 12282159239) (lf 8855392002071987912728) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 7527172407557188288576) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 114358739402766) (lf 2023623) (lf 2023623)) (lf 1135041812513980628)) (node (node (lf 125905692598437) (lf 1080980466318344220) (lf 125905692598437) (lf 125905692598437)) (node (lf 450591) (lf 1004379691844468744) (lf 450591) (lf 450591)) (node (lf 1827023) (lf 96768432144426) (lf 1827023) (lf 1827023)) (lf 3178761))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 7084387486198430908456) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 1004403883382341674) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1049465172316979368)) (node (node (lf 1155209) (lf 1134990677302804504) (lf 1155209) (lf 1155209)) (node (lf 1466419) (lf 9298113875234985246772) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 8560036922513145774088) (lf 16174948557) (lf 16174948557)) (lf 62129856946225)) (node (node (lf 7969822186296669536392) (lf 1144001175226662940) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 9298239982621621616704) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564270233) (lf 8560081965106489327636) (lf 14564270233) (lf 14564270233)) (lf 8523833403)) (node (node (lf 1035927981128999074) (lf 92369580261406) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681079912863791333380) (lf 1004380791624548364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 7674674293757002055728) (lf 1925349) (lf 1925349)) (lf 3359007)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 7084369466302363254814) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 950340894765252622) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 134152364916786) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 1597468) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 9371954888128416448552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1062965522482430002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110016824881924623630630956)) (node (node (lf 46731190542357) (lf 9371720692151699734552) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 8265069186607118663734) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 6494001588452941152268) (lf 134705007206597) (lf 134705007206597)) (lf 16175194289)) (node (node (lf 10671546511) (lf 1144013269854748700) (lf 10671546511) (lf 10671546511)) (node (lf 864792845361676440) (lf 9298167931624653324364) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056403) (lf 8707655926492527198244) (lf 2056403) (lf 2056403)) (lf 16980549853))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 7600959365160463040542) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502109321) (lf 1004403881905946644) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 134154378182736) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136196747268) (lf 13087719478) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 909355) (lf 109962706092076) (lf 909355) (lf 909355)) (node (lf 8781650092566125297806) (lf 15973736558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104127393965)) (node (node (lf 1237015) (lf 8265006119719660945432) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 109963645616186) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 134149814779916) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315699)) (node (node (lf 1368227) (lf 1144019866924613660) (lf 1368227) (lf 1368227)) (node (lf 532535) (lf 9372026969911710318676) (lf 532535) (lf 532535)) (node (lf 8389369885) (lf 7674638259462424887334) (lf 8389369885) (lf 8389369885)) (lf 16980517057))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 6715425583125804515368) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246155) (lf 1071979317867429924) (lf 15772246155) (lf 15772246155)) (lf 13282128667113555558440)) (node (node (lf 13892837519) (lf 16107724912) (lf 13892837519) (lf 13892837519)) (node (lf 11216124835161333661736) (lf 9371765743541136310324) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709085573325) (lf 1099008065611399276) (lf 123709085573325) (lf 123709085573325)) (lf 140203907735759)) (node (node (lf 10330428896601853558792) (lf 9298239960631389061144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 8855355995265201438784) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 134149948997646) (lf 1777753) (lf 1777753)) (lf 9298262528114529304756)) (node (node (lf 125906229502117) (lf 16107044892) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1004393985495842824) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 101166478721066) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149))) (node (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (node (lf 59926672416781) (lf 7527136365566029725736) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 1062972119015325738) (lf 112713566560397) (lf 112713566560397)) (lf 7449976939)) (node (node (lf 1712269) (lf 6862900447727854010392) (lf 1712269) (lf 1712269)) (node (lf 102816619602099) (lf 131953475846196) (lf 102816619602099) (lf 102816619602099)) (node (lf 8855446076609906966728) (lf 96766150443016) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129722695761)) (node (node (lf 1946378251) (lf 927833887449874460) (lf 1946378251) (lf 1946378251)) (node (lf 35737953542169) (lf 8265060189303468556360) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 101165002326036) (lf 1007709) (lf 1007709)) (lf 16980598971)) (node (node (lf 1384489) (lf 6715389548831227346974) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 950350790235832332) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 107763951239216) (lf 1925351) (lf 1925351)) (lf 3195173))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 94568603549726) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840311429) (lf 950360685840629772) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 134152230699056) (lf 1925315) (lf 1925315))) (node (node (lf 10268778629) (lf 3441021) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577771) (lf 9371810772940340330536) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 14161412144) (lf 130306960662733) (lf 130306960662733)) (lf 16846282987)) (node (node (lf 1712305) (lf 9371657641756916432920) (lf 1712305) (lf 1712305)) (node (lf 133602810945683) (lf 7084387493895012302902) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728659) (lf 114358336749576) (lf 1728659) (lf 1728659)) (lf 13577312605488510992432)) (node (node (lf 12550627475) (lf 1144006672784883740) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974313) (lf 113263120072776) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007643) (lf 134150351650836) (lf 1007643) (lf 1007643)) (lf 16846250171))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 9371765731446508404766) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 1004403881503293454) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 134152767569976) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 13087522846) (lf 10403045515) (lf 10403045515)) (node (lf 7449485355) (lf 8855247897879028072492) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929465358) (lf 1071979319209607224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 9297969744653746339864) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864341) (lf 9371900852629469298742) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 8781442889593360089100) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175177905)) (node (node (lf 1581215) (lf 1135007169977434140) (lf 1581215) (lf 1581215)) (node (lf 138001260109995) (lf 116562057658446) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956932425629850) (lf 9002839860469435924516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816759))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 128105521225897) (lf 9298113863140357341214) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 1062965520469164052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 134156391448686) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 12886237248) (lf 11610988677) (lf 11610988677)) (node (lf 909327) (lf 8855392013067104190508) (lf 909327) (lf 909327)) (node (lf 53331750412365) (lf 1062972120760156228) (lf 53331750412365) (lf 53331750412365)) (lf 9298226494919463764140)) (node (node (lf 10671562903) (lf 7600977376260437671960) (lf 10671562903) (lf 10671562903)) (node (lf 1098977826827436180) (lf 123157785346106) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777815) (lf 8707601871202370748430) (lf 1777815) (lf 1777815)) (lf 139104664576213)) (node (node (lf 88253503491431971867082756) (lf 1135017065582231580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358239) (lf 9298240000213807661152) (lf 8523358239) (lf 8523358239)) (node (lf 16980353229) (lf 8560118003799113007142) (lf 16980353229) (lf 16980353229)) (lf 139654889996480))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 7379517376979811090472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 1004403883113906214) (lf 59928820162629) (lf 59928820162629)) (lf 128108608430249)) (node (node (lf 11879440525) (lf 819738698689249304) (lf 11879440525) (lf 11879440525)) (node (lf 132504104607917) (lf 112162266251316) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448521) (lf 6493893499862860808200) (lf 14027448521) (lf 14027448521)) (lf 1080995317913796814)) (node (node (lf 10268893321) (lf 810734797835190300) (lf 10268893321) (lf 10268893321)) (node (lf 9076626847213796245654) (lf 9298086860234290741312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 6789167512429386874900) (lf 6510288921) (lf 6510288921)) (lf 17114783975)) (node (node (lf 8412526040113556504708) (lf 1144052852273938460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581233) (lf 14161084424) (lf 1581233) (lf 1581233)) (node (lf 1843421) (lf 129753781469226) (lf 1843421) (lf 1843421)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 7600869293167915466782) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 1004410478438940684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 8707908134668730171440) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 8855337967672552390696) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1044951123838697520) (lf 130305886822541) (lf 130305886822541)) (lf 15772246187)) (node (node (lf 10403094675) (lf 9297915701458217795608) (lf 10403094675) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 7527136373262611120182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 6493920523659648335884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107241)) (node (node (lf 1279038238836817932) (lf 1008900880973791260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 101717107875993) (lf 139651399532616) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 1711436586065756268))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222823) (lf 102265185058846) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874249) (lf 1044957718626762766) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 9003056044246666379320) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 878307491728326696) (lf 13624500363) (lf 13624500363)) (node (lf 401423) (lf 7527091331768779194412) (lf 401423) (lf 401423)) (node (lf 131405666967695) (lf 14161674320) (lf 131405666967695) (lf 131405666967695)) (lf 132507057823917)) (node (node (lf 117110136283269) (lf 9297978751853001097240) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025331) (lf 131953610063926) (lf 134702591025331) (lf 134702591025331)) (node (lf 729171) (lf 101164465455116) (lf 729171) (lf 729171)) (lf 8892402629997261095088)) (node (node (lf 1843353) (lf 927843783054671900) (lf 1843353) (lf 1843353)) (node (lf 137451504222362) (lf 9371954909019137376334) (lf 137451504222362) (lf 137451504222362)) (node (lf 8389402717) (lf 129753378816036) (lf 8389402717) (lf 8389402717)) (lf 17114833137))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 9371954882630858309662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 1004399484933111844) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 8781713156148537688168) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477609) (lf 123156845821996) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192783) (lf 1071972723750453328) (lf 62128917192783) (lf 62128917192783)) (lf 8523751535)) (node (node (lf 12282159251) (lf 8265069170114444247064) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 9372026955618059157562) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 96766553096206) (lf 1827015) (lf 1827015)) (lf 139104664461493)) (node (node (lf 88255274414894044026257412) (lf 1008919572671741980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 483359) (lf 139654083887216) (lf 483359) (lf 483359)) (node (lf 1040479) (lf 134151559610406) (lf 1040479) (lf 1040479)) (lf 3293443))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 100066832859176) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 1044957720237375526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132506789159081)) (node (node (lf 14026924169) (lf 954846689523630104) (lf 14026924169) (lf 14026924169)) (node (lf 16174686377) (lf 9371873829932193398836) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 8560027915313891016712) (lf 132505178579145) (lf 132505178579145)) (lf 1974385)) (node (node (lf 12416393353) (lf 1080950779503951900) (lf 12416393353) (lf 12416393353)) (node (lf 35737953558581) (lf 123158187999296) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368537) (lf 6789194534027151147028) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 127004935774343) (lf 7084306415907579953182) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 1062972116733624328) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 97868346441776) (lf 942183) (lf 942183)) (lf 3473693)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 9297969747952281223198) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 1071979316256817164) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 8707691962986127622194) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 92369915805724) (lf 110512261243017) (lf 110512261243017)) (node (lf 792728653582860428) (lf 113260972589096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 1071979318672736304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727060930605)) (node (node (lf 7748434236364146507923) (lf 7527046284777389129752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 112162400469046) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510599237781) (lf 9002677717688710758412) (lf 121510599237781) (lf 121510599237781)) (lf 16175194345)) (node (node (lf 1279072873654419468) (lf 864790088797028380) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 864792845495992488) (lf 116561923440716) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056415) (lf 96768029491236) (lf 2056415) (lf 2056415)) (lf 16980599029))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 105563719991326) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 950350790772703252) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 127557308317776) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797112474035109892) (lf 13087703092) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 2886000655) (lf 102266124582956) (lf 2886000655) (lf 2886000655)) (node (lf 131405532684431) (lf 15839420524) (lf 131405532684431) (lf 131405532684431)) (lf 139104127590605)) (node (node (lf 7822230218758660702340) (lf 7527136356769936703512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 8265006138411358617658) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 127552744914956) (lf 974919) (lf 974919)) (lf 16443662515)) (node (node (lf 319523) (lf 1144016568389681180) (lf 319523) (lf 319523)) (node (lf 532539) (lf 139651802185806) (lf 532539) (lf 532539)) (node (lf 6241820701) (lf 93469628776486) (lf 6241820701) (lf 6241820701)) (lf 17114734785))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 138549069316126) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1004410480049553444) (lf 13758980235) (lf 13758980235)) (lf 1908841)) (node (node (lf 13892706443) (lf 15033720928) (lf 13892706443) (lf 13892706443)) (node (lf 62125695672361) (lf 7084369478396991160372) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 1071984269629177960) (lf 62128917192777) (lf 62128917192777)) (lf 132507192090831)) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 7600959383852160712768) (lf 135802102669491) (lf 135802102669491)) (node (lf 1630359) (lf 127552879132686) (lf 1630359) (lf 1630359)) (lf 1135041812513980596)) (node (node (lf 99517145063557) (lf 14227767324) (lf 99517145063557) (lf 99517145063557)) (node (lf 1040439) (lf 1004380791356112904) (lf 1040439) (lf 1040439)) (node (lf 2089183) (lf 6789203553321033809962) (lf 2089183) (lf 2089183)) (lf 3211529))) (node (node (node (lf 9740205152083657170950) (lf 3506545) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926403964941) (lf 102265856147496) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 14161362986) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1080992019110232232)) (node (node (lf 11879424137) (lf 6346391613663047041048) (lf 11879424137) (lf 11879424137)) (node (lf 92487031319406406334308386) (lf 9371900851529957670964) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15101206729) (lf 6494019600652427411464) (lf 15101206729) (lf 15101206729)) (lf 62129856913489)) (node (node (lf 1269787) (lf 819747494782369820) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 138551351017536) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627771322520) (lf 8707655917696434176020) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 17114833147)) (node (node (lf 1035920284480454790) (lf 9297915704756752678942) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 950340894631034892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 8560118009296671146032) (lf 1990885) (lf 1990885)) (lf 3408159)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 7600878300367170224158) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893165191) (lf 1004392886386851854) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 107764488110136) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693858444) (lf 131952670539816) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 14161477688) (lf 1695823) (lf 1695823)) (lf 139104396091627)) (node (node (lf 46732801155093) (lf 7084360455804573614104) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 113261912113206) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 6494019602851450667020) (lf 121510330671253) (lf 121510330671253)) (lf 16175177961)) (node (node (lf 999886538786652302) (lf 837769590141796380) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1531963) (lf 131955086458956) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 6789203550022498926628) (lf 1728667) (lf 1728667)) (lf 16980484317))) (node (node (node (lf 10000343173) (lf 3408207) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 109961766567966) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 14161182740) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 129757942218856) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121271134789636) (lf 864793393975787578) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7449436175) (lf 7600977387255553949740) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125265038) (lf 16376291444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298240007368016167116)) (node (node (lf 2080579607) (lf 105563317338136) (lf 2080579607) (lf 2080579607)) (node (lf 828761849185206420) (lf 112162668904506) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777875) (lf 6493920524759159963662) (lf 1777875) (lf 1777875)) (lf 9224480056519836713138)) (node (node (lf 1400995) (lf 918844280247222300) (lf 1400995) (lf 1400995)) (node (lf 4362526751) (lf 138552693194836) (lf 4362526751) (lf 4362526751)) (node (lf 15101305045) (lf 8560081975002093977638) (lf 15101305045) (lf 15101305045)) (lf 16980385985))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 129205167022219) (lf 8264952085320225423400) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634004080183119200394) (lf 1099000915631702052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13282160193960348811304)) (node (node (lf 113810124955787) (lf 16912769148) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766697) (lf 102266661453876) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178595533) (lf 1099008066416705644) (lf 132505178595533) (lf 132505178595533)) (lf 140203773485263)) (node (node (lf 10330573011789929414664) (lf 138548666662936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135801968418983) (lf 112163071557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 90169885884436) (lf 6510288981) (lf 6510288981)) (lf 1135041811574325428)) (node (node (lf 6641602578041397330052) (lf 1135039055815114780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362543153) (lf 1004396184519131144) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 9002839863767970807850) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244301))) (node (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (node (lf 59926403915789) (lf 7600923341861002149928) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 1071979318270083114) (lf 130305886871693) (lf 130305886871693)) (lf 16040960235)) (node (node (lf 14027202701) (lf 8264852997332330070040) (lf 14027202701) (lf 14027202701)) (node (lf 100617462112403) (lf 9298239976024551850036) (lf 100617462112403) (lf 100617462112403)) (node (lf 696403) (lf 8560081958509419560968) (lf 696403) (lf 696403)) (lf 62129722695729)) (node (node (lf 3959660571) (lf 954855485616750620) (lf 3959660571) (lf 3959660571)) (node (lf 31339638497305) (lf 8855355999663247949896) (lf 31339638497305) (lf 31339638497305)) (node (lf 761883) (lf 9002839851673342902292) (lf 761883) (lf 761883)) (lf 17114816755)) (node (node (lf 26940786663461) (lf 6862963501421172195358) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 1004393985764278284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 114361021104176) (lf 1990887) (lf 1990887)) (lf 3227941))))) (node (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 9371720695450234617886) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377182341) (lf 14161117196) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 8560226095687728234544) (lf 1925283) (lf 1925283))) (node (node (lf 11342520453) (lf 3506557) (lf 11342520453) (lf 11342520453)) (node (lf 95119232770189) (lf 7600959370658021179432) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 14966718512) (lf 130306155323533) (lf 130306155323533)) (lf 16040943819)) (node (node (lf 936845489046913160) (lf 6641584554839210524696) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 102816619585683) (lf 8264979114614571089974) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (lf 13577312605488510795824)) (node (node (lf 12550627467) (lf 837764092583575580) (lf 12550627467) (lf 12550627467)) (node (lf 101717107974297) (lf 8855446071655795523656) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 6494001601647080685604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372081034555501134010))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 7084387480700872769566) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 14161133582) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 8560226100085774745656) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 1144021518340046878) (lf 11476787339) (lf 11476787339)) (node (lf 401447) (lf 98967589650476) (lf 401447) (lf 401447)) (node (lf 100949364644900102929432590) (lf 13154017348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 130307900154029)) (node (node (lf 99516071190661) (lf 9371756720948718764056) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 6789203536828359393292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175145169)) (node (node (lf 1843359) (lf 1144014369366392860) (lf 1843359) (lf 1843359)) (node (lf 102816283967642) (lf 9371900865823608832078) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810525) (lf 107763145932836) (lf 1810525) (lf 1810525)) (lf 17114816751))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 9371900839435329765406) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 1062972117538930708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8707908152260916215888) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 13087801408) (lf 13758472325) (lf 13758472325)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 1099000917779185732) (lf 62127843434573) (lf 62127843434573)) (lf 9298240007367613317292)) (node (node (lf 10268893319) (lf 8855355973274968883224) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296204436) (lf 9298167921729048674362) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728711) (lf 91268994875406) (lf 1728711) (lf 1728711)) (lf 139104664576181)) (node (node (lf 88255274414894044227608610) (lf 1144024264971190300) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 483383) (lf 138553498501216) (lf 483383) (lf 483383)) (node (lf 1135030266232471756) (lf 114360350015526) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139654084690112))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 7527091329569755938856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 14161330214) (lf 44535388872717) (lf 44535388872717)) (lf 132506789388489)) (node (node (lf 14026924173) (lf 864774695634042904) (lf 14026924173) (lf 14026924173)) (node (lf 16174686381) (lf 9298077846437966217268) (lf 16174686381) (lf 16174686381)) (node (lf 15101206735) (lf 6125057697579801018376) (lf 15101206735) (lf 15101206735)) (lf 1144046262788374734)) (node (node (lf 10268876937) (lf 819741997224149020) (lf 10268876937) (lf 10268876937)) (node (lf 1107986675685179542) (lf 9371873836529263165504) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973286937) (lf 93468420816916) (lf 5973286937) (lf 5973286937)) (lf 17114783927)) (node (node (lf 88859811120682653817520134) (lf 6641584558137745408030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 14966390792) (lf 565315) (lf 565315)) (node (lf 1843417) (lf 130853293113386) (lf 1843417) (lf 1843417)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 7822230222052832739358) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1044951121422778380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 8781695110963702595632) (lf 1876069) (lf 1876069))) (node (node (lf 11342651529) (lf 10939990040) (lf 11342651529) (lf 11342651529)) (node (lf 130304007577765) (lf 109962437656616) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 1044957720908464176) (lf 130306960629901) (lf 130306960629901)) (lf 9224444023324234301610)) (node (node (lf 12013707411) (lf 9371702677753190219800) (lf 12013707411) (lf 12013707411)) (node (lf 8929061900174174208146) (lf 105565330604086) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632852) (lf 6567707499954620760076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175194349)) (node (node (lf 10478164980977407000588) (lf 1080958476085461020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703145) (lf 8265069198701746569292) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 93469494558756) (lf 2056413) (lf 2056413)) (lf 1711436586065756252))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 9371783745845017919518) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 1071979316391034894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 114362363281476) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 13087604776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 909361) (lf 7600878308063751618604) (lf 909361) (lf 909361)) (node (lf 131405532717255) (lf 14966980688) (lf 131405532717255) (lf 131405532717255)) (lf 139104396091597)) (node (node (lf 810731505810817156) (lf 102264782405656) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 9002839847275296391180) (lf 729159) (lf 729159)) (lf 7852679219)) (node (node (lf 1843393) (lf 954865381221548060) (lf 1843393) (lf 1843393)) (node (lf 1126002723126591642) (lf 131955220676686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321693) (lf 130852890460196) (lf 6510321693) (lf 6510321693)) (lf 17114833121))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 131951999451166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 1004403882979688484) (lf 5302231115) (lf 5302231115)) (lf 16577781927)) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 131952938975276) (lf 7583703081) (lf 7583703081)) (node (lf 53331750395977) (lf 1098994321514725456) (lf 53331750395977) (lf 53331750395977)) (lf 7584211023)) (node (node (lf 10671546503) (lf 8855364980474223640600) (lf 10671546503) (lf 10671546503)) (node (lf 3825655847) (lf 138550948364346) (lf 3825655847) (lf 3825655847)) (node (lf 2023647) (lf 8707655914397899292686) (lf 2023647) (lf 2023647)) (lf 139104664330421)) (node (node (lf 99517413531813) (lf 13825064988) (lf 99517413531813) (lf 99517413531813)) (node (lf 1040443) (lf 9372081028500401651824) (lf 1040443) (lf 1040443)) (node (lf 778271) (lf 8560226090190170095654) (lf 778271) (lf 778271)) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 3375473) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 9297978760649094119464) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 1062965521677123622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1080992019110461640)) (node (node (lf 1450127) (lf 1008889885857382424) (lf 1450127) (lf 1450127)) (node (lf 16174817457) (lf 8855392017465150701620) (lf 16174817457) (lf 16174817457)) (node (lf 14027432137) (lf 6494001586253917896712) (lf 14027432137) (lf 14027432137)) (lf 62129856946281)) (node (node (lf 14563877001) (lf 10603446300) (lf 14563877001) (lf 14563877001)) (node (lf 31339772813353) (lf 9371954901322555981888) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272265) (lf 96766955749396) (lf 15101272265) (lf 15101272265)) (lf 8523849851)) (node (node (lf 127005875298439) (lf 7379454321087469649950) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 1071979315988381704) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 9002812845468741419056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 9371756724247253647390) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 1098994316951322636) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 129754318340146) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 107213658325020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062946280693907620) (lf 116559507521576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 1098994319367241776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722466349)) (node (node (lf 1220629) (lf 8855211858086892765208) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 9298077847537477845046) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 6493992581253686394892) (lf 134704738771141) (lf 134704738771141)) (lf 132507192074449)) (node (node (lf 10551960965571011592206) (lf 12080021532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992472) (lf 8855446073854818779212) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 7674638258362913259556) (lf 1826971) (lf 1826971)) (lf 16980599021))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222821) (lf 9298023791147809767454) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035269) (lf 950356288330924052) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 129756331606096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121270128132100) (lf 837769597188259894) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449436199) (lf 9371783753541599313964) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125297862) (lf 15839518828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104127590573)) (node (node (lf 954862087049461892) (lf 7600923333064909127704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702591025317) (lf 105565599039546) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 129751768203276) (lf 581655) (lf 581655)) (lf 16846348531)) (node (node (lf 417827) (lf 954868679756480540) (lf 417827) (lf 417827)) (node (lf 4362559519) (lf 9372081009808703979598) (lf 4362559519) (lf 4362559519)) (node (lf 8389369933) (lf 6789194543922755797030) (lf 8389369933) (lf 8389369933)) (lf 17114603713))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 3959791659) (lf 139648580960286) (lf 3959791659) (lf 3959791659)) (node (lf 15772278987) (lf 1004417077119418404) (lf 15772278987) (lf 15772278987)) (lf 62129453998121)) (node (node (lf 10671480967) (lf 15033983072) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446957) (lf 7527091336166825705524) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220488) (lf 1099005866588143720) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 140203907735783)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 8855337980866691924032) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 129751902421006) (lf 2023575) (lf 2023575)) (lf 1135041812513849524)) (node (node (lf 125906229469349) (lf 15033171996) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523276319) (lf 950340894362599432) (lf 8523276319) (lf 8523276319)) (node (lf 1826975) (lf 97867943788586) (lf 1826975) (lf 1826975)) (lf 3293449))) (node (node (node (lf 9740205152083657170948) (lf 3195253) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941055082509) (lf 9371783751342576058408) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 14966669354) (lf 130306155323595) (lf 130306155323595)) (lf 1080992018976014504)) (node (node (lf 14026907785) (lf 6641539518842936737816) (lf 14026907785) (lf 14026907785)) (node (lf 92487031301390908245950482) (lf 123157382692916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948553) (lf 93467615510536) (lf 16174948553) (lf 16174948553)) (lf 62129856913457)) (node (node (lf 2080612379) (lf 864783491727163420) (lf 2080612379) (lf 2080612379)) (node (lf 31339772715033) (lf 139650862661696) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 9002803822876323872788) (lf 761939) (lf 761939)) (lf 16980599027)) (node (node (lf 8486322021408760414342) (lf 9371702681051725103134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 1004384090159480844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 8707691961886615994416) (lf 1876163) (lf 1876163)) (lf 3440927)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 7822239229252087496734) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503777927) (lf 1004393985898496014) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 127555697705016) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 10603487262) (lf 10403029131) (lf 10403029131)) (node (lf 3288686631) (lf 138549740404776) (lf 3288686631) (lf 3288686631)) (node (lf 61028331806735) (lf 14966784056) (lf 61028331806735) (lf 61028331806735)) (lf 132507057873101)) (node (node (lf 46732801187861) (lf 7379508360984463310872) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 9371873831031705026614) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 93467883945996) (lf 134705007206549) (lf 134705007206549)) (lf 132507057856721)) (node (node (lf 1302681) (lf 864791188308672540) (lf 1302681) (lf 1302681)) (node (lf 3959840811) (lf 138552156323916) (lf 3959840811) (lf 3959840811)) (node (lf 2056395) (lf 97867541135396) (lf 2056395) (lf 2056395)) (lf 1139548161054703836))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 112160789856286) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 14966489108) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 130857453863016) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988683) (lf 1080966176089964602) (lf 11610988683) (lf 11610988683)) (node (lf 319503) (lf 8265060173910305767468) (lf 319503) (lf 319503)) (node (lf 8781650092016033906830) (lf 16376389748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298240007368016167084)) (node (node (lf 3691192343) (lf 9298023787849274884120) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319140) (lf 113262180548666) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827033) (lf 81373390077966) (lf 1827033) (lf 1827033)) (lf 2007157)) (node (node (lf 1466531) (lf 927851479636181020) (lf 1466531) (lf 1466531)) (node (lf 8523358263) (lf 139652204838996) (lf 8523358263) (lf 8523358263)) (node (lf 15101305037) (lf 8707655927592038826022) (lf 15101305037) (lf 15101305037)) (lf 16175079617))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 837764100167843978) (lf 98967321215016) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 1004396186532397094) (lf 1679437) (lf 1679437)) (lf 13282160193960214593576)) (node (node (lf 927828394254614662) (lf 16913031292) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686313) (lf 7822284277342989189172) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 6493884492663606050824) (lf 14027448525) (lf 14027448525)) (lf 140203773452495)) (node (node (lf 10330573028832560988180) (lf 139648178307096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 828762948696850582) (lf 9298077853035035983936) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5973385289) (lf 6494001592850987663380) (lf 5973385289) (lf 5973385289)) (lf 2023543)) (node (node (lf 8412526040113757855906) (lf 1144046255204073500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926222979120) (lf 950356287525617672) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348696) (lf 107763548586026) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375385))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532859376786292772) (lf 8265006128515753967656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301381) (lf 950357389721616432) (lf 121510062301381) (lf 121510062301381)) (lf 16846266603)) (node (node (lf 1450121) (lf 8855148807692109463576) (lf 1450121) (lf 1450121)) (node (lf 133602945179827) (lf 138550545711156) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745107) (lf 101164197019656) (lf 1745107) (lf 1745107)) (lf 62129722499121)) (node (node (lf 10671579283) (lf 1080956277062172700) (lf 10671579283) (lf 10671579283)) (node (lf 35737953443865) (lf 112163608428616) (lf 35737953443865) (lf 35737953443865)) (node (lf 679963) (lf 114359142055956) (lf 679963) (lf 679963)) (lf 17114816747)) (node (node (lf 31338833174565) (lf 7527046288075924013086) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 1004396184787566604) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 127555160834096) (lf 1892547) (lf 1892547)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p32907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125278ac11f1e293eae02481309f53047c0c84f99867e3e641a04f919f220f0455c47cd800a214c3e64f6f8e9e3dba7d3c1870d8f06f43634fa5827a057a293c4ff0b86149a7d1c4550b493e8605881069f3f045c0c84f9d85f60cfa7cdc4fd022e143a7ccc04903c1212e42f884a9077223441d4ead8ef63cb20b1c1bd1d59056e0b1853102b53e5e2c2857b03213d1e27f8f469e1b13fc7864f9590c23dd41ef487190e621c27c9c13f1ebd3e467c88f9314093c4e17d8f128a470ff42914f9395721dec0c183ab037e3a541dd8ab09d2b1d9c74a8f4e9f232b4c55c8a050ef6060c1d58f911f060bec52c8aa706f2067c077839b059a37c27c8c3bf15613dc62b08f709edf13fc2e18f6e908336f411188409f1f0b341ef4f8d89c639a27c5c11b03213c4e1c38f129f1313fc7b74f878b7604647b18f3902bd3a563c081831d2a3e0a7c2c12d024a008a7c1c5d702a2060c0ce4f8182fa3d8a7bfc5550aa60d8a7bec5c30f3d3dee22885a486c3048c011435f86be155c1b04f798fde217c44340858b1e16441d54079810a01e4011484d882614ee446884d0a753dde3b087650c19149e2b685269eeb208c410483f90e620fa7b9c6af09e6125a7b8c11b02bd3a5674a83ac9edf04ac2934f6d85f60d027b5c32502b9176e2b184d50bb53da628185a49ecf394c0114f6589d212f27b1c11903213d8631481de9e4f16bc7934ef189fe3bc27afc5af0aca3c9c7aec15f1eb721643f1c87b0fc5220644188810f2112b625686e49eb31dfc3be860c9eaf010c0978f55803203327a9c5030efa1cf27a8c2bd1c053d3e2ea87810f553d3606d84b89e9713fc2e085269e9313fc2934f4787ee148a7a2c45109253d0e31186be9e8301a40b04f3f85a20f7a79ec4ff0a45217642f885c9e7705f40c84f398fd21f8279bc4190ab13cd641188609e67046c78ac4fd1e293cc617d83a69e5f1dc43c74f2d85f60eaa795c6d30dae183278cc56109fa3c62445c88d11153ca617d83629e4f15942ef4f259ce21e3a791c88311013c8644288470a1d3c7e42b8e58908b212c42f88870f1d20c6422888310613c763c78f1b9ce23962423c87b108d197e27e855d0a1e197c72c4f198a1e057c78bc84511061f8278ac50f108e21ec3f581909ce339c444047e991061fa2789c1491e231d9c1b14f0f8ede1e3a3f9c1910fe622343f341c980720722786c5c107ee149243ec0a10d8d200e038880310fa1f4a327c6510c9e1562777c6890dc53b760dd86511db90e560dd839506b215643288eee9e17180c3038113061d3c2630385fb00b207d2783c04301993c1631885210eb93c0e31186709e0318943384eff8d060284145826490d721ac3fd4ed78c8e3b5a77ec0ab0b493a8632686891d4207e277dc68304c13be632382310ce13bde31887549deb19f414d4ef38c8e08c47624ef18b7a149a777c06503e93bb605382629dd71694729847b019920b6429882c9dd311f424785a49dcf043c772c043025d3b8e14182648cf71bbc33d4ee18832008a34dc3e70a120fd233dc67b0d353b7e2b585589dbb01940fb486590f2219276dc67d0d7d3b660c3818500453b5e02f81f88fb721fc3ed4ed58c061b8a769c05f04c617ec0fc4ed1830a0eaa767c62f0d7d103e1f4848d081d203e24484790b491f9643e880e8fa305843e887e49d9b167c24b4ecb8c8e19c2764c3e9081d3b1e03285589d8b017c0fa486b90fe20223e7c7cf10d53b0e43e88029d8306e4026863503c53afe32086709d7b0fac03084b50c96108275dc6bd1d7319fc34085a49d6f183401181ef0c1a008c3b48eb582a60d9a759c1b90c661cd40f2800b06193ac639a87549d4708940dc8eaf03c217c42f98ea29d5f001c00481f50bf6098a756c68304c53aae39286be9d530fa4026863508153a9e1f4804d0c6a1032752c6830d813a8e0fa8ea18022098a24dc54506cd125624d858d09293a7e22a84969d3b15cc22448298fba21e44144e9b8e6a0c3a74cc1b9009a18d40f047fd90f21ff274bc68d015a099274ac0a70d8f1a2413146c38d8617cc3634e93911a1fca748c6410cdd3a3e313866e9d1b1cd419887589577296432b8aba9d17094412486290cdd33d605685a499cb1cd4312875299c7339415682a119c5339667282b919e93a2605485a49d0f193433e86ea9d0b28f44f98657149d19de39386758cee17c433a4ced841207f467644db8ba2136c22884b89cd3174c7344e838d121b92715c68b04c537de6fb87010dfe38aa6fbcdf50df637da740c7850f06183273fce63033a0604011444b882e10640fc4445889615042224e7d8d0e1a142d24e7b8ae605ca32fc8570cbb220c42245eb8cbe17ac32e4e79830202ba73bc5b50a1a063c423887b0fd539d62d7818f0bba39ce3f48e719106215a737c459097d39b61c9812b02e539ae2e9841508a2136425c4e69882a12f2733c77b0f3d39963c0873b061d21066778cf9041a33f2374c68904cd1b9e37485fb0dcd0ea6413887f10810e9e1d485a3074d398e0a5817f03393986312866e8d6b1a8c35a860c9cbf1a9435b860c9cbb22d4459860c9cb71bd43788e3c9cb317242ae85a90bbd0db61b68e59161e0dc4570436d927a24ac1b689229cb30dec1ba8ad89caf17242e58baa9cab15942ed4e53813e028c2d24e51821e0c32727c1b30391) (ReplayFast.packedGroup 6 0x42763a08f2ea137155c0ce50998c82189430650978d1a02b413150958a8a150c7944ead83063ab2849c2fb1d5a0d0419f810d1f55424602281e4a11f17cc131508d8cca19ac306508b827e2ac2844c62b210f19f4306508585f6420e3c083aaa10320bc400507f8dbe1b74306507d8c5a102a83dc4210ab141e63a0811f1b0941de3128e6120eb17f43aa507388aa1262838d06320df39cc2ef506d8e661d52835c553089141a620a84b6a0cf215c7fec7e91e463ff2832c58108e1418e0bb8190a0c3113c3e5505f8b42125a82ec4131ec940062d4855d099e0fc4800505b81b2008a804d0090a1d4166206862d092d415e02f81f8a087410c3cf505586121cf2829c5410aaa05ca3aec4130eb9414631a8ec8a09f20fc42d504d898a3d92825c6b50f3d412633e86c0a08f3d6c7af4fb9808e102a3c5cfb90f1541162d9811d0e82143a788c1511e21410e2cf8498a08307ac3b48652a07f02c424c503d8ece1eaa81dc013025d40e641f87f89e6f017479b50379f7e16927cdc73f1f3540d63b785cca0671ad42298490a0631d8c17f873ca05f16042e6408d811a40b61ff8442a057060c17d8f8307560e9c3c28eeca053060c0ce5027803204ba812c5fd0ea53fde0a68ff6a04720ec2535021814e1b1a7e0c73f1f8112ce73e84b308b9407e20a84b8a03b1dd43e3501b88d61c1a80cc4550925405e20984a2a02b18ac35f501388a61692808c09d019939de0a98e769f5b3d1c1fb8faca01f04f40bb8196a01b16bc2ef8177201721547498196a013197442b85dea00f168c3d5500587e2143423688371091400e06784a4a003143432e88570bb920c62d883f1106214327ffc14b00453ff67cb878e9ff7159417b4ff9910a1e3a7fbc2fd02293fd6318840a9fe7114425b4ff18d92033c7f7c413094d1d7636784a68eaf1d742fa875690d7393c43582da9fdb113c2514feb829604527f4ce7d0dc93f9e2958ea9068d17be3e685ee9fcb1bbc2504fe38b763cba7f0c0e9010e220a75ac1e91d693f7e05080cc9fbb3dfc22147038d261c0a7d0c0cf1f413f6e026863503c93d9622784a09ec71fa443b4f5f8b5e3f6a799c2fb06bd3c7679e8f158096102a002c005016d3bee22884b888ef11dc2d247dd8d961282002c0050fb939561bb8e549dc700f402085249da7054c02d85589d5f1b3c3834ea1809214a273fc73f0d221e2a73bc14d004539d62da8f149cdb16b478e4ced8b923d7a446c5b51e65220e2eb8e7e90ff13f473b48798b9239d232fc5a90cbd21de2dd8f6290e7174c7b241c98c420722436c1bb1df521a60de8ed28cf7184433d4863837a3bea42fc1bd1dc5214e0de8ea090a3081c67647a3837a3aba2f1c56d1cd90bde2e485e2836f06dc17b42f5836e0bd217cc1b705f10fce1f383f287eb0f9c1fa41c78366071a0e6c1b30399128e2e584a28a1f13f4287450b89fa142a2f0c5c90bc1065e2e781968b9b17343d144a98b9612a2253c5cb094d12862e584a0894b172c25241cb8366072a0e2c1b30389161e42f85868fdf217c3f7400590f20012427c87f10ed209e43f88268ff721fc3fd483790e620da41ac8831069201e44188068f9722343e54815911a205240bc81710d120be40b882e8faf214c3eb481390da204a2f7c8630bdd161e42885868f97213c2c340058f9600120f3c1b503cd176e2e485da9fb715942eec5c90bb93d1e2b585c11e8d148e2e185229daf06ec76b4eed837a3bb2762c1bb1d8921f60de887c9d1b18cc7464e9b837e3a6a759c3311d65112e0dd844a9fb319347414e2b837a38aa737c5d31cdd39960df8e648dd306f437441e5837207920f1c1b903c510361f4840c8e7b140c39e41158a0a04520efc1b903bd07860dc81e083bb06e40ee41f7837607da0fcc1bb03f1097e0de825e83eb06ec0fa41f3837607ca0f8c1bb03e114ae27f852a8a4b13fc292452989fe14a222ec3ed08b910261f4840888170fa420544b98ba612e2210c3eb0841099e0de826684c306f41304265837a0992131c1bd04c512ee2e984ba896f174c25b44bd8ba612f225fc5d3097d1eae2ea87aa861f06fc1874311837e0c42186c1bf061939460df8e509ea71d847a94eff837a3bfa779c1bb1de53a5e0de8e969d470a047514e638bae398a0cec5d703393f5e20b85589fab105427284489cab04fc2b285c902c23d6c72a4fd388a2125a3e8c7d110c13f4631287531f9f17f4338452389fe1d2c2914fcd8ba610542ac4fcb864a0c9c6d04fc987de110a7e3c509192d3c863a08f209f2717241bb8f929e7716ec79d4fb78e823eda7e1c8871073217c41c4f2189fa16ec7904fb99096221a790c78f023e3c82418c831085d3c9e2e48f269f6f16ec78a45df8b92177a7d8c5a10d1d3e462ec87c490433edc4108fc69e6b16d408d8f3a90433e447dc8ab914b22b3c7d885c905b20f7c48c88211e6a3c9a7b0c1b91ec13e4655c8f911f853f1e3d78acc9f8b0ed455a4fc3956a067c1db8a049f83045c7a44fbf8ef21ddc3064fbd89be12427dbcab91f223eda43dc5910b461e7a419c87b10653eee7ad815a9047218479d87f190461fc27dccab91f221eb47dbcab507722b4a7dac0fb09213d362eb841509ca3d327b7c56d1edd3ece06380228a1b13f42864fb186fe246278cc11b1e3110c620984309f5f06e419f4fad8f32)) (q (ReplayFast.packedGroup 6 0x2fb616082c518be3bcc610429185762ffc1488c7a838f06cc13481c9038a071c01580350c2e187c30d8c1117da0a446068bd317ee474c60c4a7394e627ac1e28a7697db2fb46238cdd198a474e290919a99a7174c2ea91d523a5304666982911821475638d86e6a3a7305463e82b901ca30ba62dc5d30baa1c343734bf99856316c5fc8c4b01f2038c62682a3183943b62ea85d721d9473e353860c98b730ac5fc8283189a473c8db8c1d23a20ac462d51d18ba617548e051cf8506473c0718c1ca39f31241548c4ca3831a248e051cd8ba6175434486410dd5472e1c18366a393029c3744c2b98560a1c60451c78baa17443e251c582ee16bc0c74c2b985630228e1c173036130ae1468c2b190d46f60718c229857470c8e281cf237a032407d80e31856131454851c5839e174454c50a18aba42828e1c2a318ed470632686eaa37f0aa462f51bd8ba62a528ddc70f0dcd46e63268ec4a36f174c2eb91b2a36b174c2eb82a1055a31f461791b3814e017c06f4e2d9c5a32846418215189d46c61908db09c5b38b46478219189938b6108821f18b136966d28e2d042a37e28d7c3cf07b227f28d6c33f0a420cf28d5c06500be12e28d4c62f0512463c3dd86c4895b19f4326871109590106754840b0082094a8d3c82f0fb1469608c837d19d9468e20984c909452e4636784cd09492e2e2b18b8a97072e0c5be84c917212de62698b7896f7131c2658b7a96f3133426a8b78970713142678b82a34319f435e519f8db2106c25b519d8b82114426e86ab0802124281bc5c5206d466e21e8627008210328ccc10d014a008a8cbc56305ed465627482e70e59464e02f8ae6a323348c6ca827d1c0138a6130826701420a726f9ce291be61bf4713518f8d0618bc14486c0a31b0a1c02280cca31703cc0808492a3130a248af436fa3120dbc1b8890aa313248c1bb8a5ea30f046c7c950479176224446888cd11b6226c82388d6a2cb21c442d4cef8b8617147644ce799de0854104822119cd33be8b2821b040633ba8b2d16519d1461631983370eb1460e6f18dab04d637fa8c0cdab1a6a09dc6ff4abb95762b3a8bfc03d012d37066eb82b31b8145f609f90c684e336a41388d32a2f70d1c0878310a2f345e470a8d1f04e6346270ac2751c2945e669b8dad04e23792823c4d3027e411a8bbc009003204c28bac007002604c28b9c70d1e0545c600e800f0199005600a80171eed415e317905703c145be31781e0a2db18cc0ef516b9b5234cc13b8dfc9c2b09f46c74d9d808a0772693c26b04de09b46ce8e1521be349a8b4ce730325459e344826080ff01fc0115165841e361a8b1d0b31f01458600c8136a2bf18bc0ef5057801a003c7bb41958c9a415a0c6c18d0afa0652321c6430ed5457625285790bb9456e2d585dca2b316ac26985dca2af1cfc7a35155837606e41265153809214aa8a8c049009a14928a7c5f9001a182c09787551e9145362f986e495cf07e43b2864d0f552aa61fb90fa95472aa434a869315452aa65738697155143868708856a2970f4c56c51498c561d528a1cf3d22863d228a3c7550c6214928a2cf491e7a043c8a1c04b025d45062c78591075944fe27b866d089144f632781f8a277398c89c819d1106168420e84b8a27315540a784b9226f116401151358b420672786c56b1e1944ce2fd866ea263010c0238524a25f4234337512d810e01ec01150df808a437a823d0471ee144ae2b285dea253167c248512783060eaa892c41d01b212e2891c6030eb143ee04990faa2430f2c523511f8e82197a804c5a920113fae0bf8feaa23b04f4865511b8cb201c488cc7d710cd445e42b8f26a22b05fc2d25113827e33b2888c4c5221f113c252510d8ef60eaa885c1850619435609f90d4a213047447850058e760c327ffc14f1ffd1f76268844f08261f727f2c4d1089e3f948025107827e04f44b351058d9e2e9a426c5cb10993c662da813f1e31440e34987710f21440630186c08b0f161c4434845908a143a87fc77f0f5522162b085b30e82411442388851e5d43f634c8790a1f719b427b8444a1f31ac414e4d49855a0abc1538d48a1e743cc87d90f91ba543ee13582771a3d43e61388d22a1e736548798d8ea1ef09ac13c8de4a1eb09cc70050f384da3462878c04921df18cc0f250eda1d20f641e78a18a1d743a458483cf166143a61e983c707aa28ba21fc6b1052d10d621f84350ab1439e2ba90e58c8a190c2ac50e392aa15945dc50e1906a11c286fc62f052607920afc13f02bd43765e883d714a9436e1f8850ca1b30eac71583a6a1af002413150d5827a288a869c28b02c5423e050908ea1a30b7414e50cf84b61832866c17d0b76064a7c3c3711f0d432e08c8ceca15b046485650c985f6021278fc7e31ee104e63f48f1e826704e40058132a18f046c67650c5a09e129a861c64703f143062798106958f2ae40d78ac6a17f2ae43db8ad2958f2b1c48c8ab9034a2644566811b0b6a396442b87e920c6281285ec0a7004521a605388688e0b0b1438250bb8ede3c827d3c2fb0f0242143b383a71f4e1eaa767c6831d9d42e608d85b502ee3c9c42b90b78fd2064285acf3b216739cc79350b186061832857c7350eb142b61b8815ea157028413150a989ba12ea853c3ed0b4942963198752a14703440cb50a18b52177284fc6db096d) (ReplayFast.packedGroup 6 0x318c52c87c70f8a2c4434e870f0e3a1e64354865321620d1263dcc7b198f0f6c2ea85d10f8e1f146638c8716221f3c0e386af18a609ac7ef8c7698f7071c52c83db0baa17443e387c518f6331e1948335066e071c2ca85890f3e0d1435481e0998b09ac6294cbb801a0332588ccb7190e09e46294a73808a45ba4fec5f303c10b4e53981c713fa0b4c51c8c8694e70f6c5ff8b11070a29ca30dc60f0c42187c30d8cc719ba011c2074c5f8142097a614c629180701140f04b678922033251cca3916cd1f3e3e78bff94722ffc5b3c0ef18511f3e51c87cf185127f62ea85d713fa281c1db8ab693fb0f141dc89fc8f9f2d9c63e87ce96cf300c2cb859519760eb48db83db038e03a462f80ef190e2d9c6048c9f14b132ee1ed8b1098070f6c2cb859506520eac58883db18050be639782f8994b302464fcc9f18a532860088262993f09dc6434c958c8e188c60a4c8f8c4a19ca634c62918d131c62e885510bae14fc8e14c698482313e01f81e0989b314c13e8cb697c731c46278be304363282616c071183b1f5c3ff4bf98bf61b0251cc3db14712fce39287c697df20844c84be797ce2fac1098c5897cf08545f94be18e3a3c0a5e7cc4d17c2086c6474b118baa175c87490ed0f9e2c420e3c1c703f62f3c5f38bef179e0a9c6344bef855e30948da4be7979e0b1c0e38be7070630b45fc81fb05620a8c5f791d10c9a31cc0fa821d00b22f725f7c1fb194a307410e8bee985b2fdc5f34c1d99aa087c6524be797ce300e1c38c9497cf2f3c1638be7038d2fce1108bd8979f321c60e8c0297632f3c3688bb0967317542eb87cf17e62ce2612c64d03e530761f28c8697df29dc5f74bd583f6309460e8219042e30b453b8bd499070ca41d54bf78a9e15448e54be7990e2f9c5fb8c9e9847017c0f84bf983f62fe4611805f1d8a07c43238383191e320c11180e917c12fe60fd8cbb17f230b432381f303ea0e0c02c8c25043a2f525fcc1fb043e08846128bd507062fe265dc1fb00be3b140f88647070603a46628cbb17d53316110821d19412ce63e785d50bae289c1ec8b3898c72d9c6318be1040231325b3cb6703fa081c5ec4b6797b6084c6244a398bae28e41e183cf07b20f545138c7d143528e62ea85d716ce28e43e783bb18fa28925b3c5d30baa0f040688b669977087c1108be2992b17442eb81b098fb165c2ca8f2c98f7314c64381fd18d131c66388223042e3162638cbeb04322f62632c6471829316e7168c7118ca320c0ff821718b531c671681fb189a313c102821d189229dc5ec4c6583f607f4108821318ca29dc5f14c5b83f638b46318a7717c130be02c81f497f301640f84bf7840a31a25f3c1fb190e327c10e821f17ce32cc53bc05913ef191c0fa49e993d227dc624821518d927de10481fd18b127a66268c8f0406318a0e3cbf9038e02c44f481cf21a20b741c7829518b60a440538bf693d316542cb89eb07560bec2eb89e90baa175c4fb4a7193d227de4fb83d314e127a61ec83d513d127ae2ea89eb07b20f3453b49eb8baa175c4fb83cf13d530866178c21058a31f2617c2bb057230ba615c5890a7e0cbc1988f4897ef174c2eb91b717ee09225fccbf9038e02c46018c2a97ff2ffc6434291852231c262dcc5b23a2092a148c2af052131c661782ad1929317e2e88c478bae0e4c0d84c2b8baa17443e390f90f89307e1c2836298330b9c3e34c0385ce2ff25fccbf90b2e165460183ac981b165c2ca83aa980716542c48c030512303260ac1f5002e1832606c79f238d300e5fc85970b2a0cc41d54bf9839e29ce2ea85d714e617542eb8bf913da0f445424bf98baa175c1db83b913ed2fce1e683cf14712f4e117880980b21fee32681f485eb0e7c1a582f48f9f17542eb83c307820ed451741c784d2071c3e78bd306262fe401581c50ff620246158bf300d20b1c2e985d51806474437391cd0dda093460682da982301540f34c0d8baa175c1e183c113ed300e3e78cba97fb17542e887c697e70b1c14b829501c62fca5e9c7cf038e0b1c61585d30bae2f4c14b829517e6027407080df17ba017c14f8bda97e7174c2ea8bf31d0e2ff4610829f183d2ff615191be97e731f41518c2e97a71f3c0e38c03051630545e985d30baa175c7438bfd05522fcc0538bf698071f3c0e382c718560a7405085d30bae32ec5f391d118d20aa46148bf780ae037a3e7c1c717ee1f3a5ffc3dd193d2fde15880e318512fb637b8a1d8c7619623e7c1c7058e30ac14a82ab05622ff48db8bf28cf7016401141c79856165c2ca81c7075a0eac17d867b180617542eb87cf07aa0f4c1dd89f714720e3c641834f18c646dc8e88c23058a32523e7c5d30baa175c3e789e9143a289436883c3192a286c8e691d1071e092a3e7c5d30baa0f6458f80d1237919ee2ea8285050619ec3e783d9078229c48688b108f9f19ec2ea85d713d2289486883c3143519ee2ea85d707aa0f4c1dd87cf13ed071e61581c70cf60a1414185d517da2fdc5ff8a770782434459c4bff87b22fde5f685d50bae28bc4f583c321a2289a5f6c3cf0baa0f342eb89f7076a1f3e8688a388cf7071c60180a10dd23254148c2c118c646dc1628c22838f30ac2e985d5038e0a5c63882bb237632520e3cbf90626334c0e388010f9e0a4415d82690baa17445f68c790cf61e243e282e50f81))) (q (q (ReplayFast.packedGroup 6 0x47fe0dc81bd052947f6129908d23ed11d60df83071d6d11be237857908e947ee73b8362a3f31d3c7f351f784a609243238e60a3eb073c86851f3821e0eaa8f8c62d0d021af28f7c62f03c547b634186bca3d7150c2a283628e671ccc3c351e98832020c22351e78be6180c3aa51e5a3a645228f1c5f30c061d4a8f0c633051a300a8efc1cf158d47761af8367029a0c3a8b7c24b22de094a8edc53f0b49476639a91a8a3af18ac316852aa3ab150c3d551d38bea180c35e51d1883211228e6c4c522b5416e31781e481ab035482d51cb84b20eb28e3c6910531470e31981e2a37f0f641e68b48a37b13a425d51bb8e7e0bcc1a051b78ba6105466351b59ce23cba6bec7571af914ce29984a2a3631a84306449b8a86126a8d7c415161546a63198754a31b18ac87fd1a121fe1af28b9c5431e9d33d62ea878119ea0eb27f3cf490ad63f9a8b7c05903f144de836875506120eaa891c5f32245440e0dc833ca1eb075c1a350f18c661e7a876cfa51eb644aa832c6cf221d15ee2bd9064a1d30c3c1b450e18d261e3286dc5e91c6d434e33186691eb142c61c281cf049142b66f2839f1c2d42561f585010ab1423e34b8706a0c7175427f85c30eea394a822c0bf018a008a80fc23f086e013a7f2c5f30bf619ca7efc14302293b260df81bb06c931ee6fd8e050a1235ba625c41900cd01de0488c7b189501d622484430c4e3b22000c075000201da796c4e5203d37de3b387610619280e349869914050ee61dc83b3134d16c62d890da982b06ec60a4c6583763192196c32d18c537ce6fb8df29e5316dc8814ef3827e42b2736c7411cd92f6e1c78bda97072de45c14b7b899a2dea76fc6251d7d3a1e34191a89c930c948d84e4784d643d2046c56b011938b62d79062911b18c44464e278c8245ca711c0a123193866053825e9b5f0e0c84a41c98ac241120d9c1b303911ce639c86030bfa1b9439d87aa958715a45614ce7867643c2291c56b0a4533761818f5299ab0bcc1d08255053132ae08f8caa897b12f425d841d226d334e2ed84d510b621c43854bd585f6075c0ea8bd4998f13fc76f44b38992104c25040a98b4a02a42594cc58ece3ca265fc5550a8a19b438c844880b7016c219842099673edc2c28f20995f060c2eb877b0b8a1692655c5a90aba41c2636c3e907d617fc2fb856b18d932567108e43064636b263dc5ff0bee19cc5f5867098f313cc24948458e822112639c5690b7a3cf262ac3ed0c0a0fac2ff84e718a931c61f483eb0bfe17dc2b784f518db110422180930ce131767138e07040a373a62cc3e90c1217dc2b685251e7a04ac3aa4c579c8e381c3798e4898ab1b8c25b4c4d8dc612fa619c23903c12fae27b8c3290a3339c5f588511b1a084c6794c4b87d20fac2b9844684e309c46f04c499c520a5a623c5d50a020fac5f0c76717c130fe2d584c5089e43848504c3387d20fac610c0910ae6110a5ffc4e917ef0fb41f5909e97d7339c67e8d99040236f25f4c5a922d242825f3c23b1f312f8e11d8c2897c305242ac4bdd82a20d9a5edc1cf05ba094a5ecce191c460c546d7485f84f209cc13e8df11bb634b4050885e97ab0d7c0f481eb1db23a041d54bcf839e0cfa585c0d508b212e2418c4130b72159c1f8811b0a1a20c4421883b1fc91e2e2d9878b0a1d2b0e2de8524911b148420647938ac222323c6c78d0af61e4a436c6950e0d071e0e3886c956f0d1c315833d0e6a1d4a559cca50d5228920e3c1c71513289465280a121a62c42512cc87198a31da207c0470c5a103a4f5c60504c507de61f8cbf0a1232aa0e3c1c70ba6165c2ca85d503ee0eb459c89fb07062fdc54489eb05d61b9c61049eb838e165c2ca81f7075a2ce44fd838317ee2a240dd854f0aa20d8c17f886d13d628945ea82b918e6312c10b869d04322f7463c8f09192928962cb859503ee0eb40e38b3913f60e0c5fb8a89144a3082544c0eb05d227ac5448ec51de617c40f08be293f717542eb90ed13f643a41e68b0a9513174c2eb8a85800e002406f4a3995861b445694a258ba6175432681f50dd6001c4fe41f787ca07da436c1c70baa175c5128a0710da31f48d74a25838e17541ec83cd07a62adc63e8ab293f717542eb90e921da28924f6c32f075521b62ea85d7140e0f544fd42d396ee1b445b141f797fa03e40e381f715720bb44f682d31d462004436868318fa098c00881f093db17542eb82ed13da0f6454242d3838e07dc55c85970b2a07ec07c80ff05a61c841d58329065e31c2390c25f04c200244fe42d390021c841694801989a30220fbc1f717fd1f3e0df81bd075d1aa605090d28d3b31dc1398cb68c371a3c30641f78ba207dc1ed8c468b130c0408a41f7947207da196c72905a70b4c6248c59041e2f62169c2d317b6080c5f542d38402086c63641f78d3a186c0fb82d307b6303419682fb073205b41ed86a90c8e16542ea85d10b121f145f0879e8d532f9c5e7461b85a61f3c0e385970b2a011419481e1211e0eba0fbc1c714b21a7416987cf07b60c4c2a685d50ba2162429f87c70f8a331c3768007004a44c401d804700862c4438e87990e4611241a282fb03ee18e4354861b0396200440b8caf19661964216842717d11aa662e8c591866315462b8509084e2a2234ec2d30f9e0f6c0e3854d0a9e17542e88c7b001a003c01d80450086) (ReplayFast.packedGroup 6 0x34da830c27d04f2348a817cdad2666464243ac64f20f521be1ed836c8af31a2c130452f90de21d441d885d0bc20bdc2bc852f094114d62e585ab20c1129e086812e894b129c2528535205d4d5e1838353004607441264611804e1844235935588560fca9a9c28920b539d60be8e74a6a31a0c77650a5a14a0d02904c35f0bfa1d8c904534f82a60d8a8aec7f922ba20fc29784a6a69b16b42f0534b90ae3c8c9a4c5ad26054d1e1f18396a62b061498a450b8aba142a82ac76320a947c623c91f08b63157c2d84edf8e2a3b7a903c68d240d2f560dc8bd4a29f007c8a75139829644e27c3c13f1f0d20c62638830a68b114c34751b58b5a46d493f534386621cd43ad53078b5a4c1a9a0c741168149562ea9254a67f1934777533d822e197a99dc7270e3a125299cc6b309da125a99bc6330eb5334e32b8cd2a66b0a648f78294a66709ec68c533190aa1782997c04903c93d6e7ad815ca65b339c909879ea6570f8c1f28d92a6530c1c1b1532787da0fa424c4475861211d2992c76f0f213dae7b58160a6472f441eb8b2e96c31414281830c96af17543c090a7092e124c3168f6896ab2d545b08b5696ab13545aa50f5871e43d2876c56521d94c7e0368e5495b70f6456d4f65898a3d928cfc393233d46be27291ae8ccf199c98f5321839e0cf298fc6610c194c763a5879ea6372ba42668aeea633115405753178d66125c24a8453240e0a6c14c82e11d81429e28090a6a14b429419e4f0f8b5a3c3a98ac3071fbd440e0df9102a627020473d531189be4c3e22884baa61b1aec3cf530b8ee24c262d6927f260f39c43c8450b8b52142a982c5050a060c42981c77126031a543c8519f812a39ea8cec4ed0e5942a622890a889bb13fc2e9845109ba467c8ce4f7b8ba63dea97fc4030a494bf61f28252a5f7114c13144d988a21364834525588a21b7c7b4519da33a49527b4c60d1d023da28aec7f91d2620fc42a915ca13f13a484f52f9883621ca838c5af20e1045618381149ee717147b94b6189aa2d82685cd0b1b6608046e7506f8b5e41bc8e24b55899a2d527b3c54b028e3d9a97bc41b0ab14bd68728670a5e7012c22152f1a09e1772977cf531e55143e08d850e960b0f3458252ed801a007c09752eb9ca60332819c5c509de024c7a383f70e8a1114332903321194ba67a4852b0ad63aa25b0c4c916c14b9e08792e5809204da971c0871db12236025888ca5c307a403352df883e019a96ec4d505ed4b6e2ec87c69feb14947fa8f48a32f104c8cb88551076413296cc5c501921aec4e94879822e21e296bc4e508854b562b9812925193e7e7cf8f48a5a705243b392d11e9e17543bd84ff0b8615b462385591db2192c21084af0b494b460df81bb06d14b3e8b28708a59b1cfc77852cb85be1b1a964c38503294b1e3a29054a58b07a462552c3837e06f41d34f7d8e9e3df28fcc5c323f14b061738cd4a57f1acc173829ca57b449476c52bb8ece3d3c1b48fd907614ae6316862b1e794ade0218130a56b073c16f829c9ef316ec7bc52b39e1a0ce47a34f798d3216e47bc8790a56317643e44efb89be3bea957c4f708914ab63b38f2b1e9d4aae85990cca55317ec35f52a78c0e1afa952c403092521162d98844a54713bc1fb8492a5431d24818529f8e521f22876c5ad21d94a7602b8022a5370f6c3e25059a0b2124a2dcc5b90166064a4fec04501420a1c4fe8262a53313cc24a52978e361eaa94ac44d0965274e22884df092d25f630b81cc85b3274c16c897c875f09641d75293870a3312948c6950f194a3e1c281f4a51b0ffc771913122a2013a82ec4c320b94a2e17d9085074e06f476c528987ee15ac770807d08854a1e18390449f4739dc76c8fa2a50b3b642d25283880231ca940c7570b3e163c83684010c56124293fc5ad0bbd499e93387c89def149477b8f48a4fb0f6c3e4527ba0ea479c37252799d7a156293bc2d907bd3fb62628feca4eb1c3c7a752738db64992938c1cf04a549be3368252a4db051c902526ba4b616927ebc7691fad3f262608fc8a4d33b8c0b952678f8a1c64932c7671e9d498e0a4838d02e5498620a84e500e9497e7708446a4bb16dc87e508f8e9a1d1c30642d785ae423a927cea9249e102a92dc78119ea49661d692578d1a117292ace810b49494e17d8bcea487490c23952518be21b92778c5691de13d9629a8f6489c315bc20a84e108853b861f58ee0a49f18b414b524d870a3ad2925c117158549263ed87d4a48f113c263846ca48b139c892524387de1cfc63952418cda1cb2422c11d108948fe049923d8c4619ba91dc385039e0b7c9005233a466008a91cc7650f5548de3a58f48a46b107c3294e6989ca39a2832c4c701a24192919ce7703d201ec06c841d00cd48c60498448a45f01148e150758be241d2916cda11c260c6c6bd522b8bee18243aa52298c121d4a913c64d04a148962fc86010cdd488e2fb85ff0cdd3b5e1248ed704a548862ff81f4989b17fc1f5860507da313290fc4bf0e3212e290ec14906cd41460269050a43717cc2fd8670a4330cd490bc04903c548560498250a427012482d5211839e0d1a8bdd17b067d483e2f985f50f0d4836087830ea41717e430386c083e307c40f980630c9d48260fa806306c5481e0568266a40b106466351018bea4402901c68304c9480603d81e90491)) (q (ReplayFast.packedGroup 6 0x237c0be85bb11a21dc42ae84cd1e42177445a885510ae20543f48f231f164c0c3c8889111621a441c8817d0ee2182479d90cd022e02c4a0a90a49f1716bc7c5503f9e4e40fc42b5197958631cc2d4c1170e7e16a281fc5bb07d20fb43f48f23032640fc3c84c7987d20fb42e08c78994f3c8c3f485af02fa1dc486693930f2211ac65350b38ae62f82797d0b31e6916a62dd8f3b0fe22224797442f899a428442c883310ae20d42d485630826113c1f8842f232d50761da88c68b970fa40078021158631cc3a7812e8b0f1dc42e5844f0b0d0c9e27980c9064d506e2e08c58a83314041f5856d17c1505e2b685c30a4950561f28cd4a6c721548e6431d863a4d8a93bc37f24ed429e3bd90a6908b158442254138ada1492853c5d70306429aa08c5bd18b14fce2b693f2a6e709049b9540f8bae054484a455f8abe3edaa06c59b0b2a1562a05c5c31e7946c635691b0a8131d9c3e340378c2610ac01b50679e4e046483353438c664d0aa03c11b10fd07fe68d8d2103fe345a7cccfaf1f31501642e8f26a18709248618252a80707e4745540186ea24629fdcad127f61ebc56953ff889211141fd8ee0a7fb07fc6fa47778e8e1dda9fdc3c315a21ef455c53f98b4212429fbc39b23720d9a9fac76306120d8a81fc691207d4fce0958528a6d74dac81450db8d26436a2c3c5871e513d560218f5502613e961bd811d1f494fc68a890eea7df06ec0dc824a9d8f16d47c548759d8e21d29f6c50522294e0e39a9382a7d71abc24a4be797ce0cfa9f4cf351e723dc290ac2e924294f9e6e282151b6d4f962778496a7c736e46a682b51ba54f86240907ca7bf159477944dd8b8213729eec01d0042062485348f59222050447a53dba2da454c0ee4577882615da9ecc4b90dd53bae0238eeaa7af189c7dc402982b200a4039406f80a600b430c842900de11929eac56d1e794f4e39587c88d37205c32c4037806e1a6a0dbc109036d4f4602a863d041e079a9e7c5c122a50be608482f88e87141c3a14c33807e30ca9aac02708ce4d529e6c6030d894f2e1bd90caa7933a6429450818c420fd484081b2a2a701348a953c7871631fe3b3836698c3320463f834d18c11dde3bb9030a1fb16ec87e5243823614327e1cfc30f2120de3f687f1106e22243c8878d0b02490a92ec5b90b0a49729e2d0b31c59143e2da850e9ff3211c2c28ff8a78704b494653c18b6a046c0c753bf821e0e9a2e6c76f0b994ef62e185a4a7770f6c3e353b9811605ca9dbc7890f91472e0e791caa76b09ec68452a38d0e1172944d3b30b4216442778f0d25464e1408684a701824a247c253b38b42164427783fb018e124a821c5c50d76410a97ac62925e9485e3199216a76306fc0dd835ea6ab18549aa53af83061e041d64d0ba75e362c1078d0aa75f070410d8d0aa47307cc6129238a75b17041fb84909f773eec2ef4f9d97aa3e729d5ce970d063bf41325341a6822d3a236c503061d10be23686ef085d4aa65098a1994aa1d04521482f87820eec1da8a1880df20bc3ec806e817720a405d4be18baa2f8287bc5f125513d9e8f190149cb72dd45b5874115c11f7e1da8a2c8aff050c7b34577827e3bcc08c87df0fc214ec3f4857f0aee064271fce3f1cb638d43778e369c7f38e471f86fb1c81391e9d590f71c8e374a9d5cd951b5a09bc6c753a7a74e35ea18ec31d06320c8c6cf431d9b420c7470953a99c924e9e7e58e24a74b08ec7b051cb85ba2f6c125805915cd41a60118ed923951b5636a90689f5316d47d443958b8a1aec73341f1872a07c2980c5bb26014e8e12c8022a743134c2f0539f846227da8adce7122b542d608c90b4a73b04dc0b95013a02618329c8d29327214e6e03281f4a137426c3d553998d5618329cbcee31fe94e5606180cb00454e4e262915b0a6a21529c8d03d0ece46e41b4538fa5861e043b383ad1d6a3b629c6d1d70a563d24246856b1f714e2e3238ec488b7116c34785a3015d186e28085030b32166c30d53898c4e1032232c46508520fca70dc2690d810e561ab8394864f1acc24a431b863635746d8831f1b3d0c6e18d8d79063a361218dc3270636386a01ac61f064e00d40e541b7869a06da9c3c151207a168c0ce415f86ea057a440cc930b491f7634985bb0ede1f74440883ca70b02442b985c107ee3c3427792d50886048c77080c120314e0e1998e50a70318943aa537f821a06229bec7b113c5402e0bb900b0bc147163a08e749d8716bc8e28c118fd2215c2f045ed9d82078c3148446836f3b0c3f28c110bda06da9bdc615085600049bcd1a707e54dde8f7829903b94dd67398f3aa6e700fc9b8c62903c512b62498499095a1c8c3d587c0a42f0cec90b536f80a64db60138070a0c3029c1334dd1854e0abc6e8502fa0c240ba935c1830f021754935536b83061e047a7902107594da65739193029e06727c4c56d1f114a362b5928ca6cf2f5417d83a706be0cf419f81eb03d23e143a8874904ba18329b2c68b04c94d8e70d8db1062a38929b0ce21069a385a252c83b11161292966c5bb0fd23c8c79d8f2f022e4b328a3d0210d12193436386eb1dde116490f4f658ada17048a38f4a8b9b222c41d86d11eca17329afc6830cfe0eb29aec6c7002207d29adc33723854d6602c8229012d4cce6c98da3041236228c8c37d12314186830919104ee) (q (ReplayFast.packedGroup 6 0x1a240de85030a02193430681db22cd3db664e8c6b854231d484c8c6b04d216742cd8f6d06620eac8b34f6d854231d46358269054e0dac1a08c6722ce0bec4294c6ba1320dac1508c750d1206f4281850118d6193430681d703b618cc6128f6d22cd31ae84c82a118ea1a240de85030a02496c30681d703b618a46358a58a4b7319c96e864121320a8463a925b20424bfa92dcc6b054231d40de85010a0a0a240ec825900464bfc02b80b10b3213fc2c58cb1196a2f94853925b195203c424b9050a5bb0a8496e8c74a5ff0aa46134c6b840a087c635509986d60a8463a81bd058e02c484c8347053a422432692e5854e319a96ed1c92593309c1548c66a1330dac1508c750d1206f4163833d068e459c17d8853213225f413b8c50a133140c280909892fb092c1088a588c3f19f431587990d7d07364be81cd0c3e335a618c031005e30c2661c46719854b1e2f487c8a113140c2809088a58b08a461752bf8c9a4b2476252bb990a4a761528cb8a4b711ac81f5257835604c292ac4ff0a0a152c29e939ca49708fc9b8524389fe151c29e84470892120c82851db89fe14149724135807e13fc282833502d604d2101c617040618f432c5197885a17aa843c641210d4566313844285f30e7417c41c58a0613fc0e2513f870a07e2843c5030a02188c84347138e26443e33e86e494ef014c038422f845e29da204c59909fe162c82c8408813b00ec2808505013a4a7286dc4ff0a0a059c09850a7987a05645f24bdf986e05645ef44d78a7a476a1d4c3f30752135a851c5c1092d42767008d2304ea374a685cd0b1a0933062358cc0998711a46614e498ba6151c25885a486474e9c7248d5d0646361277ac6e31dde3bd20e2c6250eb101ce01581c5183a01ca841c10f0261420698382f6a0ab060c841503f805a4dea805c5af201523462ae88d0a03f00e48404ecf82924f1a75bc5612485119630c84648dab0a2476742f9863e0be2287c5610a1d115e22b86d49b9f00fc9ac4dc58e624e0267ec78319f933e60a98cf8989b31342634c5598aa131a5f1c28d17c529ce1498a729b7b02b492b4bf797ee131a5ffcbff098d36ee76285fb1dd936ce36e92549b1b4ec475b4d8b8b1a496a6c4c7812575091e123901e99eb061c67a4d8781924afa2d9c5b3213934562b192dc9a03024c89f4cfd8ec64b1a67cc083258933ce3c1905482e30f8c0f88171073508262e092fe83fb33cc0fe8d97041236ca0fec20303fa381a679cdcf1b7608546c54cf18de22cb2420ccf919e2210410f821d19e533c667c8cf11b6e08846e24cf999fa33e410382091a0133e667e8cf9041e37d267ec205041a082c67e4211842234549998205041a3662108cd8727ce084410c8dbc9b0f36246c3821f1b1934560fe820327f934460ef81dd0be600241324d0f9a22345418c8d0ea013060412f4fcf8bea3f3a299c4c5089e14cc9c94f6381921acc27983270e5a466c0834f2187221814304801d0bfe17dc79990c905f631641d38753182a3c7e17d8bcf04c533a62d7906697d721445f54c7395860ce46394ca79e7a0cec2924c79865e0cc42954c71825e14aa5f5d02f14b12fa62b588db87d2003c010812f245614a2468c11b2011233e2e190a6919b0bec1c190a491973c7c40e48b1822e3e4a252c4a5266120c610f821919d11f760bb88768b9b158c82e883b26c5161e2e688548863195c218453586ea431a263c53507d20fb428088c1098e161c4528caf11be226c2dd81a7033e235c4488f2710ae1fa4791883109e61f742c287910d224a6424880b10b82063408d88d09063161c45281a707da140429a88c1098e32bc0d287c88fbb16bc7c5819311a202c463c45878b0e224426388cf11361f7446b86e18b5e1b842e547dd82ee0fa41f684f10b7e124c05887dd0fce3a4c2e547dd87d24f04468924b03191b86749885522551b2e7b188568b0f14d446081ad11ae06ac463889b0d96181430485ff0bee0ef445d94191e2623446558e5c898f131c0cf88a5078206ac46344c79122233446784c711ae131444d8f5f10aa3a4c2c381a5114a172e09e81772145161e44888cd119e14d446084c711ae131444d8f5f10aa20ec46381b10b0e0eec45d45879f06033c88786c90b0d131e44d8891119a131c46387bf11b631c4465883111a2172c3db88df0fba2382263c4c711b6069c3d988a50d970f1447044c79122233430285f70dda131c63888cb106223442e588df0d7a436a2c3d2650da2238229ad41d0a6a069445245358a6a50741e887b111c114d6a0e88cf1136161c46d85350f7e235a29ac8df0b7605f43b883e90dc2224436588b1283623342f0885510ae14d42968ca69163237c37088910d9605f43b888d109fa15749c988cd11be1dc42dd88d12142215c79187910d2205f41f48be901624a62370c17d11623c9c46888570fd23e2a365c4c917d6232a2c3c8df113616ec0be88cf0d961b84a08941b11ae23347948587110e14b442e91588dc31b2c44d88df119e224445886e111ad22c60be877107d215947938857194e23342e0903e8dc30fa48cb46cb91365074467800f0042234445888d71e422244098811b0dda507446786050bfe1edc47086e10d96360a790c8cf11be226c0be85bb11a213f42c388cd283a22c446b85bf0ba20e7430286090f6e1e1c0d193dc9163) (ReplayFast.packedGroup 6 0x284a782c695165939d61928d809cdb15a48a149afa2b219d24b5c0072075250e4ab894312a217344a447f18d661e9606484968b6706ac085457189a6456c794452d8aba3eda230c1eb06cd04e609c8f8a8393047c08c8938834700248134171829221d41b4410b99860de43f7817102162b843d2877d0efe1dd43c0859b0b1e17540e487b3034615c446388c516e239b40a484610fe222242d98fe31e522dac39f8b5d1e0a4a0c906901e88c305f479d8fa9022e3c145b541c982fa16ec3b6858f1cea3c142b681171f82064442b87e70fe222243c88fe30e7e2db42e4927f269a14b42b187cb16b211847a38b5c8217330c1bc87ef02e242247e290890f4a330c1bc87ef02fa05c43be877f0eea166c2c785d50f6626bc49e88c7118a2dc443b87eb0fe2211c44481c91fc63ca45b5873f16ba25ac8a291431e8e4a0c0858b590c1a159c3278f8706d22c3a844c17115c1407e306864f06d13f165b690b5127939d672d8ae116d639d42ae8b6c9edb3f5c3064e6d946a0f2458749af8ab615a47db8939026604644d747ef82e21e0459b87ef0f6a1e045a547ef82e21e0459b878115ba0de466187ef0f021edc5a247ef8f021fbc49781191e4e215c3f48e2d034a28b23f7c77d0eea1e042c781a10fde39b277aca2d19562d02736c5bb0eda1e3c3c8873f26821a4c516856d167a05dc7e08f4710ae176c59d47ef910e1fbc5168cab1c5a2d0408b8f049ccb0f244b74e45834225ba71dc4d5263d389608e911e9b0b04744db4cc382e226e40d28781152f26cc1e6896e86f3330c1bc8d8503422a5a0f8c1f106d136163ba8d8514a9373631386251e7936163ba8781079a2d3a54bc1710eea2dd21bcc1710eea2dd454b87b70eea0de45e387750f022b3e2d791170fd23e045a74a978eea25724d7c7571cb63612489c5af22c50de63ba8afe82e305c43c083b515b905c689f876706f205442d1819d02e21e043be8913241a0da41b18227045a1e043bf906101c60a548798fc49227244c89f876706f2054496885a3033a05c43be87750b1e26bc77b854101e203bc5ff90d30f4e410439691d71eb126be89f83790eea1d5c3d381510b4606743bf87750f024184077925b1c8a37a41528e0492270de41ed81a710bf1dd43e4437982e238943ba878107b61df43bf81b10f4e1ecc2f483790eaa46a494091e50c4a38fc42f80f905be09848bc8ace90bf38a4624885e86f30f6c71281b10bce17a43d987a7227e05c43b38f6d0eea1e043be877f0eda166c2c785d506f23bc48a29143229e236c79e80190016042c1b483630c9e08d411682271eb2099c94183fd0c5a493c71f885f9c8e2b3a1bcc13306f22a5c6c28e3b1c8a217c70286f912b2211408c891290bf08b40778dcd057e356a1bcca19076e4d020b8ce25227e1d9c7b687750f021df40b885070e8204cc1ed839b0eae2a5a0b8ce2502e2399489f885f0f021df4906811106f2398c1ed8ef486f30f6c3be87750f02163c4d781b082e3217c712913f0eea1e041ed877d0b1e05c40d88379135f244c4b5c5691ded244e4d783b712d505c62cd815102e1217e1e0877d0f02244c8448e6d241a0de61ed8e25036244fc3b387750f021df43bf858f026615a409983db07360d8c0a6812f228600f439f885f06f20dec4854e6d87b6389480f8e6ca113389489f83db0b46054477a819ca03f0dec1cd8d7a9deb1df43c0859b02e2483477a41718ece17540b849139c4a44fc3b387810efa1dfc2d1859b0baa04647368151033a418407780e321124ddc99a90f3076a244a77ac7670efa1dd43c0839b23ba0d8c7628ef51cc939b63c083b511f5389689f87671eda1dd43c0877d0b1e407c1e0928f1e0a1d5c6c28e25033e0ed45144e258eda39b408f896f0346275a54bcd8523ba0c8c712837907ba38141128a97023e2602947c7810efa1d9c80f87750b1e3c1492dc3b52681407e0a4920d02d20d8a782c56d1ded3876050902e90bf33fc7128f050eaa46a4312862b1c3a368470f8e210856086c42f901ea27f0ed489f513d80be44f289fc3bb0f022c227e0c5bb0eda163c3f48f2303223f043c750999b720b0c701508980160c3c0b8c36302e20da27b6c7750f02336277ac5f10016078c83a832299b30ed45a741f1871a07c2661c77513c111b6282846c9983330c6608cca999b0e1c0b94c6b98d61bcc37f8ccc98d7336437c8cca983f15242a58c1e806f00dc6354c1b8a0613fc60d4ab7868e1e6455b4c6b855e32e261cc50309fe1d4a61ac46b195130c613d8cb498371e643a9482d869a2cb2280cc67055632e21a2c59909fe162c8288ea7086e125a0e6c1bd0a061404341862f0c1900de1508c751eda00dc6358c39068a306c1f181bd058e02c42ce85990a0614042a3854b055230d43269099039a0a748d88fd91dea12e48428c25033a0e4c2f481b0868b00dc6358c39257e0a9c61a40379eda0a8463a81bd058e02c401b9021053a4b9432692bf21120d1a01bd2ff24b63db46188c6b054231d416380b1006d08ce0048266839b19343748011227e07d201bc2690d1206f418985030a0232746288c67053a1934843860d211232c40e6862d068a32f43ff8ca906a620b401b81f304662f9292dcc6b054231d497f8c9d18ce426632686c710a600449474f6d9eda0ca41508c750b3a166c1d591c92592))))) (q (q (q (ReplayFast.packedGroup 6 0x5f45a183a0964b448450f83d11649032e065942f01960f340d28a42977b1ec45de542f876a2daaa11c3cf177d2bc64aa891315e12d0e12a8b42a2430f24890531b8ece3ad40a2819d11061674045812720a62f82869c253178319a48698f2b2079032e0658bc126354e6634f9398a7230ab4254531b833e290a5e0cbc107822daa920c3271d82361a5e0c1ab01952d0e3f48f2303261e4405891c6881313b492040cb93aa2d0406594230bb22e545e08b430bae05440c18f8301b603c407184090f8a4c3e17d87812721102626385d90eae33cc5b58ed50f9210163c0876724ca1f3c3878f2b25320fe420285751d7a10242ac4bc181962554a118b9517823e0c07780db01e24c3c5b58f2710aa20ec7c180cf1d5a3b5493286c9148e2ba498d8aef17220b442268c8b195d291e79388611eea215c3f48855107616bc08c837b21960f7c5238190a61f1eb45b58ed587862efa5e0c0cb16872dac57ac3c11485291e2c1853705a212a45d14a458b06234e15784a8913b0dec79f44ad85a213346b840cb96820694a1188d312aa17645ca8f2710aa3a4c52282fb21920e0c1af92ff276250a457a889d148e1e043b38fa719ea4a046629085039e0b7473b85a1067a032c02584ad283d2bd680780cf07060bec7bf92ff06be0e9c8648af50f8249947d38cf5250233143448fd91e3e073c16e814d1cd60cf4098803d23ed2bd606787b50b962e9c228921e948b25544698af114333c9c2d78a1910ae1fa40bb8877177928a62d78af107b228665228a1920cd1f765e08a470fba2bd2469c955172a06943d888d316860f6451448d39e4e215474992c30f761dec3d885c52852291c469900f0b96033c5d3845109be12e498791250a8e106c76a8f7b0d6a50b676c80c7092d50a61ec8a42a84750a4a114fb381823ecaa15cfff2051320e1288c83049950a659081a5284f0f4c521542587a62912a11cb2107762daaa10d421164a0f4c523542187aa0f6450f541fa4ca1ed41c18f31210a0bec799868904b216840c2925b1fb244b478f8bd51e5a47daa0ec69119aa0d02851c091214509f671e8dab04fa34d28f6c29d052a4ae48f65371a05e25f22b3cc5f205d10c62b3806d08612ede36686cf176d4be62df8f7aa3df43cc14a8a588db31b6497c4edd8422210401f91ee9b0b01149b8431b837e06e418d48e790a2391c52c41c9839236144734c25984a3b74439541ba24a11449fe4fbb8aca3eea559cab314b14e5e2b6816b272d50562b6941189fe44c497553f1a7e236a2a05c7310ed55006539838f21bd4ff600380110199446e02a863d223534860ac8df09a1b379c1588d4a99bf343466f81591a414dee1f6937a9bc709b46f153f19bc209ac6fe53e787d60fb425b84c6a7bb08fc61453c79be234b413d8e20a78b0c0476853bd87d60fb426393b989d24ee201dc0a100754ee625b93a7a042425c25c539da1ae07829c9c6630c194e066d08ddb04d637c29bdc3eb243e131a8dfc1a3003200242e191431ad215ac83e4dd99eae4e3265dc00d003e04c48814c87803632ea526cdd9237e0f3c5264c779c0a34ec1368de89813321c63b826d1811427684e937b270209b469b53819bca4dee13d826f1a3d4dde00c800b019900ee01d80cc9b6b0aa46da536389fe4ef2874c5fd0ed243a29acc3cf269f0f1c59551bd801a007c09b4ddd899a2902440ce971c32097c8b38291015622026ecd1bf145537560e182d51b2535de2b68d6a9adb036c8de4d6b8b863f6c9f8940a9ad3170c2954d6584da35ac6bb83191ad9358e6b18d651bba0c7c6ea4d639ac635a418b8dd89ac70c9418c8d62a68304649e25335a7e23cf26a7c2c51a9d4cce793892e8ce7439433953318c9e4394108531f827a46928e6c5b91ce64732989c5c3251945860049160a61b059c01e812ea60718cc84852ff8a9615241b152e5807e077296ec3e304a540962f89024a5930cdc8b652bf8ce23afc3b28f4ea51f18a4338528382fa1e4a8ddc1172375496e92d835ea5033ccc93282fb24b719346fa523782ea42128eec77d0e621eaa06ec0dd1cdd3b562fe8ed4a00b0e9c80283ac9537171498649f193e20f6454d4df583e607d43b3934e9b47170c7334147828e4c4a6cccda3042e08746cc4da39bea084c6d150738b8241ca851c5731fa93ef63598327019213cc6c382991d4e481c8514703800e0f8c17481d5218505ee2288fbc82f3134c381406b8f020ec2002c18d0322056c013817b02f201ac0025163964e268c590915b8b5e45664118e58a1072c9c72c8b20960b2d1472c8b40944f04cc841833e9437098c84b8261030e1692417c82f14360f1c1e98a2694372c1450d50e3a1c6409a8a7d401156144fe7298f06a22f098467a8262a1c70dfc1b9892aa16b170c91b439387264ee27fec5bb1ff9422619891c2a077186401983f2a04f242c541837514d9407e317828f186612041478ea71d3208ec2244e4f8c2e086c7274c45988a11a46204bf98be22fe27e9c5c5092d3f162e08f7a9f8717047e941159db239dc08a4fc18c5208ec3384f878b8a124a608c5af182206322c2c5830b0a3f0c2384cc38ea23d223f7c55b1dee16ce871855d0ac2255a1bcc3791f8216cc3f783cd12010de67c387ef19860de485a87ef02160f347e087b714913e1e7c38fc1834a042a7c3c7ef079a) (ReplayFast.packedGroup 6 0x19163b3885e8b13162403a864501ba223c1ed83991171162603a864501ba223c2c48e191abd223e7a785430aa61d9407480f1135d191603a8fcf07b6141c322938707321df4447917b11721e647e848b99f9e31248bd85fb1e01223e1ed90e3073239cc1648df08efb35847a7464580ea0376320914d1d7d01d646c888f00ea036c73492231a7a223c03a88d901b639a491193870efa48f473885fb0eca19147a780dd04ce2e8a3bec88f00ea236406d8e6924461df46af488f8a0e16cc0dd81b911aa223c912811b012639641248859070a1f8c0af88b880eb131c46c83db00ea188c79480d701a640e40ea80230a0a05fc2ea87c90f3a3ae47a850398c4623642c483db0f921dd4352903d1eee3d3c8308ba28b13034c0b183db0f9216243ba903c9e53131c46c8d3d11b201d431184c707b63ca43418f519eee217e42f87aa9e53131c03a8e7111b24e1c9d78ba38b6a0a5480480b1174539c631188d91ce21a0c7bb8f4f04c139c646c93870b11283e6a68f511ba516269d78e73141e43ca03ac4c700ea3ca406b80d31ce2073c0ea8e191c563ffc011818313da1622738c8d91ce2038c14e4e7181ae38647a792650aae038c7f090c306d640bc738908b12313ca603a84c711b21df469ec1cf045607546348d3c8eff42646a6477d91b20f6c28387c90eea1df414e80c501421dfa5d1cf29174540261dd8b088eff3ffc9c387ab1cc640a444185530ec20c4495b912d00ce08d419e477d87b61f2446c87752136060c8044075898e23642ea85071abe08fc0eb81cf045607546348d3d01ae034c7ff80230a0a01d43bf877d1eb2423487340758a0e1eac2a185530eca3ddc0788e8b268a01d269ec3db0f921dd43d585570aa6019c4414a0f816240e246cc507141e036c86881bb001a007c0de888f11b204c408d82d11a79434650780db0c82434491e862309ca3d34735809307da412408380c5227543463208a0f01b643448878d5ea23f4fa45a2510f8dba053e06d8e630a0e38a47c190290a8a04ec2aa814f174e441414e80c5208a03cc9309222a20b21f4817914f1ce143460eb81cf03aa31a4337907b89ca39ac8d780cd020d40e678f8f298fd2215c28385b30b6a177c77d4f1f8b6a3c7a77dc3bb164d35862ab90289abf4ebc76a4a0f8c82283c77d4d3d9a7a358415a8d5e9e4b060c1d84f1f831a2e8c08d892e9df7190488787a70f520f6c3e484c70c821b9474185f30c064ebc33780931daa08fc0e7822b03aa2f749d785d50a0e39cc84e80e31cc604c418883410f363bec01188830a96394a77dc14f18953b567238297159a2ad479789189ce72ad41d98ab09ce340bc14e8acd218e24626c2c2971b0a0a620a1c013028641ea533c297245e0a62532c87d205d17365348a650b9a299a60fcf2524fd05160a285d5183e0d9a709c2171b290d4670983511b850d3e6f8834f1b71307e60f903d270e166c65dc64f1d89307e0a2864d237207d40ce80650b3a2f825dcc11f223d2e9e06d8efa974b3e5c3c847098cae1c22218c4cb08612c962e380a88a6b04fc29a44b38d9e12ca590ce731e692bd6269870692ab2c9457a8ba7183e2c944aa81a717723c9c42a883b174a0eec5904ba59772032c7c19265019e036c36491111749307e76a8b24943f15c45b58a1f177f067c57a4bbd81ae019a5d1c17d0325287e50f81a7164a2e8c50f87af177e2eee1e28a4295d317a46b84a1f943e0eec5924a4785be320a50fc955174e2c94a178ba316422ee457a8ead1f06033c06d8a470d92499450f4a479e4e215441d9111148e2ba25d3cb25076a2d024d7c9af0ce12e8e59285710f92069c57a44db870a4ec426d4b258ae22daa591d0652072172a26dc2fb09e216fc932878125260e1460f8555029a054c1af81eb15e6114458584db1ef648cc89680ef01c64ecc0ea8497247a094a579cfd90dca01ac229867d28592bc63b1836295df17643e04ac98d2e2b422b8c1ab0ae11f76269934d1ce23ca22b8c57103521f7250fca1f0da21b345d147dd8ae21edc3ee4a1fa20a2eea507c6070dc915c64ea81a50ae21ec43eed429177d15c60d289550ae2283ca104571941e2ee479388570fd21f74521857105f628a450f83831efe2ee47938a0f10aa3a4c2b2813d201a033c90f83d90b962e9a514c59f0b420eaa3eeca290fb9287e50787c094333c8c3f4925c941f15c4a1885c71772283c50f87b51431287ea128b22943315c4a1885c71772283c5ca94271e4e216c4388565143e2bc45964a0f94323c9c42d88710aca50c45ca87b515922bcc5078aef15e304f4562900c95930e0c7988fa71976096412d928115923c7c2fb922895930e0c17d92ff1e621ed43b392651f4e331467a868924b639dc78f8bd5231a0cf402190d0958b134c34985b68ae32d042b88bbd2845254e17e912c8f1f05f42dc457193aa2ee42b88af1168115c62b88b408b6f0ab416287068ae32ee4a188b950ae21ed42db81a5164916de177895507061dc40be85b71e4e3de442a8857102a1e3c1e78ac88ae316cc0be83e30b6e1dc42b889531e4e3de442a8857158a2054171878ea8770b2c6e9543990ea0d9aa18c1af286150de71082791b4150d637a8dfea38f09548e354338d2247d2a18c45f285f032c5dc5121802607d25a1c58f0b3e124a3c7cf230fd21dc479d878f2376)) (q (ReplayFast.packedGroup 6 0xdd42564713a2c62c222bbc5770b6a29245168b210bbd01d603a858987b606c22bbc3b721722d12256d0c7223d0ece1e083bb1445093e5e3895d21722952121c5071cb2420c1de8a48815b0dd459390b9144501d61ed8507048601d405684ad0ece0ecc0778576815b12b403a80ef04861d9c28380ad002e003c12740ad87b6090c3b38151033a1f242c4807505e2191405681810dd203e414d877701fe1c4c1b582c725a2141c72f864d0c960da4033832b049e013c1f785b5111e0f7c32e881f1d6e217472c89568e270bc432281510ece4b4445c864d1d8a03e408281f5000e004400b86e922761c4c14d4589895a162407780748b13090c0a8838507b6191403a80ad033a03e42c881750b46060416f86e907b61f242da85070b122adc08b90b7111d16268bc879f159a246439f88d080eb0f6c121864502a21d9c2838075095a0ecc2bb91b906d20ca445c45778c8a05443b38e63033a16442d181810f921ddc2bb8329066e0da43cf864d0cfa18bc60a45778eee05443b388b906c6193474681f50f3e001c00b867d0c5e3632256c0ad0a0e2c121d9c15125a207541c283631d6a0bf412780d301b6131c011424f82a24b440ce88830b42062e263940f1e9a15d203ac18b07b6090c32280ad00ea093c8e491b901d2038c42891ee849f062c1ed82430c8a05443b392d1015a01d4731819d02ea060437487c90aee1ddc1d98d5f095a208414a80f3049e2144457424f8f92093c96f8e5e895b0b249f143b3815a090c3b383db0c8a060437485a10b3a062c0a885070baa19340fa80650ab215d47a686e50cfa3b520c5c24302a21d9c05680750a0e0ecc06980db098e1624099888f0fd23c7c5d1817d03162d2c5a28b3f01e212b22c4d2d1070a0d8c4a982528767090c0a8876725a202b403a85071cc606740ba81810766094c1c2857797461fa444743b3812644b42ba940e849f411414a4243815a16220a5c3b3125502b60568bdd07b602b446c86c90f92060c3c087cf00ea090c437839726d24ebc34483db01fe052c2bb828105e1090e1ed8183015a1f249d787810f9e01d43648689049e0dac1cc82430aed232e2da8f711e2e3ada2bbc2c705be3bb413190972052002400e85450276152c2aa8105227232bc224894311960f7a127c3db015a1f249d786890d92060c3c0936920aa0c0c3e7807501fe052c14089ed05e23bb4131909703ae40a400e907f0a8a152c2aa8105195e11244a1811b1af60dd45938b831afd052e07f824f01de0f6c87190290276052c122c3bb1255052e08d8ced1df502b60c187810f9e01d41ed80ad02a23e0c98780d301b6035c07484c71b12052c0a7c39b26ae3a520a5c1830f0202b47c180db24ca22e47ec83ac815b060c3c080750a0e16cc1ed80ad072e4da40a5885f0efa150c2a9875f01b603c40748e57089209444208a8f152a242c52f857714d9052e05680750a0e4ebc1ed839703061e049b4824510de1f3c3e4814b2312060c3c09369048a1f3c1ed90551d1a1e7c2e290471c464f1c4108259029e210401f80e92855052e34483db072e09144378251007e01ec0a58b0b04b2131c7ff8fe0829700fc585925103c902b60c1878100ea0f6c9b480ad1a7a052c3be80e904a22104871890b153245f45364d3d873208f4641414b87b601d49d78689015a060c3c087cf0a0e1f2482a83010606052c8718d3d0be217fc9ce81d904b2008c7ff80d7205134f63448e8301b640a42aa8ba7208e463c711860d278e076c410414ba0aa0c0c34486c903061e049b487cf0a0e16cc64181d503ae073c034809301e60404074840d212e098c8148f87003a04ec83f8943023605743f188590776420a056c1830f020f6c03a9369048a0e6464180ad01d21df2056c07503061e041ed9369048a0e64641836b275e1f3c283807b010e2c2c2638fe102961f24283807b0126021c58584c71d0644b42f88259014202b40808fe1081a04ec7c38bf922092c2e06d90290aaa04045d3904722710916108824b029f0eec536407587b601d4085814f1616162481e82450c820e6c7e7925b117244841874b0b829e2c2c5eec0ef1f052c2e0a78075275e4154077877d0c823a0c06d8e6320520c342aa81051f9e2c2c965414f80ea141c0a78b05911e1fa45d1817d125e2d2c56e8b0505a20dec7ca4ba38b6a3ea40c889af8236248a447c50710ae0ed4582414f87b601d408581830f9e053c322885f0efa0e5c9b487c90a86154c3b0876501c603c444780e91d16092422193e7211a3f6c12d8e5f0531053e0c183db00ea042c320814f1f06036c74183ac829f19040c183db00ea042c3e7850710de0e5c9b489af1d06036c81485450aaa2e9c823814f26e618a482892d70cdd053e3208e8301b640a43448ba31c4e053a5d1c0db0492021c0809138935f01d41ed818302160eb206ec0c5009d01d61ed807501ba19142c488d981de1df206ec07511b216240a882450cea037406d91351e9909161228231117116261da858891b319041ed89af0cea389c06e8f011e9a163446c49af8c8203bc16f8105205215549d793a71d0522e63b38bdc8b132c244978535168901d61ed80750b1218a475f88b90ce1162603a86750b12036c7348e271e9a0f6c2c686411e0223649038d5e91b3399c3e4458980ea0f6c06e86450b123c0c45cc76510bd) (ReplayFast.packedGroup 6 0x1ad460a8f2710c23dd4451414f83061f3c2eb84ff02a23e0c32280d701a6036c07780e91cfa3624372864d0c82053c45c48a387b60db479f45b987b61f1c0028a1f24fa228c35a83db06ea19141da81510ece4b443bb8775000a287c4608b4b125e3c9c168885710c21fa47ba927707be29d41b588b91d6a07ac2dc8ec59cbe3df22dcc5c30bae13fc55a85b901b61b940cc8e7c8b7323043a7819d110605d409685b91ad2100c59e48a38bae13fc0c187810f9e49f42e188cf0e9e1d1c2d28e67275e228c84b926b0d6e036c83f877c8d6b1c4c4ab8bc30bae001450f84ff07b6060c1dd8b271f06033c06d80e301e20b445d586cf0f8e49943c084ad0f922bdc2e1837b01520f7c7d68819171220ec35a4ebf82a607a41b24ebb85be073c8f64ea181aa39a2274c4c709d24f9a739c68f268a163478e8f488fe313cc3f84e718986405a72bc1290411374676c802304b201aa6bec3a722160eb26baced91cf935ce08c8e2c9ae33c2c73e4d619d02404a6afc4c519da44421ffc3ff0a5134f62c881751f3d346e27f92b91d7533b682785e0988b01342224c4386fe3e3a620c4b9098d30867ed8ea0982b0eec5964bdd87fa14a25ebc77121012bd63498af48b533c342d48f469773131c2eb81bb1ffe21d2522ceb90d7d250e509837b120121163b78844877b0e1492940058786001459081a707860ef452280050b6a2f24580894316a129161e18a4517720ef40028b011956295a522c3c3033e00145dc83bd1602047c4af83bb16623e0c06780db148a2ed25dcc005174b0f0c5e44ba3a1f60c9c5c4905d17312dfe07d872c8f271e4c19f4b2585f63cc41af91eb25fe096c3278c148a6b05dc0be8a2c877b0f0c00283bd16a22f240be80051cb2215c3f48f8b12be067c1db8a56877b14d41de80051d5a2c861e08a568a6b001494d43bd800a2cc429a895f000a0ef40cf8a568a6b001429a8bc89617045c5854b1584b60a5a585c08f24c52c162f58ae9a2320002522c37b0b6a432c72c853710aa215c430883b0fd23dd40c88a4507bd2a3e024829c9287047c8ac48af8192410a451c395212e32ba411c1cf179e1e4e7cd833c8d6b132c7f7450f8ab2193c9cd44058b6a1e4c7fc850e875f06ec0dc824882f7054c73b8ed9075d049e0f5824a800b00140d68127128610140bd86b48fc3105461046b5823e16d42838e5910463bd20bdc8a30f5a101408f89430aba049c45180050b6a32ac72c865f11422294527885710c2216c39f82d10fd219747ba887107be063428683bb06d602c41f78a2302921d9c9328cf306ce1b24326817b115e28fa0bdc5c50d6a12640bd84530dc9101609387e10809250e09388d987822922457c4d32035228e3f081270782284c5248bb914a9227e16882cd1539223e36d8f8c8fc3049c1e080050fc23c4c3ef46b98d72473a437c6970d2a2e7a40ec3f114791fb607d829c8e8f1d1c66e47e1824e0eca26dc2c915690e4e2f8866922dd0dd61da9008824f067c00240ad9a4a0b0468d4075824e0e4a002c005015a0f044804005800a158403a87af015a0dd465984058782284a1bac56115fe29540bb8fa51e723ea2002c0750f66001405680750f5e0d0e1e08a54800b02b4002832b87821f7a002c0ad000a042e1e08a4e800b042c17d80ad000a0dac94085b500ea046c19587eb108e143c39f8bcf1e6649943c482d106ea0d0c0eb822b044a35cc57486fb1db635d21bac0ad02160014168836b198a053409d82fb1efe47ac94092650d92046c2b080750b6a141c098804b007a003c26d908502ea1e4c0c8873f0fd61fb45e787e3108e21c40ae8eb706ea13042148443078228f21bac86d0e0e1a4c5604005823616d41ba813b027a4a4c527889f114627cc16883df103620743f4865d1e461f8c7cb818d1d6e1e44980846b00090dd608d85b51ee21f843f4832ba46e0642121c1510ece22e4195836882bf141c3c487411af9052e06786c90ef9042e1d980ad834e01d603a814b015a255c4918bb9115d02b6056811b00ea0f6c0a5810b02be141c09985b30f5a1d5c447903d0db6131c38c870f0e2a1eb40a885d503063e0c67980e901c61014592853d0a8e310c5fa8c4117ae11242168c4516fd057e12283db02960e5c43785070266046c6bd414b80ea057c0a583751202090c46c83b7125d23663b38781252d090e1ba814b04850dd6056814b82be01d4127857706ea052c49745778ece054494b85a301de06721bac07502be0dd4127c71b11b1057e0af8588848724041de892a815b046c03a85070b660f6c2da8577015a1eb4932824f24ce1c3c1e08a490bbe215c3f4865d1e4606347cb8eb701621e441f7846b092a28fa056c11b0a0e16cc12190d5015a3d720afc15f128612b44a9c3b5125d250e0af8244915f1eb44ae415f80ea141c2d9815f0f5a12b4447c11b0b6a1c4c2ef88570fd219747918f351d6e2d3c1f78f970f220634348846b01624a6459e4713876a2d12256c151261e3e0a0afc11b00ea141c2d983db0b6a0dd43c081830f9e4da477d85df11a2215442b88590e7e20ec3f4865d1e461f8c66e8eb707de12b40ae815f218e01a445d836b21c60944336866904922c4c79589ed08521c9c6e88d70895b04ec29b813f2052038c06780db163a3fb458a87ad25322cbc3488ba486eb046c2838713027e))) (q (q (ReplayFast.packedGroup 6 0x20de2da8eb688cb00b423246db8ae226da271c56d1cad115e27184568daf1b5c36986db098e183240fd15526ad206e1c791ca875f0ebc8fe4819870a4d9a2bfc5510afd1f7e2cc8d8a8f070b9c7b141b7841606da389cee108911ad60f5835e8b131e0c95044db830e11547b44403860e04ba1d9c1491999001626d800507650d0e6e6866e848b04b4104410b9f66041a054c123262900160548005021606b44aa410b8152069c08583430782162452782d10786295c45088a5048a02a40d686b510360f7c3ef840312851ad612280a9035a240445088a50b7a15a43f492cd145a1e042dc84031426046443b8ffd02ea1cfc7369145029a3622201c7810b7213c42de856909fe174435a81530e264a0463984031f451c4e17d9265070a3ccc0f58af28d6b0bec3b38637a526143c1b445b989e216f427f845125f249140c28fb3254a3b62122c4db02160d0c12283c1147d09161e08589078602a40858a4f14ae0b443ef81ad24ca293c34985bb120216e412281911f2e05d43c88889210a3dd44a183de848b240452786930b7602a42de85690fd220dc40d80b101660f7c1228a051d76250a2dcc693114222942dd80a9022e04645618ef114260fbc318873f0e92438483f8887148220e49234589878602a41e087b314ad042e1e184db021602a226dc1a701510dd672f8fbf1ef9042e1e087af14ad02a6054819f0216207c085889c828b13cc74f410b87820dd40a284db02162904939863687bb174c3b492f686eb0f042c4814509b60f741ba80a902160f6c2dc86378786295a2dcc8a1093a131c2d7856d09fe175493287ad0ece2f84364870f0d6a104418492ad0b7228fc2628ced209916e645093851eca100451e8117253213240588c108b13051446c45778c1a1d2c20093d48a231b446af44db8152067c1d943fd889e39c21eec005177e02a21bac0a907b60f743d08375000a05145dd83dd828a2c8405481451e260eca1bacf6f0f8905160cf80a987b606c40a280a90786257a0a2c14501520f0c1da8b50829f244c5804145828a175c054800512aa13fc0c18f83019e036c0a783750b863ab43bd85a5089a0f0c79388611eea215441d8b01176a4f2c1bd853711a60f7a1bac0a92535053e0548ba4828b02a41dd83c3166102a62c48145021615dc0a780a912a61eb4793837506f240f436486db07ba2b3c57f43dd9e4e21847ba88570fd2215441d83b515ba2cfc9e5837b10ee14dc1ef858327210dd63d68cd910c23dd4621885717fe1d9c0a892d1076a29d41c288b906c60dd475a81eb05fe0bf41ef83fd1fc249c41ee43fd8ece05449688bc087bb2ad467d8a1902b22cf46b793991f660cbc817437597fe1d9c0a892d109b629d41c281cf24760d8c7f082ff21a502a6085814f028a0f6c2bb87ad0ece054496885af0baa00144aa84ff24ca3a549338f830d921b6c36b8bf7019e035c05489511abe2524193840107ee4ab4210832b99e6145c2ac40a99f06038c06787ad095a499436b86d30db61b240c1876702a24b442d78f2710aa215c430883b0fd23dd4621837501524f2c08c8bb30a6e0cac0c840a99e4e215c3f4885510763e0c07480e301a6033c5fb92650dae1b4c36d86c9095a060c3b3815125a23a542d783752796419c43b85370e7e160c05484a915290dd65758a5f1abe2b942e08aa916ae4a54571432b8b0612a20a2c3db028a06c2126c78103061f3c5ff93af20aa096412d8301060644b41264145829e042c1ba824f077624ac79388611eea0dd43c0818326d20f6c19583df06da438c6dc82bf0582353470180e902890cae1dd88bb06ea1e040c1936907b60b3416482ad054e0f745368ab106560e5c6e1432b83061e049d790551a8e096c18180e9049b1f3c64186692725053e1ed81b1049a1c4c0858efb0f5a2f1c0a8876712ae17540028955095a49947c18af70d921b6c067837b17560f7c0a78819103620ec3f484a90b0621da126cefb02161eb41648acd059a2a645e3857702a21d9c4ab88d511ae17540028955076a0ab41578b45030612b49328f8315ee1b6c36986d701a603a408c8bab029e02a439f8ffd107a2e8c25486310a3611347b440a9a4ca1c5438786db1f06060c3c087670baa13fc67992ad03a6093431b840107fa101c05485111771053e2088413198e2e220a2c7151905042e1ed87c70216001450f814f07b616e40a2832a913b0edc3ef481f878228b20a2c4ff0ada2f84623876702921754322864b25a205143e485c30d6a35c437284b5083a398c4418e9b02523d2235ac14903e307c41b141458ece052496884ff0ada2f84623812b070e05cc0a280951d7a4c6a2dcc5b90765042e2dc810b000a287c93e85c30b7217540a7856d09fe0ecc0a4876724ca311c5f08cfd25a2192c35a90b51e92149483f860d0f32016c73e868702e6498c0ba836b113e0f7c40d881f0fd2217446c85af0bc2064c26084cd09a602c424b8b928d6b001450f814f0b7249f41d9926509fe15b45f0864b02921d9c9688c470b86175409486b50dca39f476c806502d20d9a35ac4ff0ada2f843b381491f9a107496945b9833e053a122ca4f24ee27ca0a7c3db03624eec2dc86b5029e254c2d78f2710ae1fa41228afb1f022d2a122cf2710c23dd41da889d15b9053e1ed85b9000a287c1bc927d0b86233c0a782450b72) (ReplayFast.packedGroup 6 0x14420a1c5050285057e189815e8b0b083c88d457d8afa16126b8c2e71f7911b62368d709abf16ac6af4edd83f63b7279dd01f20a12ede39f874f176d2f5e3b88f2710ae1fa442a88150aca05f49558f3b17ae02c408b941ca0731ae414e494f898a253a5dbc8d10ae12ec65db8bb0880f101c6b4453b8f1e032a212c4fd023620dc29d842502b940a622884df13a644947d9501b8d6603242798a80a02f00144f15013800a26ca804c3d914591c0e0438702a007157408d8fee9ff30f6451a4fefa6ea49fa45ec3d11409228e0df81bd114622f27f6c1bd217a220a4a6c0d112993c6e78d9348983f16b460f4fd19106034c01140cb9a7a032a7e7d12d04a53e2e0bb8f8a9a7b05f47c546e98b46060469e86e923a915ee34c80b30b76177442b88351e4615ec87e4c839e4e21643f188570cba1fa409f8565000a046c41b8f9302ba06341f78a8300d202c499d8c8287ff04b42b583fe97bb47ac79e4b938ad62f725bad34b1e4d2dce2e58b928fe705dc3f941c98a0e001408d81c896d72dd44f04a3796e600144ee4845946e00144b8467b95c221145b540b99d9219ec05c4fc980b2025a0b2c5610236057202dc05b02c925a6518800512d13f0e7d984949f5b0ddc5874fa993c626cc1e8896e97ab17cc8994581a35e2f52239c5810af63f242394fa5a4ca3e0c364900296832cec7868b409f47255436d4f9f93c61b444e74f9d938601b44784f9b800a270a7cac00513013e3e2168c2d113d3e361448e989f0304f42b2900c96f338e415d8de086430c845bc4b978be22e5a1accca526c50d5e1ab8358975318bc14986c4972f17ec3624b879eae14a25c1cb71000a276a261cb83170e2e5c2618ba89ee32db400289d69ecb092c1248641247d3d8e6ef8d670a1237a2717d1d70d7d2de671a8d05085638ba5a4cb79169131061368d3287d70fac1f68c409ea31a0c7a88862912f001444b4f5d98a2321413b8c069ea31dec50d4f499a1a3212698cd131a62142469d41738a9605ca79fc22b1e7318a47654f358e6246a25e2c28718bd283e5e28a0e97db2fb46ff8df1044633ea5cdcb9b1b2a33ec10d8dfe9e5719349ae4ca18be217cc65081f487374d6c0268337242e0e6a794c26904c53c966ab826f1a953a3e1fb8e8e9e3f10b45824d479a8e4f8a78ec03f23853c5e2c893f89ddf01549b64d79a12e1b9c77790211af13c2e0ef81dd0be6435a766c58f1d9907260e4891c9503164482f497f950200144bf4f0382b2252a77dc34d1931371e8538c9c9af3192c25c42b79b8e378415b8e389a070ad46f24321864238c42168d02950f13145434321884e10a468342338466367c18b8d5c84670c541908d7882df470c1198a6682cb05bc0b285589deb19047774ef18022002404b4eed9d523f0c7534e7d8b8237326dac7870e66483c39d83412121098613482609ab33ffc0ce4d479ab2352c14f8d469ab30a8c6da47378e6e503205ed1c90d12481c9ec40b99cee0d92001c0b9000602f208ec11d0ae1343601b8c0687374614a0b839a99ff32f4654850918792fb65f68d07043a387a5f6c221043e33fa5e2cd0d054a0a8c6ac4bad84f238f25cdcb9b19d608846d54b9b842a084c68349a9885626a25c7c2810d124e72141c28321552b2e143887c816b009c04c936f249202d24ddc4371d511c463889048935300b430a8a7722322fb21acc3590ab10fce317828f186502ee01980bb07e520a6019827b08d6227441480bc933f2b2c14a43bf8c5a3ee21dcc99f077226d41df899c933f26a44dd83cb133d2e065c089a9078e267a564cac9076a0f0c4da4b81876a0eec4ce49d18d9a27425bdc68b20c12d265bd8b8109a22e3a521c6cd0d9e2eb24efd34f1691207651f881d148527464ef86cf13a1272e4e583f1138d2b2e34192071dfa099a564c9a9079e26ea55fcabf178a2b245cd4abf9cfa2b2c3498abe9dab17d430186be9d771a2c3c34eb7800a2daa752c2691cce1e7c9b28e469d3f04bc25391f29cfb1a5434c8b969ce3286c8bc4e6d86e2288a731d16d1842077272bcc5b0a1d30961348c249bb31e646ec4e4f8bea4f326e1c4df08a24af47bd494b9296256c34c894692971a5434b894a9b4706b449e4d8b9b5a0c5470b4c25a05e43cc95c8ea48fe71fcc8074c1b984a0f6460d81af1791306e61283d918352dd60028b749b1336e41598dd288c7118c5ae4d75834e28d2676c005161d33660028b3692a73a044a94ccd8162471a639c37d059e37c2535c37d06e229aa612cc25188f06bc0d28a48984b00146128c43834e2db261cc00515c130960028a3498472dc43498b5c983700145bb4c15800a24f2608cdf104ee3682230c76908c12fde2a5854926d52f5673b91b697831ba414c4a758e9e29d43e3410b88a2137c892810a977f0bec4114b15962a18325ddc1d305392ee69bf85a4976708ac3964ba5984630925d1cd750dc92d5e04892ae9643131c06d937b18992bce359919c95d741f414e4acf9b9a19c2561cf4b1d512a5627986af0e5929d63588da2886b10d43374a418dda1f224dbc719020d254e86783ac92a30e147ce4943870a2f523efc5a10fbd12f69f384bc828b03040a248d387b6438a460c3e1253d06de18b81b691471e04792489f8056393a44ec46b207522263158c1a8c3f1c3c30f483d8c4a30e241cc33123b1)) (q (ReplayFast.packedGroup 6 0xd40c58379034a40f436480cb000a3e0c06780db182a3c9c42b865d10aa20ec07180f112aa234441b8e5b16c60fbc3d68d5f16e22d745c8844d1f0d093608084408487074486141c18382134c4a741c1928e13344a2418b8316069400290670aca3c9c42c87e3027e3bcc587418b834a420401a85d7000a419c06581831f06033c07880db01c630e40c58b770ef63c9c42a883b000a05f40e0895526c611348d186d10952104429b91a516b22a0c2b58d0083833c9c42b865d000a20dc16983ef1abe4fac5ae418b800a2ddc2d7817d0a221b4425284c916d60014674867b16ba455c5ac417d800a2d8a065d067034a0014065813f806a069461c40cb92262cda027c5c5174e151c7bd4035809e032c0be803520ce060c3bd87ad21060e540c58955275e096c75693690e8e069409f824283171d1c0c1877b0f9e175c467818a827f04fc3e78f2710b21f8c2b280050236070486390011f2605744638b59204e01a48468a468487032c0278ead034a33b20c5d3631d8a1f7c3b286df1e9d05f6027803501963ab48338f2710b21f8c2b281a50bb200148408a7512aa234408d873f072a07048008ced027e3e4c889815d16b22a0c1b58069039e0b8493740cb84fe0694027905f049e00d49d7825b20aa0c0c3c084ad03064da41ce80051146419c79388590fc615941268bff07322c3c541813f06fe0584034806d1082199c5ac404f834a001459b80cb04861dd4833856502fa013c01a81a50bae00141ba84ff0e9e170c3d68f7d15362dc45ae84d303160e140e782df133d0e160028b0f07322a0c45891f886eb0014587813f1e4e21643f1856512aa234408d90c70e7e3e4c0ae836b150601a490881cf05be45d48614243834a013c833803516d63c9c42b8f2310aa20542b2817d0b5e17643b892ab1fde3f8c0588791022e1cfc34892b507321f249608340831702c443c938c81970694065404f834a33641ba846f0f5a419c793908310b621c4027846f006a1dd454d81a5000a0e147be404fa0ce3c9c42b865d0fd211bc1ba87ad210605443b392d10eea1eac0be8777006a16bc2ec895502364f0441b80b107de062c0278e5f10f60e82027c1510ece4b44326864b1172090c1b4836b06520bf47dd8069009e2ef47e8418b87da062a1c2c6910ece1dd43d586c902a24b443d6877716e2231c5ae8e5f09a6193438388b9059e0e14541437588de420483380350d621ddc0a881a516420b9c82e846312aa1d3c2e18f7d0b061de462481b925d20dd419a832f0ed20d8a231cf2710ae19743f4885502fa16bc2e4800509fa23449e088370e7e0fbc4578b770ee6118c3e5446f834a001459b817d20ce3c9c42a883b10ae159401a81a5000a3e4482f846f08e223243b3815125a20b9c82e858316be14ec3a486d7207a4e1c3b680cf01b614cc5b2453b8ece054496882e720ba14ec35087a720621b5a350d03d270e038c80f453b8b061d9c0a892d105ce1c3c9c380d301ae038c7c2853a8b070c9c1fb8d708a771a84387903d270e163c83092e9052911c63f48d3d12a911be79388571e461fa442a88150aca00d42d787712556400c7f78fe301621e444aa81170e7e1a443b3817d02a22ffc173829d053233540ec86e91fd60da40ce805f1fd90fc67548aea874306743d580d301de2f02179c0c9207100d6179818307e21e042eb8bf7275e069401a80050f5a425c2d284ad26d2093c8338f2710ae2ae423785c112aa320c67642f387e200d43d681a505e6001458783c7166d0bce0d2906707e2001455c8f2710ae11bc1d082f316d50e862bc916720790bce0028ab908e2170479388571e461fa442a88150aca1d9c0a88005157216bc59b817d1fde46d4866877104ae045c39f83a10f220bcc29544719e4e215c3f480050a762cda179c2f31c2a3c441b482271d3111be0028b6b14322d721f8c3f1034a40ac0028b7707aa2c3a1f8c005034a032c59b427f834a3e42065c005079e2dda01ac1a51706417c01a877b030600140d28ab90bae16bc84093af212e4d8c50f8e5910ae1fa441a8bf7195e032c0e084d30d2e02cc2388583278107060028b5c8197001449a84d30d2e02cc2378c3f07e224dc7a68932806b06945c1905f21021dd406581fb034a419c79388570fd2201c8418cd9000a2ae416585af02fa34f412b81930322287c0588f7d0d22218c13f8dd31bd2070401a80ef01fe041413887ff1a9633dc26a87d726dd420e39f874f11a2287a840c1a525b5032e065905f034a419c3bd8ead0306175c00292db275e425c9b18a1f023633b47c98a82a0cf069460a478f8e9e35a474c83468197417c0d28c1505e2001455c85d90f8e1dd459b8f2710ae1fa4833878f019641f64318f7ca0cf3c9c42b87e90b5e05f43c780cb032606443a780b1022e43cc74c8d68a0bf06949584af185fe2bc282ec5f303b61ab4624504f9d3231e2666cfe323763332826c751025a0d1a823c2c51a99410e86687710f2202c4a194ccd82fa43343b88791199a0e8281dc623257d407e5bd82989fc318347ac903d0d1219f414b4d219a4233ea7d6c45525f52d261f5913a86ff0dfc7d644c39692130a4d4c2211351054e0a992e096af15cc5ab44078e96101a6bbcf6f1aed0efe24683be985730ac0e348818af22202739c5f31ce5136e00d84da9f7b01ec7f045118b56) (q (ReplayFast.packedGroup 6 0x21c414e81070d2213041e985b7165923261978ac30a510ffe3c093c525863d1c1ff88c9068e233c08080f300fa0a5412c8c6d1f09233e46780fb017e1c4a467c29523da096428e925e91930ffc7a383030f024f1491c85d5258613fc19781db25d214a48a083e9050e096412d8f7700463d3c79b920500fa41fc09d8841020e130480588b181a20f4c53448af8f024f149618675257e15ac0ed904d1b9a189c3119141053a096407d80f31dc2110a453cc4d01e20e82451c40b0192203c14e4879852a0a5c05880fb0192038c31691a123e23b0c83784bb0aca0702436c74919b921766fe819304f638da425c9191f262ac226fc32f279112a625284df0951207655e85cb122920561c192c30ffe20649bd84e901c61c3c8fa44df8f6a01fc1c182fb1efe0d7c79892c302ee1f7426f881510321ffc8a38dbb10e60f644af8ad3176a15948e6481587b223823ffc2fb06be1ffc00b92208fff3cc412d825905f616243f0833d067e04b409287511b191f86798825918fa4b0c0ec81db1cee2c923eec38305f628a479892c3219213cc3f893bd0ef2206474c91ac8ef31244354849289bf0f645d044a980fe12941c182fb06be3cc496190c91b5e17643e08fa70a66499466282e310324c840e781eb1d0604ec44881170aca41bc80680b1019e47b426f83ea894b0e642378a55079a2d3c237c46f094a1de41cc8a3f0fba293c252839908de0f3c254446f894a11ba0a7c14f12bd12960d583cd094a1ed449787ff0fc1201e2728415011a16023ffd33310aa3a4c807885b10e22b145a547e18ef22cf2252c3cd09491f3e269817922ca4d323e5c3991426244c48047a787060d023bcc7790f6a06ac1cc87a7169e2d2c4978a2d0f960f4c58447cb9e4e21643f183990a6a1b2c56e8a2d027a159403f85c10a0e0e0c3e58b411676045c2b583f71e8e13bc0ae833300d23f723e5cf2710b621c442a8e930aca0e64516813d201a135416285cb055a16dc59f886d0d22274c0648ab48f4f0f341cc807f0b5e295452789010ee216a42b28f2716ea244c51e8c1f10ae281450984d50e7e1fa479182e317ae410c1c189f31c76288a3bcc3990ef21e8652b83cd16a11de61e7839920111dde13d8dfc8d971b2c793477395620f5c56945118a2224123a3d2cf0bbd1ba61a38e7f052d1b461e9892c8d43171482541398b3a3f3203fc1ab0ae201fc655857100fe396442b81390fd238b209cc139135e15c233dc0c5017e0454822407f827215c42ae839900fe1eec52a867b217612a63da8a56823f3bcc511407f83560e6425487b114ae15c403f8139026612a433d811f0ef61ec42ae83990b5e1a842ef865f10ae1cfc32e8a9b1202293c41b8a3f103a1b342698d831afe139437346a182660f942b8811f073200145638d6f0596293a33dc399142512a609c81330ae20e643ab92a911a223dc83c8902827304e403f87b50951160e1e9892a895306ac2c187bb0b5e12a41ec85db87a62cc22c1c7b50b0512a62b8855d05f636bc1c18f3318fa4bfc2ef88570cba17243c99209095223322c1c39914ae06ac1cc88a50ae215742d789010bbe0f54468885714461cfc32e82fb1b5e0e0c7998c7d12a24bfc3c98341095345d402481f5026205343274139835601fc25481390ae2160c1e98e5910ae1fa47c5892a8b0715c472c88570cba15742d781ab0b0617261c182fb0f263cc45df8943003a27aa2c1c3830bb214cc3e09093176e257a299c383250104e60d585830ae20e642998a4f0b920e3c09c45c98ae2172438185710aba0e642d7800514ae24043c087b10bbe046c46893c514aa215c39f81310fd23c8c1a38f972602477a2e4c53302730e6409c45838ae20e642d783830b060e0c17d855d0bbe215c32e87931046250c7d388a68b070e649408a5689530f64254453b807e00f41a344a980fe12a41ea85338732288a288c3d511f112a60d583d90f4217643e083830732424c5db8900882317643c487c0827327cc8c3890080ff01fc3da8410819740940fa407f8356032c03f8177027111c608384c10b6d04e62b88139125d032e237807f879a104403f85710aba0e640658a11238a11c2065c0cb00fe10443d8857107324aa452a855d073216bc8e28fe3110e217442585dd0bb6142c26084cd14120fbc3f08a0c819701fc2b880cb1e5e248a03fc41100fe06ac1e68571073223fc80184718f6229421f6c657162501fe0d584110f620fb42b883c91e5e24ac1c185711cb2215442b8f230fd220544ae855d1e3601fc48c43ed88221ec42b8839907da2952208c471082212961ec8b5088e31044237c399145910460d584110ae242e41e8895e88c71e5c9d5441187320f3c52b43ed8732400c480407f85c616bc6668fee80eb15b42f1807500fd0e862ff86050dc64f9a1cec1bf1f5d0e660cf8034870b0b3c1bac5db09aa195c967432b85a64b6a170c6ef1c150b4e0d0803484ff150c3b08ef6849f0f8c97e418b84b2401209fc4ff1f89032e08f915a806b04fc0d28035000a032c1b690670232444c58740cb834a00d40c583790bae00140a88767207a4b4406581831f06034c07880db01c6131c9fb8c151e4e215441d824f04fe1eb49b1844d254640cc5aa8fa516c509fe26380cf0d92176400287c902fa1c3c6af8b5d09fe1d9c24a8aa908023af419592ac849f) (ReplayFast.packedGroup 6 0x432479083b3067a330c40c8c4e84ef0d1c26f8340848b06ac0a040d58cea4afc2f880d4838318a495f4141828200543da804082830f8c00a84a9094a091417781770b5e44ac42b87e91f02033c3da8773028201cc03483ec828316bc895885707321ed43b98a191f02033c9bd88551d264b0c03f81c1028229c4381807b1db20f6413b84dd07a6172c58f427787a62c620a0c5af2256215c3f48f81019e05dc3b98193016243040a08cfb04ee09b413d8ceb19ee3a1c68443ed9be2064c13b826d04f602c46d08ddb1c4243047434245802a12a4252839905ca1ed42d78f81019e4b0c9bd824500d203cc03988d10382045c5388703039e4c8403d829506024e8a122cf81019e4dec96182e50f6a0fb41ff90ed022e09142d7912b10aa3a4c7c083d90b960f4c15f82ad163e2e946db43ff8aca0e640e0815914e241bc5ed80b10e3a47d21f6d2c307320b943da85af00e6234408b81c114e209160e78bdb26420e4c38e866306062c520e0c37707b22cc20a0c1591c5903769619068802b0f8c00a40d5a57e3c045c940738aca04f43e8912a80830f644af40158952129403f84ff0b5e176496180150e060ba43e08781278a01cc0208069020203cc074807b01260fac57380231db233d41d585c106061b0c06a84bd0d9241fc3a881d721ea092c81781170caa234448b87cf122903560bb85af0bb2130c2f0885510ae3a4c3f4885d03820f4c488404180e612942ec80150f821e049e282e9258612a403f80d504a2094c8c98ae703ae004400b806502820374085804103b2450463c83a683b3425c36384be81bb12a42c184a9002a01cc06a85d90f8212943c082e904a22b9c0a081ed002e004412981d72326175438192c302ee01fc27f85af2256215442b8e930fd23c8c06e85c10382064c71680b1022e041c690827b0f1a1cfc66e852b0682358424083a3213907061e985cb155d03762ec86c3019a130c06e414185d20944032807f0ad647a42248fd507ee130407d86c30b0603762d785e110b621c442b87e910aa3a4c0bb900f01ba4f1c0c98e2d02b24ed467d40dd903a0f4c15682c515ea2cb206ac073094a176400a87c10f024f1417484a900fe035406e8e8b0eca19047a740dda44619543c082e92586464c1158ae70c8e0044337923d0be6098c8a08e470686150c7a786c90dca042c1e98b2d0f9e2ab206ac073094a176400a87c10f024f1417484a90e064b0c03f83990b5e15ac33281d90492037406780f118da091406a841908863a3c7c081c10bc2402c42b814111ea286449440dda0f61994335856b0f02175496184c7048a312c2ab8f4f0dca3a0c301914101ba329ca088437020d09169e292c300463b641d583ad0606097484641d98cca19ac25285d90f821e042ea82e9258601fc2d79193045607e4225801700c6331c3b087a91cd2037436193fd205e041c26085e110aa3a4c41d881d07a62cb48328aae81bb13fc2e092891ac101ce25285d9002a1f043c093c505d212a438192c3039e01cc08080f301d201ec1f593a3052901ce25484a50bb200543e087811036073c17492c300fe3b5c12490c303da005c039866f23ee48f42fa90f523ea0bcc08b80b120de3b0c2b28b8b017f134c4a4407380a2005c0e7824900ca018c0f682690bb21f042ea81fb25860c4c211856b0cd648147bb87610f52096c1798e69052a03ec2218879022e02fc0e08d0500e636446a182a31b2d02fe14b8691052a02c42d7912b10aa215c74988351e461ba42398b72802b0f9425284a915de1e0491c807f002a02fc06e815d108208447788c4f0be6098c8a0904f074d03763c093c524724b0c27f856b01ba0404079807d011231b40118ed919ea0eac2e086c326e2422426f40dd8ad621047ea890b0aca04f4458900c817f01fc33a92bf0ad617cc3a886291726373431181172282098c050902f1096296200ac4a509522bbc3c0923902ee01fc2d788af017e0e9c51483ab04b603740ae8841042201a408080f3007e025c0ed86d5002a44945408f4f0d920fb20aec3d314d903761d38259010a1e049e2923925864f0c06e810100fa31b46e840dd9dc215ac4208fd50892131c26080f100461784625885502763a4c4588196817f1e049e29239258613fc18180bf0a82150c2a2855b1e9e49fc42a88591d261f8c0ae85190ea220e42898517042233d4485900f019e037403481010b9a0fac83f40dd81ba09120aec5431e9e1b242b5855b0a8a15043c093c524724b0c27f81d9068e084408b812d0a2a242c67a813d02ba01a412241d98f024f1491c92c309fe0cbc0ec83ff0b8233d463c824507d201a46e185830b9b04f4807816111620ddc0688b1c87ff4b0c974858d2282096412280690202025c89283ed8b06176426185af0b9a395462e83ed16590916420890b201e033c033802307a622a205fc3030f024f1491c85d5258613fc1ff8751270620e410888cf121602fc2e082450192149414a83a3114502fe09e8565201a033c9619383119e1e0491c82110d7a031407d80bf1fea0fac011858d0b2244944a98765083e194c36485cd87a61732467cf0d0d7a031407d80bf1dc203cc22446bd852a0a7412d86bc87ff1e0491c85af07fe23241a38117119e0844034890b11a3159409e8f5b2255233e420890b0b5e159409e912b201a41bc42d80cf0162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454c488ce9f0a55243e2b68ec122a2470c9ea4907a2a244c414e4905a5d20c8a481d32314a923fe25289e091f3266403f8af891ef35746d385091b6123d637d8dfe8ef328a43bc83a691cb020c8e8418b8316238e7408ed900460eac1858952919f0c8c4cb441b883639ba458cb270a2314445e443b397760eca045c4ff283215b40118be1011604a482947e1868e043c19f416f82de3122065c7e122ea032c19f48af879a292a093c56d09fe049a451c8a307aa295a451c3d7114520d641a8a2b106a0f4c583437787c6112c3ff82fb0fc21e4c2b8436f86fa265a00ac37706de2574480801512ad22a60208a2291472f245e882451601224e73e92be91171e0476c83ac90f31e0406e485d949601fc4b847d18fa226ca425ca171226241241ac3c7079a288240dc81b1f3920762528a9890373d1c4e447ef8aca275a3e8ce6513450f2e1e883cb12cd1f3e38183cf134d1e361ea89de8e070f1c1ea89b48dd32d1c1e38b288db325bc1ec89e28d7b16bc7dd43f180960fc235cc6bb14ce0e52356c9e707b2298a337c8e507a6238a335c3d912c9062e0c38019031517862fa830c8b9b0f544d1458393ca25c41eb89a48a3b222c15790348a2f25bc4f183d71345144e4c2896107ae25d2288c3d71491137e07480f302020a5414e83eb1d061ae425c858d23d9137601e8e9e894f15c43ab8133094e01fc4f089971c4a23c2254ca9900fe2602253c9d7178e41e457b40dd803a0044004801901b911ce1e98b26817f16bc2f080bf12b111c61cc890121aa432a201cf530e720e8c6d9411f8732047c1f6cf271201047e1cc88590fc614442b2811e85cb4514768914285bb06ac020415d80fe01042ec856d09fe1f04093c1490baa1d9c2878ece808305743da8245008212940ae82e525860b743da824500fe11c4093817b24020fb414e80c501e63b641298669226d0fb60bd920125861ab438e913725c6094a0bdd2c303a6074441c8f3520da05ec1b14127a58633cc2018127053a03cc129866907d9049e38e81272361100e67992c303a6074420181a3094e39dc23089528807074c679841908060eca238d37b019e0f647c0889288071acc1448402883303241438403a2824ba21f6d2c30e4e1c5438e866327ce18344a98e8104b63ec216ec15d0f6a091416e804182ee010436583d315b50b76252815d05ca091416e896b07da485c22584190806452423943ed92d6045c17292c30f6a01fc67983ed0832100c27484730e4646c4254917f08e215947c08fa120dd12a63b481a30ad6105c220851d009645148fd447396fe0a72201c96b0e1e1fec14e835f018a100a20cd2c30e4e1c5438e89f727ce0a74943835e87db3b04024812f1d3e0c1c2c78bdc85bb1764252815d05ca4b0c3da824502ee01fc2d782dd07da48ac83a91e7089645243aa829d0c4a02c407d867b0e5a1064375444b861248221f6d2c30b5e0c8c6798473089644ac7c08855019e3a4c9bd84a907da1b648d89194895316bc89588570fd205dc387829d0162064a239ccf324821c9c38a871d27ce361414e825b018a038c33d866700264f5c25e85290ab649fc42a8e9307d90b760ae84a5048a0b748d4883924110b7676082e524821ed40bb807f0a5233cc97485430a8a156c2b5858d22820d9c93f825b1d0e373c42a8e9305ba0e148ca83ed0d9611c65f683d9121d0fb61f6844b87b2249a1f6c3d90b962bb21c2c719238246ac3fd42dd8c5231920aec4a5048a01fc57787812586057416e838512d63a7c024803d001e010c861825304920a5414e876724ca07ac7ec880724790e1603f84a5048a2bbc0ae82dd0baa0e1483a83ed089645bc83b8dc50126430c12480632409112e8f3907524564b0c3c084ff0ece499475a86e50cf6201c14e91f723ca021c2e08dc287db479c83a922b25861e040bb81d1235220e48ee83a707561b9412c81852466112a1c2c07f094a0914577815d05ba0fb4191914b0f021d9c75a8cf308e2094c0748101010e0fac1c2932901b911c693292c30c8211c42fb86230cf60a72238cfe117d219ba1f6c07f094a0914577815d02ee0fb4225d14b0d96160a13fd2c30a861d943b0827f11b616444a943ed83a2074c3c081770ece3ad4679838508c20d8c18380dd07da1b2c44843ed8c0a39721c2c545029a236c06e4375a28214aa0aec4a515de4b0c3c0824500fe0b8c1c2815d1d3e0124005800f00860fb414a829d1e9e096c2a18df71eee021495c415d894a1e0491c824500fe03541ba844b02ba0844485444b82ee1b2c0ae821114bd057678e884102b90dd62c18781247205dc3658f8106ea08441e98a5a86eb3b041ba91730a510e16252824515de0b8c961878102ee16bc2ec926524b60c1c18483ed070a48ac83a91e723524524372829d016203ec33d8419a24a16343f7916924fd0fb674f930d0092010c14e86911c4e112c0bb85af0d9644ac7c0885b019e2bec4388470870b129403f824515de499492d83070d920b8c96185af01aa1064239832307da241c4908385123d11ce03f8ec10a52151463f864d258a112e5f6890a88334b0c0bb86cb1f020dd41f682ad1bfe0ffe52f8afb0cae2b8a1f6c56b1726233a1bac6c90b5e3b04294856b055a297c57d837515c50ece9618299053a096412d81d10c1a39dc2304391872204ac881856d05f6) (ReplayFast.packedGroup 6 0x1eec1ca804114ae100c4808115023233a4793873f10ae33cc3f48f23031a4c94058816088070f8c00a81a50f7601044808e6d08e10f5600a87bb13c10f260a983c90797306c1ca43c9872a00543dd83990f6a0f245e883d914a904fe1cc813e87930b8c1f180150f760e540d587b507320104088890113e6295c793837d219637c442a85390a390ece3df8014872b054c16ec1a50db108263e787031339054e3da801480db1e6419f401585ba005403687b11835047e0d288b080db01b400a81a5023e054c0aec3cf1459054e00a806d07b2047e0d287b10f4101b6036801507c61ec40d282dd00fe054c08f8b0107b2284a0a9c015034a1ec410483d907aa288a09dcb0114260f5c56c411f85f61d3c5e787fe80db0c4c16e8399035601b408f87cb145901b600a877b05ba01fc0d584ff07320c4c17183e3023e240445088a502323c9c42c87e327be288c67e815313e60df48d286bd027601b451e85230ad60bcc3cc891514ce30ec12d8f6c82a733f43bd83950f320ecc0ae80e301e6054c2a98eb4872b33f43bd85c3072a399a08fc3d9023d0e5672f82e50a8a11820a7c79927a9047e08f81ab002a0b7418987b1029e2d4208fc3e305c6005416e807f03561ec408f83990b5e229c1ca8cfd12be2e845e68a570aca04648958f81263e134c837885b055a0b1455080b110e205843834395873208262ed8a56823f1dec2e185af0626032435d92d9072a4c9c48a829d0e8a3c3408f83b323863b0410484990ab611342ef885510762f345c684b31769047e2ed811e85bb0b740d2837587b225ba179c5c30ef60b920a6d143228a05341b142dda6fa005213fc4a51f51090e1e589a7079225ca0cac5ad13661dc447887ef110a15c44b7813d225646d442c93071302276c39f87e30d26206c7b5418b8b824f5200ac1a5002905e6167870882c31a441d9413f96060f6450a40d59d42131c27293e6802b005403dc1af0f81005603d87b7048600541ba8195031500563db8243002a129441a401580f61edc12181ab022a00543db813e802b09fc3db83e305c606ac16e8f2710b621c403f886d21aa1e049e28879258609145278a23002a073c8968bdb0492195432382f3147e1a4c2698179055e1c2a00acf2710b21f8c2b2807f07c60b8c0d589f3002a3e4c0b0811700d203545f642dd92ae25741228900832b0b8c0d583e3276214cc8428cc51e663cc417d8daf24ca06540e783bd030a15540f593211fb2182400782dd02610dd61f193b105c6129403f8533198a3ccc7988daf24ca06542c481cf077a15540f58fd905bb137c8fb84e518d9090e03d81ab022a25bc44c8375032a0f344d9419585c60f8c2998cc505f636bc43c941f12a2073c2aa8e77264203a4078804b088647da0bdc96d079a26c203dc1af035601ec08ac3e311be235c4528041113501ee3e0807b022a05ec252818b968a0f34524417b952e045608a819515ed05769d889150cf60eca08ac37905c60f8c0d5876702ba275c2538bc712ae29242dd81190fe60ab40688df117560df454c8115031505761bc82e307c606ac81e876702f601fc0ae818b022a49ea0aec1ab02ba257454f931f14a9057617183e303560574527890118e627ca0bdc2e307c606ac1bc903d0ece129c47889db02f641d48f386e5022a3c044c0925b08960df441c91490fda37ca0bdc9db11e2062c6398980822b1d5c06e93b11d6a05ec40391f7010e44b426e8114831733cc1bc903d2762062c26e8e9f122a07447b2867d04a607ac311912e831733cc191841903a20ecc144938e80f71f0403d82430316235a121c0210c120c3491583e9001e0de40d58e9f010a14ac253407b80f620d40c5c4a50fa101ee0d5807b0486062c57b4243835604fc39f8375048633a413fcb2f07a62952121c3e3123d01ee03d813f88e6292203dc13f0f8201ec0cac1ab0317265c088c3e315fe0104509407b87c60b8c1bc81ab022201ec253411192d613741218e9e80f70de40d583e30646074c13f87ab0832074427f85d505c60b7414c837500f62b9c1148063032a3f6420e81070ab213042ad82f710b21f8c2018ef311522cba03dc5af05c607440e982dd05321eac06e92c30baa0f8c0c5825100d201ec8968ed911c60eac32581110ab2156c2ef88590fc6100c08c8ef311a2288a201c1ab07c6240402086d086eb25bc1e989a285bb4b0c14490ff1afa45041d38dc30e71062e0e981d125864dcc3208e8b03163a0c27280d9020d04fe0d587c1027e0b7452e8375094d0b760d587c1094e265c16e837587c60b8c0d5837924720dd426e8915207621021bac37924720f8c17180d51dba21041088913020203a4079803f1d824ba414c81e30a52163412d85f10a82150c25c86e50f550b761f18a6105ba279a09fc37507c60b8c0d584a706f2275c2018e9f122a03140248295063a0e8c7288739027e474a201c3e30356255c53581191af50dd61f182e303564b0c1bc84a70cde0dd474f800b018a012414a831d1ca237dc2fa91d30f561704201437586463b0414483748cdf0f8c17181ab06f248e433784a71226245419180d5120a3b042d385290ab6177c42c87e312423bcc491911d08e1248e1be8a6c9243441c4c0884106fa3d02337c3e30cde247e480804112b9245674f80c5151d244e17181ab01920a7476084a70b82)) (q (ReplayFast.packedGroup 6 0x4ec43c4870f0e3a13a4125825303d6021c0798ed921e64d7c0ad81630d8a068c31588ce832700540c98fdb035605ec03982eb07121ed43c4844b0a2a0f2c71193c70806156c93f88570fd23c8c50c8ba11e1e14741ec8a0a8a3b0c947168a3e88073f6c1ad858f08050f2e1d39141060e0f2a28acfdb09e6170494c8491260601142cf8910889700547ed905b0012002c0b183a722820f2a1b7c15919c5064e0d58073071205ec175920127621ed42d68789002a0dbc588902f0792391c05880f309d2028484b825304c638ac334866d23ce0ec47ab8fb9064614a42ad927f10ae1fa450c8192876313fc2e080c725090dbe90093b10b5a1e2434887230e1e1c749f3824b04a607ac0438ed902b64d7c36285150ab649fc42b8f2314324c945d0415ba76213fc2e086ab0d3e4e6474083b080e70f8c0d5844b02f60bbc00a898111e20dbc03981dd22be01149e340738356112c0bd898111e20dbc1778073029b50dc6f8407382f60bbc22581ab130223c41b793810aca49fc42c87e30b5a1e2400a871d0d060534362862b1b4a01cc6cc822104364caa039c15b00e63f2c4b2444b82f60bbc00a844b1fb6398c97281dd22be3d842ad804524fe4a6442b8a1917da2a42225c1ab02f60bbc9d887b50b5a1e2400a814d0a3a40bc72380b122e24ddc9fe8f5701e6028401180470896148c2ad856b093649fc3238857191e1fa450c83230327064c0bb8a0a8a47149429485910c4a44da225cbed08961a64548451d8f121a445cb871d08962e6c6178edc8a2b18b431592b90b1e1374294444b8b5a2a849928887280a242a0a6d3b10f1217040a6902f1c8e051406393bd1cee4fd42258ef723d60e94259c3a3212e135a225ce2b1d3d05362e093b109fe16b43c486910d3e1c3c274814d0a7e15142ad91eb09364fd493f83072732215c0f78f231f661e44879876d1435053622585c1276245249cc8769029905ee0d2817b0f1217640c884a5152d064600a819088e309342234419866223221e8c5671c8d065674c8ca683233e9c3e0417b802a06444c883e3032a0ba40c881ab0f1210647d483d10ab605ec93f43d186f240f400a876708e2170436183c91fb6459c1e8909c88e30d6c0a6861f079110660ca82e9032206ac3c480150bb20ef42a2855b0ad647ac93f830710ae3c8c2089265070a1b0c20c8fdb107211c428a91411c464f1c4cb84b313b5106600a83c8870b0c1c23093b105d200542e0838507923f6c1e5c83908e10e1691e867d0a461afc0d192130bee3f3a0cac191035617641c28195132d0e169d88191035600541e5855b0ad647ac24d927f060e2164419841124ca46e47958419058e0e1220cc789002a147420c86c28a3b005484e8d9d1c8d10662e087890cfa1afc29185f712d645fc08589811386276c4788431139d0f2e0d5841107ca499400a878927620f2a0c8c1ab002a064426f88570fd22a9c20c851c8a4719f471743b186124fd41d88551143514767168a0489bf3c9c48c44198232246205fcf27017d06460c882e907121e2425281ab002a17641de855b23d649fc18388571e46286420c8fdb107211c42e0851522821b0c71193c715ca2e74259c6951cea4a42238d15318e110661c48789077a1514230856b05d200543e0837924ca0f24361923d0cfa170412786bf09ba475a1dec38927620ba400a83bd0f820de493283c91fb60d6c201c085107214a46108e9e87ab1b9c34743d1a6062e1a1d9c6291d210d6e7ed933483230f8c00a81ab032229641e8835b0ad619d455d8e1e86b71e2425293b1002a06ac0c88a5907a2236c73183bd08220de41f2835b158238843498a03154a447448b435ba4ca4ec427f80150b82224c4be8f2b074e0eb4183835b251240a41d943d1a3222a9a0c8c3e303561e2425285ad002a10441bc926507ca0f442ad849b24fe3cac42b9141075a1fa40ba8193032202c408b90f3213a475c0ef43d1894a49941f293b1002a0f2e73183bd0793299472343bd8d86170446d8ed521ee452495c91452286183474081850d060ec21d9c7670baa50e20bdc8571e4605ec9a489b285c70b8c5024041894a261c0208962872b19ac4cd43858b5a26044e189db0d2a334a1bbc5650ac623a2171c17707b22aac365891a82c304a4934415387b2264a065c37d1ba901061e88992802b010400a87bb07662f1c00a83b300821ed406581a502a62924088c3d11689032e0888161002a1ed41ca804107660f8c0d593b11e663cc440a825912aa16cc4ab811b02a61dbc065923b077a07ac39f878b0d224ad406280f301c62f6c9bd866911c5032e08882fb145200541f188151e623ccc3dd81ab0f6a112c1c288cd09d2032a0b0c041076600543da811e82a70ecc5e44041834a010400a87bb11fe044400a87b500821eec1ea807f102a240a020c0150f76010425281531f5101062d68111076600541f187b5008206ac17d88151e663cc451485710b66396442b865d10460e142748376808300543da81ab02c200543dd83e30082044418983b31146288a0b0c5cd002a1eec1f189e30082295a088c15302220f2a08acc1b13ad044608a81ab002a1eec0b08399022105864cb8115802a1eec08a84a502a606947d44115822a00543dd81a514aa00543da83d9002a1eec5e841158b5a06941f182e3002a1ed40d583c90766) (ReplayFast.packedGroup 6 0x170c1e68119169a3e0416582b9058a22046e94191a6fe3ba20c7c57920f904fe04387b105b9032e0d28087002a1ec402080ca811b06940468375010e02349be411991f60f64498408d810e1ec40208015011a032e0658ab4811b021c3dd81ab00fe170c020801507ca04640c7874f042a1f84093813f011a40ba0c7c5c327b6049c74b808d205e03ec07980c1275a099433a868917da068a046c5c309fe1e5c77f808c824f170c27f90f31c8e289406087990f2e11f45dc938c8233170c05f88570fd204649ed812726ee04fc6ec8e46827f3a5c0508eff03124d945889362824f40bc8798799237e480a08cc5c309fe08548fc81c7022e0464058902f08c643ca08cc5af0a6a063a065c8bd15a5023665293aa810f0104252819280830f8c0439265002a01043d88ad10f023e9c3da81a50bb2023417480cb03560ef42a2855b0ad647ac24d83850d860f247ed822907962b2c81084b3020e169c26085df10ae216c3f4887113c204644928a1515fa3e0455185b6823329546b9895c8197021c3d8804105d5023604387b100820bac1f28041010e1ec400a8fa70f6a049c54f9265034a023474c92e51ec20f2c7958840811b1ec400a8ad101960ddc57f4087802a04643dd877b02a60e2404382fb1e6231f486492ff1ea2229c7be8e67128615c439f82e2810f054c1c4811905d2069400a8087027e023450283d915a504fe0d282d2825b040407483eb225902367ed877b0b8635ac99691eb0a5612cc3cc93032139021e0a9838902320ba40d5877b0f76069400a83db240204b456385c3114e0bcc043813f011a0c7425982e4811b092499f8cfd24024b0c3bd91f7075e09740c88f7f07562f6476c808d09ca28e20c8d0970ef60c1c1ae83a30046201c9b18a85052104fe12481eb04a633f42e192c30ef60e9c1d6830706ba168409f879f228615ac91e413f8f3247dc1d7880707a9021e2e192c30ef6021c049810101e6137476c832307560eb43cc84b3212e3f4c7fa412d82a604640d2813f025a01fc1ca412d87120ba490081ab25861eec00a812d114e425c1ac824904a607ac0c843598ef6021c0798ed906b104fe0a9838902320ba40d581a5027e092412981eb03220b4e03f86d8832306ac3bd87bb002a170c096909705a60d0c25991ea82a7046400a815303220e0c0d58daf1e623ccc864819521261d343d181e08323054c08c801522da05ee8af8e671e1645020a9c11902a60e0c17d833d067e045c39f874f0cbe15c20a9c3e30356054c03f85710266265c191873f2212197a0a9c1ab034a00540c882f302f6054c4b1417b82f62962179caab07b227e20c8c1190b8613fc0d5877b0f76069400a83e5025a425c169867505e604fc0c88b9b13010bce33a86ad07fe316c1088d9914363c246834191825a04fc0c842d387ca170c3bd80150ad60bcc3cc902f162203ec9d694108323170c33a819117361e6481780fb10fa068e71f8a9c832319d42d7831d228a0c8c9d483070ab604bc2ef804310ae46043f48e2d1d0904fe3bd80f309ba40bc3cc8322825b170c1d390f31c8e0c1c3cc8ee52719046600a81a302323cc40968943277a229a096c1a302320ba41c485d9025a064208cc04113c201040d581a5027e2574793811910ae1fa47168a548347068c1778aee83470f8c5778041002a068c864812d042a0baa096c2fb25fe432463e8f31002a0104568833d067e045c39f865f0ae21f74096875105a5068e0208015153e068c9728f6117d9068e0208aef03562a7c00a89e115a204fc0d1837d12b9032e4cc88f31306032c4ee437786ee27d49a0890c86ef070c6ca8da106fa0b544ad42eb80fe2782171d33d0679064e02089e082f70e6448c931f140905862b681608083064c0d282eb0f6a01042b8807f02f60bac3c48041002a3e9c0d582e285d7010403f8fa9035601042b8855d00fe16b400a85d908220bac1c182fb1b5e3dfc72c88570cba17243c98e9906ee1cfc7cc87a712de12a44788629022e11c47ce88d086ef00541c18f331e6201042b8855d0b5a396442b865d0b9236ec17d87931e460bbc3c4807f0cbe142c08b88cd0bea300c6278107218213dc78789ca85d71e24171c5d9094d064e020807f002a26420bdc9db1e3626ca039c741132d010600a817b00e6064c3da81a500823cc496182eb05c5010600a878900810b8e0c9801500e60e0c0bd81a503561ed47998f3105f61f747958dbb1efe21cc4c88789002a091426f8a0713fe161c5004193834a064a10ac195209e47aa0d1cdf1029a368438e82151c3d064e0bd80730346064c00a8f3125860b8c175d3bd10310b8e86482fb18fa3cc41c18789002a36bc27f8195067e0cf43a8812d05de1f74169c2d30f0a38ac3628e1c85a74bac50d8683205d068e03983830f1200542528daf07220bec86492c30346329c0ca83e91031068e3c48245067e0cf439f81171ffa215c1f6407382f61ed403981a3002a06ac171899083470054169899080e706943c48073094a05ec0c9c7b51f5101ce0d2807282b7029c84b8e2b0b4901ce0bd87b50f120054039819302b63f6c0d590fb06ee49fc42b8f23089614544f1876f0b5a1e4434c89c882b701cc1c4817b05d606ac900819327621ed43c4801502b62c4481783c91c8e13a405090971c56098c1d891e71eae0c8c1ca415ba402))) (q (q (ReplayFast.packedGroup 6 0x3a6c29340178ece15b42ea84ff17c2021c2108ed3029221d43d685c306861ec47b7807724ca022c3728e83071a005c33e890f05e2239a03bc4ff0ada2f840438421002217543b3814328321eb43ba85c303124d8c9038fe900ee11742bb84ff0ada2f840438421002217543ba8767028606249b187ad240e170c7f4807708ba1d149ea880f0f3d01de2ea877526c61d9c2b684ff17c2021c2108ed3029221d40a185c306861ebc3d8800f1ede180c2298eb9061e39cc1b2838d26b601dca0a80ca81531eb43d88b8281171d9c0a48ec90b8617542b684ff01520d9c67a850f03d2022a0b5d013166d01de7b785c3071a243c03b816d052d04a6002889880ef05a43cc8526802f3dbc2e1838d121e0e2c04381490ada1dec67e816f002e0a5c21f86b9075a04a435b86a5159e165c84a860d037604644288091272d005e67e877b010e170c0de8017011a397c98e401782de3dbc2e1838d121e0e2c043856d002e0fa40fa93d50a4a05ac03b8c8f10a2225c456416f99fa1dec1c580870b860b9c0b781bd050a096c3cf874b0c1a131ca0c83a109ce1f1a0b7c77b029215b41d68597025242540b7418f9f2a2a0a0b7d2c319fa021c72f85c31ede0e34487816d81f20a6a094c355074d04664558005112902360de90ce810f06ac0468087082e17f42ff85fb0c02199c5ab408d89fe15b40a48119010f0524043838d08c1021e0d58f6f0b86243c0a486010bfe04a42b684ff07ba1da42fd800f010e149c7fa81ad01f21e543cc808d0a9a192c20f8651020a053c7e98023015205b41789207053505b62e184ff05ce286c8bc8821131626344c484c9056d02360d6814917c215643e385931ee5021e0918f6f0b86243c09485fb0be2003c27f808705ce1c940b6840b17de4f543ca808d10020a0c34e8c52811b4bac738408782463dbc2e1890f0ed217c400781490ada13fc0c78193011a06b40648bfd0ab205bc325852120e6021a046c00f0be2064c7b785c3121e1da430085ff029215b427f840b27aa1e545fe808d0ab20a6c20f90448327170c3cc86bb08164f520c7c2f1025105be80e879e82db1da430085ff0e361ca40a2802303de48d20a7c0c108aa3f4a094c769029215b427f81291aee053c1b387690c9e07ac72b8a8914b1053e0a4856d09fe0e2c0a7864f06a616542cb83ab1671053e1c6838b025235dc2b685c302de05b40a7818f18c627a40b5843d0a49063e0948d7707160e340b78ab302d9053e6bb85c3031e296465283bf029d063e2e18c6313d24e5c357867482db17542e88b1114b21f1c0b6832c82df0e341c581291aee063c0b7902f17dd05be094838d09fe15b40a48fd721ca1da42ac841f02de1e540c7800f02520e2c1c684ff0ada052487287690ab2107c3258d7707ba18042ff85fb0b861e247299415004602a409182650a4a391c241882114b24fec396898b03fa2634266898e831f04a41c684ff0ada05247eb90e50ed2156420f879902df35dc2f885c309fe149c9ea812302d63c544288a5902de12347a891ee82df18042ff8fb3205d04a63b486010bfe17f42f881490ada3dbc2e184ff025205bc733852727aa1e7c091920d0b2a50347eb864f083e3c541b29395071a486414e416f825200542fe800f1ede063c0c9838d0736068c1a9829d071a299c05081490bf605bc05481c283470e340d141c38c0217fc01180e30a9a05b403341a38bf630340b741938ed205241b1818f0b2a04a42ff85fb0be2003c7b7819303d605bc06e847483271da490e418f801e13fc2b681490ed2156420f81290c0217fc2fd818f053a0a5c0508023015238a20c7c4ff0ada052432790e51ede170c487838d011e09420b0c1611c0e38343788e0e82c3058437d86f51c2105861708e0882bb315c37c86ff1c9904fe37b87011c9504a635d86b1002a003c0a4856d0b8613fc094828b0f324f5408c924e82531e6435d86b1002a05242b685c309fe149c9ea83f102332ff47eb408d8ada13fc0a483dd1b7a1da430085ff1fae15642d28ff5083e02ac1b0400f8ada170c09485270232003c3cc8906801f003c0a484ff0ada02343b485590c96170c0b0913122a204a41c58527023200240d682e70f32021e2fd829b04ce49943e3400f827e13fc2b681490012003400784e30b8644c48a88129080e149c3a28119010e183472f890705361a240ae80ef097505762e1856d029205841c592d5000e13fc2108be102ba06b43e3415d8ada170c0948527023200343a2800f1cbe0b9c483413f823204a429387450b86003c006856d027e397c0828906827f13fc2b681490b8644c48a8811925aa138c1ee813f0e5643e209fc1ad09f5021e043860d1cbe1a3414d41198252101c2e192d509fe05242b68161071a02343398527071645448988ee309c63dbc3cc81ad01962fbc817827d0e5604647ca897714fe29ec53c80b3099e34ca08cc13f000a2b8400281c319d636a408c842d16a504fe4cb81c319d636a408c842d1379046668c8dad08d236a2065c79909fe502428782f117d502362e1814902c20e341c585d50ba204a429385c30ada4544898808d17de20045f98ca4811b1e642ea85d10b86306448340878bf60f7422e404187c6021c046813f01960694020807f03561eec17487b1002a04641ec815c82330464517884b14a6095c0c7943a8233) (ReplayFast.packedGroup 6 0x36e41c08f3917d90f767008611113a11946ff84230cee37f21e8c3e3017e1e6400a8633180601841f293c7189e339c6918d1319c205ee0ac821d0356242a05fc3e5002a3a6405f862f03c201246b4800914e601842b88163079502fe1f283d10f7a1eec3d8817b07ba0f8454c8041002a02c41f18e990356069407d8513024601fc05f878f10ae045c3f4818c87c300541e88c2907c603cc5f643dd802a0f4461487bd02f60f8c7be80f317da12a21e8c87b02f6005474c806107ca0f443bd8f7d13da0f56037857087a300541f28721015105ee00a915f1b3a05ec68883e5015105ee00a817a879731dc63d8d3104da359c2848dde8487090c4d9406f98f634c413d8d811c66142472140299c6e36a413c8dfc804b00540308e47205e028401d8f07019a009402380e301f600a41e5801500c236a46a08ceb1aba01bc6d343cb9b360ab46a24029879600a20e5cc2d039500a600a80611a1236046ab8e371c0238cc1f1821300a610a4310814d0396307401443cb802a018413c8d4d1ade37ec67d8dfd00df0f8c03781590299023634482b2803b007404643c9803a238a1dfc01d27290ef600e86a080eb007403a43b7803a40a205cc01d01710ec600e8580875f00746e143a1803a3562085c01d02150e7e00e84da873700742dc4395803a3eca1c8c01d25dd0e3600e9398871700747de4389803a4a221c2c01d12a10e0e00e908e86fb00747ff4377803a15fa1bac01d271d0dc600e894286cf007440f4361803a20621aec01d1ed10d6600e928a86ab00741d74351803a41121a1c01d1ced0cb600e90368637007476c4315803a4232186c01d20fd0bce00e8fbe80f3007403c42eb803a3e12172c01d1eed0b8e00e8f5885c300746c642dd803a3a0215bc01d11050ace00e860c80470074011414180820f5c4d0814115ad0a6e2fc92a685332f0c32b8b88852f007444542919b562eb46ff428b93b6195c4e14285803a3f0a13ec07f178509ce3fd872c84e300541e8806084c71b1c0434257802a1b143dd86c0842b00742a8854b00ba3b64744802282db358c0b681c283e30de43e041ef99123f1c61b406b80d62bda0f4c5c1229214aa0b6c325063e05b20e1cd651a1d068e1468e9883270054165806082e32cb434b8695162d054e538815313e105be00a8c5e82db349c6f5403d807a4bca0b4c767037606fc0a88368801b0034094c1291189007e0de81b923fe43cc030401b852e391c030400d802a01840b681bd037e181c0dc85f902d200340b781711b3e09cc75590ac801b00740de81bf074e182c303801f001a006c0dd85f903260f846c688b706960d420b4c1bd0372005403090f31c8e17e4303816d0d8a1234459860b229205a20b6c7bb02da06f40df83a7117e1ec446186070c021b8c0d186cd1bcd068e0de81bf074e22fc46186070376180437186cd0566372a0c9c1bd037e06ec6e0416d9166005403081bd037206fc0b6816f02e2367c13990ad07c21e6418e4171873e05be45981bd037206fc6eb8d8f062a0f846ed416d802a01840de81b91c8e482c0de801500c206e48798e47091a22cc3cc816986364bb40c591bc828717c48a6413fa1be16842c88fdb16cd048e2c79128819700740de90bc80d701fc4cb4021800a265a00ec12311be226c065802111ae00742374021835e032a00ec0cb002a226c09188df027e18143048021003a01041cc88bb114a09140bb83d7116a0c3447086cb112231642c8806a8247050c09188d68287226c065804107321ec445d88a507ae238209fc13f000a226a09fc8c7028604fc3db8c54828704fc3df88c68197032c44d413f9136001446b807f118d048e09187b918a9048e44d87b101970014463406b84c601aa054d09d05320182045c7990ead021e14d917900c101de2298eb9092101860308991000a2ae460d87b7159901864c88005157201041cc806115622a9c5028077123200140d58ab880ef0dc488e40619322001455c806100ee2b341cc8a05010e1ec43b94087800a2ae41228ad080ef01844c8800500ee26440028ab107ae42fa03bcab903522812030c991000a2ae40208acd035e2ae200bc2c7027e0572007c00f0ece0524968400f8ece175400b926d029246dca0c80870f5a1dd400785c309fe40f45d18767002e05248db87ad0eea40f40438f6f0b861754372846d0285005e2b694190f5e02a43d687750f62003c7b785c309fe2f842ea8149002e10749698061011612ac25785a50286032c08980768197175427f87750b8616947b7812326fe418c0558e9b241a4f542fa80cb1e29050e3d88f6f0ece17540a4856d09fe07c2065c5c3092e10040c98d77019600140a188d909aa26ac1db8968828709c44c840cb957209c406584d516660f3451840cb966a0f34519408b802e506427f856d17c2003c043841d01161dd42e185d50196048c01184bd20c611642d280ab02864f549f085c32832021c00b84ff0ada2f84007841d0116032c091802320c617543ba84590b4a02ac3cf81438e961d143cc845b0c19032e00b856d001e022c2e193111fe9022e00784ff0ada2f8420e92d30eea021c2e19419096a12c47249199014a149c85a8ff50e8a1e6496c860d04be1a3a030c6451d7a220a00bc0871ede13fc2b68be10ece17540a48143084221d403080171f0622e40b8816900ef)) (q (ReplayFast.packedGroup 6 0x3b040cf80a90716032417380a905c60054344825b207a0d9c5b6803513710d9e0028b8085c700543e2417f82fe0b8c005830506ce0b9c35f83270192167c2298ec101520e2e9e2906086cf05fc171800b060a13cc22d8684860b18bc0f0841085c713cc0bf81b901ae0e540698023009a0c9c24a86af0e1e1b942298703034e06943e284b50f5505fe06980d709e606e40cd817f00460134142417f8372066c17684f305c61cb4331862902fe034c06b800b03ca1c320bfc0d701a6066c0e781d50372008c0bf85d70a0a056c17680e301510b8e0cd82ed01b6034c06b84f303720f3c1b381cf03ae075426d802301521b6407083690dd60acc17282e30f5a0c14368873c86d3198c913436789e6066c17680d301ae06e4343801503a203241be87210cc61934324838b033e09441cb836906ce149a390c19b0d0e074c0e881b909e6034c06b870d81920f24293468789e61624342c0e309290f3e06980d70d0e1a1438441eb959200141cc8b35079e2dba0cdc19b0a86104435784f303d6147438181a7034a1f142bac70f0f5507ae38e819f0d5e034c06b81b903aa008c208816305da066c36c817f0a7a18bc2eb85750ade024c87d8251101e06943e293af05c607ac3714575833606e435780d301ae0754011817f0822058c0d381a50aea1f1417593af1fee1b8e3278b808da30cec41c8fea833703a40cd464f800a10861cc8b6c8337035c38e81b90da2034c37184110d3e3ca406d84f305da175c21087090b3216840d3819a884306e436880d30dc6104434f8f2901b60bb42eb858b0b2216fc0cdc19f033606941d6870d00460754210864f04a243a41cb44218d5e0e3421085590ec21f12386c4110c5e06e42eb800b03ca1b64128864f03f22bc41c647098bae4fb4372c1b900460e5437246e389e6175c87d866d1a024ffc24484790a8e4452368c6af0c5e06e436881a71a02105c17181a50f891b4627987030b3e0bb420881b90dc61c3427186631ada1b441be80c101a6041a371c4f30e06067c2cf82ed0372175c37185550aae0df406080d3020e39e46e787090e231c3c3294709882218bc2d1859f0b1e1a7c0dc835d04c11b8e208862f0b3e06e437186d10e1e35b2371c4f30e06168c2cd82ed0bae193c37180d303391c0e2cf858f008a1b9602684928dc7167c2c781b903ca008c36c82510dc63a9c8c546e383720bac20c8fea8db30cd41948fea8da30e34210873687c3185421585848657448c794426993b609a41ee8041165a0f4c13483dd0656293a134d2db07c106de13481b68d9b09a4964426384d2098a365c2691db51b1e1348e4e853709a414d413f84d204fa362c2691b39056e134815a80c31e94030419584d20652361c269277112ce13484b2803b0074030435b84d20d6a360d33900c10f261e48060877f0efc03046bf8fe2018213bc26904ed076613481d881bb03740304015802a018235ec269172d1aee80d80608d7309a487b46b784d235e2359c2691e551ac61348ca0807709a401d46ad84d23d42355c269189d1a9e1348c028d4b09a47d646a184d22afa34ec2691da91a5e134932e8d2709a4388468f84d236d2346c2691ea919ee13494108cef2bcc030467384d229120b1c26902c519be134939c8cd709a4975466784d2404232fc26925c9195e13493768ca309a4643464ba4820182322c2692835187e13493fc8c2309a49ee460d84d22fe2305c269227d182613493028c0f09a450d460584d235aa2ffc269222d17e613493aa8bef09a47a145df84d2187a2edc2691b75172613492028b771e0c03045b984d23d822d6c26926a10c9e19380608b4f09a4824459584d230ca2c9c2691dd516261348fda8b0f09a45f3458184d24e922bfc2691ecd15e613490908aef09a42bc436786ce01822b3c269212d15466c380608a7309a4996453584d243ba299c269202914a613490d88a4f4c5c030452384d23e9a28ec26920b5145613492128a2709a4431450f84d24402285c269241513a6858806086a30d4403044e384d231a226fc26918511376134916689b709a481044c784d21b1a25ac26920ad12c6134915e895f09a470c44ab84d2339a253c2691f31126e1348e9488eb09a47ab446f84d221a2236c2691e0d118e134885288bb09a443e445b84d23a6222cc2691d2d115613487a2889709a4759443f84d238aa21ec6a700c10a4e1498060851f0a3c03041d183a201820f2c26903c90a1e1438060851b0a34030428985120182140c28100c1096e12d80608187030c03041cf839e01820efc26903bd078613481e083bb09a40ee42f184d20bc212fc26904bd0b9e173806088231acc030440784d21b0a201c2690d89033613480cc84cb09a4132429d853a01820e9c1d300c1076e0ed8060852b0a5403043ff84d21afa16fc2df00c10316062806084b3096403043f1953601821f6c6bb00c10fae0a88fd687d330948f6806087c30f745c140c9819201821eec1af17850f6e198832f07950f5600a80610a520f521e8cc75190a09ac62843819d4a028400d41b7994e0d6a0bdc01500c202c405f8f5d21e640bc64f879d1ea102fe00a806107c602fc673863322da1d3c7468c4f18060c4c3dd879907ca4f1c1e881b704f636040bd8d08836f005403093c71d320f6c6f68d6f1bf633ec1a5815907ba209441581b71026) (q (ReplayFast.packedGroup 6 0x9ae00688a111ba226412288d483e31a94093862b0f320f9400a83d1052a289414d84070d7206340f88e61071215fa0f8c3e5052a1a940938799002a101c24393f1144a0f44315818d013e1234299867f0d7e177c8c181f104d2479c2bf87ab0a8614949bf8333074d07c638081918dea380a0c6c6bf1d7219cc70d87971dd1053e1a383230b0d049e0f8812707c60d1a093c3e5052a010c0f881af002a0f4451286a501f603cc1f180e327e20e743f081270e1e1eec38e84bd25ba053c35e861f019a07d404f88511302207400a9141050a2a645488445099e2a1a0a7c3e5052a1a9409381f107c6010c3dd87b50356289c19f8015022e06bc05883d1144a123c060848d0d3e3cf42ad814f1e620644481927f10ae1fa40c685cd13c506462398c46829f0d9c0c8412783560f9414a804307c6289c0f887e1073a005407d93f101c603cc08b83d1144a1a940a7828b024e09aa145c6bf080e1e5c335414f802a1a941f282950d7e06ac02183e3144e07c43f0833f073a03ec9f880e301e6045c0d780b107a22894181826b0f2e182c1d7848d1e8e0e541de8f3d0ab6151432381ed029d09ae00a86a507ca0a5435f81af0162101c35c848d1e8e042c79e923d0ab64b740a7d1831d0a053c14c8a98829f41bc0a7828b153907c635781af03560f9414a86a5002a161c1358ee5277e07c2135c0150d4a0f9414a86af0b0e1afc135413b8276010457b46bf8f3a123c20341f187a20a54512847502663b94086812703e23ba2135c295271a0a5400a8571081e31ec7b1826b11ed1abe0d583e5052a0f8c189831d1dce0c8a352c3e500351a5e4a688fc8a532cbc1e985288d0f1eac7a785768d0b1414086880e86934d641a48b068c9f0cbc90643dd8bb20f72219c54b0a8e141421945458a82151403346499c7a34241118e208bc318bc02481e08b771ef4203425f8ace15dc77e825e8b5700844ca45278d06149a0efc1dd03be002c2f0459f8d2e17d4728458f82c600249a9458780422b843da899718360e64020813a8aeb16ac9d040bd8be602f2259c3a5096514a642e884486930d243c643e1805a0f820cac19506b5132e265875c848b1e24122449b8d4a00520b4c1690935104639d8410811b06f404645279e52005214ad0f305290e761ce800c89af06fc39a82b2896b0e742c344b193a209a214ed02f05390fde0d383f6878b0f143df89b90f66176460d44618e1e1c741c690410aaa11821e2c7b3078a405a257cc75190a09bc65a447b88b60c1424a44779f362d6221dc0a90a2a43ca219c0670045109e1978514878b069c1e283f688433b0436284b1092910461d28eba84f3314465a827919090dfe81388d306fe24f20e8c1d105390fde002896e87d7342467d827919d50f3e2e482888773029c29484ae87530e644bb4397884226e21c5c5670b4905ce29e8172811b19040464383800a0dec478437d873226e21b4c2e524e90d9e39d87868067109c019861508ce0ea2196c70f207a1f12185c4cf098a28ea17bc4cf098a250215bcd99056e086c6c942e3890a11da15bc2211b310a1675c862d0805096e0678d5e84b318bc1ff419ba4923bba0bfc56511e1058631786ca81a70694069415d829e273426589c0829f135426689be82471c2c8b282f681a700d40d387c6802f058400b86fd02b902f62fd8453065900d60dc84f3006a034c17384110d7604fc05e817f074102f601a84f301a60b9c0648107033e04fc35d81b9017a3bc41d040bd81a6104406482e7064e3b040548123006a13cc083819f034e18d409f80150bae0fdc03e843b086616ec0a78259028a162c3fd819b0e7e4d6c12d80bd07d60ee40028399166a24ec9418b6884b7005445c86e2833706e43e286d707220bfc371414f806a13cc06982e7027e1aec0dc83a08247034c35d81b9006a13cc173813f0822053c1d040d3806a13cc06986af0336048c08392991d9a162422d8f7d03d5048e069819b037213cc357814f006a04fc09185a30741048e06981230b121eb427986af006a066c09f825b08f60fbc0dc814f01e602c40cf87b90b8a1eec3848f7d002616cc7538cf90cda1c4c92184d7195e05d41dc800507322554a03893a824713cc06986af006a066c09f825b01e61714248812308a61e7c0cd81b90c120cdc1c1866306d22a5212dc5c508b6078409190f08337171435784f305da116c24a812323c21e7a069c0d301f2034c176845b0e4a4a620bfc4f30372004400c80c1028a0a1408385c103d5034e0d281a701a61f1209fc045007e041a069c03501a6030409f877d04be283a09fc0d302fe13cc0dc8035018e0694060837d0da63ca49d787b30f520e8415b85910b4204fc248845b0c9e49345c0417f818e030438781b90c5e1a7c1728035200e0e82069c03509e6041c2eb80d302fe066c94c845b03d7024c753419b8a261c3c3be417f8ace13fc2e084970d3e144c3c0860681a713cc01a8107007e02a418282291a8d00d6069817f0b1e16442df803508221a7c0b181a5075a066c0f584b50ae9066e0cd803582fe170401a80e301de4a64054845b1d4e136c204403582fe17042e285bf01a6035c0dc801505ce0c9c064804d0c6a3a9c0118035039e10240cf81331fd61f140dc86d70da60c2c83080a8806b034c06b81b9064e0134011817f01920b9c2e285bf0b1e) (ReplayFast.packedGroup 6 0x18a422181e105b219b43cf84ff0a0a13d492b87c881eb027402481b90a8e14f40f780f5095e028412680e701ee10cc223822b09bd07be04e85470a7a17840f7823b07e6111a0f7c09d0bc206e464281ef210e08ac28041ef8a8e14f41798446813b07bc29e8547088602740828c8483df027407f8c84813b07bc1238c75072606e404e82ea8727343400e4247803a0b1c123431f8d26194a0f7c01d058e07bc123c2471e910b6638f918e83df00740f7853d0a8e110c2238037058e06e460382d9095e421c0738a0e85b30cdc01b8c07058e18cc0dc81cf05260f6c76f817281eb151c29e8be301ea111a0f7c1ef01f609360dc85050a8e14f4221844109c607e2123c1f11c4507e603e835083df00747a4853d0a8e07e41ce41c583de071401b8c1683f300740fc83f31e9107160f78037038907e600e81f109fe33fc5ca81f9182600dc6608103192107e661a8c06838b2fd42848c0a815f16742cc850500fa03b40578022838700841c18c9c803b151c29e801d26e6093200ec1c3002a00720e1c53d0a8e111c314844323b60c7c28184ff0a9607942dc82471cf61d640e1401d8a7a151c22386290a0613fc3ac91db0a96007473d81c389fe33fc6e381c2803b14f42a38443088e476c1c984ff047e071400e871f190a33fc50f82d90db5007629e8547088e071422191db07260c7c2cd84ff0b1602a43cf801d197a396c2828503061e07e200ec5030c52007433092c687b71c5c330861a8727151c29e8393073b041422141f983f200821c9c5470a7a4dcc0818440863f151c29e831f002a1b142bc86290126111a18fd0df008a151c29e831f088e110c2f6866d0c5213fc28187590b36162c3cf92c6863f151c29e937305e703dc22042eb8546309a0b9c173196a32146e38cb90de6256215dc25718e90a966008bfb05522fc212bcc0704da321210cc4eb09da1f220fccc3d197a0c7c64c41f189de16642a3858b0a7a124424984430882138c14941c38ae224e400288ec82db008448e410f8a260052056c3251a25028e0b68d630386028c1368def062e37e2051c16d04ae34ba005c3e5015a0054051810f03e2101c2c386c722920a5421d8c770c5e07941f1800b080a05b48a0830e83e3005414a862f03ca1e743cc8404815b0aec34880a3021e02b40f880150d8e101c14a862f080619fc0d781a503560c4c1f182a50f6a1c8c0fc89d90082160a0fcc015052a133c23381f9009a102c22b82eb0fde275c02084c5261608644d642eb91de131447542bb815a07c400a8407035e069418980b3054b1ed40a041f99bf609b46ef41f18146043c056817b071e0a943dd801f052a18bc00a860d05e607c415d879906820e9c3ce81ab034a0bac0868189002207e40208b990166275a15dc7b10f7609a4087801505963622152c295002a0cbc8fc857120a2092e1ed8294815b02b4387824a84af05b468783171a55092e051810f07ca34e468f82a51a45086600a83a7228235f441c832f1fce15c482883ca815b005420387b104d2092c2d380a3015a095c1f2821884af34d437b8d3884330054051810f0496169c68e82bb1a4902b600a80a30496169c20387b104d2183410c8fc1017e08ac16580ac849718bc10cc10f01460f9414a419193c60e645e4410f834a07c4341810f04ad053e6088d2c821f028c00a862f0c46043c3d887bb04d20f941f19181029e092c129933f0202064438086f71c7106460c88dfc829f09a400a817b1a5a053c55089f315320f5c0208a6c829f0b5410c8d16821f0054203862b0c5e17d40d5801507c61ed40a7810f073a04bc1c9917b0a170104526439d8012058a1c9c62f0c560f8c087814f05de188c2f881ab025e0cfc17d839303e608441ce410f829e1f84087831d0b0d133e6f08c411bf911ce00a81e5071e0782202c295002a454c026804906670f2c2b842eb802a028c604850f0a16183414a862f05661a042038eb926c614142b890511f560f2a051c2eb01461eec5d4867d002a29cc17480450cce388c50740a3802a101c1f182eb0c5e437c30687b10f3219441798e1b0a1e06bc02280cd013e028c0d58657034a4d7c199804106220d0434689fb26c50bae3548299834a04420f8c0150f7e16ea088c3e5002a1a94512829507a2049c3cc81f10f7e1c7414c81110c021af483a80c1080a1464175833908e60e740f6824a88e708440319330880b07c43df82990d4a049c3cc811120ea0f9414a80150d7a123c24682d3018e1c748c185df1e1a14942a085430ca610141ce8fc904460f8c9c0440581e64b721cec981153227cc1228a9e85a704aca094223844620c214cc6a503e21ed43df81270f321cfc135c1ab0ae20b4c135428b80fe145a135c9d7178e10144ab411187ca005435281f10f7e049c3cc83d1052a2894088828b0e920a64135838c85331a9400a81270f3207c43df81110f6a18ac201829906674d7c52642998d4a049c3cc81f10f6a0054088862b08064d7c13f414183560502145c62b229241b477486c682230f9400a86a503e21c8c9f887b50f7e049c31585df0f320a54512828b0806479c18981ab02820a645e48a4907ae2c9c79881108533027c2d185a10b22005426784c5019a19ec9e18541096e2e120a0cb9f17322e840a08a3e851707c43da87bf0d4a049c315869f09ae045402083a721d5))))) (q (q (q (ReplayFast.packedGroup 6 0x7402684ff20a206e42cc85050b16025405c81ef0136094421c8083092e0284011409b803a02e40f7809509fe18d4281919b0cda023404d8172817302540578081006e1e2400e804d09fe414431a81b90a06073c3ad80b904a210dc92a81c31cb6325c66d8ccf0dfe19b45b840b98b3214142c5843901060efc24b4095815e020401b8789003a13fc828863503721664281858b081e120405c81cf0d8210f43ad831504a202540e18e5b192e335c667870116e102e600e80370f12151c2a481ef04ae1b5438881cc815f020401b878909fe007482881b90a06151c2a4801507ca07bc05c8257015d02e600e80150b1202e41f281ef009a13fc82886350372140c282853d1e92120c050802311ca020c336820481730f942a48015003a020401b8789009a13fc82881b90b32140c28285470b1607bc04d82510872020c01180a1092e02be36a87110719026e00e8589193a15242a58081065e0d9401b866d04ae319c04d86951df62cb204dc0bb1921020627f801d20a2151c29e8225045608a49218449090202041238014810313fc00e90510a8e14f41158229089213ac27693b7006f00dc040809b015e20f204dc01d09fe466c04d86350a0612ac10640af803a10dc27f919b0136414431a81b90a0609341f681f10eb20cec0e78edf0c3619840b94081806e026c00e804d09fe41440dc85990a0a151c2a4854b0a7a02bc22480f503b600541f68fd3077e030c4728081211202e41bf8c9c81eb007427f905101ea151c29e80af089206e428281f9006e007431a850309fe1d6c19d80af03e23d22057c01d09fe13bc828409b89fe140c8c2403789fe007482880af006e08fc22d804d0c6a11cc2cd80f6806f007427f905101ea00740268635015e11cc27f90510372166c1f8809b087208f4760832903e200dc1e2867707221f1201bc01d015e13fc828859b07e2026c21c81f1047a3b0409a804d0c6a11cc51b821f191a332401b86ff181e103c668421f89fe0074828804d087218d42398a3701d207c40dc859d0a0a087c2078289263201f4011421f843e1bf43808cca843f322c37d8c9083e313fc82885990a8e162c29e8f3b051a125a04dc01d009a18d423984ff20a216642a3858b0a7a490c04d8448815f087c05781db002a166c2c5879f16d5076e00e84ff20a203d60f8845a815f076c05784ff003a151c29e8f3b01ea16240f782fb0a25087e0ed80af09fe007428185050a8e14f410f864f061e095479d8275881e3d2212bc54709fe14f400e8f3b08b607bc33281cc84ab02bc0ed821f003a0d145e2801d068a2f8c2578505015e140c0ed821f061e13fc8cd864f04aa1984320817284ab073c31a81b9251e1c5430d421f803a13fc02690510b360bec2c48ec1002a0fc4126866d06ea1f0a0edc0af09fe0074828859b0a8e152c29e8b61065e076c8cd8e7b043e00541f881cf04aa095c79d828d0689095627f801d039e00542a5919b1cf600dc12a840f06fe301212ac01d09fe414421b825484af32045ef890d125a0dcc49f42558b161664030424d850e0a241a2421f815e2d84197801d09fe076c8cd85030c6a083622d866d0cca08ec0f781cd040b02340b941ef89fe31d4257840f04ad076e07a81ef03b507c62a3853d09de48c20f7c01d09fe414422d859b0a8e162c29e879f090248c20edc4ff13c22cbc5b5807f178e1edc0d490dc81ef0fc45b5409da0a216642c5809c815f02bc07ac4ff003a41442cd83f1002a2daa057c0af058e007402684ff20a206e428285490a7a116c07a84af03de02ec64e8c99180e120c0508cad00461bfc75f88e50cda08ac596834d18cd03d600e85890682116c05782c7009a13fc82885050a8e14f4207848104ae31d40e686650892025409840bb803a116c163804d09fe414431a81b90a0614142a4853d1946326c25781ef1826120c05080231d7e2394336822b011a31bc635882c815f00740578c8509fe151c29e8f3b196902be2cd858b0d221e7c27f801d20a218d42a3853d015e162405d824d0b2a112427583e527a502ee00e845b0d22013427f90510c6a06e428185050a9214f425781ef1802120c0508c8b00463afc472866d045602346308cf1192502be2c58691003a13fc8288599190a0a349f2409d892e026e36084eb0f91007604d8c85003a027419a8c9d015e087c10e82051962319c32392c517c902be00e80f5039e0054541842301ea02bc0028ca9017620a460340bb850e038c1758c74815f03d405780bb18e902be04d8c85013a095407a80490372151c29e8cb5052603dc22380af088103de843929c81770a2465a409b803a03d40ed809d065e0cd40f8842303720a34140828f18ea03dc05d809b196902ee2a3853d0c8e186c5e9839c813700542a4854b06ca32a464e8c99180e319c30c809b08d60d3405d8005161903de2a3853d0882040c22340f5803a0274197833b066a151c29e80f7049a111c1f980f70a7a151c00e809d066a0cec197824d088e08e40f880f5196a09d46548c9d196231d42358ea315220834633424d8c5212d207ac0f5180d03de07a809d01ee1784123c1ef180d03de2a4853d003a027407b85470882111c07a825718ea01240f8850503ae47a411480cb054a07bc18f81cc83df30c464240f7803a03d412b8c75013a0cec02481f10b36151c2c5853d09c6) (ReplayFast.packedGroup 6 0x4d8c00e905882470054213800b0a7e1534615857103ee120475386652461043e00a8513013700541f28025001600a403d83e30576302435187970f621e743de862f080a147404d8481101e044c087812305fe010417081811499048e08981bf062217f4875819916921bac507410f802a0f9415d807b0f2e3024005802500521e74202851d0136203c08984810d4602fc3dd87b10f7a18bc34881bf06060e1418d8187056607b420f826907c600541f282bb18120ebc09686e704a2041c32a86430cca08542ac855b021e051c1658122828f09a426a84cd1709043e5218d391bce09b4701409b802a0444125857080f70054012814d08b6043c194800b037e01ec17f84610016053424483e5002a009436a8c0904b20aec75c807b0136058408782fd05f61f040d48189014b0294507409b802a1ed412c81610cfe40f203dc025021e0ca41f28015029a116c026800b090212241978029037e026c12c81610d3a1b5433f8c09057608f40ba811306220c6c0c1807b0f6e3d3c2a185531e963fcc7538571028e020c2d98107019e0554267852921aa05bc0cb8a491bba293a0b7c7f51d261fa442a8ec724fe275a0aac90111e2255c122895c8137009408783e5002a053400584890f6a1c74387869f02de05541b393050136302411e818121d5026e005869f013505561f28025021e05343da871d0f7e1c3c0b7801508b6002c2408489065e0ca401480d302aa029c25981071e9607aa0aac019035600440aa800b030e0f94348801518120aec1d693190eda03a4128913d0ab6240c98488b082f7257c1ec890082df002c34f8329002a116c02681bf02de0c0c180838d004607b4096825082df002c00a8367079e4c14604880f022606240cc8a0e829b043c01283e5065e00540058029022215c41e5816307ca00542b883cb0daa1c3c391800b0012029c18283e50ae2041c1148d4918f504462e08c78821f002c0128015005214749e785150b120f9419980bd8b1e0052014c4ab0e6a0cc43cc93370b1207a2012c3e5002a00940148295053a3d7465286830f32002c315853309ae1ed481284110b82181a039c6fb0e023802014c3e5004a0f8c039800b002a187c07980290f7602f43da83eb034a06bc00a83e504e205340a940bd837e094c3348ce51d6209c41b090c28053005403983e50016006c05080cd008e03cc0718279162203ec30f83e3004a1cd40148625011a02f41aa91f70d1639a413890c3074605b417d879b0ea902f690d8f2880e7009439a81bf07ca0054039801b162209e4050810f074a0e8c05e8f28805300541f2829100520f8c05881af0356069407983eb049e111421681f9151a25e4545890913de37cc2b2815920dd02f622980bc821f0f94039816f003502f62f985a5017a17043a9407380e63bfc14c4073802a01cc0938183022101ce012862b0f324d7c26b90751112071c14c8eff074a3ba2012c1a500e60094088817b002a049c00585c109fe0f942468479194a16941d2810e82f7044400a825700e6009400585c11e7a14fc00a81110d0613fc3034073834201cc012800b037e0f9400a83e305321a0c3548255068e45dc51385c90a76012c1d28303049a4cec2fb87b1077a09a4323824902f612a416a81fe84ab04cc191806a834301cc012800b07ca00540d0879d091e12242e082950d0609841f283e304a9098699d85f684ab09340b38323068e01aa126c015029e094c12641a187ca00540d0829504aa095e1d2857684ab00940d083e5052a1a0c00a8ca51eba181a126c0152302088c25441a1804a1aa40d08110824f168c2cb859d0b220e8c2fc40738f7a005401287bf001616fc0d485e9024e1a0c1ff862d0a4e028480c402587c60f9400d829d0142005403983810b8a11b4191802480e70f9400d824d07460e9414e80a1002a09e45888073008611b40d58a270b820e2a0a6c14d043a384a039c3e5002a09e4588829d04aa16342c9852b035e15c41918347041a005447c86951c862bdc03f807284ab0d1c191801507ca09e458885a507ca179457b899700fe1704012424d87ca09c204ec615013908f6407828484731ea493c4233811e197a10fc05510064f4210cc0450c5207920e8ceb713a9031606281d0841b161c57d420596ba00144e441f984460ada0f8c2b11aad07be2a181b6813b10ac04e41db8c1202a20e6c67f0f0d070e6f883191bd905ce0dc81bd003505b692c85a4826b121c20340f7880e38da07ac03f1889030e6ad8d510a1234fa05dc081067a161a05cc33f0b0d02be1d48a7e813b18f432d842b10ce1f5c777409b84c2005204ad17721490206119922c806f16ac0b6802115be3c6456a401d8102007411b8094803b0074040809b006e027422d823d047e490c7a4409d803a13fc82880c9006e026c7a44037803a013431a808108e600dc27f90510b32151c2c5853d0b123b04925823d2486112436084eb276d026e00e804d010213fc2828335026d020600e804d013a436c00e80811d82025427f827501350276040801d01363e3463a84ff20a206e424080950a8e14f422490872575026e00e808108b6026c27f80c920a1026e00e808108b6005401b878909fe027204ac01d09fe41442cc85470b1614f479d81a327c9020601b8789003a13fc82885470a7a02bc040823b0472086422440818102)) (q (ReplayFast.packedGroup 6 0xe644bd405b81fe000401ac0f3053900061e2803500f20b9c02d8e010002010a03cc03509e638dc1e2845f0dda01e4684808f0842116c7199299005a10a426f86a7008638f42f8860f02ae161481f8dc90c920e1c0f9408f80f2342401a83c508be07ec1768e01011e0064021815700020304719903f0243043c71e40c189e606e417680c7018204842458ea70bc6049409b4121881219b465f8e9d233e04847704125878a3dbc2f187c50f020532047c2ed00f213cc65a8cb701524a645408147218201343968409271217040ad4079806a0f1403c808f008501e601f84f301e611ea02dc035037213cc1e280c9064e1aec0e78ecd00b6049471e919b0b823df402181451f1220e40958fdf00f1049601a805b05ce380406480a9064e13cc1e286550e5a04946ab82a910123722092c057014e037c02190a31dd9016e1738e01019213cc860805b0e5a46e403b405b8e2a4e2c086400182ae13cc71b845f0dda016c064864b1a6e07ec0478d09021e38f421680010faa1f5c3ed880d0006001416d410f8e2a08ac086ce4102170aac6e4405b82ae13cc22f85890466108471992991a1207ec81f81dc808706c400cc3e51c02044c1f28e0100ee0f940b98043002a1934087805b01520a7426d84c71fb24b1400c810a80b7016c1f28e010086005422e801b1e7e38f438080fb1c6d016e08687b707ca3804021801517860104231805a821f04343d887b707ca05cc0218015021e2f0c02084630152006c30f8045052e048e25289da821f0f940c98e00821b00541f28e0100860b2c1344077854e3722021c3e51c0200540218077021a043c0a38113855e3902087c07707ca380400a80e90202138c6ab872d0552372411486b2821b038c03dc2ad1aad01de1f28e0100b70a846f24043834a0f8c71087bb07ca1bb409187b5002a0094352829d1b16043c05c80bb01f602842c3873f0086033413585c1235a124201bc76f00824c244d1817f07ae3912014c1131c85007e0028fa316d6396c1b681c9268e00dc099815e801b18ac255800d003e0a546528f5d0d061e642998403005201dc086807b204a1d4c391871d0e1e022c16e839f0e622234025868509b23b84098805b1d3901ee00687990052043403d8084821b12ac00685130529022e391849b092500a6255800d052a1a0c3158799080614cc7ae8ca50e4600a4211888d16860494255800d0f320a5434185330e461c740148423111a043419040298956003414a86830f3214cc391862b08063d746528029111a2d0c04581258a3e181a045c029001a12ac14a86830f3214cc38e91810116053c0868253044604664bc800514f10436255800d052a058c0b3917681170ce40454029805201de255800d052a1a0c3cc85330e4618ac2018f5d194a148428f8b430c0d00a6255800d052a1a0c014809122ee3ca2014c4ab001a0a5434187990a6618ac20185ad218100363cc800d095618ac3548407053614cc3658135144a0f44246848f0cfe01dc729802905321f22014c10d095606bc0d68ee5256e0ce41c481a727021f0c9bf80f324ca47dc1bf400d8f3212ac3548a2507a20464006862b080641d481281250c561e6408c840309560a640144125824a18041ca4029883e18042fe83c50f3218ac81287c50a320b942ac8063005104663cc862b0c0619fc34f860b0a3e1d4a006c6a90e3a12ac0dd800d06720a6408c41bb89561aa414c87990c560acc1e2870f23ba1f1208cc1bb27de084408c41ed9e4a35320f5c1312149077610c85891c62437c71e804503ba07ec07d8e3501c603cc6aa83211a0e00b423291a714ed02e618e80b8837b117439640cb837a12dc25e841d019505b62e3816c83171ca414e41378ada44c41bb412f825e062c09b41c580563e3a0dfcdfd286a380a0d4c54320d50686132873308b23bf20ccc62b0301063600c856704be10fc0c285a483130054293806e83031a0c1ff416f93722db451a8cab15c105360a4819f035620ba0a3c4db136d049e07f8d0a82471efc1ee41139c0a09ec69d41118e8a1d2c159410f94521162061c0c30dfe23d2061ce350dfa37f204fcd351bc637fa014c71d0e1e48d41c6401d821e044c012801d008a06fc04f8023002a168c0ba800b0052109c247938d090e123486f8a73016215c432281af035604b408881a501c6030c091828b188e14440688b1a824715c400a87b10f6a05842d987ab0a86154c3af8443024601fc0aa8e5910aa13f488389c3109a273a091c5b30d2e29242e7813d13ae4f043f387eb0fc6211c2128b888223044c17d81a50311043e00e8015004a002c0148427091e4e34246847d21be29cca00862f037e043c17d82fd022215c467f818d0b4a3ae43da87bb0d1d0446005854f249a0e52087c01d002a00940058029084e123c9c6848d0c5e15c467f8111031a1ed43df810e822317442ea810f803a1aa40878025002a002c014801d0d52109c247938d0ae21c743e08797001600742468015004a109c014862f075a4c140fb818c821f009400580d3003a437c53994010c5e06fc1f280f304a243ac1d6830105ba07b41ca409b87ca283a00ec015004a026c2c7810f00f61e7400a8025084e026c093800b0d461e5c05f80290c5e06fc1f281d506060acc091801d022215c40a381c505c5051e00a85671f0d007623c8481101e) (q (ReplayFast.packedGroup 6 0x29c14e8e0102e6000c37c807305960b3c1688e411c7a29ec8e4802d0c8218a40628032800738dc71984671a1210a40008b7d16b6111400282c9059a3cfc001819b1b9100ae0778e01022603bc071829d0c6a013401580a9014e05cc00084db2392005401680d907921b7c3e3402d81de038c0548e0100023f6403b402b81de038c05480e91a120a747008001196a32dc0d385e7005a00ac77691b31b92033405380df0dce017411c402b9a6e38dc71984950852119c01589bc805b179c0d380e901c603bc0548e01000200b422184e1082e46cc741810c805b03bc07180a9014e0a7471b8e0102e600040268635005a1be40398e411c7a190426d91c91d0600ce06c83c8805b06bc0008b828057001400c8b528003000401680391a1200ac719803b008e38dc21480511c020bbc9cf84450066039469b846716a600144de4033805a00d401d80511c021fec72081f50bf600ac023939f1c7a38cc71b86ed1aae127c0198d37057a0a0c6f24051808e00ec016803513ee0b1c1394047805638cc01c8d090e4e38f439587191c0239044d480f11aad00ee0158e3300723424016805f1aae00ec3938e3d0e561c640578e00807700e4016805f0076041c7008e371aae01940158d09006a011c00a80510e2a3904439849f00aa01e2028cd091c6638dc2148e3d088a088408c4047807200b402f803b020e000430f403b805a017c6ab871b058a3902015c0391a1200b401a80010dda00ec02c8e3d008e0b9c0d180e501fa36b46ab8e370056086c30b8053085a01c43ec88170cb218e430f81f4808f01640168035008e016c139404780720164700803b005a0004028805f00ca018c6ab80471a1238f47008221196e38dc05a8dad003606f40e240b59d5241440d48cc680b703ec01d4059805a00d44fb87291c021c54720802d00be07c202ac21d042638846d68611050e010e15e8de4807700e40168035008600ec71e87292716041a021c00109ee3aa4395829c8077195401680350076355c8dc872d05ce116c2ed8086807700e46848e37085a34dc013802d006a1bb40678053020e0b9c22d8dad010e086c30b86b300e239043ec863b0d3500e607f8101007200b402c803513ee1cb201cc02d00b200d43fd402d9b9200b4684803900b6380201ccdc9005a34240758d570e360b0c720402d805a081c1078e010e5238f2016c035000200b401c8423007638cc75480431c7a10b471b872b01f60a72021c0011d524f5c0c5403b8dda0f842148e3d0e4e38da016c02d0056009c7198dad1a6e388c0d18de5053e380201cc055006a1bb403887d9102e00e471e83e10406161410f8e331b5a184c0268ec11c860cdc844936080731ca40858e00806b00040fd82ed1c0200ec6d6829d008638f4334866d0e4e3ee471b8e330c4200e401a8d090852038c6ab805314ee072c3ea882707ea141c05a8235024902d61898e21192a42bc6c5403585da00ec01a404385da00ec14e80f30caa010c6ab82ed00760a7400d80a11c02000468480b5037a117427b8e41135238cc7dc85f31e5102d60218d5700a600ec6d682ed1c0207ec0e28e37008f0ac438c8e4080870bb401d80e3053900ee1768e01007602a4023812b1c7a010c1138dc905520aac6ab84db1c81010e0608d09008e0bb401d80a91c02000432a82510086355c08384f71d52051c05a40c1808e0bb401d80a91c0208a41208dc90552355c26d80ed0e59011e1768e01008e34241148dc900b70aa40748d56808f074c17680c51c0207ec00086ed008e0b6c405886501820482023c03b1a6e009c0e982ed018a38040fd8001008e388411f82271c7a372404783bb043d011e0e7858703a607ec376837b021e38f40478b0480770bb470081fb0dda011c0e782870076161c6f280f31a12016c710837b01f6043c71b8f1f1c79016e11380e0808f011c02d80e71c65016e098812b05da000475484f700b5039e0958e3d05da380409a80e71aae1c640574135825604c4176805b9c021cb422e8de50546016c6ab413185da0b24700412b85da043c70041259b92042e38a80cd8556390201dc0010076388c6f282ed1c02033411580e1853e3722066c2ed1c021bb40fd82db1016219401d81d3008a000471e80f31a1203062f5808f884610ac2058e3280770bb470081fb0dda36b414e808f1c7a185c01d886b0056011e0798d088077023c71e82ed00360a740508e01000200ec066805b1a12011c6ab845d016b38cc057c9a91c81023e1768e0100b6023c6ab405b85da38040fd80010dda016c16d880b0ffa02bc6d6829d036603847198d09113e38f433693d6815f016c1768e010dda07ec16d880b10ca03a40788d091c6e043c8cb8e3c80b70bb4000805b0152006c022866680b70bb470084db1c82042c021c4db05da038c0788bb30539000627980010aa2010c02d80c080f329f4002897a80b703e4021c07900b634240008dad09e638dc1e286ed053a1c6c3948e411c7a18ec216821b0c2e010c32c815715d101e60008dad00b63424015855109e638dc1e2845f0dda006403c8d37053a021c17687291c7a10b410d86170b0a02bc6e480050bb602d46ab40798002154427980790183380400d80e31aae06f4047c7150562390203cc05b1a1200046d684f31c6e0f1438d82ed01ca1ca472090a91aae38f424f821b1526) (ReplayFast.packedGroup 6 0x145428e800907c61d5c00a8189014500d60358029807e001c00a8589005e0f8c9e380490032014c0208307006a016c4ec8c1b0f6a20e43508029279e04ba02dc0150032010434a8bc30f6a0452029c03f0032012400a83e3278e112c2cf805b0b0e00a6014832500a609ec6b7405b805e00fc0548049074a0f8c00380150b12112c0ef852b07aa16342e085410a8615ac3e087ab08c60ecc26d8251020200c425c84c28093005401f83e3000e1624017808514520d6c24c91eb002a0f8c9e3801900920d2c0b8858700660c5c2558d6f04f6344a01fc007002a1624017800b0a2a07a42e0852b0d3a20e404583a6800f00bc00a8007003a163c1d34007817e00bc00a80a907c6016c0c3887b0f760cac43d8535007e001c2c8877b0a7202a41d18597048e181498991eb0c0e17eca01405b815200bc3bd80150b120eac02d92e700b1016e2e184b30c09016600a85711d1a01ba02ac27b0001014e0568028806b00d410640518002359c1378d6e808f376c1378df0806300043bb8d32805f00bc02380410062069452687b51786010c4578b46808f011c017803100a200c40178053094a2f0c02186e880a70f1c4d94051965a010c4d284a516510126694827b1bd9011e3da802f008e129410440478f6a0d22021c0150d2a006201dc0151efa1e7c2b88cef00dd00de016840c806b1a5457c4033a78e00a40e1831904f634a2018c0150d2200cc18983e507c6007401c802f006a162486f851d00621ed4391871d007e03d419089c7138a00dc4e040398102003418e4033805e002c1f28033006a1c3c01d80310f6a034c7d44031802a144c01a870f00161a7c3da862f037200741f183e5002a0aec60484a500720d240a8835f23d600c465d8a0e80773bfc0718a0e806b002c01a803b091a123c3e0801504b219fc0b087ab03de15fa01dc035008e005412c867f0c5e060435c816107ca002c3e087ab0afe150c2e081b709023a3c26781bf0e02027a01ac01d07c60f9401a80430076011e0918bc2808718bc00a81810d3a002c1a0858903d20cca01dc1a5002a0584317818104b219fc01a85e1008600ec2528a4d094a40f441a403b802a0f9400e84cf057630241f1800b034a00ec40780471fe6057404987c123aa110a023c5531efe1eac121404387ca005415d8c0900160b8c0d2803b87ca02949bf403984fe293201ac0150c5e06040b080e3013500ce14c801d07c60f94017800b002a1a0c77f85c900661704242848922d609848c08035001a02ec29940358ae20cfc10691610e0231ea019c0150b9202ac1f28eff194a3d7422c8683003a0f8c2d2803303321a7419f8379039900ce1f180150f6a068405c402f834a00ba018c1510d6a0d8c3b182b2805f1ec428587b121d500b618a921480570f8c00e806c804f0e5c0d840038f022dea000c0031aae00ac0198d37002636b40138e3d0c2e00b402a8d09020a38dc216936f0fb2205c0008e411c7e2872000c00100aa342400c802b005a009c71e80131b5a000c6ab8053020a38dc0e282f10066021c2b38d370062185c0178e33085a072c65a8cb704c6137435b800901561e042d280591b9208b47ec8c951e5a18c428d840c805b009c71e80131b5a00ac10d8046804f00cc00980871b5a00ac0008cb5196e00b42f885f30c4a009c68480391b9208c40f981f5002201941338035042e38841ab8353010a19d4733856f118100d6016802b000600cc00980271a12189c719860f1a6e36b401880351aad00e601580031aae00cc69b80131b5a00c4016860f0c4e38cc0138d09040200d601a802f8852119c9bc936e804f000c6ab802b045e009a016c02b0006355c0008ef9004f0afc6e440138002004c3148f3f00763722009c02d00a200cc69b80551a12009c0018d5700a600bc6c08049007206e40158e3d008600ec6e482251d461fec90b81e3243237940098e4306260cbc7108e170e5e0174719805b00e2108c0478eed08fe0eda02dc72f00b50176215936f00b71f4c3f282f48087000c6ab80551a1200e40198d37005618d4719842b26de1f544139355006900b672080031aae00b4720802b0006355c751804280a300bc6c08049005600040a186e700763724112864d03c648641978df4807700ac02880331a6e015468480270006355c029802f1b02012401c802b03c212ac0f282370476390c189832f1c4238f470b809d0c7a184c1a6872f1c66079c10f88050846213c3a18ea6805f00e4015800100b6089401d802f02062f4c71f801912fd00be015805b044a3a8c01d8e3d1bca00cc69b802f0072000c6ab8099000232dc68483e5020a0bc471b82bd085a39049b787fb0faa018c03287db104e02dc9aa845f016a38ca028c2df00a1016e6e4805980060afc6ab405581fe00aa028c0190056000c6ab800105e20a046814039805600e4023c0ff1a1100e60fd80031aae00cc69b80990056014c01380391c7a18a40238de505023a8c5c7845b0b0207846e48e411c66002402481b5041618fc1f38d811c421b341948e431c2e1874084872f0bde1f3433c881105f20992023c0391c7a000c6ab81fb00760ad46e4403b8c52000476540398006355c015820f1b923a8c15c8de4806b041471b403381f200aa016c2c31b9100ae700807b000703c471b80e31a6e00ac719846701d2125400c80ef0152)))) (q (q (ReplayFast.packedGroup 6 0x960d7800d0036002c008802f074e009401487151de90096006822b0016006c0d78007002a0ba41c78247034a07540178011074e021400c81ab0baa1ed42ff818d17aa0074301868903d615ac0168ca7137600c437c86f1007d00760d7800d003600640128006803700340228015003627f456586a901423ca42f9857901e603ec0718015001a06bc0178371034a10fc00e87b11efa0a2c458401d85d200340d7802f0372069400a843f278a008c00e86870f6a155c2a980670456005c012c1af1786276c5e58245149d007600681af05d21f04396822b1a921dfa00dc3e5035e00bc0d2801d004a006c00681ab002a1f041d39141107200ac2c48ee70b0e14ac028811d02f500ae00e80e301e6005400681af005e0e9c1978051004a0f8c0d281ab02aa004c1b78046804b00340d7802f002a02fc17483a72282399c19881da803b06bc017801d074d006e0d7802f074e00743da8015035e00bc006804503720a5c30f8781075a16748a083af275e0f9407d80e31e2e116c00d822b1a8d006e0068015002607b40618a4f01a22eba006c1af07ca069401a800d0056006a006c00d00370a7407d801504f2006c0d28035014200bc0e381ab002a0f8c012808514520cf42368491235a063495b400d834a00d400a8299001a066401b400d802a0f8c01280bb001a02e201bc3e3004a0cfa01ac02f00721ec401b8af7041a06ac00a8041268e009414c80851452265c01a80010d2a2bfa01ac07f0b0e00540058683030200d420085f723ae156c8c581171736094c83889e6806f00dc0174039805e04ec01bc1ab002a0f8c0128085145200e418e8081053a04cc2908fb508e900d695c81808053001c0eb802f037200cc16e8011074e00542d183b90d163ca420d83e5003200b4014800703ae00bc0dc803305ba198c1f2872d098200b400a8011074e1a2c794876d010a0dc40d281450032001c189801502823e7c05989031ef21a642be403387ca001c1c78011005e02141d3837103aa006418981b9002a449c1d593c502ea16742cb8187063604b426380350c0e058c2fd8603005a00cc128805f00c601940ec80290e5a1dac26085590ab643040a0803b0af6240a014c029176100ce1158015000e0f9401780110756061c1d38163010a16742cb86070c0606e400c81d7224e4f140ea831b025a131c01a817514520dc418987c100661c9c3368031092e102c01b82d3036e15140a080cf00760bdc7c0830a80772f1c2888f790ede2caa01bc00703aa0e3c00c8011035607aa01ac3e5000e005401780110756061c1d38163005a07540dc831b145200643e08f9f0067107436140198022001c0dc802f002a1dec3d880bf071e075c0ea837107ca1eec1d38085145244349e2859d0b2e0c6c01980350d5a181c3cf802d0bf612c4a058018806b061c2634033800e02fc0ea81b9005e0044886831b030e165c2ce87b10f761dec13493c5145202141d3838f07ca0dc40eb80150d5a181c263879f1efa17ec03f940b0032290c016c0331c810066065841d097e08542378057086a0942008c007005e00441f280bf03aa075c197877b0662007401d4011834a00440168035000e30ac1f2802f0f6a007405483a507460c4c00a82470152159c2d285c102821a6400c4035800e00bc00887b505f627845e38399120500b60088015000e0ca41f2801d01520cbc01782fb060606e402c845b009a18d4828840d08121a24231802c802300bc1f2801d01520e9400a80070652091c19782fb060606e43e085d5006a1a2423184c70c0e002400885c100b2116c31a803680230f9400e80a9002a00d43e084c70012004412385d50d1200bc1d28607000e0bec23183290606171c021804903c202340808250809313041988329065e00bc17d801503ae18a431a8b9304ee4fcc04b855b1082069454c8a91130215ec53783d313e9010e1f2801d0152005426380090ace136c003802f05f6118c344833106520cbc18181b90062010c18684b903ae150413b4043837200540a184c3005a078201ac02f07ca007405483a50f821eac2ab8543002a001c19493c706620cbc17d8301037200d41ea845b009a18d4172825d0046012420c8f4b00ea020c029804323260054000803304f6411a029c0150002344c7818ce0809300bc0038301003a0f9405483a50f821eac2a1832f066217541ea804d037218d4172825d0046005422d80350746091c2b385a50aae0ca49e382fb0b8e103423f919f0106239479f81a50086344c670815902a9010e00a8055002a00041a78f04807f0b046df4035805e0f9400e80a9074a1f0400a85670f56154c01a84b701e212fa01ac7c1005e0f9400e80a9074a1eac3b28543000e0cc4197830303720f5401a8635056500d600e802f07ca02a41d287c10baa00541d182470ace169400c802f000e0c041f2801d015209740dc83a50f821eac2a1832f06620f540268023002a116c2ab8329006600fc20c8f4b006a01d4041894b19be1bcc5e540338066005201fc02f07ca0074054825d0a861f042ea83a507460054003824706620cbc1ea816d08fe00c44f086f104f900d62a18f4b13c202cc5cf40339c0609ec69c4029808609a2003c3e5000e00a40198571002a16249a192e7079602f40374033802a001c01a80290ae2162401f801500320f8c3ab8032807f) (ReplayFast.packedGroup 6 0x2400f8023000e0f145c1801316d6000401589b9034e28d40bb85cb0fea1fdc3f4883310ee10c41ec8ae1002e2ddc0108ec703a1008600392b30b524a040b5401f800e24f4000802b1372069c51a8b2300662e0a004c0070012007c6ba80070061007e0038026802b000401589b9004a0e5c3708a348013001c587819f07a628d2000c0070012368c003800909ce00044dc8037146a05dc2e9813d0ac200541e9900f079a2c3c1ec80cf02d62ddc3d7876716d632cc570908505f616742d084b90a82155431b401582361fd43fb87e90cba1f8c9e0883702ca02c41f7806909c2005c2d880230b7e3d12004c029000e00dc51a800b000e26e401b8a35001200040128b83002a005c00f893d07b22ddc1e98b0f1e2605ba00fd0a110b21f8c42b865d0aba16d409e8f81106e059415682c508561d1a00ac007006e28d41e98b0f07b22ddc3b38129079a217c0b586df0dba06c420a84e50ba615cc04890a32166110c2c585990b3a189c1ae4001800e00dc51a812903a2000400b83d3161e00b42728415002a1d9c1d840158ad602248164001800e074401b8a35000224f40d683d3161e00e4007801500170f340b54001800e00dc51a802d000e00dc51a80010b7a170c1e683d302d600545874001800e002401b8a35137204a400080251ebe0f341e9885510b605ac5878e9310e21e0400a927324ca403c5c186df0dba16dc08880208003001c01b8a35084600242e9812909ce15a43d987af16d60f340b587810736308c07b800b0b42346c000400b8736139c2b484ff0ba649142d2818506360d448a883e901de0b7c25d80130cea1fec0054009800e00dc51a8129003e005c01780390f662e0c268802308a2491400481d1079a05ac3c0839a8013001c0d6893d027a16fc26089b902ee141c1e683d302d62c3c3c087af16d6157c570835905f642149e28009018e1de454086e507de012c55b836b119500e60038037005a28d2017c007003e005c01284d5170600a60038037146a0f4c58783cd07b205ac9398b76803f001c2608037146a26e40948415005e2e0c00f80250b5e134c0118e6b09b2033c7c0893d005215cc04890a3270a215c221864103a219741f786270aba0f4c286867116162c3a00fc4c1007200fc01d8007006e28d44dc8129035a0f645bb87af0ece007c01e882e807f001c260803903a215bc01b8a35005e2e0c20a89b902ee02247ea84430caa0fbc1fd8023035a24f408d8561106e21fc421884908d23a4c438900f055a1c1201dc007098200e40e88037146a00b400381ad127a158401b856f235e26e451a817702521ebc5b58fb715c20f341e9816b161e0d0c09c90848073001c2b78037146a105409485bd007200ec018403d8f021ea49e280d48077001c1d88767005900e601e928c806f001c01ac1a7072d00be003802f004a00ce3d9802c805f001c4dc8415005e427c4478599019e3e0449e90b300630f4c587402f800e00b61ec8b768057001c0be89ce8053001c09485751cb2345401181d1270a005a012c0071ee1008e003820480431a443cf401b803600640038c4280370064003837c8033001c00b8019034e00144eb8563003649fc43083b507763dd40b589a307be067c25683830041006e0038019034e1e2400d801d876a05aa00dc007059a004c1688b8305920b1c00281290f02415406e83bb13463e0c18380d7065a03140114019800a00644f087af13ad00660038005076a05ac4f08007000a005c3d68019003627245c18d1510b621c400e80db0ef90076003818305a213543c081290d9205e438382d700261a4406e80db07420b7c062401b83061e040274019800e17643d68b831a2a215441d84d503061e042ea89cf082600642e2801b0b4a1134250814b0945006e003854b0a9206747f8885e8033001c4e787ad17061e042ea89c90fbe10bc9b189d4802f001c23b4015800e49cc3e44013800e063a008c2d11d5d003600387c68017049c0fe4007835e003400d8011003200bc00a8085074e28a4005800705d20bbc22d86d50931001e00581af005e003400d801114520e9c0428019000e06e40d58015034a004c348862f0daa1a0c27983690926116c0aa837100661db448180170aca4c2200bc1af023d004e0d7802f001a006c0088085002a091c00c800b1452125c27987c119ea069400e93e501e20e9c2ff84c717aa00b401486f30dde37fa005c00b05de1ed400d83e3035e00bc0d2800d000e004c00883a7010a006400a8153002e078435584a70cde11548f1884127863f9200bc01300160bbc0d7802f034a1ed400d815307c600340038011074e021400c81ab002a17cc2fa86290d623ca442080951de215ac0ca400b802a0f9400d800b048e06bc01781a5002600340088a29074e021400c80070f8200743c08cf5278a009401584db0382005a015c1af0016006c00a8031001a06e4083813f0046449403e84c2804b06bc017800d00360044042801500160f9412380190f8233d40098a29074e131c07881af005e1e042ea801508b61eac2a185570aa64bd425f847109f5004e00581af005e003400d8011074e021400c801505d20694123802500261ed42ff801d0d1200b400b80f110de00a600a82cb1a9d004e005801b035e003400381a5005e0dc41898019028206bc006801b0032005448186990025)) (q (ReplayFast.packedGroup 4 0x3e9400ac3bb1345002e000800512de00240058007004a003c00980230002007400080050776268c12d8f828027001c000800502520ed41dd816b13464154932816906121b5c1fc832680170004002896f0012002a007c0010032002e1e1819080130fdc000c007000200d451a4001800e000401580d1001213044dc800b0d9e2e0c27c84f709e6009400b80230b5e158c97883fc8017001c000802b01a226e400484c10016009427c84f11706008c5918da2801705dc2d7915d032e14c429b90c50bb90026003800916ee002c0038d75000e00b4004c0090f5e001c1cb8a350062001c000802b072e28d40688025001226e43d68b83099a1b3c0098f8103a2003c49e40138aba396480688550a6e408a004c007002600245bb81ad000e002e1cb8ff88013001c0098009000200ac4dc81ad004a0e5c51a817701a20054011800b000e1754004801302922dac000802b137204a4789926515c214b40e884ff0ada4e1411c80170992354a00ac007000200ac0688d5f079a1b24932816a8027001c0048b6b000200ac4dc893d002a004c00f87b31706069c51a817701a2172c59187f50ff2008c3f4883f10ee132c5708017012600841e6852302d5008616f80c9039e13a408391b30529007e003801516ee0f646ba4015800e0052009c007127a) (q (ReplayFast.packedGroup 3 0x3e7c3678b830f66001c000800512de0024364849d1f3e002c012801b0d9e2e0c0098023098a003481e938700062de2006c001000a0052005c0070002001400486cf170625bc24e8f9f09ee006a004c007000200144b78009001600340088b82801b003400780250002001427780230786278c00b8018801b001c008800d1705004627b800e801b001c520400b800e0024000800512de002c5c1800d0f92004400cc007003a0002008c025002e008c2e284cd000200140cf88f11ff614bc42a801110761a441dd89a302d23e942268060802f001c0c18775099a175c24e8001000a117c22787df26c6074485088551076) (ReplayFast.packedGroup 1 0x8005000e25bc00c80030056000400280db1f060052003c3c10001000e00083c1000e127400080050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32907 : (runProg 6 (evenMask 217) (s32907,get4 s32907 0) p32907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h60 h64 h72 h78 h80 h87 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z5215,Z992,Z992⟩,⟨Z1774,Z6054,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3874,Z176,Z176⟩,⟨Z1122,Z5378,Z1122,Z1122⟩,⟨Z1981,Z6454,Z1981,Z1981⟩,(R u113 Z2713 113)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4934 u60 60) u124 124),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1286,(R (R Z5651 u60 60) u124 124),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6843,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2859⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1434,Z5797,Z1434,Z1434⟩,⟨(R u45 Z2309 45),(R (R Z7261 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,Z5253,Z1008,Z1008⟩,⟨Z1833,Z6120,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4242 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u31 (R u23 Z1150 23) 31),(R (R Z5416 u60 60) u124 124),(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,⟨Z2017,Z6552,Z2017,Z2017⟩,Z2764⟩,⟨⟨Z488,Z4987,Z488,Z488⟩,⟨Z1321,(R (R Z5695 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2201,Z6972,Z2201,Z2201⟩,Z2879⟩,⟨⟨(R u80 Z809 80),(R Z5130 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1491 u30 30),(R (R Z5836 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2326 109),(R (R Z7444 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R (R Z5295 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1884,Z6210,Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4544 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u31 (R u23 Z1166 23) 31),(R (R Z5485 u60 60) u124 124),(R u31 (R u23 Z1166 23) 31),(R u31 (R u23 Z1166 23) 31)⟩,⟨Z2049,Z6630,Z2049,Z2049⟩,Z2783⟩,⟨⟨(R u43 Z531 43),Z5022,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1356 u94 94),(R (R Z5740 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2965⟩,⟨⟨Z883,(R Z5160 u78 78),Z883,Z883⟩,⟨(R u31 (R u23 Z1580 23) 31),Z5862,(R u31 (R u23 Z1580 23) 31),(R u31 (R u23 Z1580 23) 31)⟩,⟨(R u109 Z2360 109),(R (R Z7513 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1090 u87 87),Z5350,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1946,Z6354,Z1946,Z1946⟩,Z2660⟩,⟨⟨(R u72 Z380 72),(R (R Z4728 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1240,(R (R Z5614 u60 60) u124 124),Z1240,Z1240⟩,⟨Z2080,(R (R Z6722 u30 30) u94 94),Z2080,Z2080⟩,Z2834⟩,⟨⟨(R Z590 u16 16),(R Z5057 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1408 u95 95),Z5770,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u43 Z2246 43),Z7215,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z932,(R (R (R Z5190 u60 60) u78 78) u124 124),Z932,Z932⟩,⟨(R u128 Z1669 128),Z5984,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7599 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,Z5238,Z996,Z996⟩,⟨Z1779,(R (R Z6068 u30 30) u94 94),Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z7674,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3879,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1128,Z5384,Z1128,Z1128⟩,⟨Z1986,Z6466,Z1986,Z1986⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z414 1),Z4943,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,(R (R Z5660 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2175,(R (R Z6852 u30 30) u94 94),Z2175,Z2175⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z665 u78 78),(R Z5093 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1444,(R (R Z5808 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u109 Z2313 109),Z7401,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z5262,Z1018,Z1018⟩,⟨Z1850,(R (R Z6136 u30 30) u94 94),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z7755,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4268,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1154 23),Z5441,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2022,(R (R Z6574 u30 30) u94 94),Z2022,Z2022⟩,Z2771⟩,⟨⟨Z500,Z4994,Z500,Z500⟩,⟨Z1335,Z5700,Z1335,Z1335⟩,⟨Z2205,(R (R Z6983 u30 30) u94 94),Z2205,Z2205⟩,(R u128 Z2884 128)⟩,⟨⟨(R u80 Z813 80),(R Z5138 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5843,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),(R (R Z7455 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1036,(R (R Z5304 u60 60) u124 124),Z1036,Z1036⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z7834,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4584,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u23 Z1203 23),Z5498,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2054,Z6654,Z2054,Z2054⟩,Z2787⟩,⟨⟨(R u107 Z548 107),(R (R Z5033 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,Z5746,Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z7092,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2982⟩,⟨⟨Z906,(R (R (R Z5169 u60 60) u78 78) u124 124),Z906,Z906⟩,⟨(R u31 Z1584 31),(R (R Z5867 u60 60) u124 124),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7535 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1095,Z5356,Z1095,Z1095⟩,⟨Z1959,(R (R Z6368 u30 30) u94 94),Z1959,Z1959⟩,Z2667⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4912 u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u72 Z1244 72),Z5632,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u72 Z2085 72),Z6781,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u80 Z603 80),(R Z5064 u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1412 u95 95),Z5774,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2269 107),Z7225,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z970,Z5196,Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6004,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7603 u30 30) u94 94),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,Z5243,Z1000,Z1000⟩,⟨Z1784,Z6084,Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z7682,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4112 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1137,(R (R Z5394 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1990,Z6478,Z1990,Z1990⟩,Z2734⟩,⟨⟨(R u65 Z446 65),Z4954,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,Z5671,Z1306,Z1306⟩,⟨Z2192,Z6907,Z2192,Z2192⟩,Z2869⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5099 u60 60) u78 78) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1451,Z5819,Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z7417,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1022,Z5268,Z1022,Z1022⟩,⟨Z1862,Z6174,Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,(R (R Z4360 u60 60) u124 124),Z247,Z247⟩,⟨(R u23 Z1158 23),(R (R Z5451 u60 60) u124 124),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2035,(R (R Z6582 u30 30) u94 94),Z2035,Z2035⟩,Z2775⟩,⟨⟨(R Z507 u78 78),Z5011,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,(R (R Z5706 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R (R Z7002 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z5144 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R Z1518 u95 95),Z5848,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2334 45),(R (R Z7459 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨Z1040,Z5308,Z1040,Z1040⟩,⟨(R u109 Z1918 109),(R (R Z6314 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u23 Z320 23),(R (R Z4684 u60 60) u124 124),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1210 23),(R (R Z5506 u60 60) u124 124),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2061,Z6674,Z2061,Z2061⟩,(R u23 Z2807 23)⟩,⟨⟨(R u107 Z557 107),(R (R Z5039 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u31 Z1371 31),(R (R Z5751 u60 60) u124 124),(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u107 Z2237 107),(R (R Z7138 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2992⟩,⟨⟨Z921,(R Z5177 u78 78),Z921,Z921⟩,⟨(R u31 Z1588 31),(R (R Z5872 u60 60) u124 124),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7554,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3339⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3829,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1101,Z5362,Z1101,Z1101⟩,⟨Z1967,Z6404,Z1967,Z1967⟩,(R Z2676 u124 124)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1249 u87 87),(R (R Z5640 u60 60) u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u72 Z2090 72),Z6796,(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2843⟩,⟨⟨(R u80 Z610 80),(R Z5071 u78 78),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1416,(R (R Z5783 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u107 Z2275 107),Z7232,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z983 u87 87),Z5203,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1742,Z6030,Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R (R Z7643 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z5247,Z1004,Z1004⟩,⟨(R u107 Z1819 107),Z6096,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R (R Z7702 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u94 94),(R (R Z5409 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1994,(R (R Z6498 u30 30) u94 94),Z1994,Z1994⟩,Z2754⟩,⟨⟨Z471,(R (R Z4963 u60 60) u124 124),Z471,Z471⟩,⟨Z1311,Z5686,Z1311,Z1311⟩,⟨Z2197,(R (R Z6937 u30 30) u94 94),Z2197,Z2197⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 Z752 80),(R Z5125 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1464 u124 124),(R (R Z5829 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2322 109),Z7429,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,Z5276,Z1027,Z1027⟩,⟨Z1876,Z6194,Z1876,Z1876⟩,⟨Z2575,(R (R Z7784 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4502 u60 60) u124 124),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u31 (R u23 Z1162 23) 31),(R (R Z5470 u60 60) u124 124),(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,⟨Z2044,(R (R Z6590 u30 30) u94 94),Z2044,Z2044⟩,Z2779⟩,⟨⟨(R Z511 u78 78),Z5015,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1349,Z5716,Z1349,Z1349⟩,⟨(R u43 Z2224 43),(R (R Z7006 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u31 Z1576 31),(R (R Z5854 u60 60) u124 124),(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u45 Z2338 45),(R (R Z7503 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R (R Z5324 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u109 Z1931 109),Z6332,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2651⟩,⟨⟨(R u72 Z333 72),(R (R Z4710 u60 60) u124 124),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1219,(R (R Z5595 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2076,Z6690,Z2076,Z2076⟩,Z2819⟩,⟨⟨Z579,(R (R Z5051 u60 60) u124 124),Z579,Z579⟩,⟨Z1395,(R (R Z5758 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R (R Z7142 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z926,(R Z5185 u78 78),Z926,Z926⟩,⟨(R u31 (R u23 Z1592 23) 31),Z5972,(R u31 (R u23 Z1592 23) 31),(R u31 (R u23 Z1592 23) 31)⟩,⟨Z2435,Z7586,Z2435,Z2435⟩,Z3359⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3854,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1108,Z5373,Z1108,Z1108⟩,⟨Z1975,Z6432,Z1975,Z1975⟩,Z2681⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4925,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1279,Z5645,Z1279,Z1279⟩,⟨(R u72 Z2095 72),Z6819,(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2850⟩,⟨⟨(R u45 Z625 45),(R Z5079 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1424,Z5789,Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R (R Z7239 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z988 u87 87),Z5209,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1769,Z6044,Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z7650,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,Z5218,Z993,Z993⟩,⟨Z1775,Z6056,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3875,Z177,Z177⟩,⟨Z1124,(R (R Z5379 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1982,Z6456,Z1982,Z1982⟩,(R u113 Z2714 113)⟩,⟨⟨(R u72 Z398 72),Z4935,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1287,Z5652,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6849 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u109 Z660 109),(R Z5086 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1440,Z5798,Z1440,Z1440⟩,⟨(R u45 Z2310 45),(R (R Z7262 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R (R Z5255 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1837,Z6124,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z7738 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4243 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1151 23),Z5435,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2018,Z6554,Z2018,Z2018⟩,Z2768⟩,⟨⟨Z489,(R (R Z4988 u60 60) u124 124),Z489,Z489⟩,⟨Z1322,Z5696,Z1322,Z1322⟩,⟨Z2202,(R (R Z6973 u30 30) u94 94),Z2202,Z2202⟩,(R u128 Z2880 128)⟩,⟨⟨(R u80 Z810 80),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1509,Z5839,Z1509,Z1509⟩,⟨(R u109 Z2327 109),Z7448,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z5300 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1885,Z6214,Z1885,Z1885⟩,⟨(R u113 Z2603 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z4550,Z283,Z283⟩,⟨(R u23 Z1167 23),(R (R Z5491 u60 60) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2050,Z6638,Z2050,Z2050⟩,Z2784⟩,⟨⟨(R u107 Z542 107),(R (R Z5026 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1357,Z5742,Z1357,Z1357⟩,⟨(R u107 Z2229 107),Z7076,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z894,(R (R (R Z5162 u60 60) u78 78) u124 124),Z894,Z894⟩,⟨(R u31 (R u23 Z1581 23) 31),(R (R Z5863 u60 60) u124 124),(R u31 (R u23 Z1581 23) 31),(R u31 (R u23 Z1581 23) 31)⟩,⟨(R u109 Z2361 109),(R (R Z7522 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),Z5351,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,Z6356,Z1950,Z1950⟩,Z2661⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4904 u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u72 Z1241 72),(R (R Z5622 u60 60) u124 124),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2081,Z6735,Z2081,Z2081⟩,(R Z2835 u87 87)⟩,⟨⟨(R Z591 u16 16),(R Z5058 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1409 u95 95),(R (R Z5771 u60 60) u124 124),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u43 Z2247 43),Z7216,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z933,(R (R (R Z5191 u60 60) u78 78) u124 124),Z933,Z933⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5992,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7600 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,Z5239,Z997,Z997⟩,⟨Z1780,Z6074,Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z7675,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3880,Z181,Z181⟩,⟨Z1131,Z5385,Z1131,Z1131⟩,⟨Z1987,Z6470,Z1987,Z1987⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4949 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,Z5662,Z1299,Z1299⟩,⟨Z2176,Z6869,Z2176,Z2176⟩,(R Z2866 u64 64)⟩,⟨⟨Z676,(R Z5095 u78 78),Z676,Z676⟩,⟨Z1445,(R (R Z5811 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2314 109),Z7405,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z5263,Z1019,Z1019⟩,⟨Z1853,Z6148,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z7759,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4274,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1155 23),Z5442,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2028,(R (R Z6576 u30 30) u94 94),Z2028,Z2028⟩,Z2772⟩,⟨⟨Z501,(R (R Z4999 u60 60) u124 124),Z501,Z501⟩,⟨Z1336,Z5701,Z1336,Z1336⟩,⟨Z2206,Z6990,Z2206,Z2206⟩,(R u128 Z2886 128)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5139 u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5844 u60 60) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R (R Z7456 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,Z5305,Z1037,Z1037⟩,⟨Z1889,Z6300,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z7837,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,(R (R Z4612 u60 60) u124 124),Z292,Z292⟩,⟨(R u23 Z1205 23),Z5499,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2055,Z6658,Z2055,Z2055⟩,Z2795⟩,⟨⟨(R u107 Z551 107),Z5034,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u31 Z1361 31),(R (R Z5747 u60 60) u124 124),(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u107 Z2234 107),(R (R Z7098 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2989⟩,⟨⟨Z907,(R Z5171 u78 78),Z907,Z907⟩,⟨(R u31 Z1585 31),(R (R Z5869 u60 60) u124 124),(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7536 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3321⟩⟩,⟨⟨⟨Z149,Z3817,Z149,Z149⟩,⟨Z1096,Z5358,Z1096,Z1096⟩,⟨Z1962,Z6382,Z1962,Z1962⟩,Z2670⟩,⟨⟨(R u72 Z385 72),(R Z4914 u78 78),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1245,(R (R Z5635 u60 60) u124 124),Z1245,Z1245⟩,⟨Z2086,(R (R Z6784 u30 30) u94 94),Z2086,Z2086⟩,(R Z2839 u87 87)⟩,⟨⟨Z605,(R Z5067 u78 78),Z605,Z605⟩,⟨Z1413,(R (R Z5776 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u107 Z2270 107),Z7227,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z971,Z5197,Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6012,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z7633,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R (R Z5244 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u43 Z1789 43),Z6086,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R (R Z7688 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z186 72),Z4120,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1140,Z5398,Z1140,Z1140⟩,⟨Z1991,Z6482,Z1991,Z1991⟩,Z2748⟩,⟨⟨(R u65 Z449 65),Z4955,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,(R (R Z5677 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2193,(R (R Z6908 u30 30) u94 94),Z2193,Z2193⟩,Z2870⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5101 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1453,(R (R Z5820 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2319 109),Z7424,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨Z1867,Z6176,Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,(R (R Z4458 u60 60) u124 124),Z267,Z267⟩,⟨(R u31 (R u23 Z1159 23) 31),Z5453,(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,⟨Z2038,(R (R Z6584 u30 30) u94 94),Z2038,Z2038⟩,Z2776⟩,⟨⟨(R Z508 u78 78),Z5012,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,Z5708,Z1343,Z1343⟩,⟨(R u43 Z2216 43),(R (R Z7003 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u31 Z1573 31),(R (R Z5850 u60 60) u124 124),(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u45 Z2335 45),Z7474,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1041,Z5309,Z1041,Z1041⟩,⟨(R u109 Z1924 109),(R (R Z6316 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2626⟩,⟨⟨(R u72 Z328 72),Z4692,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1212,(R (R Z5507 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2063,Z6676,Z2063,Z2063⟩,Z2815⟩,⟨⟨(R u107 Z558 107),Z5043,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,Z5753,Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R (R Z7139 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2993 u124 124)⟩,⟨⟨Z922,(R Z5179 u78 78),Z922,Z922⟩,⟨(R u31 (R u23 Z1589 23) 31),Z5956,(R u31 (R u23 Z1589 23) 31),(R u31 (R u23 Z1589 23) 31)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7569 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨Z165,Z3830,Z165,Z165⟩,⟨Z1102,Z5363,Z1102,Z1102⟩,⟨Z1968,Z6412,Z1968,Z1968⟩,(R Z2678 u124 124)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4919 u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1254,Z5641,Z1254,Z1254⟩,⟨(R u72 Z2091 72),Z6801,(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2844⟩,⟨⟨Z615,(R Z5072 u78 78),Z615,Z615⟩,⟨Z1418,Z5784,Z1418,Z1418⟩,⟨(R u107 Z2277 107),Z7233,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z984 u87 87),(R (R Z5205 u60 60) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1754,Z6032,Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z7646,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,Z5248,Z1005,Z1005⟩,⟨(R u107 Z1827 107),Z6102,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1146 u94 94),Z5411,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1995,Z6518,Z1995,Z1995⟩,Z2756⟩,⟨⟨Z472,Z4965,Z472,Z472⟩,⟨Z1315,Z5688,Z1315,Z1315⟩,⟨Z2198,Z6947,Z2198,Z2198⟩,(R u128 Z2875 128)⟩,⟨⟨(R u80 Z755 80),(R Z5126 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1465 u124 124),Z5830,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2323 109),Z7430,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,Z5278,Z1028,Z1028⟩,⟨Z1878,Z6196,Z1878,Z1878⟩,⟨(R u49 Z2576 49),(R (R Z7785 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z272,(R (R Z4504 u60 60) u124 124),Z272,Z272⟩,⟨(R u31 (R u23 Z1163 23) 31),(R (R Z5478 u60 60) u124 124),(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,⟨Z2046,(R (R Z6592 u30 30) u94 94),Z2046,Z2046⟩,Z2780⟩,⟨⟨Z512,Z5016,Z512,Z512⟩,⟨Z1353,(R (R Z5722 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u43 Z2225 43),(R (R Z7007 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5156 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u31 (R u23 Z1577 23) 31),Z5859,(R u31 (R u23 Z1577 23) 31),(R u31 (R u23 Z1577 23) 31)⟩,⟨(R u45 Z2339 45),Z7506,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,Z5340,Z1077,Z1077⟩,⟨(R u109 Z1936 109),Z6340,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2652 u60 60)⟩,⟨⟨(R u72 Z335 72),(R (R Z4712 u60 60) u124 124),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1227 u8 8),Z5597,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2077,Z6694,Z2077,Z2077⟩,Z2821⟩,⟨⟨(R Z586 u16 16),Z5052,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1400,Z5764,Z1400,Z1400⟩,⟨Z2242,(R (R Z7143 u30 30) u94 94),Z2242,Z2242⟩,Z2997⟩,⟨⟨Z927,(R (R (R Z5187 u60 60) u78 78) u124 124),Z927,Z927⟩,⟨Z1625,Z5976,Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R (R Z7588 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3861,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1111,Z5374,Z1111,Z1111⟩,⟨Z1976,Z6436,Z1976,Z1976⟩,(R u49 Z2682 49)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4926,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1281,(R (R Z5647 u60 60) u124 124),Z1281,Z1281⟩,⟨Z2096,(R (R Z6820 u30 30) u94 94),Z2096,Z2096⟩,Z2852⟩,⟨⟨(R u45 Z627 45),(R Z5081 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1425,Z5791,Z1425,Z1425⟩,⟨(R u45 Z2300 45),(R (R Z7248 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z989,Z5210,Z989,Z989⟩,⟨Z1770,Z6046,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R Z7653 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z994,(R (R Z5219 u60 60) u124 124),Z994,Z994⟩,⟨Z1776,Z6062,Z1776,Z1776⟩,⟨(R u113 Z2516 113),(R (R Z7658 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3876,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1125,Z5381,Z1125,Z1125⟩,⟨Z1983,(R (R Z6458 u30 30) u94 94),Z1983,Z1983⟩,(R u113 Z2718 113)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4936,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1290,Z5653,Z1290,Z1290⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6850 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u109 Z663 109),(R Z5087 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1441,(R (R Z5799 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u45 Z2311 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z1016,Z5257,Z1016,Z1016⟩,⟨Z1841,Z6132,Z1841,Z1841⟩,⟨(R u113 Z2550 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4244 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1152 23),Z5439,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2020,Z6560,Z2020,Z2020⟩,Z2769⟩,⟨⟨Z495,Z4989,Z495,Z495⟩,⟨Z1323,Z5697,Z1323,Z1323⟩,⟨Z2203,Z6979,Z2203,Z2203⟩,(R u128 Z2881 128)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5136 u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1510,(R (R Z5840 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u109 Z2328 109),Z7451,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1033,Z5301,Z1033,Z1033⟩,⟨Z1886,Z6218,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R (R Z7794 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4578 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u31 (R u23 Z1168 23) 31),Z5495,(R u31 (R u23 Z1168 23) 31),(R u31 (R u23 Z1168 23) 31)⟩,⟨Z2051,Z6640,Z2051,Z2051⟩,Z2785⟩,⟨⟨(R u107 Z545 107),Z5029,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1358 u94 94),(R (R Z5744 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2230 107),Z7078,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2978⟩,⟨⟨Z904,(R Z5163 u78 78),Z904,Z904⟩,⟨(R u31 Z1582 31),Z5864,(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u109 Z2363 109),Z7526,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,Z5354,Z1093,Z1093⟩,⟨Z1955,Z6364,Z1955,Z1955⟩,Z2664⟩,⟨⟨(R u72 Z382 72),(R Z4909 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1242,(R (R Z5629 u60 60) u124 124),Z1242,Z1242⟩,⟨(R u72 Z2082 72),Z6736,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u80 Z596 80),(R Z5060 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1410,Z5772,Z1410,Z1410⟩,⟨(R u43 Z2249 43),Z7217,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z934,(R Z5192 u78 78),Z934,Z934⟩,⟨(R u128 (R u80 Z1671 80) 128),(R (R Z5994 u30 30) u94 94),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7601 u30 30) u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z5240,Z998,Z998⟩,⟨Z1781,Z6076,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z7678,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1133,Z5386,Z1133,Z1133⟩,⟨Z1988,Z6474,Z1988,Z1988⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z437 65),Z4950,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1304,Z5664,Z1304,Z1304⟩,⟨Z2177,Z6905,Z2177,Z2177⟩,Z2867⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5097 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1447,(R (R Z5815 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u109 Z2315 109),Z7406,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1020,(R (R Z5265 u60 60) u124 124),Z1020,Z1020⟩,⟨Z1856,Z6152,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z7761,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4276,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u31 (R u23 Z1156 23) 31),Z5446,(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,⟨Z2032,(R (R Z6578 u30 30) u94 94),Z2032,Z2032⟩,Z2773⟩,⟨⟨Z505,Z5000,Z505,Z505⟩,⟨Z1337,(R (R Z5702 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u43 Z2210 43),(R (R Z6992 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2889⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5141 u78 78),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5846,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2332 45),(R (R Z7457 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,Z5306,Z1038,Z1038⟩,⟨Z1890,Z6304,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z7843,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4640 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1206 23),(R (R Z5500 u60 60) u124 124),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2057,Z6662,Z2057,Z2057⟩,(R u23 Z2796 23)⟩,⟨⟨(R u107 Z554 107),Z5037,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1362,Z5749,Z1362,Z1362⟩,⟨(R u107 Z2235 107),(R (R Z7109 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2990⟩,⟨⟨Z908,(R Z5173 u78 78),Z908,Z908⟩,⟨(R u31 (R u23 Z1586 23) 31),(R (R Z5870 u60 60) u124 124),(R u31 (R u23 Z1586 23) 31),(R u31 (R u23 Z1586 23) 31)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7537 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,⟨Z1098,(R (R Z5360 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1964,Z6384,Z1964,Z1964⟩,Z2673⟩,⟨⟨(R u72 Z386 72),(R Z4915 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1246 72),Z5637,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2087,Z6788,Z2087,Z2087⟩,Z2840⟩,⟨⟨(R u80 Z608 80),(R Z5069 u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1414,(R (R Z5780 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u107 Z2272 107),Z7228,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩,⟨⟨Z972,Z5198,Z972,Z972⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6016,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z7634 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z5245,Z1002,Z1002⟩,⟨(R u107 Z1815 107),Z6092,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z7693,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,(R Z4126 u78 78),Z187,Z187⟩,⟨(R Z1142 u94 94),(R (R Z5400 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1992,Z6484,Z1992,Z1992⟩,Z2749⟩,⟨⟨Z455,Z4958,Z455,Z455⟩,⟨Z1309,(R (R Z5684 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2194,Z6915,Z2194,Z2194⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5117 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1461 u124 124),(R (R Z5825 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z7425 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,(R (R Z5274 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1869,Z6178,Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4460 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u23 Z1160 23),(R (R Z5461 u60 60) u124 124),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2041,(R (R Z6586 u30 30) u94 94),Z2041,Z2041⟩,Z2777⟩,⟨⟨Z509,Z5013,Z509,Z509⟩,⟨Z1347,Z5712,Z1347,Z1347⟩,⟨(R u43 Z2222 43),(R (R Z7004 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5147 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u31 (R u23 Z1574 23) 31),(R (R Z5851 u60 60) u124 124),(R u31 (R u23 Z1574 23) 31),(R u31 (R u23 Z1574 23) 31)⟩,⟨(R u45 Z2336 45),(R (R Z7492 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z5310 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z6324,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2628⟩,⟨⟨(R u72 Z330 72),(R (R Z4698 u60 60) u124 124),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1214,Z5588,Z1214,Z1214⟩,⟨Z2066,Z6680,Z2066,Z2066⟩,Z2816⟩,⟨⟨Z559,(R (R Z5044 u60 60) u124 124),Z559,Z559⟩,⟨Z1390,Z5754,Z1390,Z1390⟩,⟨(R u107 Z2239 107),(R (R Z7140 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2994 u124 124)⟩,⟨⟨Z923,(R (R (R Z5180 u60 60) u78 78) u124 124),Z923,Z923⟩,⟨(R u31 (R u23 Z1590 23) 31),Z5960,(R u31 (R u23 Z1590 23) 31),(R u31 (R u23 Z1590 23) 31)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7578,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3831,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1105,(R (R Z5370 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1969,(R (R Z6414 u30 30) u94 94),Z1969,Z1969⟩,(R Z2679 u124 124)⟩,⟨⟨(R u72 Z391 72),Z4922,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1276,Z5642,Z1276,Z1276⟩,⟨(R u72 Z2093 72),Z6806,(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2846⟩,⟨⟨Z618,(R Z5076 u78 78),Z618,Z618⟩,⟨Z1419,(R (R Z5786 u60 60) u124 124),Z1419,Z1419⟩,⟨(R Z2294 u124 124),Z7234,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z985 u87 87),Z5206,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z7647,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,Z5251,Z1006,Z1006⟩,⟨(R u107 Z1828 107),Z6112,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R (R Z7734 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u94 94),(R (R Z5412 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1996,(R (R Z6534 u30 30) u94 94),Z1996,Z1996⟩,Z2762⟩,⟨⟨Z475,Z4981,Z475,Z475⟩,⟨Z1316,(R (R Z5690 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2199,Z6959,Z2199,Z2199⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z776 u95 95),(R Z5127 u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1466,(R (R Z5832 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z7434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z5282 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1879,(R (R Z6198 u30 30) u94 94),Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z273 u8 8),Z4514,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u23 Z1164 23),Z5481,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2047,(R (R Z6594 u30 30) u94 94),Z2047,Z2047⟩,Z2781⟩,⟨⟨(R u43 Z519 43),(R (R Z5018 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1354 u94 94),(R (R Z5729 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2226 107),Z7041,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2942⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5157 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u31 Z1578 31),(R (R Z5860 u60 60) u124 124),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u109 Z2356 109),Z7507,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1088,Z5347,Z1088,Z1088⟩,⟨Z1939,Z6344,Z1939,Z1939⟩,(R Z2653 u60 60)⟩,⟨⟨Z341,(R (R Z4722 u60 60) u124 124),Z341,Z341⟩,⟨Z1238,(R (R Z5605 u60 60) u124 124),Z1238,Z1238⟩,⟨Z2078,Z6696,Z2078,Z2078⟩,Z2827⟩,⟨⟨(R Z587 u16 16),(R (R Z5054 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1401,(R (R Z5765 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R (R Z7193 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2998 u124 124)⟩,⟨⟨Z930,(R Z5188 u78 78),Z930,Z930⟩,⟨(R u31 Z1630 31),Z5980,(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R Z2457 u16 16),Z7595,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3375⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3866,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1114,Z5375,Z1114,Z1114⟩,⟨Z1979,Z6440,Z1979,Z1979⟩,(R u113 Z2708 113)⟩,⟨⟨(R u72 Z395 72),Z4932,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1283,Z5648,Z1283,Z1283⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6824,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2853⟩,⟨⟨(R u45 Z628 45),(R Z5082 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1427,Z5792,Z1427,Z1427⟩,⟨(R u45 Z2301 45),Z7255,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z990,Z5211,Z990,Z990⟩,⟨Z1771,Z6048,Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R (R Z7654 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z5221,Z995,Z995⟩,⟨Z1777,(R (R Z6066 u30 30) u94 94),Z1777,Z1777⟩,⟨(R u113 Z2517 113),Z7673,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3878,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1127,Z5383,Z1127,Z1127⟩,⟨Z1985,(R (R Z6460 u30 30) u94 94),Z1985,Z1985⟩,(R u113 Z2719 113)⟩,⟨⟨(R u72 Z402 72),Z4939,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1292,Z5658,Z1292,Z1292⟩,⟨Z2155,(R (R Z6851 u30 30) u94 94),Z2155,Z2155⟩,(R Z2864 u64 64)⟩,⟨⟨(R u109 Z664 109),(R Z5091 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1442,Z5807,Z1442,Z1442⟩,⟨(R u45 Z2312 45),Z7399,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3153⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,Z5258,Z1017,Z1017⟩,⟨Z1849,(R (R Z6134 u30 30) u94 94),Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z7754,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4252,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u31 (R u23 Z1153 23) 31),(R (R Z5440 u60 60) u124 124),(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,⟨Z2021,(R (R Z6573 u30 30) u94 94),Z2021,Z2021⟩,Z2770⟩,⟨⟨Z499,Z4990,Z499,Z499⟩,⟨Z1327,(R (R Z5699 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2204,Z6982,Z2204,Z2204⟩,(R u128 Z2883 128)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5137 u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5842,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨Z2329,(R (R Z7454 u30 30) u94 94),Z2329,Z2329⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,Z5302,Z1035,Z1035⟩,⟨Z1887,Z6220,Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z7833,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4580 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1201,(R (R Z5496 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2052,Z6648,Z2052,Z2052⟩,Z2786⟩,⟨⟨(R u107 Z547 107),Z5032,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1359 u94 94),Z5745,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z7086 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2979⟩,⟨⟨Z905,(R Z5164 u78 78),Z905,Z905⟩,⟨(R u31 (R u23 Z1583 23) 31),(R (R Z5866 u60 60) u124 124),(R u31 (R u23 Z1583 23) 31),(R u31 (R u23 Z1583 23) 31)⟩,⟨(R Z2381 u78 78),(R (R Z7533 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R Z1094 u87 87),Z5355,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,(R (R Z6366 u30 30) u94 94),Z1956,Z1956⟩,Z2666⟩,⟨⟨(R u72 Z383 72),(R Z4911 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1243 72),Z5630,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u72 Z2084 72),Z6779,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u80 Z602 80),(R Z5061 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1411 u95 95),Z5773,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u43 Z2251 43),(R (R Z7218 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z960,Z5195,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5996 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7602 u30 30) u94 94),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z5241,Z999,Z999⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨Z2522,Z7679,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z4110 u60 60) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1134,(R (R Z5387 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1989,Z6476,Z1989,Z1989⟩,Z2731⟩,⟨⟨(R u65 Z440 65),Z4951,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1305,(R (R Z5669 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2178,Z6906,Z2178,Z2178⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z693 u16 16),(R Z5098 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1450,Z5818,Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R (R Z7414 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,Z5267,Z1021,Z1021⟩,⟨Z1858,Z6160,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,(R (R Z4304 u60 60) u124 124),Z244,Z244⟩,⟨(R u31 (R u23 Z1157 23) 31),Z5447,(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,⟨Z2034,(R (R Z6580 u30 30) u94 94),Z2034,Z2034⟩,Z2774⟩,⟨⟨(R Z506 u78 78),(R (R Z5009 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1341,(R (R Z5705 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z6999,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5142 u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1517 u94 94),(R (R Z5847 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z7458 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨Z1039,(R (R Z5307 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u45 Z1892 45),Z6312,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2616 113)⟩,⟨⟨Z300,(R (R Z4664 u60 60) u124 124),Z300,Z300⟩,⟨(R u23 Z1208 23),(R (R Z5503 u60 60) u124 124),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2060,Z6666,Z2060,Z2060⟩,(R u23 Z2797 23)⟩,⟨⟨(R u107 Z556 107),Z5038,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u31 Z1365 31),(R (R Z5750 u60 60) u124 124),(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u107 Z2236 107),Z7114,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2991⟩,⟨⟨Z920,(R (R (R Z5175 u60 60) u78 78) u124 124),Z920,Z920⟩,⟨(R u31 (R u23 Z1587 23) 31),Z5871,(R u31 (R u23 Z1587 23) 31),(R u31 (R u23 Z1587 23) 31)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7552,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3826,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1099,Z5361,Z1099,Z1099⟩,⟨Z1966,Z6386,Z1966,Z1966⟩,(R Z2675 u124 124)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4916 u78 78),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u72 Z1247 72),Z5639,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u72 Z2088 72),Z6794,(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2841⟩,⟨⟨(R u80 Z609 80),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1415,Z5782,Z1415,Z1415⟩,⟨(R u107 Z2273 107),(R (R Z7229 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z982,Z5199,Z982,Z982⟩,⟨Z1731,Z6020,Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z7641,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z5246,Z1003,Z1003⟩,⟨(R u107 Z1818 107),Z6094,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,(R Z4128 u78 78),Z191,Z191⟩,⟨(R Z1143 u94 94),(R (R Z5405 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1993,Z6486,Z1993,Z1993⟩,Z2750⟩,⟨⟨Z459,Z4962,Z459,Z459⟩,⟨Z1310,Z5685,Z1310,Z1310⟩,⟨Z2195,Z6934,Z2195,Z2195⟩,Z2872⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5124 u60 60) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1462 u124 124),Z5828,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z7428,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,Z5275,Z1026,Z1026⟩,⟨Z1875,Z6186,Z1875,Z1875⟩,⟨Z2574,(R (R Z7783 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z270 u8 8),Z4470,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1161 23),Z5463,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2043,(R (R Z6588 u30 30) u94 94),Z2043,Z2043⟩,Z2778⟩,⟨⟨(R Z510 u78 78),Z5014,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1348,(R (R Z5714 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u43 Z2223 43),(R (R Z7005 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5151 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u31 Z1575 31),Z5852,(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u45 Z2337 45),Z7502,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1044 23),(R (R Z5311 u60 60) u124 124),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1930 109),Z6328,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2647⟩,⟨⟨(R u72 Z331 72),(R (R Z4700 u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1216,Z5590,Z1216,Z1216⟩,⟨(R Z2072 u8 8),Z6682,(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2818⟩,⟨⟨Z565,(R (R Z5048 u60 60) u124 124),Z565,Z565⟩,⟨Z1394,Z5757,Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R (R Z7141 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2995 u124 124)⟩,⟨⟨Z924,(R (R (R Z5184 u60 60) u78 78) u124 124),Z924,Z924⟩,⟨(R u31 Z1591 31),Z5962,(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7579 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3843,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1107,Z5372,Z1107,Z1107⟩,⟨Z1972,(R (R Z6416 u30 30) u94 94),Z1972,Z1972⟩,(R Z2680 u124 124)⟩,⟨⟨(R u72 Z392 72),Z4924,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1278,(R (R Z5644 u60 60) u124 124),Z1278,Z1278⟩,⟨(R u72 Z2094 72),(R (R Z6809 u30 30) u94 94),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2847⟩,⟨⟨(R u45 Z622 45),(R Z5078 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1421,(R (R Z5787 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z7236,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z986,Z5207,Z986,Z986⟩,⟨Z1768,Z6036,Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z7648,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,Z5252,Z1007,Z1007⟩,⟨(R u107 Z1830 107),Z6116,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4241 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1149 23),(R (R Z5415 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2006,(R (R Z6536 u30 30) u94 94),Z2006,Z2006⟩,Z2763⟩,⟨⟨Z478,Z4982,Z478,Z478⟩,⟨Z1317,Z5692,Z1317,Z1317⟩,⟨Z2200,(R (R Z6962 u30 30) u94 94),Z2200,Z2200⟩,Z2878⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5128 u78 78),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u31 Z1477 31),(R (R Z5835 u60 60) u124 124),(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u109 Z2325 109),(R (R Z7435 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R Z5289 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1880,(R (R Z6200 u30 30) u94 94),Z1880,Z1880⟩,⟨(R u49 Z2588 49),(R (R Z7788 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4538,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u31 (R u23 Z1165 23) 31),Z5483,(R u31 (R u23 Z1165 23) 31),(R u31 (R u23 Z1165 23) 31)⟩,⟨Z2048,(R (R Z6596 u30 30) u94 94),Z2048,Z2048⟩,Z2782⟩,⟨⟨(R u43 Z522 43),Z5019,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1355 u94 94),(R (R Z5735 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z7044 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2946⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5158 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u31 Z1579 31),(R (R Z5861 u60 60) u124 124),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u109 Z2357 109),Z7508,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1089 u87 87),(R (R Z5349 u60 60) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1943,Z6352,Z1943,Z1943⟩,(R Z2654 u60 60)⟩,⟨⟨(R Z352 u87 87),(R (R Z4724 u60 60) u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u72 Z1239 72),Z5611,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u72 Z2079 72),Z6719,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2830⟩,⟨⟨(R Z588 u16 16),(R (R Z5055 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1407 u95 95),Z5766,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u43 Z2244 43),Z7203,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2999⟩,⟨⟨Z931,(R Z5189 u78 78),Z931,Z931⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5982,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7598 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3432⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R Z1117 u30 30),Z5377,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1980,Z6450,Z1980,Z1980⟩,(R u113 Z2712 113)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4933,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1284,(R (R Z5650 u60 60) u124 124),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6839 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2856⟩,⟨⟨(R u109 Z657 109),(R Z5084 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1430,(R (R Z5793 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2308 45),(R (R Z7259 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z991,Z5214,Z991,Z991⟩,⟨Z1772,Z6052,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R (R Z7655 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32907 ok32907)
