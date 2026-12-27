import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s41425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 9002947953457562779696) (lf 57349)) (node (lf 11068532865974057410602) (lf 102266795671606) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 125907840311429) (lf 134154579509284) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 97867272699940) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3293509) (lf 8781713131959281877052) (lf 2885804043)) (node (lf 837769598262853778) (lf 7527109338470707314718) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724082885) (lf 1071986467847127148) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 140750106132540) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (node (lf 105565532897448) (lf 8855446056262632734764) (lf 105565532897448) (lf 105565532897448)) (node (lf 132506252353737) (lf 1153022668803866632) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 936849882931986468) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15503515783) (lf 878304194132918326) (lf 15503515783) (lf 15503515783)) (node (lf 12819325111) (lf 950356287525617672) (lf 12819325111) (lf 12819325111)) (node (lf 614427) (lf 801728704534691860) (lf 614427) (lf 614427)) (node (lf 17249001717) (lf 6936768498711723900970) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597579) (lf 3408145) (lf 7674692309255023198258) (lf 1597579)) (node (lf 11879637135) (lf 139650460008506) (lf 11879637135) (lf 11879637135)) (node (lf 1646665) (lf 140752455024682) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 936839992696242214) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758734469) (lf 3424599) (lf 1153051259730493502) (lf 13758734469)) (node (lf 4094107669) (lf 8855446048566051340318) (lf 4094107669) (lf 4094107669)) (node (lf 61028331806735) (lf 846764700003172360) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194667) (lf 1062977066146562152) (lf 7584194667) (lf 7584194667))) (node (node (lf 1548449) (lf 12215148598) (lf 1548449) (lf 1548449)) (node (lf 138001528610995) (lf 8855301948771138011194) (lf 138001528610995) (lf 138001528610995)) (node (lf 102762974726248130400632852) (lf 8707908112678497615880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 1098982770468175908) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 57727649128485) (lf 927847087293972544) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 1004406080929234964) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2056347) (lf 1062930883167944724) (lf 2056347) (lf 2056347)) (node (lf 1153056760913527000) (lf 8560136020396645777450) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 8781496956978144444472) (lf 13221666949)) (node (lf 1071961176731369638) (lf 123158993305676) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 128107668906181) (lf 1004406083345154104) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 828759099197292592) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435940873) (lf 3178857) (lf 8781713156148537688168) (lf 5435940873)) (node (lf 34638307680295) (lf 7600959370658021179432) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191291231262545068174) (lf 1044909887320260616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 1071947978161569828) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 105014166282383) (lf 16107462768) (lf 105014166282383) (lf 105014166282383)) (node (lf 499771) (lf 8265060184905422045248) (lf 499771) (lf 499771)) (node (lf 974871) (lf 1098966279539032078) (lf 974871) (lf 974871)) (node (lf 9445818464107209818288) (lf 140753863868452) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 128104984289417) (lf 94568603549726) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115557171377) (lf 116011094507580) (lf 106115557171377) (lf 106115557171377)) (node (lf 1040479) (lf 1153018271562596372) (lf 1040479) (lf 1040479)) (node (lf 16846315707) (lf 8781713122063677227050) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 8707718990081450033212) (lf 13356032135)) (node (lf 11879686313) (lf 7527028273677414498334) (lf 11879686313) (lf 11879686313)) (node (lf 5167996939) (lf 1044951124778221630) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 140749435043890) (lf 16175145191) (lf 16175145191))) (node (node (lf 5704425477) (lf 3408241) (lf 5704425477) (lf 5704425477)) (node (lf 100617327796375) (lf 9372026945722454507560) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192781) (lf 8560054936911655288840) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 882802288551657508) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3020234789) (lf 1080971123556745246) (lf 3020234789) (lf 3020234789)) (node (lf 69823350956087) (lf 9371900862525073948744) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002143725928598) (lf 8707709957593427836942) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 958549) (lf 7674692302657953431590) (lf 958549) (lf 958549))) (node (node (lf 102815948431499) (lf 112161460944936) (lf 102815948431499) (lf 102815948431499)) (node (lf 565315) (lf 122606955348004) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 8707709960891962720276) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985975) (lf 8560136023695180660784) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 1153049059767681072) (lf 77978150488493595035746308)) (node (lf 130304812884139) (lf 113261912113206) (lf 130304812884139) (lf 130304812884139)) (node (lf 8412670170696942895236) (lf 950356289538883622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 107762877497380) (lf 1990851) (lf 1990851))) (node (node (lf 1269899) (lf 3375437) (lf 1153055657642852412) (lf 1269899)) (node (lf 8929061901273685835922) (lf 7527136360068471586846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13758980293) (lf 720654014831771656) (lf 13758980293) (lf 13758980293)) (node (lf 7449960491) (lf 1071961175657136190) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671579275) (lf 3441023) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 7527109351664846848054) (lf 33539064487979) (lf 33539064487979)) (node (lf 1080987069898670280) (lf 8560136001704948105224) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 1098979471933243428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26940786663461) (lf 1144021519950659638) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325179) (lf 1004406080123928584) (lf 17114325179) (lf 17114325179)) (node (lf 1810643) (lf 936836693356052500) (lf 1810643) (lf 1810643)) (node (lf 17249001657) (lf 8707655929791062081578) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1089541) (lf 3277077) (lf 8707718984583891894322) (lf 1089541)) (node (lf 16040468623) (lf 116561118134336) (lf 16040468623) (lf 16040468623)) (node (lf 57729259970569) (lf 950367285326413872) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 792727003643379754) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723147) (lf 3490139) (lf 8707908145663846449220) (lf 5301723147)) (node (lf 7852204053) (lf 8264961092519480180776) (lf 7852204053) (lf 7852204053)) (node (lf 100949364644900102929432590) (lf 1062937482117349384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 1099008062188847212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1810581) (lf 13087752250) (lf 1810581) (lf 1810581)) (node (lf 138001260109995) (lf 7600977394952135344186) (lf 138001260109995) (lf 138001260109995)) (node (lf 9003002018649834406084) (lf 1153055654153191432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 140750642249764) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31339370061833) (lf 1144021520621748288) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047669808) (lf 14161281060) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794717) (lf 6494019607249497178132) (lf 794717) (lf 794717)) (node (lf 1153056760108089528) (lf 1153024870108856362) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 8560226100085774745656) (lf 2617319431)) (node (lf 1071961176328683662) (lf 123159127523406) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 119311039013001) (lf 950373883201585212) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1044931881311469616) (lf 16040911015) (lf 16040911015))) (node (node (lf 149538950479886) (lf 3342697) (lf 1153052362329145452) (lf 149538950479886)) (node (lf 105015777091763) (lf 9371846801737359360040) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712209) (lf 6272640657369000624136) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 828755793682972708) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 8191210140627843072142) (lf 17047249022) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575917) (lf 8265069192104676802624) (lf 4362575917) (lf 4362575917)) (node (lf 1777863) (lf 1062927584633061390) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 1153014974235623462) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1044931881915957384) (lf 109961766567966) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 141300197728433) (lf 116012436684880) (lf 141300197728433) (lf 141300197728433)) (node (lf 2089183) (lf 7674647256766074994708) (lf 2089183) (lf 2089183)) (node (lf 1711434936395595868) (lf 6936777509209513541680) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 4899020805) (lf 3391803) (lf 8560172059089269456956) (lf 4899020805)) (node (lf 16174686377) (lf 8855193846986918133790) (lf 16174686377) (lf 16174686377)) (node (lf 13893197963) (lf 140752455188542) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 1044936279357980728) (lf 15638257833) (lf 15638257833))) (node (node (lf 116558232961156) (lf 3539313) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 7379535393577343860780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223433) (lf 6936768480020026228744) (lf 6510223433) (lf 6510223433)) (node (lf 16175194319) (lf 1071953475719790628) (lf 16175194319) (lf 16175194319))) (node (node (lf 1368103) (lf 918826693899681832) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 8855365009061525962828) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288969) (lf 1153025967741452302) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1153024869840420902) (lf 2023543) (lf 2023543))) (node (node (lf 8633913990596238000266) (lf 131952670539816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1613893) (lf 122607492284452) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 1153025968144105492) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358887615) (lf 1153024870511509552) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1153052358302613552) (lf 1335429)) (node (lf 15906250925) (lf 139650191573046) (lf 15906250925) (lf 15906250925)) (node (lf 6912860231) (lf 1044957720237375526) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 130852622024740) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3359055) (lf 8707800055974254477374) (lf 13624270987)) (node (lf 7852204083) (lf 9371810767442782191646) (lf 7852204083) (lf 7852204083)) (node (lf 14832771277) (lf 6936642379230459625480) (lf 14832771277) (lf 14832771277)) (node (lf 15906726091) (lf 1062957274937262148) (lf 15906726091) (lf 15906726091))) (node (node (lf 10805797013) (lf 10603487262) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559987) (lf 7822284278442500816950) (lf 105016045559987) (lf 105016045559987)) (node (lf 1745107) (lf 1153024867827154952) (lf 1745107) (lf 1745107)) (node (lf 13577312605488242360368) (lf 936852081955274788) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31339370061863) (lf 954865386523361338) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551833759) (lf 116009215361044) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827019) (lf 140748226986004) (lf 1827019) (lf 1827019)) (node (lf 17248985273) (lf 8707664936990316838954) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 9003074055346641010738) (lf 2483200005)) (node (lf 12819193999) (lf 112163608428616) (lf 12819193999) (lf 12819193999)) (node (lf 128106595147973) (lf 1044957720908464176) (lf 128106595147973) (lf 128106595147973)) (node (lf 1099008067021611204) (lf 855777398426681386) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 113810124955787) (lf 3440993) (lf 8707908152260916215888) (lf 113810124955787)) (node (lf 7852040213) (lf 7379562412976084877352) (lf 7852040213) (lf 7852040213)) (node (lf 114912858300559) (lf 747672307484622856) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 765703198936973348) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 9371873833230728282170) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729159) (lf 765699907113009166) (lf 729159) (lf 729159)) (node (lf 132507057660081) (lf 140751447654436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101716705222823) (lf 1144026468625399884) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691421857) (lf 116009886548010) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305045) (lf 9002776801278559600660) (lf 15101305045) (lf 15101305045)) (node (lf 1007731) (lf 8560172049193664806954) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 1153049060304551992) (lf 9597689991)) (node (lf 4362477613) (lf 131955623329876) (lf 4362477613) (lf 4362477613)) (node (lf 7969930299079227113608) (lf 1062965523153518652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 140749300826160) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 9371864816135868874792) (lf 105015777091751) (lf 105015777091751)) (node (lf 5436465229) (lf 7010510420318724866056) (lf 5436465229) (lf 5436465229)) (node (lf 110621361578709332567834702) (lf 1044928579017981988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 15101075617) (lf 819744752982736926) (lf 15101075617) (lf 15101075617)) (node (lf 12685107373) (lf 9371900858127027437632) (lf 12685107373) (lf 12685107373)) (node (lf 2023635) (lf 8707628892800135020558) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 7010555472807673069606) (lf 16846348531) (lf 16846348531))) (node (node (lf 32438613270539) (lf 123155906297886) (lf 32438613270539) (lf 32438613270539)) (node (lf 141300197695649) (lf 129757338665068) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517712) (lf 6936804515414115024916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711431637323710524) (lf 6936804530807277813808) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 110512261111941) (lf 3408193) (lf 8560226102284798001212) (lf 110512261111941)) (node (lf 132504104607913) (lf 7379472335485979164702) (lf 132504104607913) (lf 132504104607913)) (node (lf 59928551710789) (lf 1062965524495695952) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388457) (lf 140749837697080) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282159251) (lf 3449251) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 123709085573325) (lf 8560081958509419560968) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 846774590507466788) (lf 16040911055) (lf 16040911055))) (node (node (lf 88859811120682653817520134) (lf 878301994438541356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691405471) (lf 8265096221399022469198) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272265) (lf 1153035863346249742) (lf 15101272265) (lf 15101272265)) (node (lf 2089207) (lf 8560226090190170095654) (lf 2089207) (lf 2089207))) (node (node (lf 59926672416811) (lf 105564659515436) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115943859833552900) (lf 122608163455012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1153049057888632852) (lf 1892581) (lf 1892581)) (node (lf 140204310388927) (lf 1153025970023153712) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 8707691962986127622194) (lf 1335431)) (node (lf 12819243179) (lf 113262180548666) (lf 12819243179) (lf 12819243179)) (node (lf 15503843527) (lf 1004406082405629994) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 801732003874881574) (lf 7047258149) (lf 7047258149))) (node (node (lf 1679499) (lf 3473749) (lf 8707908142365311565886) (lf 1679499)) (node (lf 3422855189) (lf 8855355976573503766558) (lf 3422855189) (lf 3422855189)) (node (lf 15906480325) (lf 765699906710355976) (lf 15906480325) (lf 15906480325)) (node (lf 16040943787) (lf 1062963872007028816) (lf 16040943787) (lf 16040943787))) (node (node (lf 1548443) (lf 11275624488) (lf 1548443) (lf 1548443)) (node (lf 138001394393267) (lf 7379562422871689527354) (lf 138001394393267) (lf 138001394393267)) (node (lf 1744981) (lf 8707718961494147710984) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 1098981670956531748) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 57728185999399) (lf 1080971125435793466) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260921) (lf 950352989795991572) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056403) (lf 828743699055018004) (lf 2056403) (lf 2056403)) (node (lf 17248887001) (lf 9002839863767970807850) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 7231970454783723536440) (lf 10000343173)) (node (lf 16040583335) (lf 131954818023496) (lf 16040583335) (lf 16040583335)) (node (lf 128106595147913) (lf 140751649767472) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 1071950180540858410) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892706439) (lf 3539297) (lf 9003074071839315427408) (lf 13892706439)) (node (lf 31339772796967) (lf 8265006128515753967656) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405532717255) (lf 846751500763168776) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 855775192826560548) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960982613777367054) (lf 14228676692) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575931) (lf 7600959383852160712768) (lf 4362575931) (lf 4362575931)) (node (lf 679959) (lf 846764700405825550) (lf 679959) (lf 679959)) (node (lf 141303419117745) (lf 1071986461069115428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 128105521160359) (lf 1144037463741677664) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197744825) (lf 116010423418930) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810645) (lf 6936768486617095995412) (lf 1810645) (lf 1810645)) (node (lf 8523833403) (lf 8781587021274110623786) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 1153055657374416952) (lf 10134610055)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560262142083443753096) (lf 140751649865788) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 936846589766008882) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3244399) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 9371873823335123632168) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223439) (lf 1153012773199069192) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541540430) (lf 801737494051029028) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 352291) (lf 878307491057238046) (lf 352291) (lf 352291)) (node (lf 35738356244535) (lf 8265060189303468556360) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826967) (lf 6936804512115580141582) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 6936804525309719674918) (lf 2007157) (lf 2007157))) (node (node (lf 10994736881380117200906) (lf 100066832859176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9445602264933595545760) (lf 17181597856) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345474257) (lf 1153022669609173012) (lf 141302345474257) (lf 141302345474257)) (node (lf 14093884496544902398014) (lf 1153022671488221232) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 900812293645844612) (lf 3547567) (lf 1153035866433257532) (lf 900812293645844612)) (node (lf 102816619585683) (lf 7379517371482252951582) (lf 102816619585683) (lf 102816619585683)) (node (lf 12249052440094493458500) (lf 1062977069569114216) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175145161) (lf 1044938478381236284) (lf 16175145161) (lf 16175145161))) (node (node (lf 819742003734659206) (lf 3391869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543145) (lf 7600977387255553949740) (lf 4362543145) (lf 4362543145)) (node (lf 132506252353743) (lf 6936777487219280986120) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 1098976173398310948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15503532199) (lf 1008913530458210348) (lf 15503532199) (lf 15503532199)) (node (lf 140200686117047) (lf 116009215262728) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007709) (lf 87970862628884) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 1153049059096592422) (lf 16577880247) (lf 16577880247))) (node (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377215173) (lf 127557509644324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1153055654958497812) (lf 1876131) (lf 1876131)) (node (lf 9445881518900173848766) (lf 1153029268558086192) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 90117) (lf 141304358904033) (lf 1153035865627951152) (lf 90117)) (node (lf 11879686315) (lf 105565330604086) (lf 11879686315) (lf 11879686315)) (node (lf 8412670172896167502018) (lf 134155384815652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 101165807632420) (lf 1990891) (lf 1990891))) (node (node (lf 2885902347) (lf 3342661) (lf 9003074060844199149628) (lf 2885902347)) (node (lf 1089973376620322978) (lf 7600896314765679738910) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 130306155323595) (lf 140753327775852) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 936853186835775550) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 9372026947921477763116) (lf 1531963) (lf 1531963)) (node (lf 1008921229322191048) (lf 7010609499510527197192) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856716849) (lf 1044936275599491108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 127005875298439) (lf 878307492667850806) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015911309471) (lf 1004399483054063624) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 828750302298963988) (lf 1007643) (lf 1007643)) (node (lf 16577896681) (lf 7231916403891613597738) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1335443) (lf 3457297) (lf 8707709977384637136946) (lf 1335443)) (node (lf 16040468647) (lf 109964048269376) (lf 16040468647) (lf 16040468647)) (node (lf 44535120453701) (lf 1004403883784994864) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1044926383753330726) (lf 6778560549) (lf 6778560549))) (node (node (lf 1679533) (lf 3359067) (lf 1153052359242137662) (lf 1679533)) (node (lf 7852236857) (lf 9372026940224896368670) (lf 7852236857) (lf 7852236857)) (node (lf 100949364644900102929465414) (lf 855771899257929736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 1071984265401319528) (lf 7584194661) (lf 7584194661))) (node (node (lf 1810593) (lf 13087719478) (lf 1810593) (lf 1810593)) (node (lf 105015911211163) (lf 9371810782835944980538) (lf 105015911211163) (lf 105015911211163)) (node (lf 134704738771141) (lf 8781695088973470040072) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363505) (lf 140750239547428) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338833158153) (lf 1008911880586788928) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 140751649538068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9224371956932425629850) (lf 1098959680723779604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153056760913526968) (lf 8707709972986590625834) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9002857885863061717048) (lf 1105927)) (node (lf 1071953479747289230) (lf 131955086458956) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 119310502109321) (lf 1044957721445335096) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 846773497706807344) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219407) (lf 3211625) (lf 1153051262549065832) (lf 5436219407)) (node (lf 34638307581975) (lf 7822320299542938452008) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125297806) (lf 1062924286098178056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 140748628738084) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8191075032088930599054) (lf 16107044931) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094124077) (lf 8855355995265201438784) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038938879508502) (lf 140748226936846) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464106941382832) (lf 6494019617145101828134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 128105521160329) (lf 100066161770526) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115557171361) (lf 122608164274236) (lf 106115557171361) (lf 106115557171361)) (node (lf 778271) (lf 6789203541226405904404) (lf 778271) (lf 778271)) (node (lf 16846250171) (lf 1153051258388316202) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 9002866895261339729980) (lf 7305658333200028598407)) (node (lf 12953460909) (lf 7600815249972386922526) (lf 12953460909) (lf 12953460909)) (node (lf 13893214411) (lf 1062965523287736382) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 846777895753318456) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243039678052057092) (lf 3457393) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135801968418983) (lf 6863008545114027376684) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510223437) (lf 8707628889501600137224) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 936845484885409828) (lf 16175194343) (lf 16175194343))) (node (node (lf 24741763391493) (lf 1144021518340046878) (lf 24741763391493) (lf 24741763391493)) (node (lf 69823350956063) (lf 8855446071655795523656) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777753) (lf 8781496933888400261134) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 8560136018197622521894) (lf 16443662549) (lf 16443662549))) (node (node (lf 129205167038635) (lf 113260972589096) (lf 129205167038635) (lf 129205167038635)) (node (lf 1614019) (lf 116010288283684) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 9002857866071852417044) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358985967) (lf 8707709976285125509168) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1106053) (lf 1157564758318907584) (lf 8781713125362212110384) (lf 1106053)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (node (lf 8412670172895966150788) (lf 1004399485067329574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 114359947362340) (lf 1990819) (lf 1990819))) (node (node (lf 1400971) (lf 3391821) (lf 7674728344649111994430) (lf 1400971)) (node (lf 4094107699) (lf 7600923336363444011038) (lf 4094107699) (lf 4094107699)) (node (lf 15906480331) (lf 6936615357632695353352) (lf 15906480331) (lf 15906480331)) (node (lf 7181262891) (lf 1098982773421408318) (lf 7181262891) (lf 7181262891))) (node (node (lf 12550660251) (lf 3473791) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 7600896327959819272246) (lf 34638576115755) (lf 34638576115755)) (node (lf 1080987069898653896) (lf 8707709954294892953608) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 140749836845092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31338833174565) (lf 878307492936286266) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866527) (lf 1044951121154342920) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 1062937482922655764) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 8781442906086034505770) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 9002866889763781591090) (lf 1409359877)) (node (lf 12819194023) (lf 123158187999296) (lf 12819194023) (lf 12819194023)) (node (lf 57729796874249) (lf 950373882396278832) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 801734202898137130) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497671) (lf 3318163) (lf 9003056050843736145988) (lf 2080497671)) (node (lf 4093943829) (lf 7084387486198430908456) (lf 4093943829) (lf 4093943829)) (node (lf 100949364644899552838074382) (lf 1071944681372106760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 140753327358060) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832607381) (lf 12886237248) (lf 14832607381) (lf 14832607381)) (node (lf 7010609527555859234970) (lf 8265060181606887161914) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8117540287063797563540) (lf 720657313769357326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 1044949469739221028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57728186064937) (lf 1008918477656555596) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187618913452080) (lf 10738196516) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6241820749) (lf 6789167512429386874900) (lf 6241820749) (lf 6241820749)) (node (lf 1153055660596461752) (lf 8707718980185845383210) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 8707800052675719594040) (lf 4764803079)) (node (lf 1450033) (lf 131955220676686) (lf 1450033) (lf 1450033)) (node (lf 128107132035209) (lf 1004417078730031164) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1062946279820984368) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023082331226120) (lf 3178861) (lf 1153055660864077932) (lf 1225023082331226120)) (node (lf 101717107957927) (lf 7600977385056530694184) (lf 101717107957927) (lf 101717107957927)) (node (lf 44535523156041) (lf 6494001586253917896712) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 846770192460890148) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 756694358199435294) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499757) (lf 8855365002464456196160) (lf 499757) (lf 499757)) (node (lf 2023641) (lf 140747018108942) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 6567833615037838524454) (lf 16577896691) (lf 16577896691))) (node (node (lf 1044936279962468488) (lf 112160789856286) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 141300197728417) (lf 122609506451536) (lf 141300197728417) (lf 141300197728417)) (node (lf 1826975) (lf 8707664924895688933396) (lf 1826975) (lf 1826975)) (node (lf 1711434936395595836) (lf 8707664940288851722288) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 4899282953) (lf 3506491) (lf 8707746011679214305340) (lf 4899282953)) (node (lf 16174817457) (lf 9371702681051725103134) (lf 16174817457) (lf 16174817457)) (node (lf 8634004080183119200394) (lf 950373883738456132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 1062950677867495480) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7527109346167288709164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7583965257) (lf 7010555456314998652936) (lf 7583965257) (lf 7583965257)) (node (lf 17114718443) (lf 1098975073886666788) (lf 17114718443) (lf 17114718443))) (node (node (lf 10846928731713944436742) (lf 927833893154439208) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 69823216672799) (lf 8855446073854818779212) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272277) (lf 1153029266276384782) (lf 15101272277) (lf 15101272277)) (node (lf 8523800691) (lf 8560145025396877279270) (lf 8523800691) (lf 8523800691))) (node (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 116010825220132) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 8560226080294565445652) (lf 843877) (lf 843877)) (node (lf 140204578889967) (lf 8560145030894435418160) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1153055656837546032) (lf 1597573)) (node (lf 15906349229) (lf 105565599039546) (lf 15906349229) (lf 15906349229)) (node (lf 13893181639) (lf 1004399485335765034) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 134151156957220) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3457359) (lf 8781587032269226901566) (lf 11476885643)) (node (lf 4094058533) (lf 8855337962174994251806) (lf 4094058533) (lf 4094058533)) (node (lf 15906513101) (lf 7674512142180183867400) (lf 15906513101) (lf 15906513101)) (node (lf 15906726059) (lf 1071964474192019524) (lf 15906726059) (lf 15906726059))) (node (node (lf 1319067) (lf 10940039198) (lf 1319067) (lf 1319067)) (node (lf 105016045559979) (lf 9371810780636921724982) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728707) (lf 7231979435594699227144) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 1044938474622779428) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 26940786663433) (lf 1008908582051905594) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325151) (lf 122606285127700) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 765693303332306964) (lf 2056415) (lf 2056415)) (node (lf 16443580633) (lf 1153019372550635562) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 1153051258925187122) (lf 4630683653)) (node (lf 16040583339) (lf 113263120072776) (lf 16040583339) (lf 16040583339)) (node (lf 110514274869385) (lf 1062965522348212272) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 936842191719497770) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892706443) (lf 3473761) (lf 8781695128555888640080) (lf 13892706443)) (node (lf 11363716799950966112276) (lf 7527136365566029725736) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 131405666967751) (lf 765686706262540296) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 792724797103849508) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10551960965571011592206) (lf 13691543628) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224218816401005428890) (lf 8855446063959214129210) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 974937) (lf 792721504877281294) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 1062977062656868388) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 97318121824393) (lf 1144027565989544014) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744829) (lf 122606956314666) (lf 141300197744829) (lf 141300197744829)) (node (lf 15101305037) (lf 1153014973027663892) (lf 15101305037) (lf 15101305037)) (node (lf 1007723) (lf 1153029268155433002) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 9003074058645175894072) (lf 10134560903)) (node (lf 62126769446957) (lf 139652204838996) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560226109437932765320) (lf 1062972120223285308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 828760198708920370) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 7822347321140702724136) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 1062942977795899428) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 123158188531870) (lf 878301993499017246) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953559213) (lf 8855446067257749012544) (lf 12953559213) (lf 12953559213)) (node (lf 1728663) (lf 1153014972625010702) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 7674638259462424887334) (lf 16577880243) (lf 16577880243))) (node (node (lf 10994520700901422022666) (lf 131951999451166) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 141300197630113) (lf 130856044986478) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457348696) (lf 7674674278363839266836) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 7674674293757002055728) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92368171745412) (lf 3473729) (lf 8707800054874742849596) (lf 92368171745412)) (node (lf 1080969475564863656) (lf 7527046288075924013086) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 59928820162629) (lf 1071972723750453328) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 855787294031331388) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 4362543159) (lf 7600959372857044434988) (lf 4362543159) (lf 4362543159)) (node (lf 132505178595533) (lf 8707655911099364409352) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718415) (lf 855781789896425508) (lf 17114718415) (lf 17114718415))) (node (node (lf 10847144912192639614982) (lf 900827139401121836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200686117051) (lf 8855446074954330406990) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843417) (lf 1153049057485979662) (lf 1843417) (lf 1843417)) (node (lf 2023655) (lf 1153035864956862502) (lf 2023655) (lf 2023655))) (node (node (lf 33538124898341) (lf 109962706092076) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111747322053) (lf 122608297689124) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 9003074038853966594068) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106334) (lf 7674728336952530599984) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 9002839868166017318962) (lf 1597575)) (node (lf 11879669903) (lf 116560715481146) (lf 11879669903) (lf 11879669903)) (node (lf 13893165191) (lf 1062965521945559082) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 828753601639153702) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734475) (lf 3490133) (lf 8781695118660283990078) (lf 13758734475)) (node (lf 7852154917) (lf 9371864810638310735902) (lf 7852154917) (lf 7852154917)) (node (lf 15906611405) (lf 792721504474628104) (lf 15906611405) (lf 15906611405)) (node (lf 16846250155) (lf 1071971071261786192) (lf 16846250155) (lf 16846250155))) (node (node (lf 1319061) (lf 13087604776) (lf 1319061) (lf 1319061)) (node (lf 103916399583387) (lf 7527136375461634375738) (lf 103916399583387) (lf 103916399583387)) (node (lf 64327135043605) (lf 1153025967338799112) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 140750105313316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 57727112241161) (lf 1144016570873266234) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260913) (lf 950357387842568212) (lf 35738356260913) (lf 35738356260913)) (node (lf 1728667) (lf 846758097832935444) (lf 1728667) (lf 1728667)) (node (lf 17248886969) (lf 7010609518202224869418) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 7674692312553558081592) (lf 13221568645)) (node (lf 16040386703) (lf 139651399532616) (lf 16040386703) (lf 16040386703)) (node (lf 119311039013061) (lf 140752455073840) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 1098971778305130538) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892837519) (lf 3162467) (lf 1153051260938453072) (lf 13892837519)) (node (lf 34638441930791) (lf 8855301938875533361192) (lf 34638441930791) (lf 34638441930791)) (node (lf 113813078204559) (lf 855758700152127496) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 936839987327189028) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86441664369572064459407374) (lf 15033720928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026797) (lf 8265042170506912530496) (lf 35738222026797) (lf 35738222026797)) (node (lf 778263) (lf 855771899660582926) (lf 778263) (lf 778263)) (node (lf 9445818464107210014928) (lf 1099008059235991588) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 128104447402121) (lf 1144046257687216240) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691323553) (lf 122607493185586) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810637) (lf 7674638249566820237332) (lf 1810637) (lf 1810637)) (node (lf 17114816755) (lf 1153035865225297962) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 7231979464182001549372) (lf 11208351879)) (node (lf 7583703081) (lf 6862945487022662680606) (lf 7583703081) (lf 7583703081)) (node (lf 1663051) (lf 140750105600060) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 1044932980823097394) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 8265096200508301541416) (lf 105015642841255) (lf 105015642841255)) (node (lf 7583965263) (lf 6936741458422261956616) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735787) (lf 828759092217905188) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1368227) (lf 918841536971112478) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 8855355999663247949896) (lf 35738356244511) (lf 35738356244511)) (node (lf 2023623) (lf 7231970431693979353102) (lf 2023623) (lf 2023623)) (node (lf 7852679253) (lf 7674674288259443916838) (lf 7852679253) (lf 7852679253))) (node (node (lf 12550774955) (lf 102265856147496) (lf 12550774955) (lf 12550774955)) (node (lf 9445602264933595480224) (lf 17181696160) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345441489) (lf 7010609506107596963860) (lf 141302345441489) (lf 141302345441489)) (node (lf 14093884496544365527102) (lf 7010609521500759752752) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 109962438189190) (lf 3178821) (lf 8707908141265799938108) (lf 109962438189190)) (node (lf 133603213631667) (lf 9371765731446508404766) (lf 133603213631667) (lf 133603213631667)) (node (lf 12249124497688531386436) (lf 1071984268823871592) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175145129) (lf 1062952876890751036) (lf 16175145129) (lf 16175145129))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 8265060173910305767468) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556937) (lf 6936804508817045258248) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 140749434142756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100616656707719) (lf 1080971124496269356) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 116007603830792) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 747685509006147604) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 1153051258119880742) (lf 17114783975) (lf 17114783975))) (node (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 127558314950692) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 91270202834980) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 8560226095687728234544) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 17248952545) (lf 8707908134668730171440) (lf 90119)) (node (lf 130304007577771) (lf 109963377180726) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 17181597732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 103364830920740) (lf 1925315) (lf 1925315))) (node (node (lf 5033517067) (lf 3375433) (lf 1153051259596275772) (lf 5033517067)) (node (lf 1089971177395601554) (lf 8855274911780210950174) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14027432139) (lf 140753327874156) (lf 14027432139) (lf 14027432139)) (node (lf 7449976939) (lf 1044939577892864062) (lf 7449976939) (lf 7449976939))) (node (node (lf 1532059) (lf 3383707) (lf 1532059) (lf 1532059)) (node (lf 34638710399027) (lf 7084387493895012302902) (lf 34638710399027) (lf 34638710399027)) (node (lf 1080978823360118984) (lf 7231970428395444469768) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695761) (lf 1062950674377408548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8486322021408760414342) (lf 918841538581725238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866551) (lf 1004403881100640264) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 846764700808478740) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896633) (lf 7674638261661448142890) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1597587) (lf 3490065) (lf 9002857882564526833714) (lf 1597587)) (node (lf 12819243151) (lf 112163071557696) (lf 12819243151) (lf 12819243151)) (node (lf 57729796874309) (lf 950362887279837232) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1062940782262845478) (lf 15906709733) (lf 15906709733))) (node (node (lf 112161729888388) (lf 3391835) (lf 1153055657777070142) (lf 112161729888388)) (node (lf 3825508373) (lf 7084369471799921393704) (lf 3825508373) (lf 3825508373)) (node (lf 100948774286038799349235726) (lf 936836692550746120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194637) (lf 140753058922600) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832607393) (lf 12482723875) (lf 14832607393) (lf 14832607393)) (node (lf 138001528610987) (lf 7822320309438543102010) (lf 138001528610987) (lf 138001528610987)) (node (lf 134704738771093) (lf 1153049057083326472) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507191877809) (lf 936856480001851428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 57728185999397) (lf 1008913531800387648) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 140752454844436) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 140747420762132) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913395896) (lf 8781496949281563050026) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 1153024871048380472) (lf 1006706695)) (node (lf 1071961176731369614) (lf 139651667968076) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 128106595131529) (lf 1004407183125233724) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 855780696961564720) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436219401) (lf 3228009) (lf 1153052362060709992) (lf 5436219401)) (node (lf 65425170161703) (lf 8265042157312772997160) (lf 65425170161703) (lf 65425170161703)) (node (lf 8781650092566125265038) (lf 1071931485487136776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218401956012) (lf 792726996127137828) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 8191210140627843104918) (lf 16107724912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575917) (lf 9371864829330008408128) (lf 4362575917) (lf 4362575917)) (node (lf 1777875) (lf 765690004797423630) (lf 1777875) (lf 1777875)) (node (lf 9445818463007429755056) (lf 6936741474914936373286) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 828759099802173576) (lf 102265185058846) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197728441) (lf 122608298491966) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843423) (lf 6936777493816350752788) (lf 1843423) (lf 1843423)) (node (lf 1144052310303654074) (lf 1153055656434892842) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1122313) (lf 3506487) (lf 1153025970828460092) (lf 1122313)) (node (lf 16174686381) (lf 7822176178857304195102) (lf 16174686381) (lf 16174686381)) (node (lf 15772262603) (lf 1071972722542493758) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 855785095008075832) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14295408787) (lf 3482023) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 7600878308063751618604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7583965261) (lf 1153014972222357512) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 1044931877552914468) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6778363941) (lf 819747502097350696) (lf 6778363941) (lf 6778363941)) (node (lf 34638576148511) (lf 9371954905720602493000) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288981) (lf 1153024868229808142) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 8707709970787567370278) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550758539) (lf 116559507521576) (lf 12550758539) (lf 12550758539)) (node (lf 1630403) (lf 122607358050340) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 1153024868632461332) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304358985919) (lf 8781496952580097933360) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 9003074054247129382960) (lf 1138821)) (node (lf 12685025453) (lf 123157516910646) (lf 12685025453) (lf 12685025453)) (node (lf 1630279) (lf 950362886608748582) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 127554087092260) (lf 1597603) (lf 1597603))) (node (node (lf 1663115) (lf 3457357) (lf 8560172060188781084734) (lf 1663115)) (node (lf 3825623077) (lf 7822284265248361283614) (lf 3825623077) (lf 3825623077)) (node (lf 130306155323589) (lf 1152999579059339272) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 140750240350270) (lf 16040960235) (lf 16040960235))) (node (node (lf 12550627475) (lf 3506559) (lf 12550627475) (lf 12550627475)) (node (lf 34638576050203) (lf 7822257256844736544822) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728595) (lf 8781496930589865377800) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 855787287454646308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 22542605918217) (lf 900827140340645946) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 1044957718224109576) (lf 12819292319) (lf 12819292319)) (node (lf 2056413) (lf 1071944682177413140) (lf 2056413) (lf 2056413)) (node (lf 17248985321) (lf 1153018273038991402) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 1153025970157371442) (lf 2483101701)) (node (lf 11476983951) (lf 131954281152576) (lf 11476983951) (lf 11476983951)) (node (lf 99135754527527676485877768) (lf 1004417077924724784) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 828755800662409258) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 3375457) (lf 1153051260133146692) (lf 5301854223)) (node (lf 7852236837) (lf 8855274917277769089064) (lf 7852236837) (lf 7852236837)) (node (lf 114912858300615) (lf 1098966279136378888) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 140753461575790) (lf 7315497005) (lf 7315497005))) (node (node (lf 1810621) (lf 13087801408) (lf 1810621) (lf 1810621)) (node (lf 9224227824150620029098) (lf 9371864826031473524794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003002018649834406036) (lf 1153002877996924942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347153) (lf 1062963868517138468) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 57727649128457) (lf 1008918479804039244) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691421881) (lf 14966587428) (lf 106115691421881) (lf 106115691421881)) (node (lf 761941) (lf 6936741465019331723284) (lf 761941) (lf 761941)) (node (lf 2056315) (lf 1153025969620500522) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 1153035866164822072) (lf 2617368583)) (node (lf 35737416605737) (lf 139651802185806) (lf 35737416605737) (lf 35737416605737)) (node (lf 128107668906121) (lf 1044951124644003900) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1071953479075741744) (lf 15503777959) (lf 15503777959))) (node (node (lf 149538950479880) (lf 3195245) (lf 1153055660998295662) (lf 149538950479880)) (node (lf 101717107957911) (lf 8265060171711282511912) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412365) (lf 6789149491433807593480) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574823) (lf 855777391849848868) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12953329823) (lf 774708756708950046) (lf 12953329823) (lf 12953329823)) (node (lf 106115557187757) (lf 9371873836529263165504) (lf 106115557187757) (lf 106115557187757)) (node (lf 1777815) (lf 6936723447322287325198) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 6789194543922755797030) (lf 16846332147) (lf 16846332147))) (node (node (lf 1044936280432255112) (lf 113260301500446) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 106115288670369) (lf 127557510103144) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 9002812830075578630164) (lf 1843297) (lf 1843297)) (node (lf 1711434936395464764) (lf 9002812845468741419056) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 8781532987974186729532) (lf 9740205152082650513412)) (node (lf 132503030833321) (lf 6715389548831227346974) (lf 132503030833321) (lf 132503030833321)) (node (lf 1679437) (lf 140751649931332) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1071957877122252856) (lf 16175145189) (lf 16175145189))) (node (node (lf 3691241495) (lf 3424627) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 8855274919476792344620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7584096337) (lf 7231916385199915925512) (lf 7584096337) (lf 7584096337)) (node (lf 16040943823) (lf 140749299908644) (lf 16040943823) (lf 16040943823))) (node (node (lf 10847144912192706764834) (lf 1008898686447255592) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691405495) (lf 9371954907919625748556) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564368585) (lf 8707800029585975410702) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 8707718977986822127654) (lf 8523800631) (lf 8523800631))) (node (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 122607894986788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 8707800032884510294036) (lf 876647) (lf 876647)) (node (lf 140204578889919) (lf 8707718983484380266544) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 6936804531906789441586) (lf 1138823)) (node (lf 1062952877965025450) (lf 109963645616186) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15503794375) (lf 950360687853895722) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 17181179940) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3539279) (lf 9002947961154144174142) (lf 13624500363)) (node (lf 4094058517) (lf 9371846796239801221150) (lf 4094058517) (lf 4094058517)) (node (lf 130306960629957) (lf 87970057322504) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 140750643003460) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269909) (lf 10603749406) (lf 1269909) (lf 1269909)) (node (lf 138001528627387) (lf 7600977392753112088630) (lf 138001528627387) (lf 138001528627387)) (node (lf 1990867) (lf 7674701293364533772296) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 1062952873400696868) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 57727649128487) (lf 1008913531397734458) (lf 57727649128487) (lf 57727649128487)) (node (lf 9371810785588751548574) (lf 116008409137172) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826971) (lf 792714901499183124) (lf 1826971) (lf 1826971)) (node (lf 16443580601) (lf 6936804527508742930474) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 1153055656971763762) (lf 4630814725)) (node (lf 16040419471) (lf 116561655005256) (lf 16040419471) (lf 16040419471)) (node (lf 128107132035271) (lf 1062972119417978928) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1044928582776586282) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 3490145) (lf 1153049061915164752) (lf 10671480967)) (node (lf 1499191) (lf 7600923341861002149928) (lf 1499191) (lf 1499191)) (node (lf 114912858267791) (lf 792708304429416456) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 828753594659684388) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551960982613777399830) (lf 13691805772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729111) (lf 801728704132038670) (lf 729111) (lf 729111)) (node (lf 141303419314353) (lf 1071984262045827108) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 128104984289447) (lf 1144030864524427348) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691389105) (lf 116010289201200) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843421) (lf 6567833605142233874452) (lf 1843421) (lf 1843421)) (node (lf 1007675) (lf 8560226092389193351210) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 1153051259327840312) (lf 11208302727)) (node (lf 7583703085) (lf 131956428636256) (lf 7583703085) (lf 7583703085)) (node (lf 8560262138234951729288) (lf 1098994320172548156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 846774597218435122) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 8265069178910537269288) (lf 135802505339063) (lf 135802505339063)) (node (lf 5436465225) (lf 8707610875103090622472) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666995278) (lf 1071950177184858148) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 303139) (lf 837759151492251678) (lf 303139) (lf 303139)) (node (lf 105565801365676) (lf 9372026958916594040896) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827015) (lf 6936768483318561112078) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 8560081975002093977638) (lf 16846315699) (lf 16846315699))) (node (node (lf 10994736881380184383522) (lf 139648580960286) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7121298999747529801888) (lf 134155385176180) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1585320401457348688) (lf 8707691946493453205524) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975227967) (lf 8560118009296671146032) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 109960357789828) (lf 3506497) (lf 8781587031169715273788) (lf 109960357789828)) (node (lf 1466419) (lf 6863008537417445982238) (lf 1466419) (lf 1466419)) (node (lf 59929625468997) (lf 140751650029648) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638241449) (lf 882808891795603516) (lf 15638241449) (lf 15638241449))) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 3825655849) (lf 8265042159511796252716) (lf 3825655849) (lf 3825655849)) (node (lf 123709085573321) (lf 1153018270757289992) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 936846584397053988) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282306727) (lf 918841537910636588) (lf 12282306727) (lf 12282306727)) (node (lf 12953575607) (lf 9371954909019137376334) (lf 12953575607) (lf 12953575607)) (node (lf 1777865) (lf 1153051256509267982) (lf 1777865) (lf 1777865)) (node (lf 2023607) (lf 8707908129171172032550) (lf 2023607) (lf 2023607))) (node (node (lf 59926403964965) (lf 112161729380396) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 116012436029476) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1153051256911921172) (lf 1990885) (lf 1990885)) (node (lf 9445881521099733975230) (lf 8560172052492199690288) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 1153022671622438962) (lf 1204363)) (node (lf 16040468651) (lf 123157785346106) (lf 16040468651) (lf 16040468651)) (node (lf 15503777927) (lf 1098994318964588586) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 846768000148668454) (lf 7315693605) (lf 7315693605))) (node (node (lf 1417349) (lf 3359063) (lf 1153049060707205182) (lf 1417349)) (node (lf 7852154901) (lf 8265069173412979130398) (lf 7852154901) (lf 7852154901)) (node (lf 8707854109071898132676) (lf 801728703729385480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1098992669026058320) (lf 15772246187) (lf 15772246187))) (node (node (lf 12684894357) (lf 11544059948) (lf 12684894357) (lf 12684894357)) (node (lf 138001394393259) (lf 7600923351756606799930) (lf 138001394393259) (lf 138001394393259)) (node (lf 102762974726248130400632900) (lf 8560226073697495678984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 1044939574134423588) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31339370061861) (lf 1144021520219095098) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 1004403881905946644) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056395) (lf 855765297221894164) (lf 2056395) (lf 2056395)) (node (lf 17248755897) (lf 7231970447087142141994) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1220741) (lf 3260709) (lf 8560136028093227171896) (lf 1220741)) (node (lf 16040583311) (lf 113263388508236) (lf 16040583311) (lf 16040583311)) (node (lf 128107132035269) (lf 950362887414054962) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 140748898172970) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394254614662) (lf 3195235) (lf 1153052360450097232) (lf 927828394254614662)) (node (lf 31339772698647) (lf 9371810772940340330536) (lf 31339772698647) (lf 31339772698647)) (node (lf 131405532717199) (lf 882780298319003656) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 1044926379994693668) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88521357582479) (lf 15033983072) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362575931) (lf 8855337980866691924032) (lf 4362575931) (lf 4362575931)) (node (lf 974919) (lf 936836692953399310) (lf 974919) (lf 974919)) (node (lf 9445818464107210014896) (lf 140753326932004) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 101716705222793) (lf 1144046259834699888) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197744817) (lf 116010826072120) (lf 141300197744817) (lf 141300197744817)) (node (lf 794719) (lf 8707655917696434176020) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 8707908131370195288106) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 7674701321951836094524) (lf 13355835527)) (node (lf 7583834161) (lf 7084306415907579953182) (lf 7583834161) (lf 7583834161)) (node (lf 5302231115) (lf 140752455172156) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960348811304) (lf 1071954578587369522) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 8855392010868080934952) (lf 105015642841239) (lf 105015642841239)) (node (lf 53331750395977) (lf 7231889363602151653384) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 846773490995822628) (lf 16175194347) (lf 16175194347))) (node (node (lf 1400995) (lf 954852741804097566) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 8855365006862502707272) (lf 69823350956091) (lf 69823350956091)) (node (lf 1630359) (lf 7674692289463813898254) (lf 1630359) (lf 1630359)) (node (lf 958579) (lf 8560118003799113007142) (lf 958579) (lf 958579))) (node (node (lf 11611234443) (lf 105564391079976) (lf 11611234443) (lf 11611234443)) (node (lf 9445602264933327044768) (lf 122606686879780) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123709622460577) (lf 7231970434992514236436) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884494345342271550) (lf 7231970450385677025328) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 109962438189188) (lf 3195205) (lf 8781695117560772362300) (lf 109962438189188)) (node (lf 133602945163411) (lf 7084387480700872769566) (lf 133602945163411) (lf 133602945163411)) (node (lf 12249124504285802504266) (lf 140753059340392) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789159081) (lf 1071960076145508412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3959676955) (lf 3473789) (lf 3959676955) (lf 3959676955)) (node (lf 12416639145) (lf 8855355984270085161004) (lf 12416639145) (lf 12416639145)) (node (lf 132505178579145) (lf 8560117987306438590472) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 846777889042399268) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282290311) (lf 1144021519279570988) (lf 12282290311) (lf 12282290311)) (node (lf 17114341567) (lf 122604673597448) (lf 17114341567) (lf 17114341567)) (node (lf 679963) (lf 765699907515662356) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 6567833617236861780010) (lf 17114783927) (lf 17114783927))) (node (node (lf 59927477755949) (lf 131952938975276) (lf 59927477755949) (lf 59927477755949)) (node (lf 125907571875973) (lf 129756532932644) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 93469226123300) (lf 1990887) (lf 1990887)) (node (lf 17249067249) (lf 8707800048277673082928) (lf 17249067249) (lf 17249067249)))))) (node (node (node (node (node (lf 155659) (lf 17248952513) (lf 8781695110963702595632) (lf 155659)) (node (lf 12684992683) (lf 112162400469046) (lf 12684992683) (lf 12684992683)) (node (lf 8412634141899923931268) (lf 17181696036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 104464342564900) (lf 1925283) (lf 1925283))) (node (node (lf 1171595) (lf 3424585) (lf 1153052359107919932) (lf 1171595)) (node (lf 1089973376418857106) (lf 9371783745845017919518) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 130305886871749) (lf 140753462091886) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 1062953976402378814) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671579283) (lf 3408255) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399019) (lf 7379535399074901999670) (lf 34638710399019) (lf 34638710399019)) (node (lf 1080987069898670284) (lf 7674692286165279014920) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695729) (lf 1071957873766367268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1384489) (lf 1144014371850010678) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 950362884595482632) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 855771900063236116) (lf 1827037) (lf 1827037)) (node (lf 17249001705) (lf 8560081977201117233194) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 1153024870645727282) (lf 7158066364012550996100)) (node (lf 16040583345) (lf 113262583201856) (lf 16040583345) (lf 16040583345)) (node (lf 44535120437257) (lf 1004406082808283184) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 140748629737510) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3440987) (lf 1153035866970128452) (lf 1171471)) (node (lf 7852204069) (lf 7600878305864728363048) (lf 7852204069) (lf 7852204069)) (node (lf 100949364644900102929465358) (lf 1044923083607834632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 1071986464424575084) (lf 7584194605) (lf 7584194605))) (node (node (lf 1548437) (lf 12483584058) (lf 1548437) (lf 1548437)) (node (lf 102816351084699) (lf 9371846811632964010042) (lf 102816351084699) (lf 102816351084699)) (node (lf 134704470204565) (lf 1153051256106614792) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 1044942872669356068) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 57727112224777) (lf 1080971125838446656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702576) (lf 10738098212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 7674593213570546450452) (lf 6510321741) (lf 6510321741)) (node (lf 1108019664322756792) (lf 9002857878166480322602) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 7674701319752812838968) (lf 1543577607)) (node (lf 1071961176731336846) (lf 116562057658446) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 128107668971721) (lf 950367286131720252) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 936845490254381104) (lf 16040911047) (lf 16040911047))) (node (node (lf 149538950201352) (lf 3309929) (lf 1153055660595642472) (lf 149538950201352)) (node (lf 93696104730989123407855638) (lf 8855337967672552390696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092016033906830) (lf 140746615455752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 801734195516096548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 8191210140627843104910) (lf 17046986878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 532541) (lf 7822347334334842257472) (lf 532541) (lf 532541)) (node (lf 1827033) (lf 846754799298052110) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 8560054953404329705510) (lf 1990771) (lf 1990771))) (node (node (lf 1044936280432255142) (lf 105563719991326) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 106115557105825) (lf 116011631378500) (lf 106115557105825) (lf 106115557105825)) (node (lf 1827023) (lf 7010564470111323176980) (lf 1827023) (lf 1827023)) (node (lf 7852630077) (lf 6789203556619568693296) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 4899020807) (lf 3359035) (lf 7674728343549600366652) (lf 4899020807)) (node (lf 12953460905) (lf 8264898036627138740254) (lf 12953460905) (lf 12953460905)) (node (lf 15772278987) (lf 1099000917376532542) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 936849888300892216) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295408773) (lf 3506545) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 8855256905078282829868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62128917192777) (lf 6789194527430081380360) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1062946276330831908) (lf 17114734831) (lf 17114734831))) (node (node (lf 88255274378863047984037892) (lf 837761900606865448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 8265069198701746569292) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973385289) (lf 8707718964792682594318) (lf 5973385289) (lf 5973385289)) (node (lf 134706416615636) (lf 8781496947082539794470) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 15772115115) (lf 123156577386536) (lf 15772115115) (lf 15772115115)) (node (lf 1663171) (lf 116010422517796) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 7674701299961603538964) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304358953151) (lf 9002857881465015205936) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1153051258790969392) (lf 1204357)) (node (lf 130304812916909) (lf 131953610063926) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302198343) (lf 950373881725190182) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 129753110380580) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3490125) (lf 8560226103384309628990) (lf 11476787339)) (node (lf 3825623061) (lf 8855301933377975222302) (lf 3825623061) (lf 3825623061)) (node (lf 14027432133) (lf 6789068426640514777096) (lf 14027432133) (lf 14027432133)) (node (lf 16846266603) (lf 936856485370658884) (lf 16846266603) (lf 16846266603))) (node (node (lf 12550627467) (lf 3539327) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9371783759039157452854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 696403) (lf 9002857859474782650376) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 882808885621522468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 57727112241189) (lf 918841538850160698) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325175) (lf 140751649439752) (lf 17114325175) (lf 17114325175)) (node (lf 1810587) (lf 1098966279941685268) (lf 1810587) (lf 1810587)) (node (lf 17248985305) (lf 6936777505910978658346) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 1153035865762168882) (lf 4630585349)) (node (lf 16040419495) (lf 139650862661696) (lf 16040419495) (lf 16040419495)) (node (lf 114912455614661) (lf 1044951123838697520) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 846770199171924010) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3408225) (lf 1153055658179723332) (lf 10671480971)) (node (lf 7852236821) (lf 9371783751342576058408) (lf 7852236821) (lf 7852236821)) (node (lf 131405666967755) (lf 140748226887688) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016382146554406048989228) (lf 140753864228980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 990895282853200020) (lf 13423108168) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227824150620029082) (lf 8265069188806141919290) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002017000365523092) (lf 87970459975694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347121) (lf 1098992666072973348) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 57728185999369) (lf 1080976073842098252) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691421873) (lf 116009618112550) (lf 106115691421873) (lf 106115691421873)) (node (lf 761933) (lf 8707628896098669903892) (lf 761933) (lf 761933)) (node (lf 1040507) (lf 7674728333653995716650) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 8707908139066776682552) (lf 4765048839)) (node (lf 3288703017) (lf 123159530176596) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443769540) (lf 1044957721713770556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1098975076840013872) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 8855355982071061905448) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843434573) (lf 6936723444023752441864) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 936842186350477348) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15100813471) (lf 878296495940796446) (lf 15100813471) (lf 15100813471)) (node (lf 12953559227) (lf 8855392024062220468288) (lf 12953559227) (lf 12953559227)) (node (lf 1728711) (lf 6936741461720796839950) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 6936768496512700645414) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400875) (lf 116558836432926) (lf 1400875) (lf 1400875)) (node (lf 141300197695665) (lf 129756533358700) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 1153019371074240532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711434935858593852) (lf 1153019372953288752) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 110512261111943) (lf 3375425) (lf 1153029269363392572) (lf 110512261111943)) (node (lf 132504104607917) (lf 6862963501421172195358) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388921925) (lf 1044951125986181200) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 1098979474886524984) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 9371783753541599313964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858317001) (lf 7674638242969750470664) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 828760191729549348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10847144904496058220550) (lf 1144006675268616232) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575611) (lf 9372026965513663807564) (lf 12953575611) (lf 12953575611)) (node (lf 1777877) (lf 8781587005880947834894) (lf 1777877) (lf 1777877)) (node (lf 2023667) (lf 1153025969352065062) (lf 2023667) (lf 2023667))) (node (node (lf 33538393350187) (lf 102266124582956) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115941660810297348) (lf 116011093688356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1153035863748902932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578824383) (lf 8781505959779352690736) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 7674674294856513683506) (lf 1204359)) (node (lf 11879669927) (lf 112162668904506) (lf 11879669927) (lf 11879669927)) (node (lf 13490512007) (lf 950362886877184042) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 792724804620124198) (lf 7047258181) (lf 7047258181))) (node (node (lf 1417355) (lf 3391829) (lf 1153035866567475262) (lf 1417355)) (node (lf 7852236851) (lf 8265060166213724373022) (lf 7852236851) (lf 7852236851)) (node (lf 14832738501) (lf 747685508200841224) (lf 14832738501) (lf 14832738501)) (node (lf 16040943819) (lf 1044949473497514064) (lf 16040943819) (lf 16040943819))) (node (node (lf 12684845205) (lf 13087522846) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648939) (lf 8265060179407863906358) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728659) (lf 8560145008904202862600) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 1071960072789655588) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31338833174537) (lf 1080966176089964602) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 122605478903828) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 801722100888141844) (lf 1728715) (lf 1728715)) (node (lf 16443449529) (lf 8707691958588081111082) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1122437) (lf 3178789) (lf 7010609525898806263864) (lf 1122437)) (node (lf 12819161231) (lf 123158724870216) (lf 12819161231) (lf 12819161231)) (node (lf 114912455614601) (lf 1071972721602969648) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1062942981286101034) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955783) (lf 3514795) (lf 8781713142954398154832) (lf 113810124955783)) (node (lf 34638441930803) (lf 7822284270745919422504) (lf 34638441930803) (lf 34638441930803)) (node (lf 131405666967695) (lf 828737101985251336) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 846767993437601828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960982613777399822) (lf 13826023502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 9372026955618059157562) (lf 1548349) (lf 1548349)) (node (lf 680007) (lf 828750301896310798) (lf 680007) (lf 680007)) (node (lf 132506789224625) (lf 140753058463780) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101716168335497) (lf 1080987068958376032) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691389089) (lf 122607358967856) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 6789194534027151147028) (lf 14832804045) (lf 14832804045)) (node (lf 8523833459) (lf 8707800044979138199594) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 1153052358839484472) (lf 13355786375)) (node (lf 4362477609) (lf 139653010145376) (lf 4362477609) (lf 4362477609)) (node (lf 8560262142083443769480) (lf 140750105501756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040680) (lf 855781796473192498) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013723795) (lf 3211631) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8855364989270316662824) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192783) (lf 8781397851398063046664) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573198) (lf 140748897206308) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 319523) (lf 878304192522305566) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7600977402648716738632) (lf 1564735) (lf 1564735)) (node (lf 2023647) (lf 7674638246268285353998) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 1153018272770555942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10994736873683535806474) (lf 94569274638376) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9445602264933595545776) (lf 17181179987) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457315920) (lf 9002839851673342902292) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529118) (lf 8707691961886615994416) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 900812293645844612) (lf 3522881) (lf 9002947960054632546364) (lf 900812293645844612)) (node (lf 3959873587) (lf 7084369466302363254814) (lf 3959873587) (lf 3959873587)) (node (lf 100344827939109294114947140) (lf 140752455336016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 936852087324147772) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159239) (lf 3375485) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 8855337969871575646252) (lf 35737953558569) (lf 35737953558569)) (node (lf 132505178595529) (lf 6789203534629336137736) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 1062947375842476068) (lf 1974385) (lf 1974385))) (node (node (lf 11342766215) (lf 927848737165393964) (lf 11342766215) (lf 11342766215)) (node (lf 106115691372703) (lf 9372026976508780085344) (lf 106115691372703) (lf 106115691372703)) (node (lf 761931) (lf 1153055654555844622) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 8781695105466144456742) (lf 17114783987) (lf 17114783987))) (node (node (lf 59927477723179) (lf 113261241024556) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713432342661) (lf 122609505796132) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1153052356423565332) (lf 1876163) (lf 1876163)) (node (lf 9445881521099197104318) (lf 8707746005082144538672) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335435) (lf 3375377) (lf 7010609522600271380530) (lf 1335435)) (node (lf 12819243175) (lf 131953878499386) (lf 12819243175) (lf 12819243175)) (node (lf 8486430125394151096454) (lf 140751649718314) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 855775199403425830) (lf 7852564549) (lf 7852564549))) (node (node (lf 1679493) (lf 3408215) (lf 8781713133058793504830) (lf 1679493)) (node (lf 4094107685) (lf 9371873817837565493278) (lf 4094107685) (lf 4094107685)) (node (lf 1695823) (lf 828750301493657608) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 140751448309840) (lf 1941613) (lf 1941613))) (node (node (lf 14832378005) (lf 13087637548) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762089264516544363790356) (lf 1153035862943596552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 1062953972912341028) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26940786647049) (lf 918841539252813888) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738222010417) (lf 950362885400789012) (lf 35738222010417) (lf 35738222010417)) (node (lf 1663131) (lf 936830091722522644) (lf 1663131) (lf 1663131)) (node (lf 15638143161) (lf 7674692304856976687146) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1613957) (lf 3309861) (lf 8707709980683172020280) (lf 1613957)) (node (lf 855780697633505422) (lf 116561923440716) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912455598217) (lf 140752455090226) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 801737501433020464) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288457225) (lf 3309923) (lf 1153055658985029712) (lf 3288457225)) (node (lf 65424767508519) (lf 7527172394363048755240) (lf 65424767508519) (lf 65424767508519)) (node (lf 8781650092566125297862) (lf 936823494652755976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 1062940778772611108) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 105014166282391) (lf 16107044899) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094124077) (lf 7600977398250670227520) (lf 4094124077) (lf 4094124077)) (node (lf 581655) (lf 1062937482520002574) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 140753461166116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 128105521225897) (lf 92369580261406) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197744801) (lf 122607895838776) (lf 141300197744801) (lf 141300197744801)) (node (lf 778319) (lf 9002803822876323872788) (lf 778319) (lf 778319)) (node (lf 17114816699) (lf 1153049059365027882) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 8560145037491505184828) (lf 11208417415)) (node (lf 11216124835161333661736) (lf 7379454321087469649950) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7181279307) (lf 950373883335802942) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960214593576) (lf 1098976176351641650) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5704425491) (lf 3375473) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322675) (lf 8855446054063609479208) (lf 135802505322675) (lf 135802505322675)) (node (lf 5436448841) (lf 7674611221371986198536) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 855780690384781348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1466531) (lf 1080953531370700830) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 9371873840927309676616) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023575) (lf 8560136005003482988558) (lf 2023575) (lf 2023575)) (node (lf 7852679253) (lf 8781478932684030279718) (lf 7852679253) (lf 7852679253))) (node (node (lf 15772000427) (lf 109962437656616) (lf 15772000427) (lf 15772000427)) (node (lf 9445602263833815416992) (lf 116009885581348) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345441441) (lf 7674692292762348781588) (lf 141302345441441) (lf 141302345441441)) (node (lf 115457101795695841518534718) (lf 7674692308155511570480) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1138699) (lf 3227973) (lf 1153049060572987452) (lf 1138699)) (node (lf 133603213598867) (lf 7379535385880762466334) (lf 133603213598867) (lf 133603213598867)) (node (lf 12249124504285802504260) (lf 140753059438696) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15638012073) (lf 1098981673909780540) (lf 15638012073) (lf 15638012073))) (node (node (lf 1302683) (lf 3506557) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 8265069181109560524844) (lf 12953526441) (lf 12953526441)) (node (lf 132506252353741) (lf 8781478916191355863048) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 855785088431357988) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15503646887) (lf 837769597188259894) (lf 15503646887) (lf 15503646887)) (node (lf 140200686117023) (lf 1004393985495842824) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007691) (lf 792721505279934484) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 6789194546121779052586) (lf 16577781943) (lf 16577781943))) (node (node (lf 59927477723173) (lf 139649520484396) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377247941) (lf 129757338239012) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 96767761055780) (lf 1892547) (lf 1892547)) (node (lf 17249067233) (lf 8781587024572645507120) (lf 17249067233) (lf 17249067233)))))))
set_option maxRecDepth 524288 in
private def p41425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e1b890e2905721bc43a8905116e20ac45a920b026920d643c8834a48b398c73f82a71c09490e1568efaa4830b1c431c8f110c548fe3b9876f0c1d48f62b9923b8b6a48828dcc3a50f7203f4437890523710cb619691e0a35346a409a5239a3ea0e9247cc8fb11f21f3a91bc86f10ea241445b882b116a04d42bd85d2a46b240c12e8905246947661b091d923cd46968d28902a46b21bc1d152338b960e1c87152318dca12fa917c5c906fe05142d087f4a45b17241bf90d8a4571ef43dd860ea45314543dd8756a44f18943405225906647d41d352238b921efc1c587fa8a5b14442db852ca4431444296452987e614a290fc5a90b7a21bc45688f7074e175438487cea43b1894360521b9cca0e7c72252198a2214a290bc8b71169485606a8280a4270d1c1d552118b920e4c37387f8a41f03cc03ec4170ac101ee03d800b00f948363df8354a36b19b48da51078c7a1894883520b8a6a174a904c277204d481e3b18765240b1bac377860ea407189c3b352018f6a0cf43e651ff8db61b7c30751c1868e47028fdc5c123f546e62e091b886ef172c1bb80f5028947f61a087cca3f7174c4568905237320ac48191b8a3ab17048ea51f9a1b60e948fbc8b523eb22dc43a51f3868e468a8f8c5750cf21ea28e2c5c50ae647128f7c7af21b647848f6c8ad23d7241448151e98cf21d128f3c5c10eda0d843ec51e58216172c871832f01de03d414251e387b61e441ea51e18b821db41b587d8a3bf079c30751dd870603d487151c582a247128edc7d923b3240c482886f0749475e1b185c323ab16a48d191bd11f214cc47d88af0ba5474e07e87b50b8603b413b8365061e21a447d882d026947463b683612379473e2e285b50bcd47362098456a397440c3e651c991f623e28e3c5c306b603f409a51c58b6a20242f351c3913622dc47f87cca3831f3488190daa37f143c2b28521112e436a8dec5c10f5e468c3ec91bb91f223ec48351b9826a15043ec51b787121fd21b9c7bf0ee2172440083730fe9440e88188f8a36b1dc42e486610c1e1ef436d87f2a36702b406551b18a221d9434a860ea35f0bcc1d251ad8eb21f328d5c8b7106546a61d291a790564696482886ea3471ebc3e6512b8b8a44aa8d0c56f0f49059e01a8166a33f15b42dc852aa33b16dc1f9852aa1ef11a487b519b8c9a192c2b051998f7e465e3be87f480c3056c326806081b3180c30380d9050d46560ae808b040e07a28c9c6930116082c0f4416d857618dc0b651918c561b1a049c0930b45463e2ba8560a31b1a3c8be516d82be1d4c171916d0309462e30186c0908f057c42351898d12455a8c3c0590ac144762a4854b2239455e04081d6a2731dd42ba867f0f4d05b60aa818b02d92d768ab913916b946164268836a307057c3a78284a303057c3aa8284910322ac440517f908620da8bec48b0936168a8bdc41508ad45e624485a2a2ef18d432d5175840607a28b9c417004d45c61f0851b07dd45be0af8017050945b600b8288a1a71a24869516b8dee1afa8b4c56d0ac1459e8888680a20f1c54340406180c206123d5c041220d1e8e3d1854b0f55231647788c4a2cb1a34360410d821e0434013516386de0caa8b0c7170d81457e4288815224d2036406800890232044004515d8c66456e3808656a2b323bc467515782423292205c3e30932102a8aac3e10c3e146c1f84495892a121c2d1515380ba1582469c3e30815211e06a913090332064469484391e6210a407c80f1085205640a8846a2a31a1c0ea514f8d7e453634786910b45452e09585a2a293097c42dc84311e6216a8a3c60f004e060c30780270efe451607b82eca28720544628656901f203c4608656a2832114427c8f5109d44fe39786c0a27b0414197513b82ae05b2426c8f3109944e608d8ca4a26f15b489ac5b90a5944ce477887ea2631d3c143483b91de20ea897c69d012a07a2896c84d11e6232a895c5b10ad61792364c2130d8b1b142f986c8a24f0564026816e997f207c649c90510552d7665f8d070556324a5abd12716ae2d6c2688b5c96af139426d8b56a253057c0808105050d449e27584df09aa2da2890d121218d449615682b11921448e024863502dd448686586f92199447e04a85a2a23b17142ef85dd0fe6167425f511b8b8a14442b58560a23306540c48cc0a22f17142b988050bcd44562e284f108c61302889c0ff028543e62e390f8a22311042188560a09f44443858709209d44467ea87051fad443e34a86f4a21b0ccc885c7c30f82183a884d0e502961166084802688a711642a48452a20f0f8c293862f08151a5634b86950b4544160808103004d225e457865f91f6225a32ec65f0bd61972881c8fb115d440622e8478a1ff11a426350fd8b9215843f085a28fdb17242b087ed0b4514ee2a0853b0fb143ee2e3841308c613bc26050f98826131287bc4130b8a13d426050f58f7e1fda879c5c509f616cc2f150f188c61272877c5c90efa1efc3fd90ed846a0cc2875cccb19ce066467850e98fb20cb641988b712190cae19685a10655439e31986890da9439607781070295438e0858144a1c30bcc1ac8277058d0ace13b83390565437e1af90d6a1bb1bfc37d907aa1b716f42b285a50ba5436607f8144a1af03b409a50d5811202342d150d382b20c1c0ea50d181aa0a12867c15502cd) (q (ReplayFast.packedGroup 6 0x1a5425e846aa5eb103c25252f380761012978c62b0f4d4bbe1f9811b233d4bb631586c0a5d711942d150ef81ee43ba974c90d235604e2973c573100a178a972c6e90985225e44b851ca5c7197c45785d29133223444c451f8a3e197c45785d0a5c303bc01352dfa1de0bb296ec7af0fb14b6e352870ea5b3153488952d78c5e101a96ac463097d4b4e2b985b50bc94b463dc836521d14b3e22e84a4a587160425252b78c32433a923c0ef01b548de3148406a46305d4176514582f64512907c45d094547062bf87cea37f05d417251b58eea1e9a8d8c413089d45d603c9157807200ec295515181ee448e02b8560a2330ffc90c51098b62178a877c0f1004d24163b191b091f716fc96148f58b524702479c5bd246d20ae2de882a91e3172c88448ef8ffa46d2476c5a5237d23ae1c090ee85670bcc15948e5855e4ada46ec4f72461236e2de924682cf188c0b348d58b96483a466c15d22e923260ab9156917f064c88c48b78336448a43cc15922a104de2e1813682d7055c0b545d78b7a175a0b7c15702dd05ce0ab817283af05640eb41d382b2074a0eac15903a907660ac81d887db0f841f643ef87c20fba1f8c3e107e112962df84a48a43143c290451d8a1e14722eac5bd0ba91f662e087d88277170c09d41338b8604ca09cc5c302711f6e2e087da8faf17043eb47df8b821f7a255c5bf095512a62df84a8894716fc25144a78b7e129a42fc87910bd228e45b88a2904b22dc412400991de0022452c8f51149204647a881090fb23d443e483991ea20e245ec8f511992236472888c90472394411474991e21d222a1c8f10a8522a647d88a8913f23ec44f488b91f6222a42bc8fb10ad228648288a090cf2414433486d90da2372455c86d1191220e4368882903722ac40d482991b620a22f7c8f30bdd2036479880c917723cc46a474991da1d22454c8eb0e9117be45d85ee914f22fc2f748a5917a17ba2c2c8a70b09228e45485849143228c2c2489f914a16122a1c8a10a85204e44f85428013204c00452718f7203f4938417182ae05c22e7c5bd0b9d4b3607681358b8604d22e8c5bd0ba14b2e3a780d7059a0a12294c56d0b6e14a23eec5c10fb9437e2e190dea45b0534916521582be48528cfc511233d45b6325916ca2ab00cc8aa518982b2462289cc2fd2271444e2e59112a263057c89850f58b9243d287fc5c721fd100e1f1840288130f8c20447578a2a1d5a06dc51701b506160ad81848bd317142f445e78b8a179a2f2c5c50bc9178e2e285e28a5f1444297452b8a2214aa235c3e708d510161f18404880f0f8c20344c18b8e130220fc3e5083d07a60ae81e88987171c26144bf8b8e12fa262c5c70989131e2e384c68ff717243fd47f38b921fca3fbc5c90fed0a1e0af82868513057c144428582be0a12140c15f05010a0e0af8282a1a3057c86841498b96052286cc5cb21b1050e2e58142828b172c0a241478b96051a3fac5c90fe91fe62e487f8a2b315c48ac526f870649ba1bbc14d06ed48a63bb9228a32705748c9512f82ba44ba879c57121e543962e590e4a59303d41c6814b8b96052a963c4150ac14b1627086a521754b0e099858109494b0601c8079257f005c07452bd82fe193a95dc03700e54ae62e384130ac14ade15482b11df94ad60cd8eb6a36f17243b891b6a56710e42b051598b8a16cc27d85e490ff456443f52b191fe223e45b888ea55f226c47f52498b8a4922956c7710ffa4aae2e491b78f7e46da2e9c5bd0ba54aa623192a78b6613c424e51f590de0e9a443c8f1110d20ce41991f507414a962658afa920724142e089030fb14a8e4828903253d4a8613b8fc8a53f1ee42e083670eda1f628fdd1fb253b14d429990e8a537145c2b051978b960e448cb5299819206a4063451f8a1e147a94bc06b01994a560358cf4a4cf170c933529391be1c42948c40f08594a3e3d486410ac14a363b887a4902f00244558816a517062472050d78b860dac86b51998b924662944c1af198d48c62099230913722dc44d482790f2209a943cd23198a063c66b4891920a2242942c06b13e54a0e8f588dea5031e8491491b48a531444294519d8a22467293fc8b910ee0eaa471c8e511c549f62a6855f0f4949ee3b986610f4149e62b087a10cf2107a7a8ce8d07363a02675cceb1ea2063476f527790de0ea2875cf55035e43aa8d4c5c32351469e1d291a7238d49d68e48870a4e70e1408590ef24dd49c61b490e98b8243a28edc5c123b549be2e580f50216052a936c26b07ad49ae23185a2a3db16f42d487af23d90b9e1a08e8085cb0b942af82e6a1d343a409a51dd8b964772934c33d074946661c29198a4cf04d4932d1a7075146968d283a6a26f144489b486991f621a2931c50f07d61472930c037014921864828860a4bf1bac92e489d920a22742a1525d8eee1dec30751358a2244d292dc58323c149662e285010ae2178a91cc2931c0521de43c8876916b22d419e9238a4af242c449c8e511250cb62e1836b065947b63ec91ed0ba5438e2e5838b21c5493e2e2814f249d477e88591dea4ab0db41a783d486ef03fc1bb45cf8ad2139c2e752538a2a168a8efc381065e0cc413d91dea4a316943b091bea49f03d41c690d8a49b02bc013524b8eea1e92924c5b309fe178a905c5cb24150cb63d7832d21ad491e2b484e90ba1) (ReplayFast.packedGroup 6 0x497c3fb5465869e0f6aa31c8ab108151863dc8902a8bf38fc72183091c51517637484c6a8b7167424e54598216051aa2bc54d0aba1152a2ac619219e45fc0b7545389da287a8e1d45323860a6414a8e04a8a7360472a82ab1c0147b63b691eca3a70d048e952e38b4a4b8aa28c297058d513e9c883eca48f041c923520b81de482aa26c0ef21b1512e07f812ea89312dc283544788ba129aa22c1db0655510e2ce87f6a5c303cc9704dc78526371aa20c36f07b548be2a5854d245d4ca62c7858d06fe4ca4a1fc37f0fe950f6373873ca80b0d34a02543b866e1a7c3e754398d4a1ed43e75437821650d605d8146a867040423585a2a7b74f6c09d5431820204baa17c105069e04ba44cc5ab07d622628e1cd85052635e2451c8a311fd350605f8d408a43470c290542d83d208d4a15c7bd0ff550a635687cea84f07b40fd81f91f4550960f981f51fc5508e06980f8a57f002c95f5421801a0074074541f8af2174aa0ec447086a1582a0dc6410c7e1582a0cc4c1047a12faa0bc88b08f9503e0ac81ed02cd501e0f981f91f19490ea03940f2486409aa07c29705363c6aa03cf41280e4222a04d409281d50363b6890392061742a04d409052e5032a07ce7f281e397aa0ac75321a1504e3a790d0a82302040e9540f8526384aa06c2ad1c015026a048e54a81713e42f4540985363812a03c293206950161b7940383b60cc2a00c1db06654ffe0568d6483c7078c30753fd807a03a29fdc5710bcd4fe620984f708ad4fde27685d4a7eb0d7c07688f307494e8e08293a2a7e70fec073919ea7e3206435753ef85f61dd49e54903920622b29f6c5750cf2113a9f5c00d00e9492e17d924aa7d347243e653e7811e009a9f2c06f004d4f8e05d84c6a7c31a9423e53df8cfe142a287c9f102a2143a9eec4f90dd21d0a9edd30d09514f6692d88aca7af015495d53d589c613a457853d3850a007400780a4a77300ec46953a987ce168a9cbc6e70ff14b7e37390f48a1f27c40a6939725be27e44fd89fd13821694403850f13fe47bc4f693af05f64f344f745bd80d6032a287c8070b4a1dc41b989ef01fa1ed428793a9277227b42ba837913e61fe427488db0d961b9445689f71122103c05684a88a1f17242d285bd0a1e20b4649889f115a116c9e388db09b227cc46e89f6a7a30bec135939aa79f201c17d93cd869e4f229e5c80723e14f26135836f07ad2bde57b86e515e54f1e2d285d0a5bf27c40a892dea78b1d848fe53a9a3de4d2c9d489fea7870df437987f8a78318f491553bf8abe052a8a2c175228a0b949dec279004d4eee0be8026a773247c48e88010ee20dcc4f7934b13da0de49c9c2fb0fea1fe49c993b78f521ef43dd863d0c4e183a9dac7bb0ecd4ece91587f290cb219443191ab21af242486b53b193de4ebe07e83690f7247ea9d6c175038d19de33586770c1d4eae0bb81c4a74f18ac346860ea5bf4b7c4fc539390024a3296fc9f1272e4e4c2d689fb029a436c3b089c1115e197c8e4852123fa27bc9d392df233227fc3d787cd05420aac78552df8b5a1d844fd90db115e47248fe89ef272e05344e093a706da197c290891f123a0f4c9d589ff0f5e1dd43e487cd0d4a0a8415589f50132027c9d6914502ea4b7a9d6c9d704b63b6a9d5c5ad0ec2436c45791c923fa4ea61b989eea74f16b43b090db115e47248fe89ef13da47bc1b989fea3fb1ed48fe48a7914e22041f653a58cee0fd422753a38f7e0cba9a2c0ad268a129a9d0c67f0f514e7e0f38330a73b16ec2d1518d88ca16ec24e811323194e6e1ba83d6a733067c7ec539793f215944fd53958d4a27d29c9c2ff13ae0f0c1e883cd04b63fa408d8dc105563bb29c8c88310814e3e33d87a2a71b18b4203538b821202c40a15389883e15829c3c48f0a554b4607692d0a70b00dc9955383815a4bd244cc51d113211fa9c0c0a5001602f29bfc7b511414d369a68132a6fb106c05c9114a6f71ffc9465379a42e174a9bbc82712014dd60568d3ca6e71efc3fd53718ab6115a9b7c17503954db620984bea6d7485c2ea53698ede1d5a9b3c03f08094d9601f862f08114d8e05681368a3f16942b284dd07d6147a971d2e30a414d860a580af815e02d401352e589e6118c972535f8b76441409748fb881e23ea878c4f321e14d763fe87710f514d6e0bb8062a6b31dc43f9535784f61d5a9aac0bb02954d4e3b692dca6a319d4307534f912622ca9a6c53f09494d2e1b280fd25994d2636793478952129c29f93458b0204ca9a1c57f08f94d062098506a67f47ac448933d8f5e1b3c3eb853d09514cee02a81c6a673230445d86d2a66f156c263533587220512999c03f080d4cc63aa90d0a65f16d488b532da2ae0732995c08701494ca62af8144a64f1404992c5b5264715c42f2532181fe4c7e07a838d02894c7623e857f0f914c6e01f88d2a63300ec03a53178ada1d941fc9218a62b029c0a552d181fa4b42989c05100e923ee05688faa6230e4c987c7bf0fe94c36449883080fb016403e530b855a3cf2984c7af0fad11e62c08478a4630e3491853078afe1f5a982c5830fb14c0e0f28330a6034354052525b992647ac86bd25b21ad44262b59108917b1a1430986590d5e22f446152ff8652168a97ec5b525cd4bee085814aa5f300e403a52e986d64ba48f052f7806e029400a8074897b))) (q (ReplayFast.packedGroup 6 0x3d41764ba1840a1b0a5cecb9717420a7c5ce558381f21582ac0cd81053635e2466c08b119955fe3fe9358aafb536435f868f0fe54b6e27292daa36313dc8d8557b8b6214aaabcc17507020bb2abbc52708114d463349350a76f15cc3ff877126f61fe49db87f48fa30954ab247cb8f9615e43e855658d4e1c3a609c22f038d2f961b5836915c52f865f28c13183207e45f04c1383de55925f2cc2717ca07cc609556186de464a61ac00b002a02925ffd56117fe07e40ff8c3497ff2f940fe8bfe954b2af452e836b1549102e01f862d081555d66038c5d03f230ea616cc2d17ed55ce37186dd0c1d55c60ba82ea984330840f98c5ca96b171c2e294b4aadf171c2e28c77296a32125e8cbc317a207fc5d6556d82be0574199556b976e2f0c0fc8bac916f055c45b4c3180aa01ca5c6cb8d186130b661681f9189555a6a318656aacf05740f48605004d55960f68bf0aac7054c5ed556198a6309c0fd8bf097672eb45db81ed1765557e93f90daaabb2eb45e881fb176d556e2e285cb02a555668bf816aaaaf19ec405553b837654ea540c35d150155560e095538e6e09caaa8c5c90b8a1ce4405554f8b921714397880aaa9b1cac13955278b2a164ca014c0baa5e2f125fdc1df03ba551ca938184971b302c5c6819f17f5302e0d08c0aaa9719240c24c23943627148f78a20970b11743d794c896fb2e145be8be503462e0a5bec1a9033a2df25c2cc2317da067c5c25549889601daaa3c5ff0302009a618cbe51706069c61855458c860612aa0c05500a2090a9ddc1dd277554be2e485cb2a5e550453e9543aa422a42aa0d52f0b92172c53b8b13160b0da4582553f90a218dca9ec04d102a05caa9dc6432a7301540c2512d8d0e075a605c1ad16f92f76896918896ff2dfc6058b83031a2f925bfcb7f0312064c5be4b7f96fe067c5ee55378d0a1abaa9ac4a121cd3046a9a953717ba06846085537832a06245fd553597ca30c40c78c0aa5a31db4968553382f2071aa98c5a9275d54be2e5952f14eb0d8c1b0835d14e954be2e485cb2a5e2c3c1ad8a7aaa5f17242e5835906be2a1aa96c5c90b8a202aa00c5950b2617242e59401072954ae5e18bb7073e2efaa93c01b0c1d54262e485cb2a1217242e5952714ba54a61b48abcaa4f17242e5835b2a4b0d745354a7d86d60d9c53e552380925412a90c3651645547e04081d6aa3b01240b855198b8e172ca8c551b89265122a8cc08729d9545e421913aaa2b1a240eb55138b8e17142498502aa231c04a87c6330cb1543618f8394aa170134a8248a9809a05aa3a4c7490b09204e4548812aa132aac52d8aaf86c62abaa83c04d02dd541631b816eaa071bdca6c46b58d6a183aa80c087017953fe02694fd8c6a05baa7dc4d909da2b5aa7cc5d50bae15dc29884a4a78f15949e354f795722ad42668ab2a9eb05bca79c65929e322ac42554ed80a202f28c2d18503ad310ea768c43184606845f654ef85420a9478c54eda9da30c40d28be4a9db06740d58bfaa9d753ac0d281a31a2d53ae78e81af197553a60d081a719cd539e0f694e5805a433a2f5c5eb0bda1abaa71d4e31b860aac77754e3852a0a4c6cc54e1881e134c25254df817649baa6dd4db1ba63c0414c9016a9bb0a941478ed8a9b7536c6e482a51de9536e146828f1b3d406680c82a5051e3bda80ccf050532406216ec0d705ba0a12a6cc68d0d7d535e6c88e15054a39c26f6cded1e5a0a9482546e18dc2106425f54d58b6e118c27986b707fe1272a69c4450c5200ec20448998ace2262a68c6250c561e82a67c56909a61742a66c5690bad532e51185291449532626b86cf298e1f5c299853d0ba24d3c25154c7921624344499217094614c42e854c58cea1e9aa61c03b0c52111420354c1a0963f4c38390489d473a9c72687071d453f3e47188b29997046c2954cb1999606840ca81ad1961332e7e781a7031e332a7e7cfcf196952fea5f8fa11e2607b47f054bfa97e07bc0fc8ed0a97f3b940f98f86a97b329c711818d1c1952ee7008e19031e396aa5cc0d5051152de0c781951db952d624985069dbf3b7ca5a8f1f03fa3c32a5ac1f903f6418276fcedf1fda07fc7ed4fad86123eb2a59c827117152c627885e2a95f1a648ca54ad853637e2a55c28d1c2952a60fa8d8a9f9f066c7594fcb9cca0a347034f7d9f9e3bec0fd90329d8f3b1c7be8fcb03da3bda7bec1f103ea3b62763cf911efa07ec76354a7a94e52a477c82a91b2d52a615382a51b99529e80d8dc305623bbaa52c5b10ad6179aa51c4e309da290aa50c4a70aee1742a4fc7f70ff21dec915549d8b4e174205bc5a709c21742058c0b70162009aa4dc0bf1a8552660ad81c8a92f16e490c53d9a7b2174aa0bd417115d52562dc942ea92719943718742a9231bcc87a548f8afe128aa46c1490b3e1574263548b85061d543a987f4a9133444a43c0bf1ac94936a26946d21b203fc0a380e701e64932a42c58d0b1e0cc2a41c67d08ad52060bc864ea8ff0edc728547d88d2009aa3dc4c5098615742cf814aa33b15b48ce54798d2211aaa3bc56d08ad51d606d8026a8e700f401f852aa6630cc4998832aa8e318940e44459a89a05240a380f308b151be92e87f8a8db16e486c944d01fe153407981470a56021c01f8026a8d71ed43e653e189ca4f82a34c2551c95519e915925f8fea) (q (ReplayFast.packedGroup 6 0x158296fc38925bd45ce1f29172ad6347243e556af84a60d141d556ad903e032ab55c3e908f55aa6ae3803f08a15a9e40f80c8a47715aca39923aad4b18b4312844ead471df41c787faad431df41c79396ad3f208c065569d812e43bab4dc803272d579e374873ea8171394354847c997f32fc064511d90061b9427c940b223a178a29bc5c308ba02b426895e7026614dc44f882cad33200c92c569787d21d6485956958efa0e3c3fc569383da3c6ab48c7af0f6a2c8ab44d68905c9583e2d7960ead1f0e948d488f990e2160c47c568d902e2122b45c41d0c9d5a260ba89e6acdf43bcb375687a0860aac78454e3a9c63bf480a82991ba15a162cb84c6ad07466c0c2565d8be259727bbc6090c0a0f9c7bb4205840a1b1261fcc07174a0a6461f568180d62792b3fc7190fe516162a18584974318ac5d0486590ca0dac163567d8be617d43e2567b81aa0a1ab1cc5b90a5e44dcb1c9332acf34cec03781ccacef420c80681f91e7548ee2b5923b25ae55eab3ac43f22ae101ab39c1150b4559c61498f0aacdf105c8b4566d83f23cf2b35c69303d159a61498f0888ff0d4c362447b88f615dc23f5667a0ca37a41558f229bab40646ea47f78fee23f2b32d6610c5a168c3e186bea46f10f491b565f85fe597ab31c1050f7e0cc2b30c62d0d221afab2fc26707a959762fd86bea93732bca4d8e50acb71f1c861561184c65842b2cc74d0f89595e20b806f08a959560bb81c8aca702b4252565180a201cab27c2e505da03c4143564da1de009cb25c17d05d959261019630ac8f18bc98d5645a03237546d09643851a372ab20c77d0ff158fe10886c4ac7b151c2d1563b8b9244bc04585a30f7a07a2b1cc62b0c5a14bab1bc5f50c061afab1ac341143956f62e195bcac67105c22b549d899a5272b18c08b014958be38b8240a1af1ab41a587ca905f20bc86b562d9f523e340fc8ed6ac57106c2635629876e3a02b13c5b90b4558960ed8244ac47076c12056218dd21312b0fc0b9004d587639e86e90a05586e1558f30a6774cec0e65619a20647f2adac4f72b69585e20a864e8eef1ddc9cb560f8f6a583ab0ac6b30c1d4cee99d8074ac270df49cb561186ea0f529ddc24727760912b07c3432851583613583daac171ab423e55bf89ee56faa60c0ff21b2051c04394c0a68311549a08452ac13029c26356078f5e240ab02c1b300aa01da44bc4dd07d6225c2e8560386560b2c12056018de61fec2ce95ff8986131c209850aa8575364a1586beabf7168c34a95faa23f17243df911f066157f613183d6abf71bcc23555f9807e56e298ed1c9111616bc356931cabef152c2a69578961f238c4394a7b86be0d6c5874a7594ea29ec54355f5874657ce93a87caabe349d41d355ef8ae213d48e655ed9ce6178482e50479cca178482355eb84ae09444eb55e9914a235aaf3c45d015a04cc98684a4abc357848074fd99fb23902af2c34504a20eaaaf1c0fd06b6499aaf0ce4b0bc23ff2aecd5d91cf54d0e2bc9342abbf0a1c17753e581ca039c01346778cee15c427a8413089e115c01d93e4abbb1a943e555db9fd217847ef55d9a10a17848394fd99fa617847ec55d78cca19c491555d58dce0e3c1235029a7fa04ba7c4cee7284a3e22640c3890f7e354263ccc3318f21c046404d51820a0d44a014d499ac235240f98d509f233e447d59029061241827c8d5d51f460c147c855d586160c1c81155d387ca144c2b05433803a145ca1955d18d521c3aae7c223043e1feaae6c219042e0bb2ae5cfdd1dc207fc7fb535b882e4d6aae4c41700c529ee1ad8a7aab8f115c22895c58c52234aae1c0512b8300dc03b502f9f7640bc1849078ab7f1ba49b655bd81fa4dfaaddc0b321fd254e4a88953004d56e60f281db014956de1c39458ab6b1ba487c55b38ae213d42f254c181e6034c0134a7b86b20d7453d504fa09e5302a1cc5af287150b6047942c8123162c04852e981da4ba247ac76111e92e863498ba0aa8f056caa34a7d86c229f2ad8c03900e553a60d294e8a9cf067ca7354ef855253baa12c1ed284955de3179576ab5f1ebc8f355ad83664f5aaadc3cd2ab552c62d994b0ab57014ca11537b8ae64dea99ac0f5266923762e488dc82cf05540b3557b8ad655eaa47c6cf291e1f6aacbc7af06c647ea435c30f10d621a48d589072b2d56a69128136a8fb1314261841b28f947fe2e784e711661fde47187128eef1dec3bb922b23fe1fda8b4c51122d1569e269840f094512f62d18091812212f2a70c45d29c153263dc94c8ab4b0cf4a1c521ba4360e641cd8e40ab4741741ce903aab43201c1ef5053a0a6568415182ad1e09568681f9083054e3c52829d0531e760a7c84145218ec21482acfc5af263956762b79496ab17562c35286ad12f5562e4d786a712e94a9e1f183e7254d4a1e1ab83d4a16715ac2d8921892ef25dc4be86cf12f532c665892870336069c7604f778f8a168a79ad0b11ff61bf48594d23a94e375c1468da29963348c7bb818d1e6922fe658958b117e3af40cf8cd2ab371e142b0559984c64e6aacbc0fd2b2b0da4ac9c7d92b23150409a558f84e20f7a191c3230b45226626f8898ab1b3f5c7cb81fb1efd3f5e0f681f51fad4d8e1b49362911b2234459558b996233c4772818d1ea94fb61f183e527d956262b785b90a55561e2b7852aab0b) (ReplayFast.packedGroup 6 0x5c1eb8388b8af6b496cbbb57b389b24b0abd8c1370272160c29d57af89d25332126c24d05f20eaabd6c4d90baa4b0c45657abae064b0c43757a98de2131a9c3c5bb270d4fd617993f4af4f15bc2b057a587124dcaab2c4d72ac94fa68d483a50b064fa443857a38dce55faa0fc67b0f510ba617485cd02620dcc0a947dd992647ac3ed87dd0b065642479c36310de21d447991eb242e507c29d42e985d204c4bd0c5cd072e054abc2c7af068e5e0e17991d8af030bf4bc142e985d204c42e6815285d3046c17451ff8ca647fa6f6c34b2f090ffe1f4959c85d30ffc05182e91bda143a6f7c7730f5137b62d48ded115e47246f78a5314b2599e3b092249bdf1ebc1a591a30f9e1d843538a509bdb436cbc085d485d316ec1a780a3233a561c1f1848f09320ba46f689ff14b21a9c1a584ed20e537b66f68def2cce5e826f6c5a9077e0f441e98ded06d64f6476f856913e537b650789ed2f421a9c6f643ff82360ffabcdc5a90aca1482bbbc8ad0ba90ffe1a780a307fe143c1a588071bca3c6c15882a505324224bcd9027210a1d3c35b876687ff16ec082834f100e561c1f1848f1bde0ffc26c977687ff0d3c2dd88072b0e123c6f7856f233a599cbd0836d05f61dd4b9287a90cc20ffab33c36b06de599abd0c4e914095e7e33387a8af3b18ac3b3579baf360f341e897991fd15e6e8228efd07a607ec7e8561b8f920a8c3e74ba58f5e1f3a174c34f06de5c9417d877505d10ffe28881050b76046cac383e309120ffc88585a3180e2e941558c5c9bdf586c6f7579983f63c6abcbc5170a2a0a12b0dd61b20f15d061a49740af2b0bdc1d4548f8fba14f4a47528d8ffa1dc494687a12f2719ec18057918eb223b2bc7d2172dd55e3633d93acaed30fa4bb4578ba1f608a4bab57898662168c10d821d0a9e131abc3c4632c5543a63b690e8af0b1a9c3e757838eea19ecafb87a68a5b15bc29653bd8cf2114a174c099013e43bc17682e902fa4ef29b5d36b12195e062768a50a533096c87d975709de029c11492991fa54f2640382fb27914b0e4488c93015a04e409b853f25855d661c0975923bd5dfe0fc8f308cdf157417646638cde198abbec2f105d1198e331860ea753144c9d4577b8b521f3abbcc4ed0bad5dde4a3853914995dd61a39078aee7136459c4b3d89d213b459e567f8e5a59fabb8c5a923455dbe23184c2aedb1ed42d496eb2ed7440c3e757698b4a1472b88c5170a2a0a22573c7b50d4e5c42370c25d04a22b9a29cc5110b8e118c27986e10a7149ae2e3926aaecf1364056934d9122324c2c1857f26995d9623195beaec7171c23184f30dc243c435b86b124a54d260569348aec341e43e390baac3f124c24584be816702ccb0f575982fe091a9a2d75926895d7e32c83ed2ebb21f4461534589b24d12badc0ad268d574612a95d0aeb314fc254575788c613bc9b654d5a85a090229cd4d50a71494e307910b24a55d562bd85d0aea71df41bc87f8a94320c46498893115a5282ba8c46311b95d3e13c80da9a3b3474795818d1ee15d3620c8560ae970c2471a5303821a4c0c01357498c5a234aab6c1052ad95486582952116255d1e0fa8e2eae8b38540c48e26ae775cec73857438aee128aabbc0412aed5d0612983a6ae7f20ac1d3573d89ce175ab9dce51073e3a02b9cc86d10952abe1ad8aaeae6f14ac96b9220ac4b0e04b125735a6f221d2b99c0ed06be04e2b98c15f02b60bba53dc36314f53f3e7e78710ae5f064ca91572d87320e74721572ba7ca44dab94c529142d5c9e90d8e72ae4b057c0ae832aae4716343fa57218596091ab8fc2452e3b016c0c248958c5a18ac90c4133912a20d4099571b8d4e39aab8cc1a71c295c5e3d788a0ae2b17ec36057138c0e1b02912c34b24495c461a187cea30f01748c3570f8e5e1b12b86c051004d5c2e8a081d8a4cf0d7c0769266abab05d4aea4cbf997e04dab84c7bf2dcd5ac6b5888aeab3f222c8e4959eae0f21dc1d3570584ba0e9a9b1c0fd26c55c0e1a48251074d5a5e86a846aa44b1a9c3e5447788ee5a5c3e44135a44a04d288ed11d0dca13e42c5858d097e156c3f95701a40a5a8ab7fc1750efa0e3c17656fda57e4be2b7dc8152a095be68ce966f813259bab7bc5ad24015bd61c493a2ade70cf43da95f10f995bc612e80ad2b515bbe27885e4addb116c251566fa7e659bc9f256eb8b52174ab74c86d10815b9e37396a2adcb136c2758a32adc728e426a8a4aaacb094cab256e1896615829a1c6ad268650a2b6fc5af0f9e15fc23b56dd8dd21cf2b6dce51195e067c70a425984b20eaa967c4cd259d5b6612e92daadaf03b4b6ac40f2d7d2c161b58b04ad6f1174b5b56d386a204ba880d1010b455b461c0817504d2091ab67c77f258d5afe056845d2d7d2b7e12b8adeac1307ac980413b992603b407e83652b7a04ec22d9608870b1df41c29372ad9b18b420143a3849a0e8ab65c3811aa150a62d7834928515b262d79200ad8f0a4418756c582ea0722932c0fd06b6499409b56c38ae213d42f156c1842a1a7c23e56bf82724c34b5b56bd8efa0e3cb4d56bba40249d41d251018f7e447c44fc3310d3b1a7423545c389a2440229cd10b0b4514de056845d0b5e170c07e835b0f6a04dc29b882d0a72227ab5cc6cb26e55ade26884a4a707137c22e9382ad6b2ef42d156b3859a)))) (q (q (ReplayFast.packedGroup 6 0x373277cd8211df23c6414e8ef09df30a541578ef8b043365c6cd82971b45607e8128dc50536378a812c2b105560a64812581d802a0034039581b8dfa54dac0cc6fb2a6d605e16c953ab02b212c42a981382de00140eb50939d023a341d78e509d13424c74485e1214560461c986f3017651eac07c5710bc550d61bd9434b01b1ba43a04107820e050ac05c0f50176602607f814ab00f02b493696a690cb1db4432580585920a02c01d803054a0a6480e58039bb20a346e74f57831a067c7ab58019b220a6473057ffafde5ff69a0850aaff75fecbfe8da5052a3beabfec2ab0526373abfdcf1b1bca0a6481357f99a2210a483757f7882a1152bfac02100260292bf9c01f00220292bf8c62f26655fbe2ba85730a155fb601a883910fa059c35483ecafd7119c26357e98e021c1c864543b86de50ea530ca690d4a2982bf3c5af282f117426686a5282e1752bf2c4e3260e5f06a5980c8af7b5ef4be057e383a6450489d57e1afc2402437f9002afc31c0c38090b4afbf1d3c14154c182365302beec6130c6a10ac3828658afb7185c45b97d987da5f5e43e8844afab06f403957d39c0a07b471757d189b24f42be7c7bf0b924402876c10b0f7e43b491156698ada51ca821c69b03d1406e8218ef9204a0a7c80d5043acd23c641469042acd30a2cb3457cd97922f2c2d157cb8b9603fc9d4577d915a22e44338877061e0e9413a977caaf31dd417e9578895722448f584aaa7270de43be88010ade4e4abe4c5730b6a178abe3d5870ecd5f1603c83010eea1e748a857c39db63c0c0ca8eb4af8337fc70181ab1c1936666cc829d1e115efe07f8146af7b5ef40d0819d1cd15ef672481a51c814e268cd9388af730994ab9873ca877098c1a683d4a60f169c27185d491cf237c4738891242e17542eb85770a62128a3efcdf920b20a947a0453f8a2214543b344ab8952129c29e93068267136493688ad2f7204ca09bc139026e14fc2a085810b0612ac92b87dea68f1364bd9943b115a4d1abd8c14f21b11fce3df87f2af5b180c143558f88520fb26ebc2ff2b1d2cf659e8b3b09d62d4a6e8cdd11bae0ab46cc576986c25d9e8d295aea4d30d64934575b8ae61ffc2f3527f84ba49fc9fb57558b5a1d84290c5210a6646f2b80c363169959863ac91fcac3320043b893c2ac270bcc1d051efa3de4f1aad2d22b2e01565e339866724554a7607e87b9253a175a5a6d1eb19265ec2598cb3106d20d6c5a64b31963a0d8c59854a196461b3c5905347827204dc29a9754a4db2244649975a8b7b095c2de4ae78b9a04c40a98b0d15ce136427484ed146649b45254ae785d24d1c50c8b0d0b9a04c40a985a90baa16a445791c92496292c57380a313ed4d1e58685cd0262054c4008771268e22b49e8543b906252844498531095104ce2ea85d70aee04ca9e8c5a90ba94d1e0568c9311224b0c1ab87f90d964d1a9dac363274b13649add2c3115a5eb29abc5a915cd44663b2856f223129ee037935a94eb29ec53a40918b3e02429a4c77926ad121e2439660a4f349ec93c4bfb82b62fea8a2c38122894cde2d4959691f7135447d51e5ae4a4792977c5af2b494a663dd82232c9d49b63b888010aea4f2c27e93d10cf20f341db87a10e8a1fd431593b4a4971dc4400961296c34cdc3fc4b258832131a586cb0d164a2d84a988a5909da49b4529924b21b549b629487590b5258642ea524b8b4a47be45791c927892d865868b252a62296451d97af115e47242d48ae7014627fa592cb0d05d22c945108575026217340a982e925de286c50f85650b4a436c27693d9115a22e45008c931122209c17d934914320dd494c90fb2eae104c27789db047644e49d282e5164f1d3c3b34b2585d22c3451082e92f7e22bc8e48a1f0b521ebc6f680a313dd2c3609885cd02a62c3445690db164a2c9c9e896eb0a6a14cc9388a52964f2c9458688ad2a62492a592cb0d115a436c09885cd02a60ba4bdf93d114352c3609885cd02a6324c5938b0d2b2a4d2c59293ef14212c9659290db2f5e2d82592c8af2392294c2d293c4961b2c9c1748b252eca2c3486d8a1a961b13f4457865f1442286c2b281310b9a054c93691ef078615d433c880727961e8c2ad87750eb2113cbb48b0c964b2c9c174943b21b65ebc592543b85d204c42e68153164e5d9c27988af2392288450d85a5100e496c50087af05f60dd413586e907ae50ec3a0576794425efc45791c9143649b48d6c5a5066e1d848d14b27826217340a988070ade4f445939595249646b4279812114760d042749078a4975ebc51d51ad99264d2caca88af2392293450897670682492c2d491aca7a315bc40384fd0cf20fcc8ce8453089e156c02b87a905fe56c2593c1310b9a054c17497bd09e6048459384e92f812c9e593925b27a15f06403907914420d2c92d89ef140209bc9cdc2fb27354f4640393d1160d5ef617497bd2f7f5ebc50a57bd85d2288409885cd02a622bc93691c9066e047429687592ee149b692d88071402286417d97b306ae49b2acac0fd23d6324c3dc9594af77424c84886f9211d43a607690e8af5b02b426c97ad0bae15ec2bb8531026e4c34b2941338a6a04cabdcc57b0ba904ce0568133094d46be45c8877235d5ede37997a4a68b02b426c97ad0baa0d5c45687fb192622443659344a5c7159415082a325c5) (q (ReplayFast.packedGroup 6 0x1c9422484370492158416a87ed062a0e52406c04d010205a41f08159114e0fb43a3887b108620348938173019e0344a5d82b5050963f601b9650b0bb00dc31a819930ba449cb288d2eb1f352a4c6e98f6a70b63dca54938531bb00ccc7e5385b1e207c4a548dff29524e1431a863331f14e16c7881f1295237fca5498dd270a34bcc7dc2211bf563760c3985d0c3663c4a54912731f6230c463887d10360fb423697d331ba63fe022806cb1fb049c6bc58fb830e186c32d58f99bf6088c70858dd992a06cc6fd585d8c362114c6e884aa70b061ca79861b295207ac64a938508da61741f65385a70a34bac7bd4a90d3e636aa79c635085200bc30d97db116e1aa4a7958f58e7209cac79c8c70ca963c6a548dfca2e300cc8b858ef831e6342c76c05300e563ae3c58560a9eb063c31a804d29e963a60e0844500f5639e21f8074b1c718d4c67c04d101d52a60fa869f2e8e52a4c7198cea95307d4a548e3b0f2238f2a54c69f2e8e049c15894a8b1cb0c641aa58e3854a638670181f51c59637e441881d00d9637643e88ab07da1aa432c58db9bfa383c0fb8e04b1b30bf48c154a9a95235f2c6bc51b1d2963563149137807e101c89b88d2ae8f63540ff9746b1ab38dc0f98e7ab1a7231c40d806cb1a318d440758cf824e35f2c66c03b2719632e301862b06aa1d9c2dc8105229963263d08775318f1dbc14254f1a9e2196ac61c843116d630675084291d21622630186c6afa762fc0f58bb33182631cbe9812d0232630c8a686c6afa762240f797d2b18f2ed40f68ba8b187049cc618d7f03da35e2c61c62b3186393c1588dfeb18b108403a58c383d61b140f698c3192a00dcc6258c3818a630ac62c1eb03da1b1405280871a5e030cc61ce0b0e5a3852c60cbb303d662fc5d88e291bfa07e47178127025a04646be914d0d8e18ac1588e3ab17f5e54c5f8e3703da383ac5fc1fb03e237f2c5ec755050d5e567148e4b03ea37faaf6c2572f294e260be9388a67b57b4832490f8ade488241ac3630fb920c641a890f1062224c056933c8a77241c41687b90a76471ac5dc5750eea0bf49d058b98c460fbc9c8d39102cd49de1b187dd24ed62de2b6807ab16b00dc03a58b39c8a0f2473958b1a5c21582c57c3632b2a0cf48fa58ad8d5a11ea254c40f09aa12a2c55c7b90fb5582e22e960aa5031dc494054b3a96616f2c54c7710ffa23bc3d04c7b8dfa1c1c63d58a78eea0baac52c7ff0ee24c3ac51d2b10f9d4bfe19392fea8871dc49884b61a8862d82c50c7710ffe4c42c48c42107d6137cc4857c1af821752c4fc2f907516276640880ab13718ac35f46978d2e11aa412c82510e962668fe88f711fe324c90b91c70a6a5baac4bd757047a43eac4ac5f10c7a1d9c3d058938aea4ae2c48d3671d1d623e2ba8456ae471dc4b91975ab11b057c0ad82e4ab1f185cac7588b82161efc1c58330b02718dc3449812a837210c42691270bda23227d7c5550a9215742a7941b038210e43404d1d9f5e3aec0cd8d1c9f5f069c68e480f901e05ba66fcfaf0852337ac44ce291c8607cc6ff58878c4a1afac42c8ef0e75620e1c980bb0ff616742d084c70aba052aaabd1a12aae1e9aaeac0af04625132a6ac1752baa1b9ca6a4093a25e1a4c04981e8b0ff17243df987f0b453a2674386f91d11620631a868722bd61fe1c487bf0aa25e5c9b9821d066961f628a8286b0f703fc99a5879a1ae4ac4b05587784b62d0ac3ad5eb13e2093c12a8abaada70414b6958738b5e582a7f7c5c90fc6435488885a29fd73fac7f786f91fd961c6b4b85a2ae2b17c4b8a586f886e015c20f586d82b6057412146c989261b22afdc5c90fc657ea888c695095e11aa31fc63f28364444c35c56f0811463e3408775231d4376c3590dd20e21be4839586ba0ea41f43829080a84b61aca1394251f0161ae76e8f1503e23b2ab43d0451e36062c7b4520986824822084c1090285596eb2d90c69ba3068c0cb8eb691cb37444729686b0d30ab47775867852e406ac32d86505220a9c77858659dfa0a6c80a586381aa43441b68286a7b7103c26a80ad27b5618626d926cb0bf1c74477554583725512c2ed75d0cb55476016951d22fe433ac2dc039037a5942c2cc317050d615e36784db0f5e4b6c46f920f912247ac907853d0fad530601e94c0addf16ccb77578faf1e23fab06c37b2c1961561bd814d07a921ae3dc80fd06d221aac29c26927595cd6b9a83a6a6f314cc9bc577d915a324c07e835b238e03acbbe585189f24b9ac27c7710ffe4aaa975d2eb0c1d6136278976eb0972014c235849837601dac23c5b5029e179a477c8ef0f7655fac22c2f324d1610e1c793b684b30be412c51a78672469a982c1531d1923ce43788f3105647ac2999304b08303d4bd8580b871a602ac1fd085307b3c6cc1dc1f51f514a7694e959511594efe9df87fab0730d8c3ee91f490670bcc41992ccae5b1adc30757278c4a1e8a453c3e1114d486eb93921b2e5a398a8afd15f119160de3b887f8ad035a0451a58358d0e547ac19c473084e0fb2c18c1eb0d8560be2a682d7304160b614c829d1c2560aec138e73060a0c2c7175829b002385298dc6292635609e18283091c6160963219820b0471134959582180c2061402f8560b03f131c2825025967613545a44ef9802a003403b4dcd9df24094c0f82ad0526) (ReplayFast.packedGroup 6 0x45c8a5533789b2469298ac7670f4547469b5929ea35f2004c1b50df854a394a481c2270fe920b615991c512590ace159882d122e24dc19e80fd06b614dc49a92492de22512159c2b3127920b6159882c90d31d848e8482d860624f42b985cb0a2616d407f98470ffe3dda252c82b105a0e9429a96eb115a22bc43384a490bf46bcbe8482d8b520cf43da835b01fa46a48e3882d10d212968e4830f05224802159c2b3126e245c07e87b5067a16a499b89490ee214ac45684a51926437c491452ba99e14ac2ea44a5871e5df2159c937094a172c2d482b3124603d4c9f893910be22bc8e4994512062512159c5a90ee20acc49c885f115e472448199431289240e9ab92ef123e028c49a485fa99e4f1c295c9310992135c9f6894485670f8c2b7959d0b721d6429580dd24020acc42f8900894b0c0c49b86050c121ed42d487c512920d7407f97cb0b7216ec49c89350aca133422e949d281a240c45689230a7a0e3444884a4a49315cc4029248894b129407a9314a4630bf491859478a122d72ca2c77132871ff490859418b8a16d408293a8b27f15bc3ba95d2b1b704141ca4f098f5e23d2691d4a71a460a3c14c8f08ae8f5d1cc6d593b8eea64eac9ec1272b0d64ee2e580f52ba564e62cc85930ac164de0ba82728db30d3c19546d78dae17b436c4b3786b62cdac9ac5b30bc5585635c9614b26721b442a5931a29a48728f7c5730ffe1e828d2c5a923dd22862df845d11424692c97cc99193a0c24650592dadd614cc96e592b9972064c75b59298d9e483a587cb0f0e1d5f8e31a97e2b24f062c7ea5303aada4c0ac92c5a3090a4c02a0fc77505fa507ac91c7750cf60bf43d459218b3e1272c8fc3790efa0bec40098f70fe94476401911cb23b1dc49b9591b86c257b2c8cc7fd2d41507e2b98805283d47d6aca91f4b223136cc885909b212548aa47d1eb11221b3c26d948ea39f15cc8e7591785f60f72c8ac56f22693f2e7e58e56b22747144f8591186c604da451c4cf0d4a1ebc5d286cf241e23da418c8a3287104de3678831015a04dac83d90713e5643e05d95b6b20f4714c83915913ea27c42da93fb2b6627dc12e98570ffe27fac86c229044e5efa8d2c88908f91f6e8d287dab21745fc45b5909a2fe5392c83d32713f948c607a8775246164160ad81c6b207006400f80bd30d94ee631793b889ff442491e90b30c52010491b843d09fe1a029d3c44b0a15388e71181a51bf53f4e3b9876f274d3d4e7a98fd31eb606247804f539ea63b8c0c88eba9ea7062c0ce8f52a74f1d149d38742b203218487052399ca648e4731558f805e563ac7dc01b004a03e4ae958f98ade1ea2c7bc7710aea565c3d458f39eba06847a658f19ba2333a9e0c771306e4f043fa4f4b9bf606847114f439e863d3c1848f4ab1c3145c288859b205163761c7837d0601633e01c80e8b18737fcc2ec2931c7d14e62db8538a8cb0534a32568d829a0dec926543f8292051c2af85a1287d4e264f680ed13814a9616b82d927112bd6280910895e32bc426992a495e32bd42668af0a9535a34a82480d8c4a1c5436046558d1a1c6c97641598d3e52a4c6d81eb101a0d540ac8e09023204b45d68ba90caa0c645d34655a9521a7cc6d865531c2049c6bc828f1c012036a54869f31b663c40f8880d1bfd53ce24792368fab18a499947498c6a0664c67402b805601b232ac15931e207c4a54869f03d6636c3ea86131bfe382401f86551c16123c052812d024e0234043874930ba061c0d88dfb0c6a22dc42588ab1756108432d4bab880a4b5c91e97370a16140c2a48725098d1d267058c95087e1d2232acbab192a1954ad68dfaa70b158416c96828cab06f41e098fd04e600fcc7687050c261a1c9c288c10caa52ee210807a8cab18d432a53859a5e013431a80811086213445d817303b24e14a9a8e10a70b0c0c37382271c0e052453e836506b22a425d5c7050c2610ac0608d2f175608846fd9179045238428bcc6330cb2630c4604bab833663ea5d3c03f22f24c020acd8f103e252a40f598f702b22e9c3eacdff1c1a0f040df87d504e52e9e0ac98f7295263847068ba707d235e41478e0102d2189c3a7812d2f8d2e9e09398f68fab1cd470a447591761b520acd8f731e207c4a548159084210a409384750e9337fc64a81bd00f511d6a548d79295205642148c95084a63847058bad17521084c7b81eb02d20a3c700874f006e04b408c92f7090a168c18c8287002e01d20b4c2a91c250566c7881f1295237fc9c298f731e252a40f581691bf653ccc6e82211a5e020430d8687043e088c7038e110df218cca5d847308ea11c470597bf02b221ec42688bb03b21b4c70a835d06d20f2439c8a8e82b3049c6bc8e110c66381c5d38bab07c205648b887d531e6230445d85ef0e921edc36958f3992a38443198659035e380cc2ec3c104e61ce470a47d5825a18cc5d38bab175a2ea401b93010f5a1d2446086548e93056442688bb0bde0764369830b061a1f543a454bb8c3652ec1f654f3a95263dc0b48dfb0c3611b41118e11297663741f654bb8c661be444098f2901b0f2470a4169a95205a464a87ed833653ca0b4d8f90c6a52a4c7893850ca263dc0f5985d1c060f04c7e8d2f04e600dcc768169175a2ea430d8687025a046409391131af220342368473014a4c04705808d1df2))) (q (ReplayFast.packedGroup 6 0x46424c0c6030be61d9a4bed4a314aa139452049798c3a53924bbc4d12c1525ce75189730dfa1c0475049739c961be472449718532437a42dc25f10b644ea4b1cead1d3e1bec7554937a1c6157c911490d8de6620a473c3930de602ec5b098830fc24efa295c4d711ce5592255d0b521761be485e42b38a263dda07dc0fb0956245a07dc2b301f624b2159d1c50a5503ee159892901f624344a440fb856624a44b183630a5603ec25589370042006c05e80ad070235a4402894492c7644449b40fb81f6248a09bc4db026d2436c27852a81f714ac25582b312c625c44ce835f0b8a144cad7890d235616d47bb80fb259925c62b985c50ee263ea4b1c52b309e5e144a448698b5a21a2295c52b127921a61a38868895714ac49e814f0956258c4a487ff07265c8a4b1c7d30ae664ec49b86050bfe258c37b86f504ba004c00d9857126a456403a86cf04ba136c1f18e931956248c49883610852523c94949638fa60e5c2da9117327d12ae25591c512b615ccc9d82b3126e18142ff85f71316260c4d384db029e65043d687bf13521bd4c3486cf1216238c3e889f10146267c35f86a51d4d256e2b9984a895714ac4d2814d0a560acc4ca8373137224dc4ad84ab0d9e258a4adc2b30a5626541b8810b028e0dcc30285ff0dea08a4403946489570dc40858147014e47741b989b912b625e42558963936e0d3cb0644ab89b612acbcd495b8bfe006c131943b328e588a4acc0a709565dda4abc0a72da1254e0d581a5196914aeca182b3126e008400d852b017a25644bb89530d96256c099895692b71b2c49b84d912c61dc43fe930f06ae4d1c4ad9447269e5f424b1c6cb126e1364099895b12c61ebc4ba495392a625c44ab89630ee21ff43f9497192e616a426c93a527a222bc445897092e7263c95689b092e30d5cb05897112e60d7c4be8981323226724bed2ad12fa26244bdc2652c4925ce4c589f1190226a24b8c26b249609144ce81db12f9254e2d4897709b21ebc4a9935b27a24ba41ab8363115a22bc448888b12e64e0c4b88265048a076c4c6898127de262a4b9c97b131d25c69c1960b12e625c49f789f092f713649ad8363130a4f3c4cf495392a6255a4bbc4d9015a256c4ab92ad12c61ebc4ba86cb12a75fd4132895292eb169c22e94c7241e1f5c45685330ba1254e0ed8013004a008400d9625048a254c1ab9353121a485cbe849619172209c063495992ee1734283801b004202f449b84d9056618142fb86bf12ea25ec3b887bf12b235b44cc8961135e169c9a2499989b226649ad813306ae5ae24ccc6a512b5256626c80ad12b625844ac97a504ba1b2c47392da92f717dc30286bf0b9a141c00d8021017a24dc26c949d10164b146b880ad12c125de2e685070036008405e893709b20acc30285ff12ea0dcc37a8977015a256c4b08b8512c525de2fb86050d7e13646b68d6f2b1625dc4b089bd135e1ebc9ba8d7125d20f4cb128a0e92ef1bf41318d5692eb17dc30286bf131e255c4cc80ad0d4a35b2295d943304e17dc302852b0d7e1734283893709b225d48ee8e992b1625dc4bd880b1d3d25ee08594d492ef0d3473b87c728763a7c3c88e9c92eb05344ba852b0b5224dc4cf9417134d25d6302852b0b9a141c49b84d90bfe0e5cbe888af1166222c8e488e312ea4d0c4bd86f5101642f44bb83512ee925ee3b8922319021b2cb6c897a92eb26bca4e87712446320436587d112e952764d7880b293a26c2295d949125a24dc15989290b52136498885d5115a2244a70852ab29715d422a54e1926e64ec9378575014e24d4a708930b293609c1a7814d2c19651e17f8184970b169c5c2579b91be1f42b06c8072c19229e1a5979a882310444535943926e1364c13939d1292651c49c93c7115e47249ce894912721d84ca159478b760f8c2b792190eb216a42ea88af2392650ebb8834b0146247ac9fca0f137a5e144d358698d9e1db43eb5827856624a2948c65325215df62db9586a9ab076c1c487bf0c120094a6a452b8a56248c4a488ad23d656ba988c7710ffa4c429cec7bf0b920f9c28981052739574e14c8e02a9ab0a1419a54cf86f60f6a9bac4d126e93e2e7d28f8b03f23b527c2cf9f1f0a07e476754a7829a5832418c6cf0fb516fe3da85bf08ba20c26ccc0f5301120b61c7877d04d25352388cfa91fd207c484242b3856624b46cc87710b921c44ae9856f126e5df426c98268e2320b46cc977d0e221dc440094cf294e15343d486cb0026006c03a8801126e136449898690cf614245ae82672006533405f88ad112212a2c34c5ff0bee492c34054a78026006c3888075126e5df426c8d99105a0bfc498891b00d6529a388cd9910021dc42e485752ba61c44a675827a34a24e2a67c02500365d4c3fc837f01f11c466cc87710b9215d4ae98801299e0f941f1801b00264e8403984550ca224dcbbe84d90d96251448d825b11ce1c429d0c57527415df6416893ca7430bfc9d054cf8aea0f8c00983e5279619e417f98ed08a9529e9259946912f159444b549d926e18142ff86f70d9e1bd428390bca81b39ccc138e569b3324dc41689490606181430487c5127a13642d493af122e4694be585b91271348e69194a705220a6c6cc53ed868250e21bec37d2bf94dae80d936b30d261929b5d01b054661929abc78d2ff5452e1f38513022f) (q (ReplayFast.packedGroup 6 0x193a07cc0d701f15096ab98240a7334e647858eed0352331a9ccd3991a02067467a539983464e62a03cf8503de3b8a931cf9f03da3f7a7c4cf8924c607cc0fc8e28a4c737fc0f78dfc9f13381471781ed1c853b9eb168ee72d263fa2773d40703de3bb2769c3e507ce12fc07d4ec5a84a3e2476281ef03fa3b4a762cee703ee3b127c4d425284e07fc7c44f7f811607a2609cc130e792bfe2d5926295f355cc39e4af395e63bf47ca81ed1fa12bce5798f7f03f23b22579c1f303de3b6a578caf115fe2be426e8af2aae71ba407d9572a03340646ca47578c161de43ab8026ae8b09f4177475784fa1d5aaefc5fd0efe577aac6d7451ca136a6ac68da8b05f0dd4c8b582bb11a261ac13c1591cd5600e05784589b5336a476d57ed82b238da93ec77524fa0bb2b21c1ed03e23cf2ac6d58d1d9207c478250199b2607c46d04dd583f64064b218dd4a9b3600ca6c8da4a9bb1dd41764fc78e9e593a6ecd0430b4536de6ec94dd1b6e0a647e354dd854a0a346da4dd99db653746ca4dab856236dc0f68daa8fbf1f7c6ec82a7055236926eccdd905623c2a7ebc2830502180c00e81e89b5f07d46de4da99fae3dfa6c9cdaf1b5207ec6c957e39d423a442128e98afb704141984e23afb6388c70d57dbafb639a40c58e0cafb7063c0cc8e02992f32540c78c96af8752940745777a4720a8c4239244a47348e4bbb8e55053e3802bbbc28d051638128c0c5f90c161d9a8a0c32b23020cc2570cad10d4a2b82454d411228222a2bbac99d2fc549169228e631c0a0a946c25245a48a380c1558d82a48b0a7c1508d7885474914bba82ad0546380abbace6f053e384abb5c4ed09c62b3aab2ce0b1cce0a3472c540da81a60acab283071c555d6681b8f0d2eb20a9c1529063108e376abacd0371e1a0a3480f573f8ee21fd2b9ec7611d5d5c8e2da85e8a43327841f589e49fab16dc2b792189e073c0c0d181a91dc93c0e7ea819f1e055c3e2b985e48b0713943528582ae1b16a46f656e592c24f1ab71c7bf06695b661d3886f10ea5b368f5921732595ae637d87031c9559e614682911e8158f66fd8e0705823802b13c11d21b120ae07e835b10560e92b12c0f5071a4d82a9bc3c507863942644c6f92a6d22f637c88bc96bf2d7c06180c519112d7e64d80c11a652a565af80ad1529582e30c81a7219d580e29f87a0aba31ebc974559185a61582a33c0fb28ce1bd22c1c5810b06628c23e546f8f761ef4902946eaacb60ac72a54e1a0ca5384813555982b6057412054e186163ea2a6ccf0b051e3bea407c6350c32203a9f7d3ef199d535644a86bea91f15bca4787650f41531ebb585d0a96713a48d2549da2061f22a27c54d289e49f2a47c6290c4e4862a3bc35920c94ce630986852672195aa32c7710ae64deca27c6270f51511e1478de4a7df4fbc7b1543f8c1e05fcb27543ba40e1e44b2054178eca48f29fdc23b1ed14fbe0d38eb6a6f3145cc3e52f385e657d23fbc6a50fee4bba5fcd59125b92e2e1c3936095b31ee41ae83a523b64de443a4aa7887e4bca531caa715b20dac5314b7b96f606840cf8b8a96f72dec0d68bf897bf06245ef53cf838e262c4eb53c58a22153c2a297492d9a00ec22b51ab8e3253625efc19517f12e665cc8bde983f1cb435f4c1780765d2260ac619031e18d432c4bb18e3a51225cccc1505622e641568bb1182d307621491aa982b30749e28c150f22307a2f5c5eb0cad4f1614f82a5182e2e645d8c11d17614efe01b85130a2e021cb864c1b98362ff40fb8bde983707fc0f98c1aa7771514b1e538d831a4dd631b950b26d75ce436a535b868e47529a4c7390a154d1e315853ea61f13a42768b5aa5b71444b1352638ace498a966c4e509da2d623f8c55b0fe212fa6f1c4df30e523964728da329de366c1538de2a0374b34c32901aa59b619c9b552c58bc2142a6d1c8e529de0a7c1518da2a54f18dca8e529dadf62142949c42127190c8e1928322a4f310944d245d78bae16a4bb5526785fa0a0a92bc5b527f548ee21483eea4471cacb1f51ef8e4a5122479c36311e547a62af982ea1db0e2c87651ab805e5f6a8b8c6232fd9451e1ad929c934b00d44d249778b5e25da88fc37f287d446601a98b8a1d7186cc194dd7900e375a44bc5a7112d334e3118cd2a1c707c4c1a50df8ee247ba406c68d1019083e107970e8c3f187c8b840918b2e024204ac0950d393dde2db91189ebb4a9c07d4f5581f649e27a6d86d2eb13bbec3693ba9d7b62348a34eb3801659e2751c3812c053a4e27295d09ae35b94b71486581da21926b7c10f223d35b62d693c49aaf15a4b9e4ce78b6248ea582c3631609334e01a83f089531f5c92b84a8999b17c42fe87730cd263e43b34cab89fa201c8f449bda966236a4dcc0fd0b520cf4b9f49b784ba499c1d4857b10ea485c9fb49b182fe0bb24d7c7c1269126a62dd85b911a52696311944f02cd267e8618f3d034e349a4cec005000655648674999807e102c24c94772719265630e90ce931f0a6414e8f40931b26344c790eb035606a4669498f931a33347a681ad1eb926364c6898f0326065467e498f931a339c0cd8fd4931b06440cc819719e1262e4c6898b2f8606440cc8ee4931b2634c79819d034a3d524c6ceb51d6606ac75e498b8312063cc93498985823bba4c2c5cb0b46154c0a249838d26) (ReplayFast.packedGroup 6 0xd8cccc4b1d8b5e5a443e788f72b7a2c7459146a18d422a1483299af0d992a16542951f166e2d52350c6a70d412cb659686a513952cb63528aa3b3822d141ad8b2c950b2a3c551835d1509547e1b1836916411b361ca8219044e089410f82b51f52421c6b28f692a7e4622350c6a50d42272c52299c120ca0e541138225043e547c15a90871aca3da442886cd2a79547e10c82251f52547c6b259c186c60da458d59bfa7be66f60a88e80a7bf483c9ef86c50d3e3a041318fe9337a44463628c5918ba025c0918113229e59f431285a320fe1c043859087222241e2cdecb7716d62ccc55099478b5e5654ca353dfa41e421457d82631fd22954384870704b61a9483c907f27be2b32cdbc2232d0d528655086a5152d483e0a98e80a3171c1c580c61331a12beecdb8b010d4a2bea5b7c6a70d5a2dba80cc5f5231536be34d87c49b2740646c981ed1b5d2c765908b1d2942133c90759bb82b239eacdcc037267566de35386ad16d566d644a996ab367064c76159b1a112460c81358898bea62224d8c77f136166be35386ad148566b678a828d204566ae35386ad168511de5128477144d63ce1e78fe2ac5366acc7983b92c5166ae7319045077e40da874c36b21d15286a508b1cb1e763cc83241e3a216078acd4c3cf079a3a0223bc4cf08ed52361bd943501765232cd3c26f100e0f5aad0c26f2b4166961dc83bd1fa1620e13298829717042c5c557398c6e05bcb9c86d2b34706345f159a19c360634701599f8d3e0802a12c17928496676b96849ca4cb02b49325957a13a423c2f08e8483c7078c19858e180d627aac59c06b13b526e61ad89b892eb13344ba49bd89d226f2451c5af114562163fe9884aef35de4c5957dd8c6e1b52a8ec18d2a3944462cb9110a8fb3b4ca3e577987965de2931c0bb24c532263098c88aa6f0f04a9b4da3866e368a91dc617247554d637f9534ac171624c7051e98aa647a2a79c19b2fb950b6118942ca7c70f949f154658f7e655aa27c02d2c1543ae2af944e93071ffca3242098412260a36fc02f21d5164601f94f28123164404846db8dbe1b6c37280fb0c1d5e262e39788b337025c36258918a32624231fc5f10c7d61e62d79878b1a700c4c695179833645e2c42ced331094a063fe9280a223162c88854f58c3253d268ec0651a3914ee1b4853aabab0574aea48bd8c6622f28b9d17308ad6666510835b13a9665e8cd9424b32b12849ba5993814e5adacc8cd1d16b924363be890cb31f12d42b052f588ba4bd29f1c5f70c124f8acc6d22b0ff5628e12e91f4a8df0f941f398a2a4bf51bc92f598b84ae47d20bdc0f702f60baacc4c2fd237d26de1af89b6b30f138cbda571f83b65c7a97ac4cb25e96616bc28a0eb3070e5453a9064b3030e3cb51988d24095ca62ea8d5709c25ca450a597fa40a5e92cbed15100e565ee3b8890cb2f309744184adf84ba2b7acbbc0d90d2955fe372957ea5d714447bb85b722164baaba6d26b0f86442c91f974caaaf1dd42b782fd2aad65d62888895229d65ce26080fab29b1a94ca659718cc21d0acb7c15b02ba08facb6c1f5210965ae8a686c087470be41d151f586c647d2c06c4f9301965a63b9876f2c29659e17982f915514f8eab983e727c603eacb2c59b029546c633c85752361191e323910e814313c496a409b813602849709360a807042c1c39402ad3f18a43404873992647ac5fc46bdad3e21ca35ac6bd0d695c7eb8f9622873b41941ce9044b29309b4ca459638c5a114a7a8cf511ca165868728284ab0b1df41c89584b2bf0e4ccae944d01f6600acaec393121a02ec2af8148b2b7361473a851b1cfd65661c98244b2af0e2c0858334b2ab121424885a2b2a70bcc50651cba3965baa902c6f301f64812ca8d22b26b1653e1ab96aca02b40547ac82c1206d5e467e88fdb05763d3a99ac0dd2f2120ce1af8832a32f465c2d0933489a7134c51c43a190e20e82ca6c4e10e1d652635c86710e89470639f85e10e79129e38788df11c222448e491c1094d651e47b8ba4a6c70844755530da7064c349b159438ee26506a68957cb27f57fc283593b89c24f42c96c59d0b3e0cba1bec80106f9649e2ce859f2809566617d9598b22f40fc0fd8efcb2031bfc7f058b9aef23fa41dd9064aef30efcc5c44a98d9e12a2a63c5a90f6a0d04a635271ab2a22b4bbc85350a6649c2b56d6ad27ed63e627691d0b1e70f4473958b987a63f6ab96c6b12e59628e26380fab1071aec39e587d8ee21feac33c0bb0489612e7f483d11c8560ce83c904d053e3cc2b83c5350a66640443756ad84ba5c1aa28c0ad25865ab2958c977256250a290cd21913bd478604a832290c71ebc3b680ed06d6478448389092392218c3e487cf2c36514223bc6cf0f5e16bc352845d241e222447b847686370c7418d80950b455a4e2d9926aa7234e44669516382ba057c8b151618c0e17e48b05679850a373295ad2b5197151ee0af8dcca88f1374a6654079a223c6c0d3907ea4c70e1c93153a993ba0bcc4ec52638dd251ea82cc0fb0b8e4ea281ace3b1c2607b47274f859f0a40d40f99262a06b501c7884efba0b2407477d82a720693f361588fcc98032e545f3829d1801300e5f48b97053a300a6e7cdcf0516511a6e7d0270542373ab16ceaf0562364282cd6791e160a6c82c4f8383e63e0aa13c5490a96))))) (q (q (q (ReplayFast.packedGroup 6 0x33348e0d085220307ac0c390eb820a316462e9665229e41bc3158f1b2112446408d851b1bc9333643c870710a2231432e4af188ce3fa40c385b51506127c57886c5210a26b43888b5384ba27f24d6c2310466359484386fd13592bc60ed8a91210a041462c8c5d229e18ac78d908902360ac46f24a918d3e08524d6c2330456421c7b4868526e9119e0c385b5060626b42338a833176317462c8105150a2a0c83282610d8a42140c3867f20fe2a44843821d221e0cac2fe93d295231be43198a0f06c24ce2542c7bf2201119eb9282610d8a4214ac5810508ce05d4542957924fa333487591de950b05d47b482b5037e06f4542907f1e3634443f681f520de57e47d4446784c21b1484281870b6a15ccbe48467036206fc0de8f6920fe3c6c6888613116e0124c6888450df220e4843944f043a60ea233d72520ca098436290852b16041482284671aca12c411082292f123da484387c10f860aec9a88a0f0df241fa233d0452e4a098408280a708ce5e243e087c326a21ea42ad84c7043a4f4c1954467893e5c940c3859d08ce12bcc968331210e085c3428f6926ea1be483f93511e3609fc5a949ad844a089c10f82191aca421c7b48fa90d12542c040970a8c77054417f83de88df18ec2378205020a26b41c180f524de0ddcb9293e314562bc454891c123b257ac7f451d9ae4a0ad41818c5918ba088410d8f691f521dd433c85750f4241fcb6791df1e361844315818f32da5dd28e0c3832e4a4f8c93781db065609e404e80ae95e3537c1c182b50dee061c13481751fd23da48e08af1084219f483f86352276212c4558c151e352bc6281907904a22bc28e0c2692e4a4f8ca0181db2c461f043719615042926b631d846f040a529c4d68a2aa23b108428149ad870e419496f8a0d06c2295a31dc46f040a18eca6f89ac950b06f40df81b11a223c6c83f8f690c3218d4a8e463b840a11bc54289ad020a0e1c05d81db21ca4502237c205223a11ba027c63b009e05ba88ed20f25be0dbc83289d12792295c1b58a0c9b9f3fa46b280bf1a2200dc0db95b9047d2d4e153828d336111be102846f241d2b7e56f8b5304b62ae2237c46f06de0f5c17f8a852b320c0c54281eb03b60dbc1eb86d9166e3fa404e96511a22373ca249111818a41e26e7c1db2e3e597410a4b379fd23ea46b28245047e5044165885110762cdcaa59545036e41fc688944f1e352cde02a80bf1a2111be5428263241d08161028a87040a11bc59b8dcf071a4194a538a2b143a0d7452b4dcf966e08146e78a0d143a295c3dc995323b1373e740814d14552d660f580a4968b4bdc6884b37840a65142374a9180f6279c5488d10965b07ac1394b23aff241fa237c20508de2a1e0a78e8088df26b4102846f32f62a1c5a98b3316ee0d74832838d16662ddc3dc8b532f06283a543d97b08de602c5438a2a95370974bb44a87943a28341ac9953143a283452b9235253d26b62839079135a2dac2688b72935b141c83c84e5150d11be0a68e80840b081454d920f0b6a496423789ad16462cb4be4941f09f201ec6888b3731c201acc5989e3261a278259bca3b142a662c4ef4b2d8b6a4964a0f807b1a222ca6511806b13b92c8e2da9259283e2c7603d8d11153f272403589be935b11bcb5e920e88df2a7ccc189ad08dd2a7e90785b524b23a0437b87d3223a1b9c07d90870ae660dc1ab8b1d16462a7cc8188ef31524d748e0875905e21a7caf983a496472c74373983706ae44745118a2514065b5c5134b1d8dce60dc1ab8573223a271c4e280fb0dce272c48985af11de62a49ae8b178eb20bc4b5d4a9f86ae092c1128219043e0e9c6b28fa91ed221bc02680810d1218dc64986d311b2235c40a884f02e64d2c0ec4a9b9536081454f826b2736471457dca1d14ae4b445064aa383423c6a54fd1c513a12a6e9258204952301ac51b49ad872a5484832446f95220e5453b8a7d20c90c361118f6881b303642d142059d0211bc186820502a22a8454b94a1135911be186820508de3a02542c6c515f64212237c15114aa11bc59586a5135b139484290790ee25fbcca0446f98ae26b42d786a52872421447b95bd0ee255f4a68862d2fde41bc2379078935b26b45424a878a0e2d9c26d9078935b26b44d58771323e4e8458b8acd06ca096cc5c4a858a162d642759078861b08149078a85150e274c4e5830d241d2a1e5438a8906b6287a544ca1f20ca474c5444a87861a2a1c5214a89871e283a543ca8706ae0d6c1af8b0904ba59047f486f304524ffc5944a87a0ca285c07e825d10660e3c5034a85a41e28941868a2c95072d5c2829078861b1a9484287710ae66502102d9bf27be3a04186820513a629645219947143d08161869085040a44447f44a818b5e2e9253fd87715650c361868b2d15091b363528a88861b08147f49065061a274c5168a590d43287c435959504ea21bc1d2811b1b9d0c361ca82b50dfa421c11e8239046635947b48fa9009a438c428881504b605aa102c6a1210a1b140f586cd040a2a148324205a10a08147d486c503d6092c2da8c5704c21b34832830d00f634442dfc5bf138e29fc1ae999894ff62cc53f45bf964628bc1b48a12861b5b0c5518b1d150216bc5418a9f150e0c342df4a8391460d745414a8195022a6a58eca891522615c5454aa395462cc422e8b1d1647) (q (ReplayFast.packedGroup 6 0x169c23893c7115a2ec4843863b1f525454041937f10f118ee0fd819f12f202fc6b288371086038eb97804b845a3da2003cd11040a011c2e6804b000e58742854007840a3c6c7f4819f210a07ec4bc804b099220dc45d884d1086173462b8c5b0faa41bc00389a52232169c23893c7115a142c28186f70e3a127c843972f1ed218ec7d4951501065c5c36b40078faa41bc1028f1b005a3fa40cf908503f625e40258841103220f44148837109a18742e686d11f52085434390e31aca021c052850b007a1bdc38e8de50d5e421c1f59515000e038a368cfe903f6067c4bc8837108608142e6850b0e3a421cb978f690c7702fc551404ba2223fa2023cf1b1a2242148ad81f51f52011c0c6804a808f421478d915b03ea3ea410e908704961874688802d0b9a011c210863b20f2592401e803f1bca41bc368907f23c2230cc69887d008a5f941f646d1ac9200fc8378421043a421c39b8507093e1a1410d82171aca3da49c6950b22e2211231dc1f51f52086c0608d648097085c7b44047a10a087484386850c3a00b40aa85cd18ae316c31d90792c92142c281803d007e1bdc39b849f1bca41bc83f83e1230a10a431988c11186634c2f788bb10fa011c02586d105620fbc3b587b705321594409463b843a18ec837873b807e592231dc63b210e421437d84c908e61b7c55f8b5b11061cec40e964923b200f46f2515b9e36187468885cd22b641e49078979238220dc4208591007e22ec455907f2c923ea490c842123c2421c8f78d6528360c3290cd0790b9a142c28186f70e4a127c8739086a41f3c6c6888c5918ba061ca03818d03461cdc7b490450a0e142c321879f23d2104cc7551c1a0de41e430e8d11005a17340b3883f1082206c45591850a1610848e0809d007a275c6f291d920fe478484391ef31fe35928f0c6f92a1d47660da8f69009200aa8e0d06f20f21734688861d02ce210445591850a161084b248fa922324f1c45c882702ce20dc426824b23823da411098351ac94706a0d80c8a30b1bdc39b872520fe421c214950ea2b73c6c6888c5d0992456c837803f230a061ca03818d03461f5422084311ed24114ae3864323d21e2c8b45185807e1874688897910822064561c4e309da592456186aea2b73c6c30e8d11084e11cc36f89a5110206344688f693032088c84351018e325122875d18502cd373e8f782231aca3da4666c18f168b506c41b8166966f08d48434b0384423592578c42507d92b0e3438fa8954708b46b24a8784523592541c1eb0d8926b631693328c7710ac213907f0faa41ba2f6c6bf310e658a237c6c30d263b9a233c78b3041081623785b5040a119c31d925900f634442f689ad1fd22a0c4eb8ee700f6344454195b9007a00fc673921920dd26b64d687312f9126b62f685b524b201ec6888303210a26b45438f690442088c10b8d65210e3ea4040868503b2215440c86f71e36501c30e81f50e6e1f54357907908e641ba543c18d1e3526b64eb983d0dee085c10d821d1ed2359484386370d0a542c9ba884b094222ac83c873720fe184c32b45ed8b6a496403d8d11060609940ed8fe91f52085454181eb0bda20dc06290790e523c6ca27907e8bdb210c426941103a607546b280050bda1a240b786e1a7f6421a31dc63b337a09ccc3a8fe88c7716d40828c5918ba18ec7f486e1229a26b42109257310e2a1c551907e950f07ac87549ad9fd201ec68889ad1507067c78d49ad8dc201ec2da810518b231748a698872cca453c83f906f0c565fe484490b31586146c6f2811b1d011b860ed82148c77076c181826304223ea40f58c5918ba421443c8851107618ec2b892571e36027408d8de500620ac44ca82a52ff6422482287950602501c167997c8c7707ac03d8d111e3625e4a03818d03463da4822879506020b2c921446788de081423382690c761b844d689f11dce09a47f4863b13e25e645419084935b081423784670dc209a47f48a87030e16d4082830318b231744d6914d15063ea436386710c5a4f748378f1b1dce503c41b884d2822074c6b2807f27012a0e2da810518b231748a682690d8e19c431593dd012a168c1949242935b11bc1028a8708ce1b841348fe90b6a49640c38303210a2a0c4d6839d1e360c0c0c38269150607948428fe903f656e497b800b005200fc688899520de20fc44086df20f2373c548c4f901792a0e8428fa90e2221e4428883b15063c6a542c0871ac92a0e4bc8b44935b316462e91e1093e26b2370c1db1f5207ac1348fe9030e0c0cbe4867b20fe2a448428719210e18cc34481d510a223148ad86191e35119e237820508ce0544133944088cf119c2da86e103b609847408a83210a041462c8c5d229a3fa47d481eb030e4404b329887084241bc83f8f1b2ff2503c04e931300ea015441b8d6528363da2541c26115211b864f886c533564212233ce8108ce3fa4370838105fa0e72370c4671fd216d40828c5918ba2bc4832825115061084b618a850dc2076c54891c09507119c7f48af120ca09441ce85b515062cdca4886e18dc209741b08b02966f2a0c082830318b231740f581db1aa22a4419587c3210a2cdcb329101310e02e483f809d00ea5fe2578c4671fd2061c2da830318b2317457884212d8647847d4867f20fe476436290850e2233328eccfa91fd2061c2da830303d6) (ReplayFast.packedGroup 6 0x814002404f832a638a002cf1b1fd2013c83f81a1000a421483c870903f61874003846d02d63da431a80830186421c6b282351f521a1c9f8981482d73c6c7f4804f20fe0684002908520f2012c0fd816b045e08544eb81b701860754042416b9fd241fc0d090790e1207ec30e800708da421cc0c86332286233a027d0851fd2001483c8709000e3c6c0fd861d08da013c7b481890106421c0618d65046a3ea434386af1196233c426883b225a000c4ca4083831207ec30e98191196233c421883b2a0a00044ca404f809606ec0258fe9000a00dcb28876b20f100168428fe91e3607ec30e804b000e11b4247906f006a001483f8707034226544208819115617aa002cf1b006a42147f481fb0c3a315c62d8651057e3da40c48995134a4e4441b88410ace210c42688193036421c0b58fa9042a275c896804f03860014041904482d713240328c5718b608d46b2804d2a0e013c0b58639085a221444e82c30466419215fc05503761b4215ed0fb0472519a102c493000d075ebfc958f2eba47820eac23d1ac902167f4839d07ae27c2041c61b106e20fc421884d110205ac896887907e20afc15e8083010a16b43da858480973444003804b1fd2124c888404b800e11b47f490851e3618740fd8d11005a067c4ca88411032606c843804b290e3c6c7f481fb1a22067c4eb802d132a20dc4268843046a08ec7d48f69038a1a1c02482ff03aa05ac4f8823d28ed012e0518006808f54d45814007840a001c78d81d70422011c01b80a50d1641fc04396491f52012c361871b2c7d1b0e30c90791aca421c37f84a10d12439c46c88c50d86061cc0e46c38c664dd432c8f69084206cc77c468b8e56666a025c1d7008e00dc02544bd893e44720ebc04703ae41e47f48037097a0294043876a897b011c0eb90791e363fa401b81eb0416025c7d4868b20fe1c2c0d086e10d1a1edc21086c320de0f8c205862d135220747b484bd0d7d20760d08648897b316462e8055097a1daa324c6190c6a305446088c3108620e40b78001219d12f60ad8649220a5854b95874d09791ede0d098cd20de109436146e1a0fe18647f481a120f2421c3a1863b0842544446088c3109a20e4a8a8003219d1a2e1058fa903d600dc62c8c5d298641bc34590870e2a18ec21c844d0dc218ec21094c30d8641ba345c03718b2317434584210872113436186e1830e06740c490451ed2605cc7685608d87138c4d2468b806e11c40c3818900ee01547b44471a81e20dc421884d302646247b48d650376570a0ebcf1b1fd200dc2e681d72c623ea436190870e321b120ebc5cd08e241fc0d084c90d3e07ac1058fa90d86421c38c94490a163594210843f010241bca079119134a20dc2d293c7109a22bc0eb888b0d1611f2361c47120fe18640d086c3084210fca88906f118620e4a0746c388e241fc38081a10a06633424f906f21ce5ba4a0744718e524e9a071d9951ac9012e108873133360292023cf1b01c641fc30c9407009641e468880470422316462e847108a600fc31689a926021a3c36344718856173431d89ad259a1c6c83790870c661964461887d09c6563a071d223008d012e02387312c7d011e6888fe9222234447f48f1b0b9a011c83f804b0842038ca2781eb1dce5fccb1897f501161a4cb35800f007a04146f297fb054a0ac48229089230618ac3a782cb059e1b0c8ef846faae6585a071c619033e210445580bf2a223594880908680973c6c30c8d111fd2067c2858719210e26b483797f92a22230446188431072059c05f8ee701c63592023cf1b1fd21894394804703d611ba023c59120de188c2e687290a161084264819f0d3e539488c89a5106e16949e38843109a22bc05f888b1aca11f48808461210e5454b97804b1f51001e1028007008e421478d84710f6e173478d86e120f2061c01b96491f5207d430e94c320de00d4239881d08420fb444088d115852076a61906f08e600dcb248fa90d0e18ecae186f70e3e35943578bdd210d1b8637087b7a0fe063cad68f6885b30b642b04471a10a00dcb248fa903ea173440e907908e241fc3db89d704ca5daa3dbc81d20f200dcb248fa903ea1a1c0d98f690c6a1edc4be481d806e59247d481f50c3a1a1c370907f103a108421f906f1b9e059c84388411156478240ec6e120fe00dcb248fa90a161c9484386330f6e570c03b8d6500aa457c7b447b7806e59247d481b304da3da4052915f15091b8639b93a68daf63b403b843708924e12023cfe9000e316462e8f1b008e061c0ce81a10312411483f8f6900aa54ecc0b82d730465702368c0372a91011e8428fe91e3607ec0038205008e108436890790e121b5c83794c30e8a1b842718afc8dc3421478d8fe9008e108483c82150dc21dae0618d648dc33fa40fd90790dae41bca61907f09c622f459b46d788e62692368c42103f610fc225906f20fe059c383884111561972023d0851fd23c6c0fd804720f211c43a2863b89c64c3a238d4c320de11cc27489a4808f42147f48f1b006e17342858503093e5b7437b81fb29861c74837908702ce1a1441b88bb2fba3da402a9848800f344484282051e3618740238fe9033e07ec4bc88411156001c21080bf1aca11c483f87072a2230543704471a22207ec0cf8979084202fc6b28837109a173462b8c5b0992164483789a52232))) (q (ReplayFast.packedGroup 6 0x7d46a74a858c32069cab4944e934f3c4c684818d1ec5269628897a691af3d8c75b81a51eb123460c69994919f3e7c0fa8f1091973adc464c1f51e89231e08986950ef123160c68ce8917b03046aa489d8ec64682442c5fd0c8a6252441c67f0a1121fe8108f110532377a41ecb31151520a608d81230a7e5f1c3a680469033172cc584813a5c2444a406ce051a7239e4a7a8e1c8f6f4b840a5477982465a5c023416382c6341c0618c8a88e311c469c476ba94a046c673475b86521d5414446e1b3720732175d0ef05d51b5e3ba830080b302f402c91528d8709444d346af8aa2011a345d2bf00e5199632793b280b3016405e4663818a39da31cc5490f4117ae0a081528bd33154623851b173d1616426981288eb4524b974471817e3282233c6430f3e119a226c1fb20f510e602a80370dad10b62168cb9035a3c4a216c1a1033e3422211d92b033e06246674407893e0fc62108504877738140fd8e7a873b188c01a83ed2eba3052186c6330c6e3d8a162d46302cd0b06165918283ab1084203416ba8c654420b1c0c5017e3572041c63726d6548a023c1230226168a004c15d2216410a003d02305323782002c047000a002438d8c5918ba3c6c0038187336e020c68882231ed2063c83f86251f5e441c226878b0ac2038e01b98ec81073c6c0c6830c800f00240238005000e058c7d482231ed23c6c10882291aca203483f863501065f5c8934009808e0014842800920fe3c6c1118f69031e088c7b48635043a3ea40fa868722be2a1a004c047000a001c07180091ed1058e002821d008d002631e871f210a11b478d821d1f521a1c0fa816b030e063468882291aca013404088c910a200240b1906e801300d4004416b9e3608747d481f50c7a1c7c1148d65283620dc4bc81671a2241bc0e08163888a5a7a071c04704460012023c0e3210e001c78d816320fe011c7b484930932020c83c906f11021bfc21288c71829020e30c846d0926126483c906f006a2bc2023d08702c641fc78d861901c60014003846d01063ea4249849920f241bc01a842507da21ec45d804682c73c6c0b180e3210e0014003846d0e5618941608f6902d6124c24c849b20f241bc1618d111f5e070496a81d52a9a5a1cc7e82491aca0eec25085e905790b0e3118035031a012421397d92a090b061108d65092641e406095ad1a210af656b81d789da2b520eac27331fa0ed4124416b800a038c39581630d264872004d13302aa0f8466980090a32033c06f98cf1bc9058e07182110009038e8438005000e42140b581d7307a421478d861d0436085c6b28f69009a038c83f86f931dd038e78d82171ed218dc10d8d65009a0864832861d0d0a11b462b8c5b01c6058c0ea90790df6128436a88d911ae2054899817305860b1416082bd31d241ba15ec15507c2334c1f688a50ace1d6c21187b11025038e026861d0d0a11b4a828845057a41bc071848f0df641e215ec87d0c6e05541ce4205885645e20ebcd1102d6421c8428685000a001c2368f1b0c3a07d47d482051ed2063415e907f0df2075c071c48f0436038c83c42bda10e18dc0c6908502d607d47d48685000e0af46b2950b108a0fc4837848f20f21beccca43f190fa421430e81550d0a11b41cec3e119a6229428c875f0e8e480c84442bd84360012102d08502d63c6c0fa80831f51075e68881d720dd05ae842816b20fe421c003846d1912232c4268843000a3c6c1028fa9231235941108f69031e604a102c00708da3224467883b1e36513c68888c51196210c37c80831ed2063c60a950b02ce10846b2906f00a24c620b5d085210e0014003816b1a22070478d861d08da08147d482bd1aca462442a8819303205bc83c42bd8c3a0144ae186d10842111483c906f303200d443f83ec840b3c6c30e868508da086c10b8d651ed218dc0ea90790df660642508475119507560e0816f889601ea0b5cf1b0c3a421c002800702de3ea40b5861d08da08846b2918910a2215441d9133103225e4c0c81a320f24114247906f19a61d843ca908882df1874041816b9ed20634c844083842e0012000c00102dd012e31a86591182230c421887d02de00041f6400582d6020c83c80051fd2001c78d804b20fe1c2c0ea8ee7045e08d424c8f691aca41bc21294f483ab3c6c7f4804b20fe06840419079000a001c236820480973c6c002816b009602160f5880c8097001c025800502d602147d48fe903aa3da40c4846d093200dc8378167134a20dc210941b262635920eac7150c7a1894346815b0376441c11d82bc810b05ac002804b000e057438a863d0c4a1a3462c8c5d0916126c8c9820b064608d4a33808521f6070c883416b810641e4002804b000e3b4c0b581eb210e3fa42368c5918ba3c6c773849920de00d431181d520fe068421283ed2eba54420eac49b0916464c191869302ba00dc31281d5048e01440869253243a1994b2841d58c4a057402a953b045a07520b5c08320f200147f4800708da3c6c0b5907f0342081624c927920dd05ae78d808320f23fa40b5876a83ab00dc8c9810d1e9905ae7f49087000a012c003846d02d63da40c4849903aa41bc7d489a5084211c20eac20b13ae08c40e1808482d7020c76980050096001c62c8c5d037654ec321815b0c4a00dc04395c321de10e4226918f0ac21ac43bc86628107) (q (ReplayFast.packedGroup 6 0xe86ace83e914222914510825d05e61a946f6835907411c4e1cb8259029e1ffc2b9937f038a0d5438996ef01f6251c04c809f25c248ca389c14f0b6a0cdc3898a4513661084ad9990714a6599c47f888f12ee29324d9ca530ec226cc95795dc93671d8457f8a3a8e27053c1cb83550b6a5c3c264857301fe171419b8ce7084256cc98b990704a61a9c52291bf2bba23fc47e888f11c61c4c32880fb30f262b44bb845b07d226cc96d97f7221546fe3ac8127247937b644591c92dbd20c6b57927524491206c3088de84b304842b987ff26fe07142da85c5066e5c3c41891592dde03ec4ea8a3b149a0964510999901fa5bc212cc40f128e132419b810506a227fc3538ded2d5e0964b8182f105e627ac1ab8a112af246fc2a9827b0632168c232848309024d44c608ca89bdb02b4437887111224d348e48ded2ca520c63ff937f038a0cdc4188a45144266649c243ff8eb20ffa418c7ff26fe071440283510b0727fc1a886c5072e0cdc12986a713aa29142d785831066049c5088d8b10620a9470748319c9620c473553958b6a0484278970ea6ff071440292eb8ffe2962418c2fd04e507160e28351100a0cdc58a88309bdb15dc6f64b15829e5e1458a91dd13d92c560a792eb2f0a477458a8a09274256dc46f80a7261d2c568ee85732dde2c541ab9436a5d74774cc24831838a20c49bf8b0b86a2041419b92eb06c64e544e087af139a1b3c26d93a111be238444891eb23921f5c5858deca7431b3c26d87d0a72b0cdc082835125d60d8c1ab87af272a2702540c6a515014e5608285730b6a171419b939511fe240444788772bca096417889bf237e55e418c85532d26168c4e5845b09ca61ca9cad667244a50a44e78759139648f408e96eea5d709743d783a70fb621bc43886cf192647ac8e492eb139a1ebc5fc857b1bda27da975c25d074e21c48e487af0fb61b2c9ca89c10b8a599c91294290eb226bc48989cf122e272c975841901414e5612e83a710de47ac96e854110e2472464987af0fb61b2c09c8bf9014e15ecc268ded272a2e929bfc351100a0cdc9bf93a113a64e9e9d3825113f94e9ec1c83a70d9621bc4388c9323d6472496e8bf90a8215ec09c8ba5014e6134cd789fca6ff4dfc9d0c36313a54dfe4e992d510de5c0c4fe52d5992647ac96e8541027202b45254b0b8a7a5d0a418c337100a66142b9978510620484b778b0b162b0974bc283a726fe281a418d78504ba20c4585c363138520c6bc287af0fb61b3c50441c5872e4b540e283550ae60cdc418924f029e5bbc19b8b0b06ba0974bb3835d270a281a585d38106ae2a6e05d97be9063493c41848a38bf617f43e2483191460d744188b0b2b5d20c61ae80a310624e1458a483184ba1ebc41848a39536228a585c2f32469228e05188a2961346ec6b648a39612228c58552d5a5aa07129c6ca191146285a96ac8050ae60cdc09092d52dde4e349a5835d27374e144e5538d938a0d8c19b9381a702285a9b5c6a526d60e9a96ac33725aa4d2c1ae87af32f227329c2d70524ea4bba9c0d70526ff1a949b5c87123922a029a5c25d315d071640281c525b35e1496c41c5900a4d2c50f89d304964b44507825713d20bf40ba81c4a697287cc5789d2a67f136c961531987125b8a987c4db267d4c360f58354a5b3493c50742d585aa564223ec5ab08f9024607f87bf071624dc4c280912f7d4b564e28a1f32222862966d42924ea5c0a673c12719cd4ace8e49428a4f316d40a797b10a9a1792930c5b5029e4b642f25257b1c22b2291dc00f007a59e2683cc551a0d133604b9105023651d216cc5f109990b5e16b82d8a4332b1c91f91f09673124c28544cb89962d02266c5fb0d8d132e26584dd099a2ce2907ccb919220a6467c5203805e48ea8ecc5490ab653428e0c4d109c62d228c7c2a5207546161058b3aa2e339d488c8e04a2b7035c1405067a3a6287a683d0711a0e10a4833515380f64aec2ba8057089d45462b787630f41041e0778106a29303fcc6d514387ca0f9ccb95127846260da407c04d101d448e00a93eaa22312c404a4b3b811649823f8c4bf0fe210649d944cb9676132c5a44665a4ba1992880c057098d43ee33d82ff038d438e008802301d118e631c864e958f18acb9348c5a9f613a4bc58ac68d1700e43454423918a108c7a7506989c62aca7d7c22b306d10b62168edd19d2069c7f048bd82c622f46744fa5b26654d26e7c1f51b9d3e6e3429738917b22f47ef447188e2390a7a6c46d0a153be64bc946329e53746210850a9b9f506c41b89789b8b014c8914b0180922c023c5c78b0f3e63b4959807a9207163cc9048c58846231476e47eb8ee2240c9ac46458d2a19143f586f49aab1424bc3850a9a9f088c10f98369a0b15d403d4cdb9f2a40fc0fa8efc991313ac9664c5b98b663c47ac4c5b98b606346e88efc98b732e40c58cfa95870c0cbef48d791ae2b0c81e818b1e25315e78b81f51f49315662a90690856341262ac425084e34225eec4df09c62b12545ca8b20f52ec665c8d0b03ea336a5adcb371de20a3c6cd4b37851a0a946e24b3181a603a2581c7750b261664039807b0aea4542561cac311ad233e467907295e33e6c78681f520c12b0e0cc818f1df9269e4d393ee95474b6c3b348cb91963d92545cf1303ea3e824d3c9a7031e066c65c4a879a8e) (ReplayFast.packedGroup 6 0x120412c85b51012071419b8a25145e15cc5828a8111ee23fc47e91eb111e238c25484770b5e455c18a88090902096451285b5038a27c4090940b0e263a4a254c33704b220245178481144a2c1454088f723d612a418ac3511d12493c18a44a9901209642408a2514520cdc54088ff11361d8457f8a2309ca16d44f881212b6615da240c7ff16161af42da8573038a455c2c1813104b22024582848100ea4c4c254805722292c2e2c1825910120cdc5178a290b5a1d848d188f709025654509448190120964582858302620d449ca84808b07096440481c50b06271a389d5b308b61b2c03a931322011af68ce811d22b1160e0a7915911c109663ff8258890715ac8ab8a7700e9096640282590b6a0cdc389848314b20484b878a2113aa666412e80fd074e5bc44388a4d239213c4a1c8a4489070964402871306a2048452c8583038a01942da8259100a1c4c082835102425c3c2648a590ae6171419b939522b201ec89198b529da01544ff89d5149a097435380ad0d7a34cc69f8357037a070467384828e272c2c389814f038a23848ac825914422914977924f1202284443b98449617201412c92ea8e2716d412c8805029e0714470915908420d44c83970f09921b141288b6f029e0d442da95b301f6456440481c52bc209cc03883872fe61c4a241d7152032120cbce87a70aa2168c887831d04911af635e83a684b3202440282591616071419b8355162a0d747ec98af2b2a21ac968886f11ee0e9412e82f104ea15cc2da85c5128a283c4a0877504ae0a446b689e92d9229440bd8a4322ae5be403a4fd986ba0cdc4e980a327352c5619b8a1f138a0d8c051938084b31ebc0e285b5029e238499395b322b22c2c19b92d9271a0d74bc2997904b12c2e1a88b15100a2c2c4028351066e46cc4028b151fb12c2ebc289ed161627f27ecd7851fb146ce1b187af2e0621bc8f587d90a8204d49d392d4a2d34acc4384fd993862c2c4e94e6d8de2520258ac351038a0cdc0a788e1264e2c5253bc05300ae446a470c8e1003662d2470d8b52246002c00c805110250cd63d68334904b209406648df89b646ca3ebc43322d11b3613a886a838b04840e2431594261b3451741c58ffe47140e28805145a07148e287d7062a237c19b8351142628bc512943911ee47ac9908e8891bf07148e28805145a07148e28315237e28bcc8788de862b47140e28805145a1ffc18a87d7038a471451781c5238a0d4419b8a130d9b3f644e34315838a47144028a2d0ffe471440281c5062a16d43eb970f09020bc41aa81050d8a27c4cd585c5145e1b34a348273326e0e04abc82e50aa60c5c18c85a3095e12c412447d7814647140e28805145a47140e287ff0ae65bbc3eb8a2f11bf27c41aa91dd0f5e289c50193a1250661a23ebc1c5238a1ffc2b996ef090312044f845778f5e1a9c73687d111be238444891eb23921f5c5d2853d0aee16b42518b46890328bc4e38a2727421b3c24044a9945e29dc5178a130f7212a28dfd1c506a93f66aca8a2511ee2a02744ca13253e280a18ac7ff038a471418a8b05900a28b218ac805238a2c140a785b52e1e132418a879b038a3f64125820d13e20d54adb80a701761a9c7448a2e9fb3053c2da970f0d923f641a889f104aa1a9c7254fd981fe16d42e283550566025c04e814f249e0c04a4c81c90e2608dc4094e899cda1c3c46f930f144d39b63678a269cbf08ac11697be9a6f60b472f82b11c012c4e7448e84960b0c548e2879b038a2c141a881210426083458982fd1a6e39944ee4b13872a0e847438e450e122c4a732cc9b1c92069c6ff4d8b94ba54a45554d3784b62772589c70732ad2c1618a91c5100a1e440e281210b6a5c3c364812713e21a9c7078ea90562362a4d9c76114511b364e38a03144a176e2d78862894f271c1b58a02862b20140e291c5094e0c542da814f2e1e176c1098805038a471425383150b6a053cb8785db029e08347358c9f1c821bf405f8e6d047a34da2edc14f0ae603fc2da85c513e226cc10c82252226154c2af8fd9304d0c5609081c5238a176c1a889f104aa20142da970f094e0c5408285c50d9a1b1424196b48d9b390410c98268bb747140e28a2f024247140e28355066e049c05182131cd61a943668b1b1b06574c43544a9938e288c51385db015a150425445db9426271c07e89c71446289c36793da894f47142da81c5100a171425380ff24f25ec42ed85530abe2c141a88fd913e2053cb8d4b05894e47140e28a2f3082053c7328a7d94260d9c50144a78242129a1d0c3a12a862c4a253cb050ae6129c2e288050b6a04141a88ce7038a47148df44a7a38a16d4582970f038a29f45178351049647140e2880524ea1a7c3629395138e132419b8a29144e16b436780ad094d49d61a891bfae3627c27ecd93125e265aa582d1c514fa08341aa4a7d94fa47140e28b0499cf1444cda4b058b6a5c3c1a889b313e129f68e281c5145e29dc73243a1960a0e8253bca1306d2271a4d9c4c904aa3f6247cc23528b11c4ea269802874329f453b41358d4e094cba081350af623e212cd24f1411071638980a30e260d443ff825926fe071419b83a1148a294c51086a5249e284412e876106b24bca1d0c71306a216d412c814f0ffe5c3c264937f038a0cdc92783a10eb228445228a2104ba0bcc35283592be9)))) (q (q (ReplayFast.packedGroup 6 0x1a94a4e80b68ea70a0cbef87530f4937be3828fe0994f406c90a88e4966b19a46f74b3380de58ca087c10f22160434013832f04fe078a597c807153523c6597855d083623c2597d0ff098e167c3db4afb8a0201ea54dc13325e524de2ba92c691ab1dcc2ba979e86fb04cc1be42e780f659a4b28426f9e6e41440d18d248327169c2d28a3e82670d4c099826f0326053440394ce832704cc173924b11aa0d4c0c989c5100e419a46ad1c505f6064c46a891b95f64e545868369123123568e282fb03260f6e57d8b0d11a90b9e099880704de0d4c0c980a307b60b9c4e243db900e0f6c1ab91c505f6492c57d89198b5223543da80fd23f64e5246ac5a914422804cc38a168267064c17f813311aa028c4ed91c513ce246c48c897d234a5a344f248d58266064c17d82ff077327647ab89da826704cc051835303260ee449b91c514aa03fc0a685cb238a0becb1a897d194e2904a1c88d511ee4a8c52b4937877204cc0518193238a2ccc59584e50d4a096c0a68937166a615c1bd8a9b165d24de1bf8801245e447c8d79943289242ea1dcc2fb06a6064c1dc8a0f14020d0449b4ca785f6283c8e28a0722c6096c1a086a50b7215bccba98f321090ee609980a3238a25f41dc85a9029a0bec1a9819305e223546538a590eda4a7c1b3827728c2242466cc5352481329e1bd814d03265134140825b04c60d4c1a092a091ab0dfc400911f291646bc1ed823523de40ba1dcc5a901fe028c0a68193143e24a450b892704b61a948ff8a15077228845c2943514310ee62ba8353029a582c07f877106fe200499488d5289a025c09793e5205104ce1dc83cd076e0f448e2835303260bec0998a0f14020d0466c413385f6308c0998ca704b63fa41a089c506d62882099c771291646bc3659209138a287409993c31431419e1a0800487730bec0c983b91846283a5bbcfad24112a865508b3325a22dda611d06713a50ee661183b507720d5c653c25b194d308e1a981930146098c8e282fb23c60f6c4008c230b723eb4a044ff1941a3fc44e14c23a2c625f461189d1143a4b4452b4c23984646948e989cea2c725f45058a0d234a28027f8ca1124e228027d6d21528620a0254cc4e315313d5e8e989be9ccb3eb48164cd984b63fa2653d47f1fe11b667328ca7192a06b470641e18db207847ab99b2869b105420c850483270d341b781db06565214131916303260544082812f0146354406a809d0b324cc4c2082cd059e0b2c9d99029047e017488d46d983c2331c0c48cd883c333d47ab8eec821f043c00e81e083270d340c98371029a5c949059459013a02ba0c9c2fb06de076c36c82751902064c17889d1141a219452b4193869a0dbc0ed8d510db252143e0819306ee0534868942e83270bec0c953b383b608fc04394852a4e009c9d985f7229e08520c9c36f069a076ca428d510f821b648688097285e0f4408280a304ea16646408263324e549c17f82f12282005c06b92bb032626fc4ec886513d54ece0ed9623047e1ba405e419383b6064c03084672d06552c2b182452dd6029c05e88b9097e209c26480c9018e067c0d68f368327076cb11823f017a1ba425b897d20062d740c98f72a74f123c3184ca79cca06840cf8ca6926f096c49b53a19e1a0a6480f45db8d4a176a9cfc28520354e6e6508cad0f8e32a29cad1d314214e36700828f1c054e1634686f4953313b454c52f386de4bca7e7c25b1f9d4e0ec9c87faa55f4abc8225381854e35e2777c0b31ddd4a460359290a6ff13a4bb9534da12e0c1c7dd533d89b22d2a99cc79b117d3f3e2e784e70ca63f3a993d537126d4c3ea558e60857339c473082b91c4d3ffe37c8ffea58f1dcc96352f3869a57f20f0c1e122814bc627b845289a74bc426b84d2a5e3292c2738a32a5df5e9410e988aa5d705e4117998c926f66a4c2548f9926e23e4c4544cf899e64a296ec4d12f55081637f820488eb064c23a4439836e10e2324c18f0c91119e0dc8466a5b300ecc73481d83da2072941c551250549d63199274a5ab59d455352b3838a57626e7c18d1b9d2cde14f8b36a24f1ff489351e18c264782957c3b3334920b6b84882ca2a31dbc8a840e3837a038a44ec76f113947a62ac91e8935b12644d652a78c1a4f8a94ac5c72e994a3e1c7943a9fa71e0c7e94eefa8de3bba941c5452c0536ae1538daaa4eb1be499c526d8ee64a3a8eed3473195472e2369890a37f071499e51b3a6f265da1d1c34507451d5e3048756a32f06349535169838a576a891d3510f4d02be05d80fb015d1f0e3e1939ea22b398cbbc82bb1c3923ce1b188f2967f136459f5103844a08f439f500d91ee5b3447f48f390de23cc64991eb0af615e4ac94ff78aca4402749c30f0a6a0a447494dbd9b7a3fdc28d900ca20316a48e54e938b523a4a7ecc56f0f410e861d08b0501f53a4ebc7946a9b3349b44564d33a60e440c98384e3115e222c9a14b6f84a25cd25b0c3911b3122364468976962b05647554b0fa01e590c7e14b0b87261bcc05d8b60960b1bccb4a4aff837a1ea253ac14f232d23f61c4949091372c3c1d547138d4a27f235ed26f32c1160e12b8cf4862b095c94a41c5838a16d418a4577831e3362254cd9131ae3aba240c40f27065afc449854112164b7223bd1692bc90e861c7925e862b15cc09085e684b329d41d041c58ffe) (q (ReplayFast.packedGroup 6 0x9c413988ad23d627b43b6834f26121b2ca4689f70d9e58344fe4273a1b601fa138c9ef16122b8c03f85a5275e29b407f9435266e2b920e9c07f0b4a074c2e788af239246b427389d704e609c403f85a503a6173c45691eb0aca150c94f965f06f64f64537454380fe2b8c9388a6d06f6597a273c27304e201fc2d281d30b9e22c444384e70aca150c5718fcf252249c43658ae5291a29b22a1c07f0b4a173c45691eb253e27ba139c34f03a601fc2d285cf06de22e4413965f13ae096c2a1427184e209cc125856785f64952139c27313ae01fc2d281d30b9e22e4413854380fe139c94b427384e20bfc133925484e30ddc4e0807f0b4a4ec20e9c42113fa201c03f85a503a6375c17f8271271e0cdc1ee875906ae40348d141d393ae01ec9428cae80ff27ecc8989fb14ea2ddc03f8b53315e27bc08291ff13fa64444fb891d123e15cc1b187af0b6a07142e281d308c64df413987c30a861a7c24e803f0132009c28b8567252a494c2ae86f10141159e0e283f50c5e27cc275905d0f8e42522a1c1c5020a1f0c23189fd123a247c2da85c50a8613ac4f984132eae5e2c3788fed2d4a494a2a1c5b50bca171462f909132d618ac673862d212a27e4845811b0a36379a139c463020a247448f81310b820e04c4b9419271227b44f9855d081a153c874882f0eda4a542be85431eee159c4fc41d393fa1b144fa84e50d4a02ae1a392b280ff27ec53a8b7723fe0d8c1cb807f0bc227f45a99911315e27dc27886c513ea1a94850900f04e6089410f8219044e061c6ba8f7b1f864324055929d282101fe4fd8a7516ee2d4cc579907084247fc1b185b5038a27f44f79911020a27dc09784f1007a1b1497b89f5014a58c4352807f1c6e32a47438e4b03a6019c035821f044e214471296fb1d4d2d4e4fd8a7516ee2d4c8ffc57306c616d4402924925ce13e492c84c923fe648c4eb89f72bd64a14a2851ff86c604c49c489f513ee5b544f94b7793f62ddc1a389fb0b6a07148ff812f01fe27028ffc9c113f600f453a891d23fe482ea2680af2f7d47fe2da93210f5e0d5c4f6911723ce0bcc91a89fc94eb29d44ff4b77829e270253ac9fb0ffe27ec2da81c5241627bc8ff89c114ea053c5bb89eca3ff27ec90589ef23fe27c41a381c506b641948e9838f13d9482e8ff89f113f60d1c0e29199314227b44e0835f071241928ffd1c513f547ee99c81e0a2c70d6c07682f3234d447e3dc83392f052c26584929e969b0d1c1d38b4d10dd43fe0a688f8a1830e24bd2821d2cc542de1b682fb0f86099c9a893ac8af316a419e882a861f15ec2bc830ea12716a4b034b0bb02265742f08b0aa0cf247c48e968ca0171bec8df500790de21d4448921729f13ffe70a87911c053fde1749307147d2d8e1258b6318453fc638881ef03fa3f0a7bcc433088615827bad83f1eea3cf40fb8ed69eeb07cc0ff8fc29eaf34940c68f789e6b1bfc37d8f331b473dd40c68d208307060cb454d458df21bec85a4cf7afc24044862870b217932266448ffb200a1bec8034c8999121c1437f900a99133ffc7fe4c239e6a1c0c38490c096c71c0438590b689974dfc2654b3783ee3512597d3811b052caebca81ef2fd92a8670a909303da38f21ddc3cf07a20eec54dca9b03f207fc7254a9b9bfe07f47074a99a48a4cd415149cf8ec23fda1ddc3bb264d2466c8b8fd08c77087410d946e8bb7599c507437da9c62cdc150828b1b2d0da667b8293196d0d4e2bc90e884c718ec48c413382660da4131835302a258421b4c26306d204cc1a98375334d0da61b4826306ee2744131836906ee0d4c09985a906fa028c54c83752c22274c4ea89cb27a21ebc457888b23922a042ed8341138924666448b6309be2daa3a9c09d2d390f6ec46943e86d32464131835302660f6c1ba9611334e29543a98a1d2c6a0da41ba98b910d6096c13a96888ea7098c1ba8353123204cc49e87750ea50f6e1ed891984c60df41a9813306ea5844cd38b0d0eea16a4a5193d1115e222c8e489190f5e4ebc2ed8a1f142e1a943e487590ec2286c48dc56f023644d22edc7750ea624d44a2811b0d4a176c3e48761127124664a48a4514b21d4c9f68a208ea76234a228279013a025cb2644bd897a1b52196d3af13a5098e8e28f5704c60cb450645db8b721d4a196c26306fa176c1964753ad56561a2edc5a90bb6283c4038a9b13864ebc50045db89da4f4445791c91fe21ebc2d4835302660dbc0ed80a3140e1a9454087c90eb2041448d432d84c60df450842639eae098c1be832d100e295c4e88a9b25a22872196c26306fa1d4c05189d10f5e0d4c2ed836f288a09d4196925b14822954432857b11ee1a94b0d45db95424b442ed8b2a8ea7098c1edc37d14ad098e13183db06a604cc48c89cf100e669cad08357029a47b44e285630ea5273e7ab891904c616a41ed89c531f2308a131c3db12322cbc3d781050b520d4c099826330aa0dbc0ed933113a6028c27689cb27a21a94457888b239211ec3e483e90ec256244e7491987b60df41a9813304c661544ea43db9b46098c1be83530266028c1ed92871231368e1be8353026604140518a9b06de501440387ad12fa076c05181050b524f44bda88af148a29648e486a50f9e1f243ac891ba662368a1edc91b07b50df61a9837c8ea71d4c9044f5786a604cc1319854816f) (ReplayFast.packedGroup 6 0x5fd4ba380138c0a17dc3608f5d00fe004c01280210036559c31d939d1016403c7f4851383fe3bb2159c0fb0ace0accb0c80fb0b8e0f9c30286090a261f1402342b38266008400982b301f617fc2fb857d105a1cdc133868109de0292416d14304523b4a2bec01b004a04cc01080130ace559c15980fb0b8e0f8c30286090bee20b43e2857d22960f041e49589262915f6099807f0c0a17dcba3826b0d81159e15981332fea16ec2b3863b0bee1814360834f00fe5d1c1e98f748acf03ec1f183e521e21c6cb0f42b38266004c01080a50afa04cc03f80fb0b8e004c1f386050c12144c0128021003616ec41788010ace559c3e282b3008e046459599ba8acf22c42b388b1020a03eca1a88b1069e041441783e30b76009445a8fd5205122c62dd834f105e0f8c2be813300fe046c1e89587116122d607d85c70f1e1e04c7d48b18b76041482c86090bee3b141948767203520be099807f105e0d3c443c34b000920be2be85bb026601fc07d85c700260094010801b2ace20b415981191d8920b6b0c80fa8afb04cc30285f70d8e15f4360482b990201fa3fac2591d191f2676c8eeb053a3652389c3492ed11b0e12a86c28e233fc43888f8d03ee403a2eac80b1ee9173e3b088968b83064c2ea45a5872a0964722457d81f613cc3748ed289cf124cc9a4379963e2c641f58b1a86ab11948a6849c861f0d7c9f441d38ee265fa05bc35904ee0e94437887510ce485c18785d280ff0de405b81d313e227fc4f7880100fe27b48e9827713820534916915b1cc101fe48e891f016e27fc03f9393323e27e4a5989f283a70de40e9839706a90ede05383ab09b2401a1bcc0b713fe0edc4e087710f7e01fc2d4934506f10ede1db807f03a616a41a789f1066e4c444fe927f05f20bcc4eb923113d90f5e17e84e6871715bc093913484e316a4c4c41d3816e27fc138807f0b5215f40e9875907ae27c42d288af239248044f7988b07161dc4a219373045e1e443c692ef279d169603f85a9260e5ebcbe893f713ea27cc4fb975113f915f61eb89f104e20974ca289fc83a701fc2be89f921b622cc47188b910ee159448e891f07ae27c413880ff0ee216944f685c1067a27bc1c59311288643b49b989fd30121b2c2a9994d13ea16ec6b781d30f6d170603f85a907ae27c4138973507560d5c1ac82f113de5e94c4592ef045e5e422d2c07f0afa27e486d88af239209c49398d6d13dd15f648e891f00fe16a41eb89f104e203fc2dc856f2b3a4884020834701ca58944f8807f13da4a34179927f13f90f5e05b89ff04e205341bb922d06fe157c07797bf11f250b44f7828128190de6bdb89f684e30de413883b700fe27044f6938906be0bcc8d389b713de4ab44fe43bf868e4fd21bcc3b704e227c41b989c113de474c4f64271876e09c41bc834713e10de61b9834113dd09c61db877104e227c41b98379235e0bec40087f525320f5a138c397076e01fc2e6827113f20efc0c382fd02a63a0415192451c0a15f43fe852722e239d42108f4d272115f603f85cd072e054c1db87710b9216942be89f309d239da2d2c39700fe17342d293d502a639da2d2c2fd00fe0edc2dc85a90ade4c5c89c867f0eb21d8c9ae85a5115e47243e687ad3301169603f930727ee2bf21dfc07f0b521dc42e489d72bd60be41d5927f10ea485c98397af2fa20efc4dc85a50afa2bacb848afc8b4b2ba457b83848afb467448f891d2cdd0efe4a6894f14e65be45384271938201fc1cb83b70b9a09c41788153153109c603f90db117221dc2d283ab105649fc138970913f90ede05b89fe86df4fcc8ce932a84e722d4b754271816e2bbcaf5825d105a2bb20e9c09f2bf502de05b836f04e2074c03f834f0b524ec205bc0b70eb209c40e983b700fe0bec2d493af05460d3c4f740b784e2074c1db80b713f201fc13982fb123e24742d483bf275e3ddc4f78105292a0d3c073809921de0dea139c27306df09c40e983b70afa0bc44f692d106d621944f7962905260dbc703457d84e2074c1db92450546504c4f692d106d627bc1b78fca84e709c40e9807f066e0d3c5f291d484e327c40e9836300fe23cc05b89f90fa61734138857d0eb2555c139457d93e2074c1b1935b00fd150e47983630749074e0e989c0876f074c1db89c0877f01fc2d493af0f5e27bc4fa834f09c64c1cbda88af13da47249e487130f910ede05b89f90b72046c487807f0b524ebc4f7807f0a8627c408d83bf05d20eda1dfc0b72b1227e21dbd7f52fe6044c09080b713f218bc01f97f12c62029400e87630afa0cac88683b7077e23522bec113024202dc4fc8511050a0bec1b683310b26442c49b88d50cce0b841e993ce8a8701fcbd081d383a6150c4f88273af0a27b20e9c54313e201fc07a980b071a27dcc0484d9014e401c13989ef2af2074a139c07f01ea0e34c0480a70a86602c4fb84d9200e27c41ae82728a8702dc83389f88a1f053407f943501f65a32273c9af2bee448a1bdc3811362477a05bc0b713e23c2403f4273a46209c64eb95eb313d074e4eb95eb05f2484a05bc519072e143c13881d3016e09cc03f85a5275e2ba41a782fb153102de138877505f64f2c4fe837b01ba09cc03f85a50f5e1d8405b89f50b7650bc9d840b78aca169405b437ba4a201fa139c27106ee2702138c9ed00fe15942d293d91382))) (q (q (ReplayFast.packedGroup 6 0xd5c4a3978512420f9c489401184e600441d9833702be0ae4299830b0f5e4d6c29791da861709cc4a342b98b520cdc0ad815f0ba65cd445c824b10ee0e9417882f91a4653643ac878d23aa071c4b74273803e00442d483b3066e0ae419a85670f6a23d42ff830b04e60bc4179839084e70e94139886f0a6a14cc43090e1124117fe0af895d0ade1ff489a8b1729b1159e00f856712aa15f608285fe8acf05740af9465124d0cd61ab860d066a65144aa433586b26514c8c8950803f0ecc19b82b90022182c2fc815f0afa007c3b38d2305e20cd42b3835706be1834c8c897e8c1b05740af81052dc5159e8fc83a5132221d43fe92171fee159a19ac15f066a18344a3433582ba057c1ab8363136a266c47a81050669007e00f835706c6251c15c863b8ffa1dc49cb401f82be00442be83b3066e18344a3801f124d183647991d7074a14be3ac82f11a45007e3df85c90572181c00f85b9020a4b6c29784892afe11aa297c60b0bf25f1c29745f78eea0bba1d9c01105720ecc31d8913124e05740af85f70c1a251c3fe830b2412248231dc15f0afa249a1d9c01107665c941ab815d0c1b0d1c30643b38766251a306d00d0b522e94b6c869f04960eb2051c0a300fd17562d4813504a614d4b9a42b98baa249c00881050bfe0ae44dd860505e20bccc158381130d18161a383518b5249fa15cc2b90022173408285ff10160d1c302854306a20d1c2d4927f12bd18260b08f3c86a3181c0ae85f902be0e1c195835100fe1b040908b148c0b0d1c008815f05e20bcc77d875923ae0e4448945ff82ba057c98c45d58baa00442fb833d0b525ab44a045f786b20d744a3830b12411756008815f122615f62bc82f1067a09c43ac8291054e6194691811d1c01159e0af8e151cc20a6c757439182b6057c49080f5314d0046008893a86171df40ad815f072203d4177401180221ffc18543b38f7e55b2185c1c502be5fec0e2830b0236529219fc14f2eb5004615c801112550c2e30585f90765098615c892a80230cfc49d801112260cfc49d894704960984c57892684c30714b92978507022482011c26100fd0046008924f12410046011814f00220f8cbe18567038a15f43c8830b070e5dda2bec01122560ae415a81c5003e057c80d959d0602123c13080a48acf008c0a780ff0b6a071481443e781ea1dd4b98433f867e24ea1d7d7fb0f22373219fc33f02ba07142da83ad075e046ca3d860b0c0e17e43b397c70f2212644d691090a021afa1d7c5b5038a182c2fc83af0ad60ece3b383e6867f057449d81c5075a0ecc579807f0c0e17e42da80a30d7e0cfc88b43e7a1c651ea19fc1c502be0cfa1d7c6070bf217941d785e6876724ec0e2815d075a057c80d83e7023604541d943e782be0df61be8b5a8773049c69143b38b6a181c01180110bf204bcbe1918122560ebe2498c1e875b0854762807e867f046ca71430b82be056c179834720290ae618582b907660f24099815d02b60cfc8b08240867f0c2c15c83c5079204cc03f815d02be0bfe6d48ec7024e0a3c6c942b9867e0bfc19f83af05720c2c1a7815b038e0714099807f0c16057400885f902be04b40938d232f8e19ec33f92d7091e1264a6d8ec704ee159a19fc30b075a0ebc15a82b9061604cc03f860b0c0e05742fc815f067e0d3c4b382771d8e04b409081190d821b1c245924b0f8a26141dc433f82b604cc03f816102be0cfc1e1963c875f0c2c1d783ad875a057c1dac12729b10ebe15c815b075e0ed487d815d0022056c4b2823f2ca207821d7c2b9026601fc30385f90d820ebc1dac2fb31190ebe0ae8a0f0d4e2c3a15cc013061604cc03f860b0c0e008c008801f0bf2057c1d783c11d7a0ae413586c1141e1a9c8199055051a3cf215cc30b07820f1c0ad815f05710cfe0ad815f02c20bd477f89891d690c2e099807f02ba057c1da834b0c0e17e42be833f07ce0c2ca708ef103ea44fc7c8457d826601fc0ae8ee702ba04cc03f8ec50bf2181c40386c0876b04cc03f860702ba17e42be8ec50d82201c09983b500fd15f6099807f077a0ed61a583b48acf264c2768996876b04cc03f815d02be3c6c8138fa91dce0a340f683b5255d0cfe0ae815f0656249a185c3e7026601fc19f815d02be0cac1859759079e41921f3c13300fe0cfc0ae815f1f1e3b2c1468f95079e538204bc09700fd0f966a8807e87c716d40e2814f28950ace2c6945a8277004c0ae93e681f7335c7af81a31d8102ae1a8807e802702ac48b82b3125a03ec0098025127a04ec4a4836311e65c0c03f80a3126a4c1c45697010dd2029ca37413b81f6004c1598025127a16a4055891702a60f9c304860d07ca17dc3fe88dd2afe1b6c5eb89310f7e5a54bd78929124604ec45640aba54e004a012c5b530a1004e00982b3128a03ec01280ab32f62522055c92d127a13b49e888ad23d603ecad7980b1245009607d86050c1216d40a797cb2eb6643c3e24013856624b44a280130c0a17dc05189350d7e139435280ab128a24b412e8917014624d435285f70c0a1afc49e815313723aacc4e89288043109468b40138026071449e894500fe00842768939278e22bc8e49666802718142fb86c10025006ec05815280275fd41598f5d00fe1b0c07d801b0026054c08988e70ba9008615983e32b12049c08d801b8c0a17dc360807f0d86) (ReplayFast.packedGroup 6 0xd1457641eb83d663d2539c1eb14e536ae0f58f7e876707ac1d94da983d645922dbc1eb0b6d1f7e0f598888ea707ac3ef436f83d60dba185c1eb061501fe3a9807e93e727cc03f410f821e01fa6cad44500fd04ce099807e85b307ac16c4d9383d64caa6c1c1eb2e29339e0f58ce6899b133403f4c3583d630d259dc1eb167536060f59018801307ac00441e383c601fa6bad88300fd25ee4bd807e9adf5c7c03f49b7936e01fa35ac6b500fd026e04d807e9aa307accb54d23a80601fa680d36300fd085610a807e99af652403f4c8583d63f5a049c1eb012532060f5921c98bf07acc3a4bfb83d659aa4b8c97100fd2fde0f5993697db07acc924beb83d663925f4c1eb23212f960f595528cab07ac32a4ba783d62e9a5ebd6c100fd2e5eb69807e971707ac9064b7783d6410a4a3c94700fd2dce0f597f296d707ac9764b6983d658c25adc1eb2c752d4e0f59554965f500403f4b2b97f601fa58dd52700fd2c5e0f593d2961f07ac8974213842601fa103c20700fd0836106807e8423084403f420b841601fa04ec09d00fd080e101807e83bf077c03f41dd83ba01fa359c6b300fd09b6136807e84cb099403f46bb8d7601fa363c1eb0d8d07a60f581e88d731ae403f46c183d61b02584c0f52d9d2bf61c3893495ef471452a48878266221c03f4af3925a44d2577c0af10252bb6b65807e95d70d14b094ae98702592a290c5ad0ec20d8c3d7852095cb40046dd82b11dc52b8e3d783472ea9042608480269543265c3d34a9b97322a6c0f781ed17dd2a6e61281f317c52a661f1825894eb27ec7218dff232607cc7144a73807a04548be930094e3276c0358a1494df29c4537900494e307bc0fe8fbc94df07dc7c34a6d82b2383a2c2c8430b0927fe094967293fb41cc78881fb1fbd27ee54d8e7b1c0a07ec72149f9879662fa4fbc22f03721cf21ebc77512560bb2009c01307ad0dee009837a93eb004c85b475380261d4a4f9c0131ddd0f6e00983da821f004c08740b3802602ca478c01311e102c600980b093e3004cad249ef80264baa266c01309991996009866493db004c90c47f180261fc24ebc013293d0026009800885d7004c175481980262062409c01310251ede00987b69383004cca841e38026078a4ddc013333926de00999688d6b004c35a409b8026026a4dac0132529266e009972c932f004c91f4993802658924c8c01326c1263e0098b8a8eef004c3bb49898026497a4c3c01330852616009928e92ff004c7e94971802658524b7c01331ed259e009991e92cb004c9e0495f8026481a4aec01325c1255600995d492a3004cc54494f80264a02477c01311dd2536009985e9293004c981494780265ee24a2c0132b2d24f600997629273004c9294539802614e249ac013298124c600995d6925b004c9f24677802619da495c01321dd24a600993509247004c9db410d80260432490c01328d911660098458923f004c926491d8026451248bc01326bd241600989049227004c92e490f802648aa46ec01322092356009910a916b004c886460f8026183a013c013004d22c694f91bb2c1d20be91c82a328264912416cbb322991f7e2fc97128faf069c70146db8db63ccc0f98fbc8db707fc0fb8ed084df09bc36d81a5034e340236dd2891e15113636d8f13089a3f8236dc6db03f207fc80246db9e6607f477246c59e323cec0fe8eea83b7076c03f42f5a7520bd417c8a028d87108434045b789321b120e9c01103a505a62db86c3054a05a2361ce6f0562380a2ffc5ff12e24e322ffcd811b060a346bc45b7965e363a25cc62b164d0f7625c824481b303641d8c34f232503661d883cb0bfe04cc06c92ed024e0f72297c099013e18321eec13300fe0f746ff8e411b560a946df43dd826601fc1ee81ed0a5e36ac7cc452f83da0a946d58db087bb04cc03f8e031af20aa481a40d98d1e17cc05284990916126c1d883cb0bfe04cc80c807f069e049cbe38bb3014a036469143b18266406405283b10c565e742db8499024e5f1a1d8c5ff07620f7408e87de87630ec41ab813300fe5584297451b9f8a36cc28d8fb28bff04cc80c85ff2f3a0f2477d87df069e59ea306c01325c243622ffc0a5093216dcc9e40d98b764de406c4567878a0c0229ac357026601fc297caa108ff38540f98e3c876b180cac4876685ff04cc1a783b2814b0d3c29783c9078204840968127076a0bfc052800f22621f7a052c3c908fe04cc03f8159190a0292297c121026601fc1da847f317d0f9e2b795890fae5cda052d379014a4c0400e98bc876b0bfc09991950c066164007963085ff11fc1f3852f05fe0f241da42ff82660bfc03f452f826601fc1e083c3317d0f9e29783e702660f0c1e0847f00fe55748ca85f3026614fc1d943e7826601fc23f85670a6a087410d83c7225e07141f345d397ea2fdc2d14567824e04cc2b385d30bfe0a3c5f583b28bff2f9c1d945d382662e541d9456797da2fa41478b968a6b049c6ea8db68a5f04cc2978127180630041d9452f826601fc23f852f07720f140938f7d131e52b2297c3c107923bea1f3d5ff327e0cd4ab243b3a25e022c08c812d1bb10cd61c8833509a213645b5439189b613942768b66866b2dcc2718b68861747748c842b9a48e02ba139c1591d3100460088260803f0bc48d040118766049c00f82730022)) (q (ReplayFast.packedGroup 6 0x1a40558a1f0d4203b4179833706be46a42bd96ac8d43474c0e28069015628722c0c6e712a10ddebc2806901560bcc076835f234e2882187c377061d01a62c0835f04a22bac4378c932e66029c43a9217066e20cc2bd88f30d4201a4bd988db149a56d451d40698b020d7c1288337106615ecb5680688d4316041af8251066e20cc2bd96ad0d4201a22c0c3970b024c34076835f038a0cdc09a92ad14a91606076835f038a0cdc09a978514aa0944575883310de21c42c08c9311165ccc05380ad16ea4b94ada8b6d1bc62d92350c3970a7514f62b78905226914ee5c597a28a5f1a4c363452186b646e2287d86109b65e6a1dbc5ad23450dfe06d802686ef1d644a74373824262fa1b8c0e70a2224b4409805d10310db608e80e5015e444a1b5c69903d10cfe0f4810b0f6d0cb64ae814285d732245b1870718450aa633d873e851f193c307417b8c2e1094319975e80cf019c2da85b90b762954528814d143e25f48d2414d829a0a3a033c06702f62952148c56f32e9019e03489d300ce0cfc52c417b829a04cc03489d305520bac0a6806714b20a440a68133145a01a44e980ff0552019c52c835911ce217c525414d80d2274c0338a59128205ec1968a2d06fe053429780a4865b019c52c817b038a295403489d301fe239c52597d1117221dcaf282f905e627a49188a0e82f701a44e9806714b20e4c0bd8a2d00d2274c0338a59065a053c52a8d3314860dac50f87bf0ee243b497d90e501e6027c4a4436b855201a44e9814f14aa28b41b5835905d50dae6998a4304a216a415496f316de1d642b2856914a214a451c432d82f628b4154806913a6019c52c894130f623e42978a0f143e2a0ccd7835920c105ee154806913a6019c52c894106fe0534297817a855301a44e9806714b20cdc15483430692287c516837121fd0aa60338a59026628b419e82919056287a147c06710562962138d0db0ec25ac20bdca83335e2004842406982f601a457b417b945a019c52c806914aa05ec1ad984f143d05ee1a381c500ce29643ff984f151101a6098806714b225042e6828f145a054c0bd882b143e0d6c8e98271137215e403493a5141e0a44154824b14a2292c1c78e571b0e039c37980d513e505ee0338a59051e28b43b885a904a226e40bd428f80ce29642d4894106e6200450f91d3141e5d4c4b38b050d9628e46b88a4b1b32236a0bdca1f0f7e4d14bdb8a4a80d3436c45791c9115a219c07e835b067a1ed42bc96c72ded019e03389d3051e287c9688a0f02f616b4034428f851e28b4cc2817b0b5a0a3c516806713a60d8c1a38f090ec229548d191bd11ee24042a08c9310ee0e0409c83a7018646fa0e8c0dd068e1482034c7af00ce274c1478a2d25a214ec19e8a0f23921f343b0817a80cf25040338a1f00d22954067cafd07c501a60338a1f01fe0e1c03480ef01ea033c05581db2281033e1478a2d00d203d450782510e2501a60338a1f070e4bec05380bb149613648038069019e0a3c6db40cf941e028c1478a2d06c209445754069851e28b45219307115a47ac03495af141d01a60338a1f070e4bec05d8a4b014e290c1478a2d260e22b444896b7081a4bd451c85750eea64e46d883b680cf0a3c51687b906ba019c52180690b4e528c98391d1115a283c44891eb01ea1f6429e980b071a292ccc9980880d329541f1803d029e0a3c5168941249e283c0348097102602bc072886914a101a652a83e3007a019c521828f145a364c93084c9253e241c44591c92685019e1478a2d1282250c49f832d14aa07140a783e322b2028c49a803d013228e4470833b04a2204c11882251f0233a40e8806700d601a40578237047a033c06a8f4329523f92196c28f145a0ce488f82eb876e283a147caf7026625043d7828f0b760bac1b689d305d20cb4a17836b01ba283c453817a86db05341b8852e865b0a3c175834f020a16ec57b85a90f5e04cc17493a5201a292cb05834b24d639cc3e7832502b10bae57b85a90266287c1a182eb141e4a7c48391c9234625043b092d114a2143c4e942eb943e2bdc2d4837706590a3e57b828f141e05ec2b28133335e1ebca51834b0bad0a3e5218133051e22c450f428f95ee16a4a51828f15ee528c1758a43020a04cc4a0850f286a2944525888d278d0bae57b85a9029a0a3ebda89d282f70db452a8af7145a250452881c50eea0d1c6dd89d306c605ec147906507021a82147c36d14aa2bdc5168a5112821dd46dd89d306c60a3c91e87911baa1b34005801701ee05f4574913105d51b361b68a5515ee294451689410eea36ec4e9836302f60a3c6ea923d0f22505c1a3856b0b6a0714a3981131256009c1bd80db0d9a287a6eac56b0b6a003404c80872e6e290c87b809725ba292a147c11b02f70db452a8af7145a29441a389410eea36ec4e98363038a39cc1c08a1f10d656548fa827510de094412b83a5012e27a4178828f02f624b46c24dbb829e0f8c07a911301ca039c043911b13eb0174013436d86da294200fd1d711e60d8c3ac801f07490db62d48db702660ddc1a589d3275e287c082834f0eea0db44a087c3000a36ec4f489f50ec6004a6ddc133049e058470283d31db936de2d487d30b9a28b44058347076e274c0a993af06c63a341c08a1e876f28b407a9231071a602c4f4980914960be412b83b69b63) (ReplayFast.packedGroup 6 0xd8c3d78a33015a4ba4502992313be095c5a6494f80225084409494392aa204a4a0c18f19a124fe2fe85f104d25092430c86119d9249603180269203046c47248fb884a10ac66e81f3197923e61a28b2891cf336c4738ec903fe3e5a473c1f303ee3c12470c3291b5d237e46f8be317fa07f45f748df91be07e40ff8c3291bf31440fd8c2491b7306c5cc8c5103ea2fba458cd111a521f1c69348a796be391c69e80bf194922364468ffc90d7229c458886b196922c60fd81fd1971229e6798cc303f2342a446c1ff1dc521ce55884df156521ae0ff8ce890d307e4793486183f232f242fc1f91e49204631286c6811f023c0ae813b12565d120ecc689010207623eec08700b6009a3e6c10d06651f2e5c18b810b4502de19c80b68f9312bc34b47b3863a2dda3d8c8df103e324c44888fa8e27077c12046cd975a2efc1468bba8d474c3c73846958b921a549ac46a181ea456a32fc7550f89182618087a280f3108403c45db921e1fea2eac5cb161116de0ce8cf08b5b28fc27184d116e115fe3fe87768a671f242998db5053636fa299c2991f9914b679b8df10562431a294ceed1b820ac480945219a6e56046c743a39e060e8c0d38eda8a3b10742b0805f03920c02287cc870e0231fa269c5c72dc112963a797c689470b2c164824088230ac46c4406980d20912207c7910f2e650a1ffc15707fe007c55b91a515550ffe53291a514b50f6e3be82ee874b4294791829b20590e8e0d68f02871f429479182b11bd10e2eb168e1486ef382c72c829b1d390c3e21b881885d315d428142c78dd2619a13ac6b9332e25c2126c011013e467404c811d01ca2bba0e9c1eb03a62cf20f5c4e309ca29520e9c1d303d65d5c2768b4283d703b499e41d394aa2d04bab80ec82e7244cbd240d189da03420abc1c514ce007c55c40ed89da136c5a440d189b6071454e801f169102a66978c950182382a019c20d02b2093407683c1042e086c59686f704320874096811904ea0c7418b81d3058e2e9c0f58dfb1af238447008e092c7a34bc0ab80d10d0a18dc1f08033009a05cc422884b102221b405486d483d709341068159043203b41e08275062e074c0968119063a0b1c2d1821704362cb437b821d02c207ac14c8d7b1b1a34ac342999526ea362424f8485012907ae0b08159042e086c59686f71a6a397470c8685332a39640f5980084eb09d41d99379058f2ea45c88299177109d65d68bc502c25422126c267041a056410e821901da0bf409c930d04d264740a641d3975a2e4c14c8bba829b0714405982882730c5c64240ed841a056410b80ec822f086c10c97be81db08340ac81690bfe1d3c18b8c8526f20864b2785570765007e076801f01fa0d6c19b87b50b521292076c1c501da29541638775003e03f41ad8303066e0974c5196f12b520e9c52b8a49014e21c41c786f323925804b518d6d061e293a076c2c73232007c0e2839706064c34163877500220cdc52b852110d60bc417c827513ce01fcab8406985a2090a00fc01f01da04e4055811700d20cdc505814d14a60d8c47991d70baa0e8c3ac80672f0227920a6c775070a46643fe86cb029a14acbdb8a46827302ac08b806921b622bc8e48f090272284495685da8273045c05590db117221dc0e98f09115e4724b3380672e1227ac33d824c822f071452780ab058e071419b87610b5a045c1b191a3237a23dc4808c930fba21dc36583a313ce15040e28337026a29544ab8138822f071405582c7022e0e2c1c2877d2f6e2954365850f1491045e0e28a5681db007c0e280ed022e0ba41bb836307175c2452b4377803e0714076811705d25c2452b80ab06ee15ec1c5887310dd0e2e0e28337074a074c1d382f113ce092cbc64377838a03b408b82e92e12295c3d780ab066e0e2c3ac87cd237a23dc480854119261f7443b81390d96074c05396d113cd0ba607682c780d20714506411781da01a40e28a0d0022045c1c2895f0715045e05581c501da2954353839714ae202c1b181170eb25674aab85b70c12279a08bc253066e57c491240ed8ade01a419b80ab07161d648eb80ed14221dd408b82c721ae1f2c52282e902b20c4c18b998913d6058417c8ffe858f01a419b875923ae284447f8901242e21dcb758569147619e40e989eb049b0bf4c2941d3866e093208bc397038a05344059225106223fc17882f9242e1ea44f58d570cfe28ea076c38b0eca1d8c0e940e1a29a18b4363401f866e03b4163801f01c2019c50b86a509c24f4445791c91bda0ffcaee40e1803e0b1c0768a1f066e285c50d86a504e1007e16380ed00d20cdc2368a0100ce24942d4801f14363c242b290db11ea09c49288761144222b4457857f0f5a1ecc3d886a301c2224432f96a30a3a1b2c3798a1928a6569c20884a2803f0b1c2d480ed00d2280408b806914020e5c163877501da071419b880b003e288208bc56f0a22019c2dd80110b920e3c18796a30d96257c3799729244214a42698a19115a045c50a840f11225bb2187c7bd0f761df40088f77240a27c44c483db02fe26143cd864f0a5a157407295de81db0b1c0768069072e071419b8a011442150c8eb8f0905f21d6450d955713b50b1e0e28a1c81db6464500806980d20cdc350837705e603b41af801127ea46a41d285630a6615ec4378861058e09d41874069a2c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5e53888b0813719cc3ff857321be4dec0df8a2d072e2cb43f5858d0b42026c2f184c900f6092c32881c50146019c2828945160a03f419e87f71066281a04dc7ff0ae6178c0088a2d07262c2cc1b85050452439404d4b9fa6f6437c0df80110ffe63744b24a9fabc6251654f8b9e8f63019c50a89c5143229c43d84673a1be00443ff89450fd628b486f86730cce00443ff8965138208cc2b990f3328607141d64b9f867a34425c9ca5f015a2b025c8cc3d17de0a645cf4a2d8ffe5f24008894d21be28b42da969924921dc4bd186e72d3663743dd82690e7a1dacbce43b78ec20eda5c5c051004d2e0e2cd8dc511b92dd61ab9626969f145c02341ef8e5e07ba578c04913d12b7656e87070e1631c256ecc2b0e0a30ca4fcc097004d254e4a9825704b62d3a4a9cab704ba2b721c1c59b0b32145428b833106660e0c142482d8a2e03a23bfcc05180e168a337c8e501aa406a1ecccc103e63382052c0a5026609ac54142fb850e3732052c0a5024e046c01e813316d23e22052c3d923260d3c34980a502661f7c363862b1b9a04cc17d8b1687bf30140fc8c3887b304cc1ec8121014a0f4477343d982660f647c48119025a4d1c416895687b302944fc83c5071502960998a8307be02941ec81590cde55845b2466f87b20f7c57843d987b24f348c943d987be0294472811b07b114d63bf866f0c9d0f7e31580a502662a0c36386930d221a3c4a9811b007a045409493bb100e07bcb0483df0aae488c3d443d98a6a0f620f7c5450aa231645cc87a903de07cc3958be292a718ac09986c70d1e2a0c3ef87670a7e0ed42dc856f28e64ccc9e585572c1102960528119024e04b44a9934712ae18ac1da914d2666155c9e54953824e23160908168859b1e7c2b082cd22b520be0d789529013201c404882f15e205640998b6b0d1e2a6c5f088c514e62a0c24c8d810c565f1a57bc70b0dfe3e2c57b8fe496e323146a84af783e63ba2578c159026620bc54d8be110122bc457b8b6592020f5257bc13311ca406c0948a730eaa618a578c3d115d3056441789f99f1204ca462c49b150520be40483c501b3201c06c43cf813e0f3a404c159026627e41d643d79c0a39f457e8e7487a72ba473c43cf8132009a1e4c72f2e8d099e5e78ba903fe2f020acc26b105e20240ac821d0436099c1dec4c9066a43e4131426784d62dc41338a0f15ee0f3c1de81590116027c1eb426782660f241e783d315e22cf457b826b04ce20bc4048b71118a2d941de824b222a07fc70382bb1bf52bc60ac826b04ce20bc4048b71118a2bdc1e983cf02661a4c6408e2282b309ac133882f10122dc44628af7077a0f4c1e783c9026605645b28e2315e263f4042824895e3316c53299a103462bc2462ca55118a2baa5b8c1330d4e20244178af704ce09ac1e983cf02662dc426d84ed09d62dd4562978b15a92dd61e783d315ee0f24711878d05452dc65758a8316cb39ac712818b1c1d2baebb58a5509ca2b32417c82f07a60f3c1e48aeb105e09ac0998b6516df1a4c3604b6587a620bc13583c902662d7c5b1c49315052d7e7198e7703e6382a584cdc500e520be57b83bd07a60f3c1e48b09011620bc922803d07ad2d367058e9903fe39da5a1cb770b4524962a9854f0a2e249259ece031cd607fc7314b2fa076412c0ff8f0095e337ec0cb8c9495132a245784a879a922a1c0ff8b2e919f233c59e81f703fe3b3a59ecfb703e63cb2584c3d307922c2259bccb303ee330a597cb371a912c760ac8ea095ef0f241e98af7042e2c26ba3813295fb00d40d2817a95ef0f3c1e983c9248a04cc1e9821704d60ef41e783c9007a04546c18a832eee0cac998827b01aa3ddc0744aeb8c560a8a574ce3503e63832550cfc1210207cc79c4a8b926a0f8a36dc6db1515007600e800f16b12a760fb8eb095132a240fb81f31e3d2a2676681ff1f5529e63158499094929d6ba38a750e5e11fe23f8e8094cb32640f98c9494b324ac94d802694a324fc46a4a4b9d023aac0ff8e14948f16e42c980a31b8a4b54ac480971259290e1b1925b10de57b251cc09528f20eb2516c7fd0ee216d42b992e7129a1ea2482c12f007a2da2355c6a50d0a1aacaf486d48dcb16e448245bdaafe16743fe86e5310a12fc8ec85bc943f1ffc9ac49f3986a4aea241c5b1090527a60ca918a8d2b1ef434a417b8dfe05ea31cc7730c710f5ec4683d693af004455043b38766081a1dac5f3076924fe300893e93a703dc574430b8616084a4dcc7192a3526260998b2e91c31d5447047dd82b61f724bfc1b727ad255e5f48212918f0b3ca0a427b87025c9446a832f0f8609ec307481f82be1d3c30747f18246231a09ac3490269133604e84cc8f17070c3c545bd8fe2275a0f1d72503c5160e3c0897e89030d141324315900a16d492c89570b7a160c1b184810f5e4b341328025062a507cbc28a08862b01ec18a89e28b0716d42b9880524b2256c0e2898904ca5e144e19923153e01ec2c189be8b7b16d497384c9100a49644ab8573004a1ebc92481c513a60d8c4dc8a3d014e4b0c974881f140e16f4c9189e093a7256c92489ca93731ebc1b18a3d015a35949748d69067a281c1c08a1693130d241288fe904d22c724bec265127e25c41d649678bf2181c3638ec492af256c0e28805004a15cc4ab83472f0a29e4c918b1c92af) (q (ReplayFast.packedGroup 6 0x1b545a697472b5a01ec10c8421101a287c7088e071a5e128441e4ad384d209940a3872f152a09ac27c81612592054c1338bd10daa4aec03d805315a61dd47bc4ad384d21cd439c9152952b086c54a448182c21cbc0a3826504d2120407f80f5259224a454ad8fd0ed5120639a872f09f2051c132826b04d21bdc0a997470436085c36a807b084212044064a1f83fe34fc71294f51d411b5664a8ca103fe32a227cc805013609a41329249186a4aec2da895b028e09ac92c92fd0e6213e4a8086d5150e1dac594831531c22a523b5cbb1166e07fc0f98ce28dab4bf439b8731249209942da92590ed64d9c04d8269186a4aec0a3826b042e287c5698b29062a495c36a89a695a734440ff8d26959f152c2a492bc95932b4426f8ac895831dd42b987a8956319bc9cf4aa9a82604541974a9fa3060df254ec12317d905ce1c481050f8605ca535c9a718aa2e4a468ce0703fe427c7b68d671a322344848419b83363ac2531cf3d055a432a39dc48f0e7528b6842907f20de3da43f68d10943f3cdc7948ec3198e1fb479e49e59e4641940ff90a09383056caa38938930f261c7a3818d19c1261e0d3818f199125064a08f6b031a345a4a0c1a71281260e4f9849922a51b560ff86d5042e368c4b7c1a7031e335236ac1ff03e61b6c0d38ce28caf14049de4165828e226c0b281470dee3bf444d8f131e361e44391872f1e323c5c78a86150c661a1493a86571182210c45d86d50942351c11082251d6e3c341b0913a92bf046c70a43978436088436d839703362a72464c8c91e3924a610c821b3011248e0cd8dfa91933ae40cd8cba91373c4439c8f1a82c309ac134830102c1059613582691572136427486a1156a5d94558416184ca226c464834b028e099477e816102ca248c473872f2089248e0a386f7043a086c10b90411ab23d64026999531a21a1481e872b207d2326132814711921ce4822834b04c923261a5903a9163315c550489b84d609a417a483194c60d7c26c8aa886bf0d841af8a6a8fff054c59e47f389961fca3f7cab9161a29720a3c2650242051c0b08e1502421cbc3f741af992a06bc706414784d6051c13489dc8ff314ec18047f380f62ca45ae47ef9c1e049c01947b19e6e3b0c0cd8cc68daf1e8436b87a28ddf4dfc81246a1a0d22ae20a3c265028e058409381210066383c3978e148a77048498f4147838a051c13489e6828f09a413581470442089429d86bd0176029c132824b2fca57948fb86a08d7b0bc417a80f529b91a86bd790db27a213645658ac1049a2b4a29dc01f04d226fa0a3c01f04ca09ac134853b137e03fc0a392c905ea0474af28875242e4c1c86d97af13ca277c8ce89e08a7709a435086bd003e099413582690a7629aa35ec39313d51a861ab833704965b62273ccb902423252241d2b5034e063c66743979d7e3ccc0cd8cc286d3052c35e86a0869b41ec60e906a85bb23247b2409ba38a139c04d80110ffe15cc2e485b52f925d6c16e94b1069a260c491853f044a24a425787ef008d0d363b887ff09ce0b745828301116207143798aff0ff10b7627380110ffe15cc16e834d110a2c2c4c183690ffe0c041788573308e139c04d8759145a613c01183971062019a1b4c3690022261a1b4c5730ffe0d34c2384e72f9208a436584c9049628b40e282f105fa1fac5968d4f043a0274581806706d2289cc0389c686d30d1c7d4889b1aca344478d8dcf1ed10d3616e87ff09ce026c0e28a1f0f761d9cbce89830ee21fe410c8acf31b90b762da87ff0ae6611c273824b013600445168771038a1724288948f0ec61bbc3fc87f3143e27041a6896f0f522cd493684830c8603ac16e969505ea1ec44ee8b2906d2316a3d8ca9f0f611bbe04d801112bd0d363ff8a2d09ce026c37781b10f2a16d4bad97c90ae61dc41a6811b270d1bbe18086ef2d292c2e48787ea95ff0864567cf7500450df61be94e2955b2e445568b9b05562f9a556c29505262e524b2c1c115fd139e2da8a2d09ce019a4a2cacf155a14dc53444e7838a1ffc008809b09ce25944af83ad01164714119973f124662945bb8795013a25141178187117e2c0c18049458ae61dc43ff87a905e2259427381c5075a178cbad91c5110a08ccb9f98a50236611c379822f16162c6417e894496330bc44df89dd13b60d6c8d34b0b81d664e4c3781c9137e27744ed89e304ba49924b2d75b0ffe1dc43f996950236251604d97df0ffe0714bfd434d869a193a494ca1f0b3a004451687ff0ee215cc4c187a912de2704320981e89cf28b43ff857309cd22c63ff8573145a52c4ca146739fba33a47f08c1d1e9d0f361a3834116310e5e4e38a0323a6284a04dd37b21be004451687ff0ee215cc0e285c90ce6026c1cb86690cea0bf44b289c1106624a4c27851524520a041668017083e08cca5883cc90671a6434683ac879b650c1d64397813619cc86f88330ffe15cc3df83cd0ce628b40e2839709cf139cca1439780f60e5a1e6c09b0ce6437c1e688338ffe0714b9f8a1f220e08cc1d643cd838a1ffc51690df0ce6026c181858d0b3216842b985e3079a63749bd43cdb06e441c1d68b5b0de6028c282409b8ce64dec86f87ff0ee215cc0e281bf173e534404d87eb0b1a5d6c03d83cd165222c204dd0df26f606fc3ff8b9f0ae61dc4a688673038a1fac3df807b0136) (ReplayFast.packedGroup 6 0x2ffc1d6812f08e60ca45d3958701da17c459340ed8e9e44a405185bb14f22ffc3c0878f11be1e4409783ad08e6026404f867701ae158413c80170f1a0ca4caa839724d60c7c76f841f01da32ac924873f2f4608d411790e5038e262c41887ee81db1d3c89480a30b7629e43c6844d11be2ffc1d6812f08e60ca4caa80ed0136147403340ed8b761d3c8948a790146027c3c6809905660eb45ff8067089a03b440088e10a3a237ccaa451d85d62b74935910e81db2ffc1d6874f22521e043c6879110161a546d5867704f21efcbd297b70a2e65541178397209e071c4c582bd01da135ccb342b3814605642dd809f0f220df43a79129025e182c3c7878d0132004428e82b3091e1424b2b8153004e172c918851732aa0a0c3df880a8567028c0ac874f2252182c3c787810f1a1e4404f80990b76004440585c90d2a183c317849d0566165cae781cb1b8a009c06b96ff21820a0a34ac5c90f7a119496d89808cef004401391830eea274a28ec11b11ca1d3c0ac878d0c1614748988283002e00749b7978b3169147608d88e50f1e1e043c680110246044cbdb851d0132027c48e97972306035c40589b50c5e4aa228ec11b11ca1d3c0088113003a30d458b838129be4dbc3e18153316a00dc33b8d9321ed098ebfe934104c60e5a239c08b161e2ddc023440f881e07ec0fe8f16881f42040fc8f3887b75bd45ad43a1a61a0c5c1b942ef8b8a558a104c2ef05fa1e448db87950f0a026c1d08797024e004401e811b022a04a4b05995f07b6028c3d58473081e147417e809b0b920eb410481c9045e3eba104d5ab1b8a62d495c82088a3b5ffc283850b2b56624a239c12705de0e843c891b702360454094960b00221a541ed809705fa1e543c287970b925e8c373943d0e861d34315979d0c1e24b4523851c87b72d6c7c443a185de02240118791236e1fac3de8b6b0236233423942ef8f220e846a791b7108e1e14008830131ba26141779421007a24aa1d0c791236e211c0938011060263741d089852d2a18aca1083ad045e00f449583da8d7b2554083465d8a0e082231cc08915f118860288055047e0dac12346119ca23aac7528e2715e232ba104c3351d3d04ae49582ee824b082418b812502561482305c089165917de3108623215517562ea8f21052e3bca2eac2ad052640aa2dfcc6118ca1be4631453582ba0eb227cc89f0b45128647085a2890325044644473824e5d1c01143d3872a2a6454443c99ce63a1c0ff8e06872f27f444681fd03f23cb21c1c5b90016039c13542dd816658ac0134091825a0274048930c84d704bca3988dc84d35504039426596520c54c708a3a840b35842398d5a83ef02cca3e41ef81fe264a0b2c3892cc5058655088b103ee07fc76a40a985920b2c124408989f2051c132826b011202a40a98a4b028e022413584f90152054c740826504d21cac38d873102c2086c8c9816503de2da4082803f120a114c2c584c3068a1fca0f7c16102ca085c395808904d613e4054815308da126474a8ea5195e307471341658e621cac13282691305058638d816104d613e40548153028e0994134824b02ca56b4c7e8249070229d20b2c16509321cc43958147011209ac27c80a902a63a041328a6508a607ba0b2c26904d609940a384f9011202a40a9872b0e6205947408b73186a27cc53281ef08a64f144cc803f0aaa23744d480e083df0994135826911f105965af83d31d021adc31689f314ca114c21597190d0502a60b080ff04ca03d44948089028e3dd42e580f5071a09ac27c8929301202a498f8123023609a413298fd04520884c058089028e1cac39881650eea0bbc16e914d03de1e8431c857506761d54307899b0c221fcc1a2908720f23da483f82051a210cee091914d22fa1de20f7c79703dd0b761c1937883df18ac091811b0b96453440f85d5135a12920b2c72b11ca14d4172862b03de453440f40a981125a840a382650c0e182c5b997252e6215447ba87c522f9022627c826b01120cec0a981612592088427c826b0676054c0548161071a0ad41348265028e1c8c39c872f0e6a120446786db0856019435e834b028e099436d84f90dee269c458865d02ca0c34460951705b90cee0548265028e0f22054c0a9007e09ac132814709f21cbc240808900ca057410c821b042e022cb2489250f6e16ec0a98bd102c22e9c4958b77065217da054c0890902019439a872f0e7213e40a3826504d609a437b83970676057410c821b042e022cb2492e50f6e054c054433b872e1204135826900ca1ce439a8453165209940a384f90e5e0224ba3815302c24b241c682211b262a2415997db2dce29c419d835d134e495a1cbc48100ca1ce439a845304d209940a384f90e5e027c01e84a10b7e086c11088cf0db610ac34181a7072e269a341cac509c62afa2dfc4f904d6054c04492c902c1128613281470e5e0224097858b2e8e086c10b826904ca051c39187390e5e1cd424080650dee130c054932102c102a62298b4d015212845358d388943287c0ff97e2811302242d0848100ca1cd439787390e46051c132826b04d21bdc089810501fe0454ba3815d0432086c10b8dab0d060584b7384a10b7e234473944a188a600fc5ac891712565722240c7350e5e1ce4391814704ca09ac13486f70ffa120454a8ad30b3e044c08280ff0986))) (q (ReplayFast.packedGroup 6 0x7c06c940881db1c9c38b968b1335036606c831d0246046c0768a79014903b618e811b01b2056400f80ed02a1098e15e94fb09b629520a8c133003e056446f831d0246044c5ff880908e60ca45d3815101b22cec0ac8133003e1e34403878f04c50c760ac801f0266036440489fb02b2007c18cd56123c5036640483190266036404980a50b76007c06a812f07a2239218cc13301b2024c18c80a50b76007c81483d112010c6606c80a506323f5218dd193065245f218cc4990149024e2d085950b36163c1938092861744a409780d52051055e0ab967681b3007c09983bb01b10bfe3df8b7682d30abc1588f1482af1b140ff81fb1fcd03660ac801f075a036418f8b6481b3056400f83ad011604cc46f8bff161e36ac5bb860305060dd402383d4803f049c00f83c501b2007c1e283cb02b204cc0b485ff317e55743a798590a2e0bfa096c7633229007e090801e824b3fac09287070dfa426a092c8d12131034645b863529e10246487987c8067171ccc7401f824e034410380d1015604949bc8213003e00cc051812d0232055c3c4879d05fa499c140915b0c061d54048830a84e7361c1588e8a812300cc0488831072a1fa4139430b981615842d1943309760f720abc0d10066007c05581251062055a139c7fd12e6019a0abc169275a5f7a092c1250bfd0346019812702ae0494019812702ae03445d48bad261a041418b83a1063245f4be94157a61a17fc0b4812d04e5034609380d1024b1e4429040d181a207b4093930d062e1e4409240d1824e00cc6ff8d7f054a0ac472087911c9d007e093831b006602444188121063a04b408c80d1061617fc10980a30156025c9bc95fb12e61ff400f40d181220c74090831b00661e443c48521322a1ff400f815701565edc1d086c901a202da0abc157261a0ffc051976a863b048418d803310625ef436c87910ace6374c7e8521059608fc1238317295d007e534801f15750c6e019831b0616049c2b38791063607144058033063a0dcc38b84a3113d0c7618d8791261a0c5c44f431b838a00cc048883102a60c7419b85670f120c6c36c807b007601ccc76817d18223de45d78bdf17690cdebde831a863b081c048831b038a02440a9880b006620c404e86d904d21c848a9431b937e007c4ee430fa6f21282185d30d024e04b409081690bfe09ce18b83a1176629e4185424d80460c02107d4bd19621be44b78e0e824b38ec1588d7c816f3a742088e0a8067083404481c510164c3405b991d0dd608a43b897b7043a1efcae78121020a0044093812d0c1600cc0c381250caa083c009848b30fd0496048812d261a1efc2e4810510622c745e78d3f1c4a43545d395fb009a3a44caa861704e60344c6840b7a61a0c440938121016e00ccb228791053902de98681c50e5e1fba048c0ff016e1fe409080b70f221e24048824d261a0e1c2e58011106248ccc8795b7123e482c2a9855d061e0cdc38b836d063a0c5c11693690c9e266c092831a86db4c341c380112416022404f97d2866f022439f809f046a5f4a187c55d0f221e240448831038a1cb4390830f048206dc04f803f28ae140a187c011063a0c5c0f3822d26d2193c307863108022a9c0e4424d816e093407f853b0acd0ace0729914851f153c28a828e84ef005c0078517061e01d2126c2130122022405b801110620714090809d012e028c577920b1026145c11b91030f121e740e482b3103104768e08b40816f260c1b68993012220c405b81c5066e28ac51787af136a28bc3d78a030eda0714515833704ee02ac12684e90ad2424c2eb9101023a1a7c3ac860b07420ee2126c1c514560cdc51183b711fe485c983824d14490ede2d49771174a1d6435694ca84ef280c3b68a7d1d12284c8f6890904ee336205bc36d01fe07144c9809110620edc52b8a110a7a294c29c80ab144202dcb8392688a73071452b8011261a57946998875148a485c29c97d1149914f60e28a570aca0cdc05b955f1442094405543b7838a0edcbc28a0c876f1ebc1db88f723d6479c4e743b7866e5dc41db87590a7a5e14505453d8f5e0cdc2b799150f4e157c3b48b7523b50db60e2899301220044418833713060bd429e82f332a628447848a0b0ade16e4044932d139e5dc43ac87a7322a157c1b649cf91fe403490b835d2fa24f445008a090992498a29ec1c5066e28bc3d78a2b0a7a26d64e78a288a7b28bc501876d038a28ac3d782f500220cdc2b7811d0fb2241c8e497710eb21e9ca4b99150abe01041b6411d8b7215bc28880ff0b9600441ab8a7d0156022448f81c71d660734996811d02f201d4ac4853d07e610fc070873e93070e3407a8982892b125407049938ffa02460908090930b02743064091838a202c008995f013e02424c1c12121b125069188a0a92530974033491db2aa140a482ccfd29d232da47cc1bd0c150a7614e88f920620a646f948f985620a6c6e5429d9e76368414e8ef691a31c0484f48cdaa4a296a1a9d7b50af60d4a058c0b1102523260c68cfe913f0484290488d8e6a06fc596483d8c52459a418c1210f36049c3c68168901b005400b97ad03d11c4e1c687129003244c3fd47ef8712202a3e2c2c92a191b5610e987c8d2b491c3db89f51031147628e8dc905563bd228ec2950526367a159c4b5086e140a076c74f2252028c2dd8a7911be) (q (ReplayFast.packedGroup 6 0x2f7434184e915990ece00f880b1dcd0e8e0a9836a86eb007c73c432f803e189c004881f065d0dae00f8f88869f007c388433f803e490a189c01f20350a7600f8a4a84270f440a841e983d2022414e8745100e007c0f48089075a0a7439f86e90e8a20143fe821302363734470801f075a08cc0458833046a237c5ff85350fe2027c19f81528427007c04489fa83d302240f441ed803e3dd20f4c01f053a0eb45ff88df05f618c40f4959d0ae615d4109873d0f3a07b2109c08b06d61b8c08286e9001224720f4c01f0426007c1d6808b05f6567414e863102ae14d46e688e505e20c4c00e81e90afe0714c64880713660d3c3b087af08ee28fa1a7ca571a662912193c01f13f50c4e00f8dcd075a237c5ff853509e61604470826513f50a76044829c86233cfc0ff90c885df007cba341e985920c7c144860303d10b3e23989fa853b0a74106879b003e0d2c2948f1b03f6421214ec01f0427046c4fd420d803e2394337820d0e6a2ffc1d693fd003e1984336808b0012239401e80110cde009c33c901b101a0c9c96d959d09121f52106c01f041a468444e87751561083600f81ed91ca00f400f866f01d223920a1c54d0f3e050c11b82250391049e2b780e882430e8c4824119811250f2055ce690fae327a00fc01f024e04840f6401f824e0bbc106801f0242385410981210232007c0558e3c8427048400f8e5081570b3c17783bb0242084c055829d003e32bcc1496db2fbe0ad41658e271d561874a738837109a267489642cf803e0b3a177d30d0157049c00f80ab02423642055c0ab05de260406e8105003e0c4c25c979d268e255c61f874d22f90bbe09080dd06e902ae06e812100220ecc1888921069e02ac5f595890b721444082801f06260bbc24a431382420c4c05543b3803e14f218bd34f288d0c4e00f811916290b9611d8e2683db04cc00f94d7078207b214ec127003e0a74167c12129ad0a7614e813307820f0c0f6c119003e38f40f68e14853b048400f83bb053a2f645ed803705ca0b3c17e879716110b96090801f07760a7470a81191c7a0c04bef81bd015607b60f68e50853b048400f81273051081e01b8087171505367d29188828f08d41198148827314ec86290c30dfa402208cc207024e04640a38121053a007c09c8313043a43d418b814c853b04e408c83c707820c5c1e24139a61a04641e383c105ca04e41e24119824e0464090829d26190ec624287c882330ec408c429d862e0f2208cc01f01161ecc1a781270242046458791950be6180cc178139053a30fc551429d824e14cc14e81fb180630041d9454baae6265ca40860e8a8b054c308453d824260a229dd7e9201e1be438390108a7302243a044a19bea37dc37c8df088233f7cc808fe487ff152c9b842fb891e00fc5b442658116044c02399550d39004e3ba8012838b022417d8805249247140e284a1011600f413285f50bfa145430187df001236ac208980d07fe148447289af060114863a7935687ff201492485c50e7a1fc4997426585f6128401f80370cae026c8e281c507fe1044132886a89771dd4b5943ff85f60ffc28c8805249215cc349979d09761b1a17dc3ff0a3249240e283ad0fbe5e7417d43ff900a0ffc290840b15ea26b2290d24907fe1f7c40285730a420becbce85b11996529217dc53905f6046c99742fb900a15cc0e28dcd11ca0a14c6482fb05921ca4a4292e68a73492400e4521a4920ffc3ef88050ae61a4c363862b097753443ba81c5247612821ffc1c5075a128401e803f07fd12869248b6887ff1044abd83fe882307141d68805249219ec60989f708032cec0e443ff838a0eb49248b3b10d6195cb4043dd812e24b413543db8c562dba1ebc8c511c90b963ba801f042e08641728fc724f90f569238aee879717242d143c9803e60a21e2c01f0d450eee093812106eb007c1c5427384e6381a1b6d0bb216a1c1c8014021804234548458429211d00860108d1308564232010c42700410c960ae896683a72cec2dd801f03a604bc0828151064a08648c989fa864b00dc0458b3b0b7604bc082815d122e188430581bd2489074e59d846d02a20454192860b043a06f40e0821903a61cbcaa7849909260db45e98bcd177a2f1c5d48afd17910db68c984930b76054400f831b27465c3c40541d3811600dc0ae801f02a2045419282190c1a182c0e081bd043a2cec2dd83750ffe0f24044836d04ce2f442369955174e2d340e9839907ae39e21dccb0f16850dd60458115167617148ac8375161e2ddc96d96fc86eb00dc59d915900ea015c029832502a2007c08a82190c1607040de81b3043a16ec0ae81e706ea0ee4b878573091e64e44cb87810c610ee68ac85c532aa44acb7e437583ce05742a285510b321794ae6828f15524e9a192c01f06ea0c944fd43b786462d0a192cb3b0916464c19283a1aad627fc5d48bb503f22f021bac0370116045459d85bb02ba054400f83a100ea009c8ac851701a603541ed8375232644f4ab587c1101624dc4cd43a180a2015c02a808b1676007c310824703ce0dd424584930e2e13046c186f50b920bfcb0589fe86eb007c4fd437381162fb4390836d85fe202a19bcc7918f630bc37c8c36863b021c02c431986321c246f74319a0e21c1c7ef42bd9fc641ec380908082a32ba40ac8133003e054418c89fa82a3) (ReplayFast.packedGroup 6 0x7c6298c51000e01dc04083ad010e15fc0548d0b0a6a081c0dd80511fc63c5496c906b0c46059c42088ab0a661084225951120f506ee01b811b1676044c2398a9d0652491ca7684ef0a6502a600f81bb1eca15fc0038081075a01dc78a8c5118a602a408d8de10532408c10082bd0176072c23942bd803e0eb46288c532a0212c415bc047065211ca100c0b9101a072e19482648377007c0038081045a0eb2054c01f01023f8c03b8f152e5e45fc054415989924aca040c01f1e2a02046858077000e0554110821b044a3d947d186372a461a240438845107202a40dd906b07c2188c4528747002218c40ac90530c1640fc0e599ad054a189c6f0803d21a2211c894892b136209ea0acc01f1e2a0204685800704423d94a918845107201dc05481bb109622ac31b9085003e41ac0ac888d20f61864214865a8377123c0d8c03f1b25020600f80070362007c3188077000e3c54c2d81bd11f23784018822104363d947d1858502de20dc95b907a80ef007c0038f150d9641cc0408d0b00a206ec10082bd0c62616c0de82b711f2378483d90dd0062186431992b7108222ac32c8421084a01dc01d906a857b007c00380811a1606ecc7e8567003e001c83980811a1606ec36582011fc61c0c1d682bd1e2a41ec30c8535040e00dc043805118a2314c98984210c922d6446e846d2eae16ec1dc8231009653b48358935248e0ca45d342bd838663f2100c01f1e2a08047f183ad031214f2100c01f1e2a0adc83d818f04010ade00f8c5118a600dc3c542879fc608061108f648377007c00380811a1606c681f801f1e2a66b415280111bc203541034081803e02047f19073000e086c00f8f15000e08847b2818d005a3e8c036d5231092206c344804900da135427580828103007c0629072800f007c6b080811fc6001c05f8d0a8153007ca27816720f616448354007803e02047f18f150d9602a4003804300aa3d940c49505108a20e40d8816720d639ec247843f2fe217fa0d8c01f006e0eb40458c5118a62d642488485048e42141db811303a5001e00f80a9000e00dc04083ad1fc63c542af907b00ea007c0d08619084213f421f951116760b148354169887240fa054c01f1ac202040548fe2800f007c0408fe31ac2001c054c0c320e5001e00f803701023f8c78a86cb099205a40c38007037601540db907b057a40fc30c80a901464b648358167108222aca888421036102a600f83ad011614d46288c5316b223742dd822b02ea65541dc9061141e0ca415b9022800f007c0b48187006e02041d6808b1ac23c543658c5118a63d940269505108a20e41008b5905f616ec242906b048e188c1db8323015204540809805000d080600f84c902ce41ac247843f03634acc2854169803e00dc0408fe31ac23c549eb8f65009a0624a828845107205a40b3906b087e01ea0b4c01f1e2a02047f18f65031235840269505108a21f41d6808b0a6a1b2c6288c5316b2317c17d846d0b7612148358247006a188c1db83ed11ba10848e28d5481bf1dd42b04081803e358478a8c5118a60204685803701be080c7d1918910a220ec40a816920e608040d88f65057e581421c907b087e40fc30c906b034a00d48674201803e061c0d986108363007ca85818f02de41ea0b4c01f0102342c06f82031f4635848c4885510da54d483d8851102a3c5484295ad003e35847b2950b0316180206fc01f0d96020468586311ac23c5430580df030e06cc0e090dd1eca203c83d40df803e02046858d611e2a05545a9860b11f241ec0c381b3207e18643198f652a16211442780a91676007461a8fa325b21a240ec906b06060f844528747050e66b2054c01f030e35847b2950b108a21f481f8f1508da123c835803507da334c2108519054a5bf46f0408180ca007c6b08f151a1600b40228155018241cc73d811b1bc202a41018fa3010246244288853107644cca27907b0b2241ac1f0862302ce205c03580df07dd02a600f86311cf6046c6f08f150c1602a400f81bf02d102a600f8f151ac2342c31880c11cf6182c100811b1bc202a40d88169854a40fa054c01f1e2a3e8c0c38d610d963d940e5950b108a0a640b4884f2046420c0ec80a91585080600f818702363784091811320e6092c6288c53039e1cec239820120d6216410b888f1eca542c14c82a5108a408c81f887d065206fc2d1907b069a116c23e92028c63007c310c15921091846a858f648c031e6c81f45ffa106007c0b485d7823637822c0c627103d15fe00f8e7a8acf06dc7b2455f803e1ccc842453d845a3d9229dc01f068e1d8483b453380a262d228ec01f17c22a6c5394477803e3b9a076c01f01da11dc5418b6b17c22a6c245868f13fd13ce00f851515360574349860e81db007c07684771dcd03b600f847717c22a6c28e80ed09e51476347869113fd13ce00f847715362f8431586c7091627fc3a680110c1d03b6396860105b2160c04c80ec88ef007c0ae86930c560f6c36384930916126c23b8727093249240458dab022a046c49e81510f22160c3c780ed12721554616952b089e1bba076c5fd01da24b4bce447788ee1b8ccb84477803e046c0458009074103b60c080ec851f154414743d1a9123fa21e4c719164a140a1e3c04706d50f1600f8c0503e631621e1c01f0a3a21fa1e0c01f1e6241e40f98fba8777)))) (q (q (ReplayFast.packedGroup 6 0x2bd600f956a9313007c4c44af1803e2ffa574c01f16352b7600f94be95a7007ca774ac9803e5212562c01f2385245e00f89169587007c8f24abf803e449245ac01f116923ae00f88ea955f007c75b4aa9803e2fc2553c01f18192a8e00f8c4e9543007c6264a9d803e3d8a54cc01f1e252a5600f90769523007c82f4a7d803e418a53cc01f1ab529d600f903894d7007c82d4a69803e41ba532c01f1f39296e00f8fdc94a7007c73a4a4b803e311a523c01f1ab9287e00f906c93fb007c83a49fb803e3f924fbc01f1a1927d600f907c93e7007c84349cf803e358a4dac01f208126c600f8e7c933b007c7b34993803e366a4c1c01f17dd25be00f8f1a92cf007c78b495b803e3b2a4abc01f1e1d24c600f8f0c9243007c702491f803e3bf21d6c01f0759247600f8dac9213007c6ee4905803e3612480c01f1ca923e600f8c1891cb007c6dc48d1803e4082466c01f1849232e00f8c26918b007c7ed48a9803e312a452c01f1891227e00f8c5c911f007c6f24887803e324243fc01f203d21d600f8e7290e7007c67c486d803e377a42cc01f1781215600f8b8690a7007c62c483b803e3102418c01f1785205e00f8b888663007c1984811803e3f22407c01f1889203600f8d029013007c8384807803e3422400c01f1fc11ffe00f8d0e8ff3007c78c47ef803e39fa3ebc01f1e9d1f5600f8edc8f67007c7ef478b803e3d823bfc01f1e211da600f8d4c8e93007c70e4747803e3d6239dc01f199d1cd600f8e428e47007c6504711803e40ea387c01f1cc51bbe00f8ce88dd7007c6af46d1803e351a199c01f06650cae00f832a8d93007c7cf46c5803e38ba357c01f1e891a8e00f8fa08d3b007c7d44683803e3e9a32dc01f1f01196600f8c8a8caf007c6ac4655803e34e231dc01f1fa118c600f8cfa8c43007c81b4617803e41e2308c01f20fd180600f8f688bff007c82245d7803e34422c2c01f211115fe00f90268acf007c740455f803e3fa229ec01f20c914e60fd80068a67007c44342cf803e0eb446f8bff059d144e353800683fb07f4289447f803e11fa17bc2f7141114be00f90711f6a07cc795450b803e042c1c3833089df007cbed44d59b162abc46644b1803e39da254c01f16bd11f600f84930759116e20c8e6c889759ec211c01f2811100600f859518421dfa1e2c3c51731001600f800487bf51340ad87dd08b10f4600f83d12742376a1e8c3d11b3a0a5477943d18556371a1dbc01f05a20b6c1be42c599623cd4cc842bd883a158402f864e8577007c15d8f0105423c4215dc01f0556463a143c107044a5132100c619031e45da000c6351076205400092b6814b007c7739193057e0af40dc92df2aea0aec052918516d2078401f803d058a18acb1c8dcd063e0ca41008719048e4444143804706e70d342548ab6869b007c7a8432392b62a42100c01f1dce2da401f820108a621cc1dd831515910b1600f8ee70d260aec36342bf803e3b9c34982bb1021080600f820120f10af600f8ee7045a0aec59d834b07a1072e00f83d08373007c77382bb03721ca4200801f05763b9c34981cb02ea1b1c2fa8b168373007c15d8ee701161a4c0e582bd29260afc11787430372160447242bf803e3b9c15d852f167651c215ec03d16b10aee00f86bb1dce55d414381cb0127024c18d4287803e0f7c62c4201aefe400a0e5c01f248603b4bfd4169803e52dc7f081891e25013600f86f7000e1b9c04483ad2f4605a4893804c82e3007c211404d803e1f4c12387e51fd23c6c7b48189009904be00f812e82d3007c04483ad045618ea0acc67112622002026c01f210e35947b4804d1f3504ce2e486af0ff5020600f88ca80ef1b9c29c4007803e01dc7f181691ac202fc68580371cf6056484281330102001c8408c5118a60eb4045817116b216ec089837282e3007c0039081026639ec0ac90850e42020462880a30226048c7f7880a82d3007c003908102b204cc8428721289201dc7f180a304aa019a0acc1590267007c003908100ee3f8c83980c302663582040c01f00ee001c8408081026708d41d64081803e01dc7f1813304aa001c8408d61018641cc842872100cd01de00f8621003e15fc03b903f1e2a0a942eb4077803e15fc03b87950bfd01de00f80771a163c542bf80811eca41ec054860b02d2007408d8de10562420c14c98d9204505a600f80771a1602047b28007210211b41148d61069a030424790728153642ca274077803e001c8408077003e421400f857f01023d94054801f000e420410e8fa30452089c6b0906102d21e442ff4169803e3c5481f818b057622a482982a5335a0c0c4238de08153007c0549073000e42040408f650c16089c47c8229030e0704830903f1ac23c5483d82bb009a186431a8171109622ac0b484eb0cb506ee080802682d3007c83d86191eca1d2481f40a9803e01942bf80811eca092c0039081099208a405485e1019a35845a98823104e41ec45988e91e2a1c3ca7a94cd14a902a600f8f15000e420410e8fa304523584054807b003e112c21f907b199a41aa054c01f1e2a061c0de941b207e20dc82982a502ce3784835843f2aed020600f80070446420203bc7232109012e30b804a800f007c78a800700ee02040548d0b00a2007c0c38c5118a61b4483d818f034a05a47b240a9803e067c0c682868103) (q (ReplayFast.packedGroup 6 0x25c1c5823d241653b21c5c0d922a2004411f881322920e5445a827f0e9e633c1c5410f81b206e435c86e301120044b2a81c9047208ec04e809711ba043c3db81530fe906e604481b88a9703b417e80a50dd219ec04480110e8a0eb41178235011608cc0e483b1006e0dfc29c84ad81b2013437b80a303b60964256850302a6108470f8e070c923a12256c04d0b8a16d4997811b02260c3c1e8437f81fe1eda104c8dd06fd03b6052867b011203b40e5c1c7028708bc1d6411f8146140a076c011014a1b7433d89ed01121b82052c67b01121cf4052938f0cf600440e681c7006e015499d88dd23e227b42ab876f0d1e1a4496d979c814b036433d80890e861cf4026801105fa047c07685490ae615d43cb9481014a35d44b881430b1616349b4809d0252048c28184c7017602cc13f8259072a09ca0a1c0d9002219ec044873d023e03b42a494810ade15cc05289710d72050c08281db092a22d413f81531615050e06c80890cf61cf43a182fd023e03b42ba804d0ae61e5c0528d750a06082c1048245048645241ca81b70286046c16381cb07ab0ab41558df8858f3d044b782af1b49082606c80bb02a62e7421140a58112029208fc089002202944db40ed85fa19ec04487430e7a013400887a129a203b42e580ff041235d43599283092a5f7cb2c854b058e12b42d183d50176131c2ae9113023e2c721eac0890e8635d439e86b3095a025c07f85cb0022027419d89ff07a912b607f85cb0b1661c42c580ff0b96004404b84ad10321584007813f16150b1e33d87a101121cf4a6880ed04121acc0268011092a5964941820b01fe172c0448241058e027419d83de892b0e1c0ed8a511765082633d80890e861cf424980890cf61cf4363869308ed03b604482090ac619ec39e87a101da534417e8743009a4a0c2de810509261f7c363979d076a1a4c2dc8b03092916f606c8259072a0d2c29e4563813a0364044867b0e7a1e84104854b2f3a17f4a688b2725061acc6ba82fd0e86013400897490ac605dc2de81db0456077412c80270bfe17142da8025286517fe06c93048b7b036404487cd04b20e541e88245284600cca80456381b20bf433d80890392158c2c385b51b8a054c56295ab0ac210dc03a45638112158c2de8dc48ac71acc04485bd0ac646c4c5a4563b0de158a2dec989177a464c1204563a866560a2a5c0890cf61cf43598d7529a200442dc91510c1e152c20e81790aba155420a81c925f2455c1f34209811219ec39e94d10f4200442cc85930e9a1a3c307854b057a05e420a98b50391013606c809b0ee21ff402685630cf61e843d492112f4608242c685a102a604ba2b1c0d90ac664641804563802201349ae86e711dd132e08288b4879303641a394f6823b036408e84e3167d0bd606c82f5060217fa1bcc3470acd0136ca2804d0ffa026c06c834702a6159a026c7fd236e013203bc0d91455013604d856f00ee0d2c2b1804d0d3e036451580d92eda09c458f411981b2288a03bc7fd02320de435d807686f3036400881190b7a15d404d84cb06f10466008894d0aea15243fe87710136046435c86bb2cfe1c643598777121e19942ce8237079104663fe811886f303642ba856f26ce1ff430b90a706820de25e6c0d905e92f1e04b814f017602744094bc3867a5ab244bc0d9060114ce1ed94c516dd147e44b82af0a3d084e076831282a3029429c40d98a6603640a88213178514e65e381fd83fa14e44b741fd83fa59b25e3c55f03fa403a0bdc03502f510061e284010b452f0e08d837c8823001c30886f913e5007e00f84109783007c68343a1803e0e8218cc01f0631148600f8520864b007c19243dd803e0f72185c01f06150e0e00f8382840b007c10248b1803e22c21e9c01f07a52efe00f973a945b007c5164157803e055a29ac01f0a692bde00f8af68907007c2414aad803e2ab2558c01f1561269e00f89a68cdf007c33748df803e237a207c01f081d19ce00f867289f3007c27c489b803e226a54fc01f153d279600f89e49067007c419426b803e09aa5dec01f2279059600f816482e7007c0b948d7803e235a5a6c01f1699099e00f826691b7007c46d476b803e1daa13dc01f04f5058600f816091cf007c4734b3d803e2cf2597c01f165d28e600f8a38917b007c45e486b803e21aa36dc01f0db5233e00f88ce92fb007c4be47cd803e1f32544c01f15112a6e00f8a9a9647007c5914397803e0e5a5d9c01f1a45113600f844c9763007cb7a4baf803e517a1d7c01f075d0dee00f837a9233007c48c4ba9803e329a5cfc01f2cc52e7600f8fac821f007c0874b9b803e36525cac01f27351f0e00f87c29727007c91d442d803e10b25c8c01f241d11c600f84709717007cbe74663803e198a186c01f0619058e00f81629713007ccdd4b87803e656a2f4c01f0bd1078e00f81e296ef007cc964215803e08525bac01f30652dce00f91408547007c1514b6b803e49125b2c01f24712d7e00f977696b7007ca704b53803e3e125a1c01f28192cde00f992e966b007cb054b2d803e2f5a4a4c01f12912ca600f8dcc964b007c86e4b1d803e5fea58dc01f2ec12c6600f921a962f007cb92437d803e0df258ac01f1d452a1e00f8a86961b007cae54b0b803e40a2582c01f205d2c0e00f8be095ff007c8294afd803e2e7257cc01f2b45) (ReplayFast.packedGroup 6 0x29ea174d0d50116236a169c805011d04ee393872902750af63d986ef084e296a141c1690fae0684557427396521e441be423d8eaa1d3459442138e5a2d8a0e3c3b705b60b4410941b99b560eb203ac089012e023c402804d0e5a1ccc1d6809d037208f40e3879105fa09cc16692670502005c03a42738236485421141b981b20044116822b06fe054c1398791037109ce06c842305460b2c12c921504e509de06c809d0112025c04788050146004413b9379242a0a0cbef8281322a17d42fe876f07ae005c469879b0f3a0c0403a8819036e4ef420f80bb117a03641e68347145201dc28f8a2484ef022404b8011013a172c051804d059a046c59a8aef10261af405d83ad14721acc4ff9659084508f606c8089012e0994051808f100a0134008872d0e420eb404e823d06022ea40dc97df06fa046c4a1423d81b2027404b80110eea01fc11e87910f3a09dc0a98b3508460b240c198fd0066016445f9509178909de00885cb01fe4c840f792c90236048c06d9111061d08f6176838d037101d604e80d9009a0b343a783d70c06099432f812d0bea022404b80a311a61d5c18081c900ea46c406c8089012e028c51c804d011e2014166874f07ae180c132865f0eae0c040e48011004e1e743b786f700ea08f43968277075a0e54256423d884217d409688d3059a1d3c1eb879d0c06197c227855528660b4c15e823d1bd6367c3248da685a716b4169834702390b4e0918b86859b0ebc1be42bd90121dfc324878a84cb0364047808903b60eb438b8265162a0c0406c808f04ca1e44008808903b60eb44db87170d721c9c04b809d100a12540a98423057a25c413f80272a82595215ec1792902116c12181c900ae02f2132c08903b60eb43598011136e023c38b86b90e4e1cb404b809d020a028c40282cd04ca54cc15e42cd8cde0f5c09389d6857b03641d6810500221e3c29f82650bfa5e742dc82bd0cee09e406b80d52e6e24dcc498c4315fa276415d83c929ee0bcc41d42bd820a0df4199892d0b260af2132c81f1169047e08f888e847b0aac1578f2e842b0f54163411f85621612087c61922ba2304461884d1072545400192b681db0b2c8b78184814b0504120408f811e02240a8408f81b2029400880ed011e1aec4db86b30d72043c08f857513da4fe43d0853f0602085458e87ab08aa5fdc2aa897122a21d34a10846b13fd08563a7881f059611ba08fc08f014a085408f87192f921aec00886b92ae61d3435986e3103e1c64374853f01b2025c3f98697068e227c4ff8b1c823f023c35c8011042a14fc08786b30d7603b405280890e8608f42fe91510e9a1d3c10595130996047c99780250ef1047e08f82650a05047e06c830105ea09bc08f426581b2006c2b386d9023f0d1c08f423d811e1ae40088215021e26dc05289710ece15bc3d489ad01b215bc2dc80112b120c040bf864f083a046c1ee4215821e023c35c8011014a0854ab9823d12e1085606c804d014a0044076808f0d7626dc08787a10ae63f6430487a3011226bc132852d067e0b1c29482c903420e3c4f5811f07360852132d421257e0cfc3aa809d0ead08561ae8a710bad043e06c808f0e2a0294044810f0f2a0c0419f820b094504ee53485d7084e185a08fc0d915722acc55b8aab023213748d2410f811219e404787290d765f2407680a516ea4e641dd408f81120044047821503b6043c0ef86610cda183c3ca889d0f26148404e811b025203a42f386bd0371043e047810f023e0044317848f128e4544b23411f81b20224076810f011e08540ef81db03ba1cf43748235046608bc09d811f28ae60242a2413b809a596410a80110b8a4cbc04e892504c9023e052808f027615cc1c5413b811e022439e86e9021e029405182e90715023e0878011011219e433686610e3a08540ef81db03ba265c307851505a60d3404780bb023d023e06c8089042a0774008866d03be265c330860f0a2a0134087871d03b60b4c1a6822d046219e408f85c7017212d404e813b011e19bc12c82cd07490d362e28573308e009402c42d381b214543308679014a0224026834d0b8a15ccc23802509fe1e941808183254a091c1698f55257e2ca21a6c0a5011201341a680d90a960c040a981830845152e06c80ff25920c021a6c1b901fe4b245d441b981b2054c5af418381b21f14b90410f814a02243a287410cf21ba410a8233046a0774be48011013a028c1bf80d90fe6054c1a640ed814a0224076810f0e8a19e403d410f814a043c0768089002201ec33c8575087e1cf4c0e81830d160e2c10a8235257600dc00b81b88717036436b41b981b2004410a81db046644c41bf81531589060e8a8959d0eca18e2087c5b515f64b9a076c6b3002226dc052810f0e52060c3d4856f01d9060e06c810f0e321ca435c8011136e1aec05281b912e208f4bce87970b724b54be395b103060c0211ec0d924f62b3c30441b9821e02943949151002226dc03d857503721e82087c6b9002226dc052810f0e2a55cc11e8d050f4108f68a881b989721a2c58e40ed8f4612e4076410f81121d0c33c80a500f503b600889ed25820df2052c0d90a9619ec00880a50dc6013407682fd0e325f240dc897122a21aec0878c17036e1ae494186e90dba022411e80970236054c34b85cb092a20a43f8865f165108f6008820b006e))) (q (q (ReplayFast.packedGroup 6 0x18e606c91488c43036456f45eb81b217aa30ac0d914fd182e06c99aa8c130364aab45ff81b22fda2dec0d917c916ce06c952c8b5b0364aa8458f81b2553a2bdc0d92a5d158e06c89a08aaf036455c454b81b2268a2a2c0d90c15054e06c81528a830364559452d81b22d02295c0d9168d14a606c8b4a8a430364513451f81b22ad2289c0d91691142606c8b508a07036451444ff81b22c4226ec0d91575135e06c8a5c8973036455b44b581b22af2256c0d91449125606c8a0288df0364517446b81b2277222dc0d91425107e06c880a8777036454743a181b22a321cac0d9138d0dce06c839486d303645aa432981b22c8218fc81f01b50afea5e81a712450a5658d90be83d3126404481e9020a0b3a143c4990a690a062ba986a84cf1c9c15f41e984ce126424781e90c5e02240f4874d0a6a0eb404580092ae6198439f426781b21264244848f007e125c9dd82670a9e145c28888df11b6057404581e90c16009c9b2806f2905099e24c8489092e168c0448af084a7094c13382af009e108c08b811505020a1c14a42af975a20c41568bd4852b013c08b8115174d0a06b3d86030501099e288840b04cd0a1e19482ef09320382140cdab01120daa129c04f04a604bc5628101020a44c2129c62f009e00440208527011e1e4429f8767164e4afc3a686cd11ba2e9a0f2c5b907b9060e2dc8129158a12e408bc1170fde24841588904822f045c70982af1af1045e15682ab1b1d013e2dd804f022e013c04480d905de08742da858d053a202c10c987c822f2a0c39780b78696159a027c5bb0b720dac19387df016e5e7421182a3009e464a05bc36b0b7616e42c7858d0b161f7cbce84230742464c18f836901b2464c211831f01160a8c34986c70c4a18b43ef8a8316b246145c986d92d8a5b9c0c1871706e5013e1b581e503ce013c2dd85b90b6a16342c585890b0e08b41938a830d8e12e4047872d0c4a1e743c483a1016e461402c95bf0db207241dd404f8b76163402783871766142c56181170fbe0c9a027c0d9264216e42da804f0eb21e44bef82530ace01dc5148e61052a23b2027c0d90b72013c129973d1451013e2da804f050203641a08a12850303642dc89b30fdd093606c824c80eb0224541404f809e03649908075049a107a03ac0d9072601d44054253809e004404791cf0146025c04e881301761972027c3450ace0d1499087910f361fbc1ba8615009e0a1c1408422809f0d141b58735083e08c472f8253009d01d606c93210dee02240479793083e1e4403a834506d61cd41ba87ef0462397c30a804f8caa013c3a44277a26a025c1b84075a64201d413b441fa642513458c82810f22108a20ec45300350f567528e9f084a3a521e6c0d701a609ca1e4c7810f1219ba1d7d15900350e3e2f08d24870b118c1c1d36d0035084e2d9970e82332c8c3968bc08037006c0268067003604644158213142904c6053837e8233046409882f30036026c51b81190b520d2493f4333812e28e2109c11902620d641098a370b522f0a098c1311409084e04d801a826304c400dc01b147504c6109809b02622722109c09b0efa046451b8135142a0e14365811910565edc2958a32826b0d6c07e833d0f6a15e490f8c9310ce3a4c8e3413196c2029c08c86f707aa28dc4868a33200e142407f88eb04ba04c450a8339023104c61d587b305e20884ac2401b826a16d400d85730bce04c4b878119074a084c0518a3112521a941a3833284271a9c1a48213000d04d606c81310fa6202c00d8379023104c60988119062a0e3a098c135026204641d28a1526962722199c7350422001a098c1350262006c2da970f02320e9450a892f067a0d8451883330a090d8605184930a250cce352800715062f1a09ac0d9079a036409887d31016006c2b341318112036408c83470022006c3e98135066604c451a85b90ade0e0c43a8395229204bc0728aef069b025c045836a866704641b0835d160d04d608c8347026a0ccc0988a348667036408c8315146e0bc42a182fd00362cd4008856f0706159c39a88310f221e6cbe2991506ea1c8c0d6842314be0b2449a413580362d7a098c119062a28dc78481188037006c08c8131026a0ccc37b841f069a285412b911f13be48c4502434d82622722199c929023104d600d8119062a053c12e8a928263006c08c825d023204c417987d3074a0d34502413181b2046409883a5146e107c1e685428263006c12e8118803704641d7845b083a0e0400d8363026211ac09a83a9066621bc5768c9323d61eb45fc87d9068e15ec2a0900b2d1d04d61c0811905f20f244ef88c52af2008c075813488d7006c08c83c9307104c606c801b0262054a00dc41d075e116c2358a370b52006c51989c90d9e135c4ac926e8037036400d446b829e272220ec41d0231116e08c83a5075e107e08c8067071f0e3c20ed78514090f5651b84d9301628ca1d7c119075e053c51b83c9142a0d74b6c43c9868e04621d7c9c9142a62bc08c43a5862a019a1cdc345000d0e3e3ba804d146e1ebc1a3834d1392172c07a926f11ea28d42dc856f134a0224c059579016a45d420f8641085a277a1a6c0d9068e1ebc51b91d70a8623d43ac82f9146a555c4ef433f81120e0458c433381b20d14462862105fa182a187d001055a3b8a180c09d13f10bb62a988df0436) (ReplayFast.packedGroup 6 0x2a41d68007063a2bc4226886b11be0bec3fe92f100361f6421481fb14b50c760e987390e421cb405485e1000e1bdc18e873b100e139c4fb86350d0a000432488d909790c76003831d10022a744fa8a992e5e45fc4bc431d863a2674557830d15090c76580800681530c9c49087490e4602a41ba42ff8e460dd42148a5285071bbc141880084c71a8c2148a6483a7022445e81c9014a1cfc11a83ac80f700441a6803d004e035423898c300f602fc64e8293192901ee69a82931a5d00c6c3e841e800702940038163013a028c001803113d21f52018d64912b62aa4018848300f615d43e640318d0e18d4a7e915f108a1b444278225045221e449889670df25ce41ae84dc8007063c000816910a2000c018912d02de080c0e989e90e69074e0b48031023627a4472416f8d8a046c48e41698c6a063ca2a416382c61e6c3c682a282c7046c3cd878d07ad04660608656814b05bc089811b0246029439386250b6604645b886250e4e1b5a08cc7270f521444466840b0cda1e342f440a58f52058c05285c50b8e2aa44658aa311f20684105866104a21cb42ab851f09b222a2052c16302de044c3d480a502d204640e982630146026433088cd0cb645f4134c2ff083d098e3d491850d92196c351895b03422baa0e9c493167211248c28b9904d104660b480a502c605bc3d487df0232074c3d488bd0212021c24c803f16b22bac10586c882d302940b781230236044c3d483e30bbe17840b48119117a0ffcaf78263063905a695d807b082e098c34b96a50932453a052c1690e2e1cb40b787a902321e8445e8499007e26646c993c50a92157420984170416540434a80a482d305bc0b4807a84c7153c288840b089d05a60b4872d02364aec20b8053089e5a9424c93c51ef21e0489b41698e5a62dc205915282c7058c682816300f6058c03287a9063e05a40e7816f0236098c264872d0bc210fca5a919f04d223345538a4b1536260c310866d168a5b92134c03716121dc420f42638f520c7c0b4816f0246044c13482630676104cb52844f093217b219dc7a9063e05a4134826302c600dc0e7833b0932028c2278a9b0ab62c2219dc7a9063e05a413482630842058c0b7812302260cec95d84170d2e5a942f6d3c5229d0cee3d4831f02d2098c0b78113066a1ecc45288090efe1e2c19d881d083e1c043f189fc84c717142e38263115109a638b8163006e1ea40e7826882c70c7c0e7816f0246044c3d481190bda1e4c34681630212115c8e68499278a18b42aa84172a0245340a0962f0d7d1a3639694b50d191e4e3c9816e8bdb05bc08c87a9063e232c46688010faa1f5c2ba81230226453408c84210d1a22f40848087093200fc5ac85ed0dee1922346c1230226124c39685e1268265d4205431f82de048c08987a9063e232c466914d0d1a04643c986950aba515c22b84990c5a307a3c9c57502311a560b781190246044c8a6815b0d2a105c22a85610c5a265a34ad19b02de04643d48123022645340ad811b2d061e4c0a792c9071a602c043869509261cb4283469582120ffc24c803f081618b434a881f2c711e4e0a995ef0bc2540445e468d8f521f540b7811b11ca25fc152863a863f073c9eb831e888f1c4421ac77f054a21b218fc15b02de048c08d8113023210d426480c502c6042442a8817010e016c24c803f063d10d60b781190f52048c08d811303a6056c0b18b53021222a4452808700b60274051831f9332102c316914d004e157420a831f2c71074e091811309261cb4a5a81d3081610eccba41d389261cb42f097fe8233006c4d681190212124c962416f8f521cd4490816f08e21f7c3918663005a124c396866104161b140e983750c324adc41b8841108622ec45588b70e9208ec4d887012a22101c87341d38f521cd40b787230cc61cb4330809d09261f7c2388921246e294c0e98421088e10d488c883110b21e343c38b87002201f42b080d30601074e39687a5244d05be3d4873503a663f432a80c302de12c20e9c07b1016294c49083750c321ea439a87930842074c051911902ce2104455951113621a3438b882931362e1a414c7171062216408a812910523fbcb2e841f2b66443a414c4b126462baa0e9c7a903a60daa405c0370f521cd44d6843f0962030cb2886548ffb046c04a87f5856e09ca3f9c54d1256609237dc7f30e121bec4fd47f38f661bf44fe47df885a1e6c3ef87f30dde068c3ea47f38352067427347df8c62247c0cf863a8fb321ac226842912ad041e00a8087020d1f3646b878916122a84553818f13051f168ac912b2d510a0e2148a5a82d305a41418a9c8f53151410847a5892659723d0c11908391e4e49081a106e91e3e2588a53084a0dd209dc7b31002109452d4119827604623bbc6fd0df220023b7c41f212d10662c685a1025d04262298bc10035041e083810883c704140f1841907ca1674bd4406f80de006a3abc35d11891c7620f800487bb16e42b783dc8e2b104c00d46e183d21aea1cdc6a707351b5e051914e8d9f15c400d46cdb01e006a35ec15b0016005402d87b68d4341240c58f708d2f15c422743b38112579a06cc0d907650e8e06c83a28d170364446467781b22a92336c0d912a50f4e06c83d28ccb0364350466181b2317a2d2c0d90b49096606c8258894f036425344d581b21352320c0d91d11)) (q (ReplayFast.packedGroup 6 0x42400380050bc2019c04186a901a1013e00e80830a8a061c09980a914590126017801d0a8a061c39d88070cb253fc42588ab0112139c04189f7003a00bc0848545030e201c40b88550056012455f8b910ffe1d3c894804f1742001c34286f923c2101c9ba404f8922121415b812e8093046c391402f8056022c0ae801d0a8a06fc01784e70c620a94153828d110e1ffc439803d0c4e504c423811512560dea017c01d0056020c0448545037e00bc48f89210236264c08d804915a500be2a281bf036a086c017815500da022c59e883110b22dac151828d007a24045ac804f108e121497f406d8a8a06fc08d83d700930df43a786270236048cbe3402f8582046c01780070d261894c18846d088e03043688049139d00be34f802f086a030436889cf040a012653c82c30ed100be08c8b2e8057020c00e802b005e04cc03a89f7143e01b4311802d0a8a2a0c0c381b508da124c4ce89fd0092109c15e406d810600bc099806c80eb00bc099802b010601d4036881710aa04cc00e8545150606fc24d863119021a3c53982a5110d01d601781330056020c00e8075021205bc2a281bf036a2a0c23682a503f905be017808300ea0424312802b026600740b78545036a07641318083021204cc00e8a8308da0b0c0028c810b1e2a9c8c6874884c722a44528a4710da021c01e8b59093604546a841d9814e0304160811b10d905be484811b14a501d6017849300e900be0158083003a001c3b588b103ea299434e8545030e07645438045005e1a8c13191e131a605ba017c00703ea00ba0ecc00703ea088404087ed0db600be34588e7054e1e34341402b92ce020c4ab802f03b20074273827d119e16f40da8081030e0124a8288451092206c43e802b084225bc536801d0106255c08d89930bc24d2423691550f1a1fe2015c02b1326046c5c4427d800e1b7c060887b0da2210c11085450102061ca9141d98106255c01780070c36256c273801d02121b6c26484290c661be42a29179030e2abc8f088c1109a22ec44d86890bfe088410f8a0f0da62a1c544836703b100be041895709ce0074099802f00db2d8c084402f805e05543bf402f805e030436882210a8a061c03641fd8e2229d44da82c30e8d04ce041801d0e621cac08440d194a60dd460e87488107020c00e803f01a2022424b8489091e0a640fe801b04fa04cc00885c505d2022c10b821b124a011a13ec1fd00360a6400e80d10112123c24480830b32164c13e82e9043a086c15b984d023635c41e142e9919e13ac033427d83fa006c068848f003a0224041800505da233c27584e914a907f600e8089000a07f413e82e905db022c13442e984fa07f400e8089000a15140c38083000e1c7433f87d30fc61b6c93a816084fb09f414cc01d01a2123c14c821b0e460b0625880c10ca90a660418b8884fb020c068848903fa125c00e808902670014089827d043a0864099841e84fb236c1e5871c83fb03442478489092e007401f85450106171499281fd05d2011c28b88db05da057401341fd81a2123c992801d000a177c1fa803f0a8a020c04d867f311e45ec599855d002202640a7811b11aa45cc004820907a609f4933936e81a300fc5ac808d1b262da400e8545030e020c003876b150e03045c488cf0246046c91b8bab0db61084309808903fa1784c9f822301a202020fec03f16d2020c0f641fb800e2c9410e88cf0e0a1b6a036c95b00da2aba0b8c5990b2616846a84083893201d603a801d803a05c42058511135a126401f8a83064a07ec04182671331020e041801c83f718b44d48555082e237407041b188aa006a0b8c1710212007431281b1003a0a640fe88cb119a07ec39a4299803a215440b81fb0e4507f60628663115222940fdc11316e106c600e87270abe185c06285d682e300740418b630039055624987291505020e3968150803b020c003886b075a0bec00e8255049e07ec05f831f064e1b4411a840f0d0a08b455780492e721f4c0fe87330bc2107a00ec3ad02e206c44728155003906c608d822d08e105563ea82b10825007600383ad02e208bc4fd868501060bec52d83e10faa1874435802d02aa022c141844d085a18cc8f088c1118617bc43e920307da1d7c2368157003a2d6401e88e505320a9440882c1123105c604183ad05f605c400d828302c6157a0b8c86b0fae01240b880070faa187404183ad05f6296c045842103622d6401e88e531a60d343548c1510020dbc30f841382ae1f54152879512310dbe3ea802d31bd0d3601682bdb1be0fb20d8c083075a022c57888df09fa121427d834d0abd020e45e83970826046c15e80070246044c1b788df15e221ac1d682cf018a08d447287d50df627ec116868502e21f5c04184d10586296c15881b107ea2e9c0ab87c10ecd104e39180c50e690af600d8397057a031443542bd882622f415e81b1089307a4033441384aa0ffe27587b2869b09a40238326863f09540338109063e175c396886a86770dfc0a9431f849e042405f800501521cb400381fb0da208b41d6431d89fa006a001c0a9063a07240528007075a074c0018707100e08d405f86ea80071bbc40087d70092000a18ec2550392029400383ad0d520bec33941d38eee27ec38389f48153074c3968739075a02a408d831d0146121457888df0fe90c760e987390e5a) (ReplayFast.packedGroup 6 0xbb618c8006858717243bd856085770aec1618d9f053e21b2161c2bb1ba50b065378007100207c435142bd99be10942158cdc84fb3ed47d8842719c10126229801b04fa0af40248cee857b10942158cec84fb114c15e801a83f3114c00d801d058209f4161842719e207e466042c390d23fd2160c4530036007416082c30856217c02442c390c20072160c42508522d7215ecffb19e2109c7fa42a583f2382214cce0d03f2392213ecf2b03f23fea13dce0b03f2391a134cb5315ba109409d8f831dc1098e246974883e70074297845316ba006c2148cdf03e63c92102d0b50852429a0fec30b165107d624788d283b3430c69384292159074e2a99964831b063475d8f31032e1e6c780418d834606347b9879b1eb5071e00e81c703a6109c79381f31f61074e1ec801c838f23ec00e41b589ea006a0c1c5d514fa24c414d887e82df077c02c415581aa049c3d391b5282904a66ff8c95017e34ba08fccad1a82393a087c2c7042a047a06cc62f0a7d01ee7288e9f0e163a9202ece471d363a5c719810f1c150166303883300b203641d6868f02aa550418085170d22017403d85fb0c0625c435a81b50b9617142e494b50af654641de83730edd01660aa86070bf6180c1d686b512e217cc02c81150252060c0e3851702de172c8a741c7838e016408d81290c0e17ec30183ad02aa1ad408a809d012e25c4347869110660b7419a85072f99071e1d686910d1e016408d85c5166a27fa0c1c60300f6017402c94b9075a055408a809d0d1e1a444198245131227fc96d882c80b301641d681658246060a02cc3ad00f60174347869100b205942e280472e222ab20b2c05902aa181c2fd8603075a1ad44b8868f0d2220cc0b2993f077a054c2e59959008e107c63a4165875a1a44347805902aa027404b860702c905be00b85172a02171c8a74165822617ac0a985cb12ba2d3c4c8405982aa027404b86070bf6180c1d686b512e21a44419812f0b36165408080ff05ba05bc19a81650a0e107c5ae8771114e391c74d8e331c1601640cf810f0f323a5a0b7c155013a01ec02e8833038e1f740b78240838f01ec02e8833048a05be04d837282ab0eb434786910bf617cc0aa40d9806e550446e407b81b201ec1b540d980f60eb40c180d882cb027416e865c81b317ec303860300f617cc265805d21a22e5a03dc10500f605941d686030c0e17ec34f812300fa25c406c85c50b8e107c19a956e81b317ec30383ad0d221a3c2f984cb00ba5e5c023407d875a1a3c34885fb0be613cc58185a280f70eb434785fb0be616ec051849908fa147409784f31606463202ec5fb0be60174082827a80bb0eb430185fb0be6181c4f8868f0d2201f40e3805d0b76028c2798b0301b2011cb87405d875a071c41986071506025c04e807f00ba090c122817d02ea01ea02ec607038e0eb4541809d0d1e1a44419805d2a824efca8c88dd008e060c8a6405d838e17cc1d68a8300fa180c2fd860713e20ad43478691106605bc02e80170a2e011c2e585c72a01017608981232776027418081f70fba01740e98b57066a571c2e2997483a7044c091869f16ba174c0e985c5083e55ba0e9c11302464eec0239975181e31cc20591970c4631aa0b7c1c7075a2a0c04e807d0c0e1a3c3488833264205bc18081f700ba074c5e58bc90962382c4ff82ab1b11074e5ab83350ae21f120b7c0170a2e0404a8085c702dd071e1d6868f0d2217ec2f986b302ab13cc58183c680fb0eb403e86b30e5a11da03ec3ad092620cca5a81c702aa090c0e980b90a0e14142b8877500f9074ea5a860716c61a3c3488047013a23740b741558c0e0eb45b1809d012e52d4419817503a605520e3c607075a2d8c04e8097038e124c15a868f0d2220cc28b8511060207bc16e840b02fa55040fa820503fa0762102d54104ba11ac0fec2fd275507d62cd858918122f8c61b8c290f96188c8cb41d995ae251426e41c7875a124c26486030bf617cc30389f110661a7c0c381c716c60764a5a8097013a096c12b861502aa074c19483690e261ee42d783bb01fa07d428b850d0166228429441f58c0e0eb40e38b6300fe027404b94b5030e1a3c348883313fe07d445f898b2a82128c10441f58bf617cc34087752839071e1d685fb0be61a3c34888330d6613cc5818047264207d41d68243038e09120fac3ad092630d40438323074507660c383ad1066181c5b194b5012e027403f815503a60764aa092ba83b3061c2fd85f3117e1a043ba941d1812668c5c041d38c0e1a3c348817d0fba237428b81b5808e05be0c185a282ab01fc04e8243048a05f403dc2db04121334039807a824304844178f030b6e33020a3ce991d361bf4723413392ba051a08cc41f0a710346690842721510086010841c811b652c00d408386b20d9426b408183a6001a03ac22b13dd01b66468d6b085235ca027cd7328363efa024cff308523fea017c56f230e24b2015c08d0761007600e802b044600bc00e802b043a1c7c024876b0a8a08a454380c1119e2e2402785e103d9013e38e86f3110501263128da8805f0074015808302121c945b18083003a00ac10e80070ed61b6c04087ed12ae07d4532402b803a00ac024821b005d012600e8217005500be041802f021200ac024804f16c6007402782190116001403682690daa107a036c04f0106))))) (q (q (q (ReplayFast.packedGroup 6 0x51c0ed8665046a08cc0998d3d1d06135c05684d50de6147a0b5c14d033a028c0c4869f041605ac033825d0aae1504332993b0b4e382c71988af11162cb423d845f08c243aa0b5c14d09ce067404e809701461ae40b5840b135206ac0d6c341009906ae1d18511172e00444968527055e108c1bd82a30976225a0b5c18902d6199419e8265009905ae7058e9f1d1e1c9c38b81670c463a5c0b58e9a833b05340c4836b064e095413d825102ba464c03386650aae04140f4849b09b224f428f41918a8249242ab41898b6a1b3c2f24147828e5ae472687091d4d05360c48191033a1e6c0a6419f92aa02f20a6c14d2516380a0cec1292b190646094958d03120534094879b1c350536094814d1c2e06746fd414d8322062c6ff41498f8e3aba094c187025237fc0a48e4103464f5c64d414982521cd40c48643030e47a40a6822d033e08ac722814904720b2c11781851ade005c8b685a50eb61fea0a6c129176a2edc0c4814d0596119a0a6c18902522ed45db84f705a2119a094c189025206ac17588a72a76053416582d109ed05360c486430252061c02c81ad02990bae0c48129030e190c11b971d09ee016416581ad8b020a8a0d5c18902520eb4394825b00cd067e0c483270d2606561338c808253093c0ed8b5f030e06241168643032a06ac1658185002e460c127820b0252067c5ca41ab831208ac321815b03562ef446a8625064e076a0d5c1950456061c116812908e2067c0d68ca2831306ac0c48f4b0db206560c393d6831306540c48e0c8473076c0d6c04d060a13c2076c5f50be203b20d5ce490356385c0c78dfe83575ef40c388972f7a37fc39a82cb30b906a619e804c83430bac27d414d89ee0dac0a6804d07022624a9d8b6503422de423341a180d6096c231414d89ee0c0c0a682d116c9053627b823709e601340a68655061234c20a6c4f309ee0dac4c4804d175e053459b81a9035a068471a8b9908ce38b20d0c3090e1e21642338374829b0134a9d814d2e960dd20a6c04d035606840a68e2d06121c3a0a6c23906d601346fe830910b226c421c814d096113ee39f806689e713dc1b5804d175e38ac11b84f31a6913de5a184f586560132279cbbb177213cc64e80552a76552c72d8e5d029a06ac72c84391ca513ce5dd8bb9035206b472984671cb513c611693d71a6a38fc05f8c9c89cf02942b344c1925a04b2231c3e100cd11161e1844488b752ec38a965100e613042cb8dc4888f0d2c00343ff813a025c09897c0874b0c64366438f8d9e0c642f242f98efa172452c42f3881e158203ac91300e90b9e924806684e301ac275838f16b907be6e2856100f2101a050c06707c2114a026c1ef142e16ec22d827105e6280450e80a100ce013451082f9138a03fc7848a1b259248c405182e7087907be050806703de013451041ef84e2287422d83a5138a4c1c45791c90b4e0bcc50089270f5e23d48f98a1b0eb216e42b782b328e607ba1d2c3a505f328843d7845b06c609c450e82f3140223d41a3935b1436150c3ac82f90c12276a1d2c45b04e20bcc50080a1088d09c6050845b074a026c51040a184e2026c2da845b068e13cc50b80a1138a053c1b0970e8143116c1a384f3142e09740508a2109ce1ebcc888a190fb6118c27886cb098612fc11283ff0e2913ce22d825d1442139c9b540a19442249c54589c509ce116c12e9911307228648df86cb09ca13ac50b87150141139e493845b06ae0d8c54589c484e3116c1a386f7143a0bcc3028a0104ba0be44ed84e704e2107c011855e89cf16a422d93f71166238c45791c9068e5ab41ab84ed0d4e1f44b868ba50d961eb4c3e8a2084e3116c1a3809b09ce287400385a9329e09c2273c6a70d4a028c50b42718efa1bdc138856f0b722254051942a84e31a7c04d8a1d04e2286a26ec6f70e3912f617e8b1889471ba4033448d885206c2244c7152c410d4635d806685e70d1c50e848900ce0bcc1a84489809a5e1451044838146075222bc04d00cd1156044806688a7109c228c7150859113e1368066888f6464033444586de10b2221c715098900be288802e88830da438a801a887f02ec964442b80365714215443d86960072067c0cf070e2c5a16fc2df318d10ee1c48105255623f42a88b8a83f707ec176418d831a347221bc5550c8d0a6614c837484f709ec25844358b2a2e0a099c15d02650afe03282be8867069c77c4311862227ca049c093041510c654f83d684d716e41354171b33211ba083c58d02e1003600681068003063c00041738afa05ca217cb3b040507d601f81f4884318642fb44038842100a204c4210811101621084048037115c00d442d889e006a215c45100350fee1fd801a884f13dc00d4417887a006a20ac43f00350fce1f9801a87ef0fdc00d44138882006a207c4370035101e219801a87fb10c400d43f9885e006a1fac67d00350f8633c801a80e301c400d43d98cd6006a1e9c3f900350f2e1fa801a878f0ff400d43c38cce006a1dec44500350eee21d801a8763110c00d43a38ada006a1bdc41700350dbe20a801a86d315d400d407582b601d21b2c34900390d363b0856525c64402102c2051a3d0ca63d88f57034e15da192c0f12e9d0c8e2a79684832f19fc00d40fb81f60c8c66281971e0d0c8e0c588c8863f140400d431989f6006a17dc2d7112d) (q (ReplayFast.packedGroup 6 0x1c5421541c3905601320c8c3871735062e0ed804c82c308cc1d640b38316044c08d854500220644059872f1506360420f809f09325df43b8979d087a07040de87a702a615341b48393318a005c4c840b3816615140b081c30cf60ba40cb41c382c2045c22a41618322062c05985450e7216b4033841f087a0d2c0e080070db6236c37c81610fc600ac02341918316048c089811b0bc2177c40280670b8a06443c681171b02339cbce41b3838210f20c8c3d70a8a06f421e418b831607140c597c901662d8c0f6418b8246044c08d80b30022062c0f682d9021e2c74315881f0d1e1a44200418b8a8a02cc0e1819101661514334877303da124c6c1849903161c6c0d9942712c9070e33a81ed0926126456381bd031506460918113023602cc0c885990b2607b46a8823d1335064608980b302a6172c1e2917d03d9062e0f981c7083905ae1b7801a819b13ac10240c3807e2522059c43d0496073c10e808900ce15140e080c300ca048c059842f074a13ac066882110ae0d2cccf8410818702cc2178545037a07040448067023617842ef82bb09d6030c08bc34b03f5030e24c81910a6502ce0458219043605740598037067502ce045811b0432086c044821d01862d6401f81530b9660240e984730a9a1574c8e841f022e02cc15b82cc822f019c0d884eb1ba20812059c545037e02240618a83003a086410d821d161e0254c8e84c5083e02cc4f281ff0c160e6478540c38116086410d815d013e0cea05bc5c502a502ce00e85910a8a06fc0598f0515fe0a4c155811b0246189c2528dc2816715140df829f15fe0a2c150811b0246189c2528d9680f704e439e806680bb0274051818900ba01ec00c80b280f7004405b830100f61e4406140c58a9a157421640c3822e035421140b383f2005c03788a700b607241fa806709da136c0f580b316cd01760c4809d014605340fc80c500ba2b3426c8acb0186005c0b580b3114d05ae0c48acd09b22b2c276816b00cd030e38a809d0146030a02ec1f9029a028c0c480c5013a138c2688ad50e2a0174061c36903ca01cc215405d831205340fc84e309a22b540f5805d016e027403d879b018605ae0288488816f02dc0cb80b70312028c0a681f902d62b34276846282d707e41f081ea818b25b42718968816f02dc062816500220da4180841d01460794b23866e82cb027403940c5816e01740518189013a0dec06180c5023b0da421640c5803207e40a68665163201745da8735176e01ec1d881950f021f9c727841f0f8e26dc72540c386f6005c72481f9114e107464d87dd1332385c72584331bfd03062768a40816f64140c480a303f207340378301016e24847068dff1c061c2c1cf8067023a19bc060836908a5030605183b103ca591a05bc09d320a073403788dd060202dc10581cb034102de1d68165016e04bc38780d5051a240205bc165025e0a7c14980d51ca501ee0fc9723016e394411c805d018a030c6578d43006e028c0608ea500f605ac033820b19ae1d0c71e8e150426207417240c19ca20314657814d0386530c70a8bbf1d2a059c3118035107e220406083ed07ea07aa060c4df09d214b205bc455016e092cb9181f909da136c272825f135614b45b3827b12c63aac36587051d4a025c04e8e15018208a411181c11026389c5668a9703161bcc93b8b6c818332bc06082291a8509ee05b821084bf02dc0514239821a3942109c1d507a907e674f81e99c1612c4156829f1d3a1e4473341abae1e107a0cfc357060e2e7c02641598426107a0a3c499075900a6014814702b10676183804c832b0dec6e2801a82b3382c25882ad05563a743d58d88828f12a40514029833a391c086814d04163a6470581590052265441c885d033e08d40a3819482b30674723810d041601740a6819f02ba05bc0ed8235045a08c44aa8e9b028e06847108e830c6e019c0f4885b02b20ad412c419f833a022c0ae8bc909622f2c45380371c160ab414982ab053e3a7472c8d891cce03544638027319e14946e2419d84062f245e58b4d01122a0c1ed809306ed0656086814d03b607a412f41918ab610b20b5c07b0e8a019a099c2350341043602e813302d60dac19386930932022c0868235032206540fc806f00e2067a0c8c7152c3d0436193836b2326022c0ae827b15ea05ac099805d114e01bc0388027021a030c28b831b1a5e19541498d3482d70174099836b064e022c3498a830d8e0fd431681f9006e2d62099c05d026609ec1b583270d262a0c3638671033904ce13d836b064e1a4c24c819502d501760a6813300ba0dac193827b0d2613a40d58b6f0d8e11b412881908357017413d8327026618940cec62d02d70a643c78425054901760a680a3026605ac0ce825d00ce01745669723062a200c568405d829a04cc051816b033a097403384df03d2076c02e8e9e833b155c2a0912b239612e20b5c14d08d6053409984e91d3e097403381e903b601761d687270e2e0172099c14d033a028c0b583ad0266019c0d581db03d2062411c84d909c62b2c1f083b284732b3426883e107662b520f4c04d067212c20d5c14d0312155c0ce80a30a824c1c45c88270cca04cc033816b075a14d404e8097035634f406382351d3608b423a8e208357029c40984d7015a122428f413382d60eb40a6819d013a025c051818904ba) (ReplayFast.packedGroup 6 0x13540968763008227fa017c089041601ec0ed804d005e016c0cfc22b03070d04054402f8b2607740ef815d045a060c11e8751005d060e30780eb8ee6193a02dc08903b607740ef815d06fe091c02d860f030207fa02dc593047a1d443aa8183134901160ae821d045e08cc11a87c903920dfc02287210dce55cca4d84d50226046c634823d25b5011602685070de60d0438e402d80b6123c0758045005600b41e981cb044e067a075c08901d5072e28885070022171c25786ed0de21bcc307841f0a7a07ec3aa874f13fe44da016c48f00b6072c022802b082e105418280890446089c28386f30526107c016430980fe1dd4269402d9ede00b48508d691a36373c7914293891e0a4a182c40b0759072ea2491ef01d71c641d6405b808a123c09484c907d2016c1258023011203ac05381cb060a03244108823111622cc2e08acd14ce2b6c65f85ab08f10c16247805b0112141c07580b9039600ac1dd82dd802207fe0a981e481d7004401583f9091e016c0448507098e167c2c583232fd656ec0118415077607fc07581f507f60a8c3d5812f02a6265c40c42a3a44224b403180f301ee054c44b82a281d707fc124802b07f2123c02d80890a0e0c8c2e380670252008c1258417077618b431782dd083e20ac1c987e7009a1e9c2b082f101d611acaf189be85bb104489087c7261507fe01583f9091e016c0448507098e16740338045082e087c0ff862d006209b684e90a30df242820ffc02b07f2123c02d80890a0e131c2ce859f043e0cc42c583bb03ea0fec16e815309ee07940be8b9c83c704b4307405b875a18b40b7848f183e023c14c4045891e011402d816f075a18b460f800480b704a41ab805b008a123c01583f90776008c0448507000a171c018871d0b1a16642ce85a10fc220accbd84c703fe461c026808313b203c40a984f702be0c0202dc045091e016c044850704da001202dc48f033d0116247805b008a067e14983ac808b016c0cf848f0056105c20a80890452088c28386f3083e00b676b8ce51f7e354c7a4802d008a05a202dc19f06ae016c008848f0112141c03383570056105c108803f05ba054c0f142dd8112072c47841e39c6a38dc37c8e3880b7123c0b783ad048a0904aac80970c5a102c02d892d183e3b5c1558db2833f078c1ab8307009a2c5c5648ae91736123c01583bb033e041427785990f820b741d682450482599401f87dd01ae09d216ec35709de167458b8b9b091e04a401583f90046022428384c7017602e41808279059b2764138c35f0ced078e183804d033e0d5c2478293075a08a427787c10112141c0f1862f083e00ac20a8271057f046c0874271845213bc2ce81050f862b245748b9b172e025c04e80d504e2389c6578e151a86373c68042938c5a46aa138c223138218b41d6426d8de6107a0cdc9871966066c768412984da00ac20b84150252054c0aa426d8056105c20a8129117e0ca439c848f0526141a0e5c0bb091e141a094c15b0396088410f812921ca03fc35e83008253072c01583f90446088404481290146141c263858b0b3e054c09741cb8056105c20a826d00560eec20a83f9082e2e3409082d7030e225a094c1290396061c015841707f20eec13882210446087c05187ab0a0e131c2ce8031071509c60e5811b030e00ac20b83f9082a0eec0908b8d166a0bea094c1cb02360224094426d96f6069e6178be3034e2e020e5c11b0056105c20a8155a97a0afc64b404198ce2fcc156880e805709b413880410056045435c81ca805709c4015848f223a09b40aa803f012e04542fa85f90d720eb4166891b12850b3601f86e9020216e40a9844b025d04062cf810105b909c6044826d8056028c6e8402b805618b408a41d38ca609c2015c02b02ab18bc08ac03f090500ae0158041814600fc202402b814600442b59135008207542fa802b022a0fc491b80e50a22171408d83010836108c0e98154822b15ac13687390e6e0e2a015c5b50b8a123c1d6803f03aa10142f9862f0a2215ac89a811b022a52940158025100661c447084228057123c01f84050ad6075431791350236529408a85110b2216d403382cd091e00fc202856b03aa18bc89a811b022a16442e280670bea0eb40ed8daf25b600ac4b9425f87b205aa00fc25f003e1c2c38189f485d705ac40f42e98df226c2172ccf700cd0b6619d81e4859b3fbc4b942bd85da0af41b642cb817e349215ec4e509da0d1c29642b798ee30ec3818c86816f172c05b42b5884e019a0a4c1490acd0abe3d383fd0ac10a9639c8066853f132c026427d993e32dc318811b0556323a010c41d04fa042401084ef033909f615e827c83070a7c06985590aa6057413d803d011627fc49580270d36022402f82470dce596412c8182854320342148a6a853f0a7c04a8b77161e028a14fc0d302ba0a7c5bb8b0f01121ba4123805f06010a7e2ae945c85331b0405186be852765ec20f428d809a0a2e0fd8b5a84f709ec08d893502be13da13dc15d126907ee0fd84f484bf007c404870113f908e626d84ed149107b63c081ec84270f84213844083d707ac03341ff883e0da487e41eb83d613b419c852c819b033420e41fb9cca0c1c1828f9283e7415482886f920ad06460c8804c83db1e2418941d389760a120e7c6fb000d072e0ed83ac838f0e2402641c58d9e))) (q (ReplayFast.packedGroup 6 0x33c5cb87ab00ea02ac06f8e0f055a3aa206fc06715c2298409b89e2815720ac0ed835704920f9405e859901020b32031c02d008e17842ec805b012e016401581b5063e0c642e2841707f210541dd80df00c602ac0118229043a643427b803f02be249407c80eb009a04145cb84f90c8a1f04c9c807f21a103e67188e871d0a387cc408d3a81d70c0c2e284d5010657ec4ec808111b902ae02c806301be00b402385e100b6025c01585c5082e0fe420a83bb0a6a0eb40e4803f1516076c11a804d124a03ac04184d513b2020417c4063844e058202dc0590056105c20a805b00c6013406f88bf044e02aa06fc223028502ae45f89a709020874183819a80c7016c015802d008e178402c8417082a076c1d6822302a9016e015802d063e019c02385e100b2105c20a820f005a011c2f0805900560c7c03385c5082e0fe420a83bb00b60eb419b812103b608ac72f82d7024a026c12c405b805a011c2f0805900560c7c0338417043e085c02d85990b3616fc5cc8331009a0c1c42c405b805a011c10f81870056171420b83f9082a0eec264805b29d60bec823405b805a011c2f0821f00b2085c01f83df0056171420b83f9082a0eec031805b04b20cac07685610f121e045ca80ab034606ba02dc15b005600b42e283f90776016a031c09b0059011e02c802b005a0c7c033841707f210541dd8063008e03e40948329043e085c20885c5133e09bc0fd80df0f8e4482094c0f904460ca207cc06702720eb411788be808f018c02c802b005a0c7c03381b50632171420b83bb0b6a179c023816f02720eb43bc811303b6026c451910e808f00ac1dd802d0b6a611c0318059063e019c18c85c5082e0fe40118047043e085c11180f908760cac076826d0ac20b8c16640f982521042023c02b005a0c7c0338059082e011c20880f9035904a6026833d08d503e602c8023005600b418f8067082e011c1dd8011012e018c18c83f901f218bc1c540f98b6a179c08d803f0b8a44dc07c889701be1e141c0812a81f32b045e681f2808f008c125802b077600b4c2381b509921b2c113821d008e252cc03896a808f00ac1fc83bb005a17142da85e7063206d403187f1063e044c322993900fe026c3229939221e17f407c8b73008e013207cc0d706560a32031c0f900560eec01685170aa6016418f8067082e0fe420a9847025214d409c83ad060208d411780628253166428885510aa60164015802d063e019c20b83f9082a0eec0118101007e025c0fa82030bf2249411282290b7e13bc9c184d4820316642a895cf043e085c11185bf09de135207cc0590b3200ac016831f00ce105c20a825b034e03e410f8217044616fc2778b99033a104207cc02b082a105c1944095844a18e403f806280b300ac01683190b6a18b418f85c50776102c1058211012a529402c8c1e81ef144420540ed80be0b8407c40dfa596566a04ac40b022665d2040c0f701bd01d61ba82e9000d011e144828a808b145cbcb80e9155901061428b28805f20640a9402d805a082c022802b082a105c0168041045a08c411a81db009a04a403d802f030600c2017c02f008a07d42fa848f2c8e00fc0158417005a010411a807b082a08b40e4823103b607740ae812907f20eec2cc804710320f2405740478b261664023805b80fe037a023c5930b3201ec02689d9010604940338427156202f43c491868083011401681dd03be0574015841707f210541dd805b2d8a59540e4822f04560104023862f078e009c1bf80752706035ca118b2880eb00b40158415008a105c02d81df03920104023862d045e01ec3c481cc808f057403a4041805a00ac20a8417008a016c0e4822f005e01040fa862d083e01ea020c02b082a011420b805b2caa00b40ee815d007e009c28b802d008a123c0158427012a105420b805b039208acb62802f03b607740ae88d306fe18bc12c80412cfa011c0d6847080b70114247802f005a076c0ee815d025200ac20a803f11a6016c2838095010208bc11987210dce24941bf949b09aa59f46348046810300b4022848f00b6141c017802b0252076c01f8263009a105c20a807b033e00ac1dd8415005a011409481db005e123c01f88d30c5e016c283808103ba0574123837f09aa03ac08d8b2901da0f5a040c15d12a1016e022802f005600b40ed803f04c6013420b842700ce016c1a0808080b700ac21385c7005e0114247802d03b600fc46981dd02ba105411787c90de62494b3e805a81d7391465180bf1a75016e023841f29350116101802c805f00b4101802b082a105c02d81c907e600bc2838067077604a401681dd03b60f4c1fd8045009a05741fc820b01d608c405d80b9024a135404182f913b103ae015841707761054094802d03ba076c1e983fb07e60114105807b02ba00bc283805b020216e40e4851107f20a8c3d5812f02a61e0440c405b80560fcc0178507082a105c094802d03ba076c1e983fb008a05741fc822d0456131c478859d02a600c4a4d402f80560fcc1fd83d3005a04a420b83f9082a0eec21381dd03b6011404a80890a22076c0ee81df02ba00bc096822d04620724075860f132e206402d412d805e082c04a81db03ba077c0ae812d0c1e06044cb864e830307740ae822b03020b62096c08900f601340ae818304560dfc02d96550981016e28889970ff6) (q (ReplayFast.packedGroup 6 0x2ac03980c301d61a8463780d281d706940c78c0f1eb6034e3c48dc481873cac5fa8ebb033237143c48f0081570ef4a69878714ee01e2048d1091e623dcc85e993529a6063c6a28c172161020e012802306ae01a404480670496278c4df933f015a5a9a034c047004a02240338023049600ac27584db0886016c124835724c201a40268389070214844f182f7075221bc4e68a4d24b62822034c06709b6148426d89cd315e026c526405b84060092023c025044200ac0448067008e13ac221806709b613940518a3c80ab028c19a4047804a56b40128211042e087c0448067004600ac023804d00be18a432186c3005600940448067043e085c1088047009a017c209815b00aa024402d405f964a5eec1838fb71f6a1be47dc405b814600ac0128089007e087c10b8047009a016c05588d3005617942f1811b24421e4415d405b883e4d34002405586d203b2023c0a3004a00ac5ae8055043e056c01f804711a60e8c076805a808f00940158b5d00aa008c31481f90236011c082815b06f60184192830080ab009410f82210112019c011824b005601ac05183e51056167426198e113c2615c4f1404786d2006a012c03f0056030c0128047050201a402f8c431822004402a80630f22028c469809715e5017e01580c30342011c0b7805f01064f14143828e8107030c012805f1316061c069889680bf00ac06181a100d2011c1408025030e05bc0ad805500be17f40bf80eb2d06082c0a386bf0e860f34180405f8056011c0128187050201a40b7815b132e03c402a860f030a14542b0805f010624aa078c55d0a9e07ba034c02b008e030c0d08025030e05bc09088bf02b6102c10589990c9a018430780690ec60acc3ee40eb8a2e1444595830481bf1d0c03340d3818600944c588bf182200ac0d080470932102c10581d504820e8c20382d480bf00ac02388d303aa0e8c0618025030e157402f92bb0035030e051803f0056011c1408025030e05bca6188d303aa14441e183e10186056c4cb860f0ec6034c033879b23d20adc41e40d382b6061c5be82af012e1fca061c03f0056011c0ea83e111a61444a618281018600945bf81e123f61e1c3c680111ea60abcc8a80d303ee0cd2061c03f0ae600ac0b78047004a061c00889970136171406f81d50812051c92499350a220774361878d0c7e1fcc4ae892b247a030c8c3942281bf00ac0b7804700220f0c30780df11a644ac3b180b681bf0ff42b9816f0056011c01281870022265c2e283c30c1e14542b082d300ce0ef404d8147326a07740ed879b10321fcc49580fb1ea60dcc12c870319d5030e123824303ba076c4958372816f046c91e40ab892e16c446940638e860b92012c02b00c6009412080ab04160682055c16f0056011c012955901464c6c08a802b0786030c0f1402580c600ac023816f004a172c1c98387012e02dc28885b9014600fc08a83a301be61b41218813088602ac6d7877881bf050405a80de804b009405bc02b008e00fc05188d2804b018c015804702de025c2dc80b701460454a6183a30342535410582432a8202f401282dc81bf00440f240b7814600ac0238115018644dc1d1851102de037c02e8153016e442407583ad0d7e1c9c175837c81d7028c0ed823108861de43f2965881bf00ac05181150186017489b81530f224422055c11b022602dc89b874d30e1018e0158047015600fc031822b01be55040b7822b028e0eb435f803f03aa101c18283a30a22056c04b892d060244dc1db897f06fa207c06b82c304ca0dca06fc02b007e018c1158305008e051c0ea83a302de037c04b80c3226e03ac076c64302d503ae288815b0c1e03ac40f874b02fa2624c1040eb82b624b4180818501e20b6c10440df846e00ac01f80470456051c0ea8443060a14440ad816f02ea05e40bb860f012e26a446e892d066644dc3a6881f1312168a031c02b008e045403180c382360172031c02b008e028c031816f226e030c0bc80de8187028c0158047226e234c08a83a300c605bc06180df903e0f42061c643186205aa055c15b0056011c0b780ff0156030c35e80a30c1e190c0bc803f022a01cc46983a302d502ae04b85cb02b600ac023816f046e08ac1d6814701ee00fc08a88130886046c0558778810707740a3406382b600ac023816f06ae018c04181790c1e030e0ad809701fe09ec051803f226e1edc3a782b88107018c2e5835702b600ac023816f012e03fc13d86bd01462614041804d0156030c30781850a2a602c3bc40c386ae192c0bf87fb13b20d641b384b48157028c2e5815b0b3244dc01f81152c8e1d344ae83a32336183a041c09704f6261405185cb0056011c0b781db07ca0eb41828245226e1afc2cc87c1027a148c13a406380c605fc0bc89d90106037c026406386ae056c015804702de183c02c806302ea05dc12c81db0656235413f80c280c70d5c26a805b91aa0f9202cc9130bb5011e3168629034100ae0158417005a0c7c0338059008e1784031897300c6016c01680470bc20164015831f00ce171420b83f90776132401180ab02b6087c10b8a8b02022c4c27b80ed0ac20b8c8b689d901bf20ac13840ab80c600b402385e100b200ac18f8067082e02ac026834100e902ae0118063005a011c2f085d900b6025c02c802b063e019c0da83190b8a105c1fc83bb1056) (ReplayFast.packedGroup 6 0x1264024807d00ae04740448255003a126402d822d09d60c3c09d407d8112095400e8499009200dc02d808b03ce009cc628499003a022408e8499003a0224062851700b6057c08286930936077c2aa87150126079406d8127023606ac031405b8112095400e8499009200dc24d81e703be11dc1348b0315362d4c56e8af700b60dec38a805f0fc643540dd917c80b70074044811c803b028c02d801d00fa06fc2a2407d8f3614e202dc07d0146049400e815900b603ec0968545023104b60df847680b70074044805a824b00743cd807d0c4a04940f580a2824b01f431293590f7a09b2042d0130abe1f1c807401d814602140b1801d0146046612a834b0abd041e2e285c901f5007600e80890b76115408381190146112424e84650371041e22a808900fa049409680a303fe0d3a03ec45500f900760518107003a054408c878d0419041e00e845480fb08c41a8401d8146041c275808904aa01f40ac808b010a0d2c00e81cf0c760ef431e82330d321f54481823d054e055a042c1b30a8901f603e80c3075901f627584db09da022424d8085070a01f42a280b303820e3c00e83490a2501f60d3849b020a01f2083c0890146041c5a980a3028e0566312822a828f028c0448397020f02240a381070781051e0448147034e02cc5a641078112233c31280b3010a041c0ac81c730f9022604480a284e3065c137c37b0361017e37b9384809b017c026426d8dee0a620d6c3030359099e37b8dd084cb1bdc1f8406785a6019a109c21300cd098e37b850680631bdc01841ab8dee06aa0acc6f702b109662298066820f1bdc08340cf819e0132129c3032c69092697f804c815302a403341b9860606e20a8c15100cd091e026833f00cd09161298066848301341328066811f023c033423d865e0132106c20d00cd08e6285804c8463099c033422d8dee0f6a009c013009908ae37b8b6e84530c0c1dc42278dee10da0b9c1730099088e181865e844324fc033421f864a013210dc97d00cd085e4e9804c841f1bdc148420989de0132101c2a900cd07fe1818daa83f726dc03341f78dee2a0a0facb97009907ce576804c83df643c02641eb8dee36a20f3c6f70ea507965d8804c83c75edc02641e1973601320efc6f71b050776181864083b70c0c8ad41d78dee36020e6c6f70c15072e026897b00cd07264dd806682e30c0c0b841c5860646ca0d7d1b7009906a65b9804c834f1bdc64041a58606499a0d1d2e500cd067e1818bfa833b160c033419bb28a019a0ccc97100cd063e37b9886831b24e402641858dee59720c1c6f7090d060637b963682ff1bdcb1f417d8dee443a0bcd4df009905b6564804c82c349bc026415f8606464a0adc7c10099055613f804c828f079c02641438d62019a09ec72d00cd04e638b8066825b1b74033412b8cf6019a094c6e300cd049e37b86f4824b1d0403341218d6e019a08cc72700cd0416082804c82170c84026410184f2013207dc6f7083d03e61c0804c81e30e1c02640edacb61842069c897179a09f403598e108d65e144ec408981a6022424982ce81d70144c6240d3887a041404f808909261214248847d15e2237ccaa92ff0f7e034c29c827303da631400b81271b89034e044831d06320462061c0b305dd0226044806706960d8205cc0b3053902de00387d703e21aba048cff919ea10a4804408385422a42034c55f0c221c2c30b405f870e042ccb787b680b71e7c3cd993480b30da422240558a8e17242aa841f0dc210b2023cdc5318900960518019800200fc015801903aa101431780b72255006600085c5004a0064112803f004600ac36780470b6a49e42f1965100aa006c21585112a021e1c8c3405586f65402023c025003200ac38a84bf00021b3c2c585e50bc602e401f802300e6006c0e2800102361e3491e4001805600940448067000213ac27284ed0032089402380a3066a14b438a84bf0422167459283e50351011e0238025003208941f2800101120154023802501120064112803080ab013400280a303d5011e012808900ce000427583fd0056167425f80548003009400c82250002011c02d987d0f7a004402c81150785016e01580250032086c11280011056013404480670422017a023c001004a006410d82250112019c015862d0c52017c0e14001804a022420f80250032086c112804700563cc430b8f73217a425c7dd90d310a22054000816d216a41343ca82ad217d0066015806900320244055401980d200940448067005600642758443047100660128023007e016c039802b004a008c01f806900b60224c768015002e00644c7804d06fe0e4c20f83410c2d016e0348047007e0094044802b0106024402d824901860e1c1c9804d03f2172c015813f01a618a414080970146045408d892507fa63543c1856081a7057c20f8b04818700ac055c15303f1024603480250112019c01584eb09ca136c276844301462d9a041c025042201a402380250112019c011802b058a020c04884db03ad02460128047005602240338069095607e41018249083e0e4c0a94083807e00ac26284432ede025c2a4841b010501a601f802b00d2131426184432ede152420d8469010710140ea85f90c5e2bca034c02b24c2011c012806904060922034c08300560094011803f008e01a42e2808900ce15cc0c68b5d0122)))) (q (q (ReplayFast.packedGroup 6 0x400680870602145c02e84cd0246025c227836901121f4c07f85cb0426023c12f8a390b4623843aa809983320eb2047c00900aa132402e811b025600a40498001001a00acac485c1115a47ac0c98089246209040d687b903ba4a7c56c834d1415021e1b4806f06f609c4016801a80bb017409580290126000488980ff028a00340c3808f048208dc0d680a880bb04ac01480930002444c053800d089e0154032805d099225849e8400d8012004404480550002172c21e803716b20034043808b024602ccc048a9b21aa0d5c3d68099095a1ab41a5900d2ef5026612883452db1024e008800101de03cc180843d006e081c008800101e603bc180895d0116024c09f824506d611fc15280c4812700444ae808b01e603bc18080f501fe09ec22c81a90166076c139847680530024008809900aa13a40008067013e024c2dc947300521d940ea95890236039422a81f90146447404b80b08053019cc8a959d023609140168028813f002402a856909d2019c04487d3000216a425685d1115a22bc8f585cf0a06027c3ac99150c1209ec24a835726a5027e00491c9095a01542d4931d23fa090204cc00900aa15bc04984ad0b9e140a049c00900aa15a427481930ba222b48f58089000256bc78489408113022422b846e8113002402a808908ae291498388b910ee34cc4f5800124622844c22824081130024000808903362912044c01100aa34cc12b85a9068e015498388b910ee138c00083a706ae0ffa02ac00100ce01540cd8a5680ab019c02a8a0d2f0a01da02ac00900ce000422b8a570f5e290403b808914924ac407a80ff00aa052c13d893b08aa48c405a89e704ae024c10f8300812701dc12987568113000407a80ff26aa01561c680018012019c0a98457000201dc1ca846f095a09842d384e3260e4ebc1a988af08aa12548e4814d08d61ebc02a86ad06965dea02ac0f9031607cc0ad821a8003002422b806702a6022452b89d114820d8c3d792cd0126134426f8a4900020152049c00900ce290452b83630f5e4b340fc802b08aa0d1c43a8093149202b429b95d101f22832049c0090ace294c42c8067029a279c0958a410b8e0ad417f83eb006e293cc62856f2b3a1e046e2408980ce024c9e888ad0132115c0a98455029a0224050809f04a20d2439a409f88aa324c04f8a4d015a5eccb998357097a284204fc8350d96027a050c00908ae0264033815308aa0534044809303f244741b48463139627542d39307115a22bc8f591c92b5e270c17e82472cc246d204cc00900ce054c04981f908ae0ad42b494cd115a22bc8e484550946028c05080991395028600480a1013e169c52240a384a2394409e8326814311540a68867013e27ac1df8a1105fa091c1a391fd01fa1ed42bc835b2d8d027e22a814d228e0d4cb80818b014e072cc36824313b205dc1ee8f09141502662d3806702a611540a6809303f20ad4a6688af239222b48f58569093e115c488891513aa26fcad7812b13860bf40ba8247068e47f41ae98ab298e0c343ae86aa8127002422b84e309d2136452289cb08c60da451e836311e60964b81800180ce128c000408993c626fc9da89ea80fb03e40f04061862e4bd202dc009252501561b480a0809b225c4c6404b86ba05c2018d4bb00e60dec216402780c254e40d8401d8fd203ea004c0a3004e115402580b3003a075c0f38545001201bc03881bd079e245c07280d52f3a0c4a00ec0270112115400e81168013012c0138455003a022420e83cb009a015410c821d0456022c0598009075e00c425583111a8a1bfc86140558096022400e841d004e1264061404d8096022400e841d07ee0f2c01385450502097a025c0270112115427580b303f1009e02d8449003a0224013804b069604ea025c0110112016c224801d013216ec173804b009a04840a1819f020a024c06f805500b201f2049c04b00b60264026819f020a050c0908011004e16ec09c8129187601f6245818c809b012c044805b08920074013846d034208bc2268b0d06961f541ce87d680970eb402d81430242004401385bb08920074044846d02a22c0c56e8b530272122c0258343020a01640c6404b94b602943ea89fb030e05ea013c05b05ce0224128802702ba14d42a5815116a604e427484d9070a158a013c05b08920074044802706960422013c25100b60b9c03b809f0126009c03e808900b6112404c8051017a01cc0268343015e145c07f85bb0b9608a4025848b0156050408640ab815e145c07f85cb0b7609ec11080ab0571012e127805b08920074044846d03420b04003823b03e202dc0258a64815702241aa85a303921eec111404d815e145c2e585bb00b6112404480f104f60ae40aa804d049208840e4404d803a02242ce848b026608e2013c07d04a2093c044805b0132027c01381510a3e1364055804d01b502ae0448343014a0e5a013c09300fa094404c806f11ba009c28b80ab09b21482055c05b013216ec17380eb0156172c114804c8157022405540eb81122d4a06dc4d715ce07e2049c0db09d2016c2b48089006e026404985bb03f2044c1a588a501d65db40f886c9115208a2075c09905ce01340a940db84a2016c17380768127014404f98c480fb016c03e809f01d6068a03ec08900b6128c1c2405b80b6022400e834b05d9016e12a801d0112) (q (ReplayFast.packedGroup 6 0x55c135800506f60d2c015801a80931d9405981130056045400b816b02be31dc372403b805e002400887850f221e5c02480792b1216e401d843500da04ba03cc791001200bc024898102fa06f400887850f2a1e443cb806d239e106401b80e30fd610d409785871b8a158403c836f081e1c5402c814502bd01b60de87850f2e556c2a281648093301442982ab174500be00487950f221e5c0618049005e145c28898cf00150126aad8bda805f1e440048049005d014e0c080cc809304cc05c402f8012008c3cb87910f0a1e540178039161100be061817f0199002600481330f221e5431580d300c600ac017862b013e1a44347853f13fe0ed2017c139187500263ca87910a7200bc0158008805f1e543c8802f00135f24004402f8f2e1e443ca8785075a01ec41980490116014c01780590136052a017c09d00221e143cb87910f2a01b41d6808b00f6171c2598dc5318a06d40178eab1ca202ac752406d987231f40558c8280a700442f888850a7e562408d892d239e014c269814a809301ec11a8049001601eca4d8113024601b40d881610e2a026c09d406d8122076403680ab059501260248177083a01fc04380d082ff05fc0c0c15502c105fe08d91ce82fb18ac04f417b805600fc0a64177840a10720b2cdc502c90406080817d02ee05ea0bec1330152001a0bdc0af102105de011807d112e2f3400b8e53202e178480e4101867215fc00b89010bc2234203ac0750202178409f4175815e62ba077c62d01de034c1c14171b2f6009a0b1c77103c505860a5802b0e2a0232098c7150295032600b809d012e04c4064401d829607e2000c01d0001041e083800080bf017c000406980d200020afc4ab000101d603a800082bb074c000400980120af40004159a7c200020abc00903a90556004826700010546000800904c905360048b58803f007c000414b8002002413141478012100a0a2c00907220002066c0cd0001050e0d580008007000c000414189ba000209ac135000104fe2088000827b1284000413b844e000209cc50f000104de0008009041d04ce00481f7000104b6267800082572a04000412980121de2093c00100120732092d6ad00010486aee8000823b1fdc0004119970a000208bc13700010436004818f00010406592800081fb5f9c00040fb800200240c240f38012591a077c183000103ae004818100010386004817f0001037e0be800081b7532400040d380020024a8140c5a7ee0002061c0090f5503063808000816f096c00040b584aa0002057c25d000102b637c800081571c1c00040a98d4e0002050c6a50001027e004916b000102660048a408127002451f408f801224ca044c009140d021e384800080ff1c2c000406b8e0a0002033c4e100010186272800080bb13b40004059824e000202bc70d000101562758000809b0024256402d80122912014c0091395009e07d8000802f0004004801703ee009c0e68446804f005c00cc009000207dc1cd40178002002400b8019004e026c00b4027872265ec0a94017802e000400484e50181005e000800909ca12b4000800909ca291400080090b6a132427586cf0032053c2e2801109b6139451e89cb0e2a005c4f08a43140e1dd404e807f08b6446c21540178002002427584e509b628f438a84c9032e11042168071002e5e14503401780121dd417e91b50f56005c03f83e68033000400484e509da13ac26481891481005e00493b8802b0024356834b01c2001a006c1010601002e2a78b8f18da123463e4001801a006495d801100320004005801500a20dfc1c680010032005c0068027112e10c2013c5cb04f600e403998ed002e015c95f89a50eea0b7c5e6889703da4074b3882f4803310f400684550032009c000802926421252014c0090032003422a8097000203fc02a802704c2027419680a70c1a0d5c25684e301121db49a99093121614c42b4889304265adc2904027801201540448001029a278498388ad23d656bc99089d88033009c00680890fa6034c0048055004e006422a800d000203fc01489e12592029c030843f13c500a62d48257137a01ac05386ef067a0582013c0090032003404480550002084c01493d1117221dc013893313c2095cc8d85a906ca281c1c683fe804f01542d3801900ce084c01493d1115e222c45691eb08c60da40448d332b5e009c1f4802d0b86006c504840d0099009e00c808900aa084c01493d1115a47acad78d3308c60da422a800d03621034013804d802201542d38019042600a49e888ad1122003400080ff25920e3405396b713c6095c1ff402783620dbc013804d13b10066004808900aa000407f84ad260e1ebc45688af112247ac445805906d2118c109852112ee25d436580190362157420692cf014e602496481dd01e10166004800d08d601ac02a84ad09c610f42e78b5d0a0600ac2dc811b2b0d00a600484e309b228f2006c08f0022019c09580290126000400680870602145c02e811b089e0da42e580590e2a15840ce83c9021d0166004809f0022019c09580290126000400680870602145c02e84cd0246025c22780890fa603fc2e580a100b2028c0cc8099040623843f840a38012180c3aa98708133113c04c40a180120da404487d3000203fc2e58407147215842d181fb11c20eb204fc0090022019c09580290126) (ReplayFast.packedGroup 6 0x5e40c58014805300442d780a110c50096008807702321482011c0110f5e16bc22e812d11120562010c1b50311004602683470022008400c81c302810046010804d002e026c008802d068e1ebc1b19783237e03e404440118022053c01440218042013419e80110032023c014814f013202bc2d480c5024a22e41ab88270191008602681350132026c0ba802c8023013400c8011011e02642b992d3239e00ac010802301260f74859878d0f020d1c53b82ff04dd008601080290022026404d802d0b6a013400c817503e9008e02680110132026c016802103a200a2010c04d0032004404c92d30056026c01691cf0ae6025c0478a8b07c60d5c06e802115c6024a010c3710f0200ba008c5cd009a008401481350022009c1bc401180220132010c5cd00ba07e40a5817106f20132006c775007601f400182170019006e3d387a30ee2009a00ad0e50351004e0508133016a403c0598eaa802300640e1400988360202002c003003200143c480130f3a0024ace81070f36645401582b30a22004408d8301032a01540f44013800a1e7400a8011000a000c00c8013166a0d1c08380090f36008404d8023004a012400d82f2804b0044002800300320d1c00a80130f36002408380210136008c015802505fe0232012c02b013a4afc2da8b35015e004400480e911ba03540808031036a0dbc06f80250fde0a6c3ea4031815e054414184b3004b038403a40238b6a02bc01583e3025e07d404e88dd009610d4137808302a20a0c31c82d108360252010cb35002205540a581810e2a37142b0801b0602035c594401b80722cc200ac003068e00640028017002617843cd82f1015e06041d580651049004e0018347000a1e6c00980170f3a041c0048109152a22946e280af0f665f543bf8039056221b2009c00300120bc400c802b07d20d1c0578017075614ec4388093014237b2001c00300ee0024002879b0f3a1e24083801100ba01340508035002a14442dc959d322a039c0158013032a00941ee4015800a000c013804d014200d402e8503234a070a009c05b0061003e05088988007013400281070f121e7400d800f25a62cd40da8049087a00ac00490b30036003c96981b5000a041c001809b0f121e743cd85b500260d0417f4013887a2cd408281f5161600f459880d5006601f400a400f80360024002810700c202843ce879b0b6a1784012803708a200240028107014201842f0803101d6006c2da8025006e000c2d787890f3a1e6c00880210be6004ca5d82fd0046003c01c804080470114023401381360574084834108d611bc1ca801310c61252010c133013e034c349868f0d2205bc2618023044a52ec0104037806218b40a380ee804b028400480373229006e03080a100120014083809b0b6a006cace9915004a050c01bc111026e00c600390b9055a3cb2012c1510056105421e401b8142002400281070b6a00fc00d812f020a0d0400380eb03f9006e0048005020e00fc001809b0f121e743cd85b50bc2010c018843d083a006c0b580250a9e2ca402c80df038a0412018c0050bc20024083800300c202843c4879d0f3616d4008804f006e2c2401880f718e1013e17e81bd036e01c40378b2915ca237402280b50146025c0b781a5017a04a40c5810b047d010e004804329760bf45949797009300dc023404381360574235846f0a420e5417e84a7022d00fe08d942100064afc05e80a101364b4c0a8803d166a50843c4879d166203a42b080d5029a103c00a82fd00fa0d040528006802b0bc444b8023023e11c43b082970a120e8443284fe80071e243ce879b0b6a00440a78a8b07c600f49698b35249e225c0c38015166203a44a794210ac20354019814d0322054401182370682103c001401581fe567400a8276807704cc0548446800b00ec00280358266111a002c009007600140708034800b00ec0048005006b298c0034005801200140298035215e29a41568f28806b002401a895f058d00d600480050076014c01f8049016e082c04e8065084200d40b38837107e2104421884d110222ac02183ed07de0184027811b12fe146c02f941b3026031c41388e90402015a027c3ef0a32043c95f8073036e3a948bb8e268087027402a8043021e631495f802f1d3d010e0b38837006a082c04e811b12fe6314021805100be05a4027405f842a180201fc005001200fc024d0131dda0ac4728811b1b8100fe0298009009200fa029c62d0056034c031404981f600240248d29198e0ab42eb4049819a030405f804900a6526c6a58d7702360ac46964053937212dc04d805e8093433479f8ead0562046c6fb403fa18e18441568f3680770024002869f01da00ec1c5869f01da02a40558023010900ee1b4869f00d60a540aa85dd029100bea4b90b302aa0e8a002c009000a0afc0a4400580120014865858501f603ac08686250d261a3c01d4005801200bc07d80eb021a1894349868f000a00ee0088341053e082416490d1042900be985800680170284acf40098f2a1e443cb803b001203640054009805e0024099862b01a6027c01283b480131e443ca8009005e00ec01f898100921e5c07980b300a6033404d807900da04fa03cc011110a0164184824c80db04f41558f371e7e02b479e4049a39e03cc14e8052807f00443ca87910f2e1d94ac4803f0092))) (q (q (ReplayFast.packedGroup 4 0xda4002801a80170d1c001c0110016000c3da85af01420d043e7801511fd002e00580038006026c03b400b801604cc0e180028017002c2e6800f02c60034008400f8022002c2e680670039003601380a11d55002e00581af0007000c237400b802217340139307115e222c033800b07d211ec09381c28017046c09185cd004e561c005800d0386049c05a80b31b790036008877101fa078c295400b80224c1c45780670eb2002a004c1550261000e0088003001200340a783952b2a23dc0d6812a801b0044001801700ee169c00993af23a214841ca980b09290026008800300c20024281800d00ee54c49e38395115a03fc8f5931f03b9003600880090a0600343b0800e801309842888023004201dc2e2856b2256003401d815100120f72010c023004203940738261000654c400983950a4203d49c580b08047125401480110006077448391c900420394073826115de583c04b40218b72000c097810301fe0e54a988077225605ecabd40138022169c22e80da801b008401185208007004400680a10b5e000c24a801310c60e52009c00d03de033c012400384c203e43ba80030076085c0c581f300fa0f740b6815b061500361308013001a1252009c013019e00a60148394802b485c983401382a600443e98027020a03c401280130176) (ReplayFast.packedGroup 2 0x400b8af8801b000c00880090142002c003801900c208443d9400980060044050800b000e132400680d3015e0024328811d02e60502004c00300220014050800b000e003404f869101a600240a584c7014e05541b480af099200640c0801b00ca1d6406593770241003600880a10016001c312862b02aa)) (q (ReplayFast.packedGroup 1 0x2bc002800b042245a2002c00b0006038405787348003000c00880a10016001c00c800d049600040b7810c8003000c006824b000a0024005801f00d2) (ReplayFast.packedGroup 0 0x440308011000600040508347000d000600180010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41425 : (runProg 6 (evenMask 217) (s41425,get4 s41425 0) p41425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h62 h64 h70 h76 h78 h82 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3297 124),Z7676,(R u1 Z3 1)⟩,⟨(R Z1119 u6 6),(R (R Z4991 u12 12) u76 76),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1776,(R Z6342 u82 82),Z1776,Z1776⟩,⟨(R u113 Z2514 113),(R (R Z7296 u16 16) u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,Z7791,(R u1 Z206 1)⟩,⟨(R Z1301 u90 90),Z5260,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1970,Z6690,Z1970,Z1970⟩,⟨Z2677,(R (R Z7369 u16 16) u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3879,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5499,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2092,(R Z6847 u64 64),Z2092,Z2092⟩,⟨Z2847,(R Z7447 u82 82),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z981 87),Z4472,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1609 87),Z5982,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2310 45),(R Z7177 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3079 124),Z7569,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,Z7699,(R u65 Z30 65)⟩,⟨(R u87 Z1180 87),(R (R Z5011 u12 12) u76 76),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1837,(R Z6448 u64 64),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z7314 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3719,(R Z7814 u64 64),(R u70 Z292 70)⟩,⟨(R u26 Z1319 26),Z5303,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2006,(R Z6770 u16 16),Z2006,Z2006⟩,⟨(R u62 Z2736 62),(R Z7388 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R Z4074 u12 12) u76 76),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1505,Z5713,Z1505,Z1505⟩,⟨Z2178,Z6874,Z2178,Z2178⟩,⟨Z2874,(R Z7466 u82 82),Z2874,Z2874⟩⟩,⟨⟨Z1002,Z4562,Z1002,Z1002⟩,⟨(R Z1646 u16 16),Z6200,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2327 109),(R Z7198 u82 82),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3099 124),Z7600,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7738,(R u65 Z70 65)⟩,⟨(R u87 Z1196 87),(R (R Z5031 u12 12) u76 76),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1877,Z6536,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z7333 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3793,Z7843,(R u8 Z360 8)⟩,⟨Z1371,Z5383,Z1371,Z1371⟩,⟨Z2044,(R Z6788 u82 82),Z2044,Z2044⟩,⟨(R Z2782 u126 126),(R Z7408 u82 82),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z758,(R (R Z4106 u12 12) u76 76),Z758,Z758⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5763,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u43 Z2224 43),(R Z7066 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2890,(R (R Z7488 u64 64) u82 82),Z2890,Z2890⟩⟩,⟨⟨Z1034,(R (R Z4922 u12 12) u76 76),Z1034,Z1034⟩,⟨Z1662,(R Z6258 u16 16),Z1662,Z1662⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7237 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3150 109),Z7627,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7772,(R u65 Z130 65)⟩,⟨(R u87 Z1228 87),Z5200,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 Z1899 45),Z6610,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2659 124),(R (R Z7352 u16 16) u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u26 Z479 26),Z3827,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1400,Z5414,Z1400,Z1400⟩,⟨Z2063,Z6813,Z2063,Z2063⟩,⟨Z2819,(R Z7427 u82 82),Z2819,Z2819⟩⟩,⟨⟨(R u26 Z894 26),Z4240,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1579,Z5806,Z1579,Z1579⟩,⟨(R u107 Z2241 107),Z7141,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7533,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z1076,(R (R Z4944 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6300 u82 82),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,Z7261,Z2481,Z2481⟩,⟨Z3238,Z7655,Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3309 124),(R Z7681 u64 64),(R u1 Z18 1)⟩,⟨Z1130,(R (R Z4995 u12 12) u76 76),Z1130,Z1130⟩,⟨Z1781,Z6354,Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R (R Z7300 u16 16) u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3671,(R Z7796 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1306,Z5269,Z1306,Z1306⟩,⟨(R u70 Z1976 70),(R Z6732 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2694 49),(R Z7374 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3883,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1471,Z5655,Z1471,Z1471⟩,⟨(R Z2100 u72 72),Z6851,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2856,(R Z7451 u82 82),Z2856,Z2856⟩⟩,⟨⟨Z990,Z4512,Z990,Z990⟩,⟨(R u87 Z1613 87),Z5996,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2314 109),(R Z7182 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3085 124),Z7574,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7708,Z35⟩,⟨(R u87 Z1184 87),(R (R Z5015 u12 12) u76 76),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1853,Z6466,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7320 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3739,Z7823,(R u8 Z304 8)⟩,⟨(R u26 Z1323 26),Z5358,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2021,(R Z6775 u16 16),Z2021,Z2021⟩,⟨Z2750,(R Z7393 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4080 u12 12) u76 76),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1510,Z5725,Z1510,Z1510⟩,⟨Z2202,(R Z6883 u64 64),Z2202,Z2202⟩,⟨Z2878,(R (R Z7473 u64 64) u82 82),Z2878,Z2878⟩⟩,⟨⟨Z1006,Z4588,Z1006,Z1006⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6234 u16 16) u82 82),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7215,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3103 124),(R Z7604 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7754,(R u1 Z91 1)⟩,⟨(R u87 Z1200 87),(R (R Z5037 u12 12) u76 76),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1881,Z6578,Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R Z7338 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z3800,(R Z7850 u64 64),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1387,Z5389,Z1387,Z1387⟩,⟨Z2049,Z6793,Z2049,Z2049⟩,⟨(R Z2786 u126 126),(R Z7413 u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z775,(R (R Z4120 u12 12) u76 76),Z775,Z775⟩,⟨(R u62 Z1534 62),Z5769,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2228 107),(R Z7078 u82 82),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,(R Z7500 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R Z1038 u82 82),(R (R Z4928 u12 12) u76 76),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1666,(R Z6270 u16 16),Z1666,Z1666⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7242,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7634,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3591,Z7777,(R u8 Z154 8)⟩,⟨(R u87 Z1234 87),Z5204,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 Z1931 109),(R Z6628 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2663 124),(R Z7357 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3832,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1409,Z5455,Z1409,Z1409⟩,⟨(R u8 Z2067 8),Z6820,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2823 87),(R Z7431 u82 82),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z936,Z4282,Z936,Z936⟩,⟨Z1588,Z5819,Z1588,Z1588⟩,⟨(R u43 Z2247 43),(R Z7151 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R Z7538 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z1093,(R (R Z4948 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1731,(R Z6308 u82 82),Z1731,Z1731⟩,⟨Z2485,(R Z7271 u64 64),Z2485,Z2485⟩,⟨Z3246,(R Z7659 u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R Z7686 u64 64),(R u65 Z22 65)⟩,⟨(R u70 Z1137 70),(R (R Z5001 u12 12) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u43 Z1801 43),Z6384,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R (R Z7304 u16 16) u82 82),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7804,(R u65 Z233 65)⟩,⟨(R u26 Z1311 26),Z5276,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u70 Z1984 70),Z6755,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2713 113),(R Z7379 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4053 u12 12) u76 76),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1493,Z5666,Z1493,Z1493⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6855 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7455 u82 82),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z994,Z4530,Z994,Z994⟩,⟨Z1617,(R Z6170 u16 16),Z1617,Z1617⟩,⟨(R u109 Z2319 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3091 124),Z7584,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z7728,(R u1 Z43 1)⟩,⟨(R u87 Z1188 87),(R (R Z5021 u12 12) u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1866,Z6476,Z1866,Z1866⟩,⟨(R Z2574 u82 82),(R Z7324 u16 16),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨Z341,Z3760,Z7833,Z341⟩,⟨(R u26 Z1327 26),Z5373,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2026,(R Z6779 u82 82),Z2026,Z2026⟩,⟨Z2763,(R Z7398 u82 82),Z2763,Z2763⟩⟩,⟨⟨Z724,(R (R Z4088 u12 12) u76 76),Z724,Z724⟩,⟨Z1516,Z5737,Z1516,Z1516⟩,⟨(R u43 Z2212 43),(R Z7055 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2882,(R (R Z7478 u64 64) u82 82),Z2882,Z2882⟩⟩,⟨⟨Z1020,Z4648,Z1020,Z1020⟩,⟨Z1654,(R Z6242 u16 16),Z1654,Z1654⟩,⟨(R u109 Z2356 109),Z7225,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7613,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R Z7762 u64 64),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),(R (R Z5043 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1885,Z6586,Z1885,Z1885⟩,⟨Z2628,(R (R Z7342 u16 16) u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,Z5396,Z1391,Z1391⟩,⟨(R u8 Z2053 8),Z6798,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2808,(R Z7418 u82 82),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z819 78),Z4206,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u78 Z1553 78),Z5778,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2233 107),Z7103,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),Z7504,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1050,(R (R Z4932 u12 12) u76 76),Z1050,Z1050⟩,⟨Z1670,(R Z6280 u16 16),Z1670,Z1670⟩,⟨(R Z2457 u16 16),Z7248,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7643,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨Z183,Z3615,Z7782,Z183⟩,⟨Z1245,Z5213,Z1245,Z1245⟩,⟨Z1949,Z6658,Z1949,Z1949⟩,⟨Z2667,(R (R Z7361 u16 16) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u107 Z554 107),Z3861,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,Z5473,Z1413,Z1413⟩,⟨Z2077,Z6824,Z2077,Z2077⟩,⟨(R u87 Z2832 87),(R Z7435 u82 82),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z960,Z4324,Z960,Z960⟩,⟨Z1601,Z5838,Z1601,Z1601⟩,⟨(R u107 Z2273 107),(R Z7162 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7552,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z1099,(R (R Z4956 u12 12) u76 76),Z1099,Z1099⟩,⟨Z1756,(R Z6316 u82 82),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7286 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3255,(R Z7666 u64 64),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,Z7693,(R u65 Z26 65)⟩,⟨(R u87 Z1176 87),(R (R Z5005 u12 12) u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u107 Z1827 107),Z6416,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R Z7309 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3712,Z7808,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1315 26),Z5288,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u70 Z1988 70),(R Z6766 u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2720 113),(R Z7384 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4058 u12 12) u76 76),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1499,Z5708,Z1499,Z1499⟩,⟨Z2155,Z6859,Z2155,Z2155⟩,⟨Z2869,(R Z7459 u82 82),Z2869,Z2869⟩⟩,⟨⟨Z998,Z4540,Z998,Z998⟩,⟨Z1626,Z6182,Z1626,Z1626⟩,⟨(R u109 Z2323 109),(R Z7192 u82 82),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3095 124),Z7595,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z7734,(R u65 Z63 65)⟩,⟨(R u87 Z1192 87),(R (R Z5025 u12 12) u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1873,(R Z6490 u64 64),Z1873,Z1873⟩,⟨(R u49 Z2590 49),(R Z7329 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3764,Z7838,(R u87 Z345 87)⟩,⟨Z1362,Z5377,Z1362,Z1362⟩,⟨Z2034,(R Z6784 u82 82),Z2034,Z2034⟩,⟨Z2773,(R Z7403 u82 82),Z2773,Z2773⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4100 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1520 26),Z5754,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2218 43),(R Z7059 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2886,(R Z7483 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z1024,Z4708,Z1024,Z1024⟩,⟨Z1658,(R Z6250 u16 16),Z1658,Z1658⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7229,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3121 45),Z7620,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,(R Z7768 u64 64),(R u65 Z125 65)⟩,⟨Z1219,(R (R Z5053 u12 12) u76 76),Z1219,Z1219⟩,⟨Z1889,(R Z6598 u64 64),Z1889,Z1889⟩,⟨Z2651,(R Z7347 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z449 65),Z3821,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z5402,Z1395,Z1395⟩,⟨(R u8 Z2058 8),(R Z6805 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2812 u23 23),(R Z7423 u82 82),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4216,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,Z5791,Z1573,Z1573⟩,⟨(R u107 Z2237 107),Z7128,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,Z7522,Z2946,Z2946⟩⟩,⟨⟨(R Z1068 u23 23),(R (R Z4940 u12 12) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1674,(R (R Z6290 u16 16) u64 64),Z1674,Z1674⟩,⟨Z2475,(R Z7256 u64 64),Z2475,Z2475⟩,⟨(R Z3234 u64 64),(R Z7651 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3620,(R Z7786 u64 64),(R Z191 u76 76)⟩,⟨Z1292,Z5249,Z1292,Z1292⟩,⟨(R Z1965 u6 6),Z6674,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u124 Z2671 124),(R Z7365 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z559 u76 76),Z3874,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u26 Z1424 26),Z5481,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2083,Z6830,Z2083,Z2083⟩,⟨Z2841,(R Z7442 u82 82),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z969 87),Z4352,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1605,(R Z5966 u16 16),Z1605,Z1605⟩,⟨(R u45 Z2300 45),(R (R Z7173 u16 16) u82 82),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),(R Z7560 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1106,(R (R Z4960 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1771,(R Z6330 u82 82),Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z7292 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3262,(R Z7672 u64 64),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3298,(R Z7677 u64 64),(R u1 Z4 1)⟩,⟨(R u70 Z1124 70),(R (R Z4992 u12 12) u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1778,(R Z6344 u82 82),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R (R Z7297 u16 16) u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3641,Z7792,(R u1 Z211 1)⟩,⟨(R Z1302 u90 90),Z5261,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1972,(R Z6698 u64 64),Z1972,Z1972⟩,⟨Z2681,(R Z7371 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3880,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,Z5505,Z1466,Z1466⟩,⟨(R Z2097 u72 72),Z6848,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2850,(R Z7448 u82 82),Z2850,Z2850⟩⟩,⟨⟨Z982,Z4476,Z982,Z982⟩,⟨Z1610,Z5984,Z1610,Z1610⟩,⟨(R u45 Z2311 45),(R Z7178 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3080 124),Z7571,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,Z7701,(R u65 Z31 65)⟩,⟨(R u87 Z1181 87),(R (R Z5012 u12 12) u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1838,Z6456,Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R Z7315 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3733,(R Z7816 u64 64),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1320 26),Z5309,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2017,(R Z6771 u16 16),Z2017,Z2017⟩,⟨(R u62 Z2745 62),(R Z7389 u16 16),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z4076 u12 12) u76 76),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1506,Z5716,Z1506,Z1506⟩,⟨Z2195,Z6875,Z2195,Z2195⟩,⟨Z2875,(R (R Z7467 u64 64) u82 82),Z2875,Z2875⟩⟩,⟨⟨Z1003,Z4570,Z1003,Z1003⟩,⟨(R Z1647 u64 64),(R Z6230 u64 64),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2328 109),(R Z7200 u82 82),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3100 124),Z7601,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7739,Z88⟩,⟨(R u87 Z1197 87),(R (R Z5032 u12 12) u76 76),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1878,Z6552,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z7334 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3794,(R Z7845 u64 64),(R u8 Z363 8)⟩,⟨Z1377,Z5384,Z1377,Z1377⟩,⟨Z2046,(R Z6789 u82 82),Z2046,Z2046⟩,⟨Z2783,(R (R Z7410 u64 64) u82 82),Z2783,Z2783⟩⟩,⟨⟨Z772,(R (R Z4107 u12 12) u76 76),Z772,Z772⟩,⟨(R u62 Z1528 62),Z5764,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u43 Z2225 43),(R (R Z7067 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2891,Z7489,Z2891,Z2891⟩⟩,⟨⟨Z1035,(R (R Z4925 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1663,(R Z6260 u16 16),Z1663,Z1663⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7238,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7629 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z7774,Z139⟩,⟨(R u87 Z1229 87),Z5201,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 Z1918 109),Z6614,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,(R Z7353 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3829,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1401,Z5443,Z1401,Z1401⟩,⟨(R u8 Z2064 8),Z6814,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2820 87),(R Z7428 u82 82),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z895,Z4252,Z895,Z895⟩,⟨Z1582,Z5807,Z1582,Z1582⟩,⟨Z2242,Z7142,Z2242,Z2242⟩,⟨(R u124 Z2975 124),Z7534,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z1077,(R (R Z4945 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6302 u82 82),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2482,Z7263,Z2482,Z2482⟩,⟨Z3239,Z7656,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3314 u126 126),Z7682,(R u65 Z19 65)⟩,⟨(R u70 Z1131 70),(R (R Z4996 u12 12) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1782,Z6356,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R (R Z7301 u16 16) u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3672,Z7797,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1308 26),Z5270,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u70 Z1979 70),Z6739,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u49 Z2700 49),(R Z7375 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3884,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5656,Z1477,Z1477⟩,⟨(R Z2101 u72 72),Z6852,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2859,(R (R Z7452 u64 64) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z991,Z4516,Z991,Z991⟩,⟨Z1614,Z6010,Z1614,Z1614⟩,⟨(R u109 Z2315 109),(R Z7184 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z7575,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z7710,(R u1 Z37 1)⟩,⟨(R u87 Z1185 87),(R (R Z5016 u12 12) u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1856,Z6470,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z7321 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3756,Z7825,(R u8 Z305 8)⟩,⟨(R u26 Z1324 26),Z5363,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2022,(R Z6776 u16 16),Z2022,Z2022⟩,⟨(R u62 Z2751 62),(R (R Z7394 u16 16) u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4082 u12 12) u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1513,Z5727,Z1513,Z1513⟩,⟨Z2203,(R Z7037 u16 16),Z2203,Z2203⟩,⟨Z2879,(R Z7474 u82 82),Z2879,Z2879⟩⟩,⟨⟨Z1007,Z4630,Z1007,Z1007⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6235 u16 16) u82 82),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z7217,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3104 124),Z7608,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7755,(R u1 Z92 1)⟩,⟨Z1201,(R (R Z5038 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1882,Z6580,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z7339 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3810,(R Z7851 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1388,Z5390,Z1388,Z1388⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,⟨Z2787,(R Z7414 u82 82),Z2787,Z2787⟩⟩,⟨⟨Z776,Z4190,Z776,Z776⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5770,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u107 Z2229 107),(R (R Z7081 u64 64) u82 82),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),Z7501,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z1039 u82 82),(R (R Z4929 u12 12) u76 76),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1667,(R Z6272 u16 16),Z1667,Z1667⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7244,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7639,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3595,Z7778,(R u8 Z160 8)⟩,⟨(R u87 Z1236 87),Z5207,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1939,Z6630,Z1939,Z1939⟩,⟨Z2664,(R Z7358 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨Z1410,Z5456,Z1410,Z1410⟩,⟨(R u8 Z2068 8),Z6821,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2828 87),(R Z7432 u82 82),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z957 u23 23),Z4286,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1591,Z5828,Z1591,Z1591⟩,⟨(R u107 Z2269 107),(R Z7157 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3011 43),Z7541,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1095,(R (R Z4951 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1742,(R Z6310 u82 82),Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z7278,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3248,Z7662,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R Z7687 u64 64),(R u65 Z23 65)⟩,⟨(R u70 Z1141 70),(R (R Z5002 u12 12) u76 76),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u107 Z1815 107),Z6404,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R (R Z7305 u16 16) u82 82),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,Z7805,(R u65 Z237 65)⟩,⟨(R u26 Z1312 26),Z5281,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u70 Z1985 70),Z6758,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2714 113),(R Z7380 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4054 u12 12) u76 76),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1494,Z5671,Z1494,Z1494⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6856,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7456 u82 82),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z995,Z4534,Z995,Z995⟩,⟨(R u87 Z1618 87),(R Z6172 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2320 109),(R Z7189 u82 82),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3092 124),(R Z7587 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R Z7729 u64 64),(R u1 Z44 1)⟩,⟨(R u87 Z1189 87),(R (R Z5022 u12 12) u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1867,Z6478,Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z7326 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3761,Z7834,(R u87 Z342 87)⟩,⟨(R u26 Z1330 26),Z5374,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2028,(R Z6780 u82 82),Z2028,Z2028⟩,⟨Z2764,(R Z7399 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4090 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1517,Z5743,Z1517,Z1517⟩,⟨(R u43 Z2213 43),(R Z7056 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,(R Z7479 u82 82),Z2883,Z2883⟩⟩,⟨⟨Z1021,Z4670,Z1021,Z1021⟩,⟨Z1655,(R Z6244 u16 16),Z1655,Z1655⟩,⟨(R u109 Z2357 109),(R Z7226 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7617 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,Z7764,(R u65 Z116 65)⟩,⟨Z1216,(R (R Z5046 u12 12) u76 76),Z1216,Z1216⟩,⟨Z1886,Z6588,Z1886,Z1886⟩,⟨Z2647,(R Z7343 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5397,Z1392,Z1392⟩,⟨Z2054,Z6801,Z2054,Z2054⟩,⟨(R Z2809 u23 23),(R Z7419 u82 82),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4208,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u78 Z1559 78),Z5779,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2234 107),(R Z7106 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),Z7506,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z4933 u12 12) u76 76),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1671,(R Z6282 u16 16),Z1671,Z1671⟩,⟨(R (R Z2458 u16 16) u64 64),Z7251,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,Z7646,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3617,Z7783,(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1253 u72 72),Z5214,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1955,Z6662,Z1955,Z1955⟩,⟨(R u124 Z2668 124),(R Z7362 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u107 Z556 107),Z3866,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1414 26),Z5474,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2078,Z6825,Z2078,Z2078⟩,⟨(R u87 Z2833 87),(R Z7436 u82 82),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z962 u23 23),Z4336,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1602,Z5843,Z1602,Z1602⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7166 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7556 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z1100,(R (R Z4957 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1768,(R Z6320 u82 82),Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z7288,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3258,Z7667,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,Z7695,(R u65 Z27 65)⟩,⟨(R u87 Z1177 87),(R (R Z5006 u12 12) u76 76),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z1828 107),Z6434,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7310 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z283 70),Z3713,Z7809,(R u70 Z283 70)⟩,⟨(R u26 Z1316 26),Z5291,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u70 Z1989 70),(R Z6767 u16 16),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2725 113),(R Z7385 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4060 u12 12) u76 76),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1500,Z5709,Z1500,Z1500⟩,⟨Z2175,(R Z6862 u64 64),Z2175,Z2175⟩,⟨Z2870,(R (R Z7460 u64 64) u82 82),Z2870,Z2870⟩⟩,⟨⟨Z999,Z4550,Z999,Z999⟩,⟨Z1627,Z6190,Z1627,Z1627⟩,⟨(R u109 Z2324 109),(R Z7193 u82 82),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3096 124),Z7597,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7735,(R u65 Z65 65)⟩,⟨(R u87 Z1193 87),(R (R Z5028 u12 12) u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1874,(R Z6492 u64 64),Z1874,Z1874⟩,⟨(R u49 Z2591 49),(R Z7330 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3765,(R Z7839 u64 64),(R u87 Z346 87)⟩,⟨Z1365,Z5378,Z1365,Z1365⟩,⟨Z2035,(R Z6785 u82 82),Z2035,Z2035⟩,⟨Z2776,(R Z7405 u82 82),Z2776,Z2776⟩⟩,⟨⟨Z750,(R (R Z4102 u12 12) u76 76),Z750,Z750⟩,⟨Z1521,Z5756,Z1521,Z1521⟩,⟨(R u43 Z2221 43),(R Z7060 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2887,(R Z7484 u82 82),Z2887,Z2887⟩⟩,⟨⟨Z1025,Z4718,Z1025,Z1025⟩,⟨Z1659,(R Z6252 u16 16),Z1659,Z1659⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7232,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3143 109),(R Z7622 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,Z7769,(R u65 Z126 65)⟩,⟨(R u8 Z1220 8),Z5197,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1890,(R Z6599 u64 64),Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R Z7348 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨Z1397,Z5403,Z1397,Z1397⟩,⟨(R u8 Z2059 8),Z6809,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2815,(R Z7424 u82 82),Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4224,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,Z5792,Z1575,Z1575⟩,⟨(R u107 Z2238 107),Z7138,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z2952 62),Z7525,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u87 Z1070 87),(R (R Z4941 u12 12) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1675,(R (R Z6292 u16 16) u64 64),Z1675,Z1675⟩,⟨Z2478,Z7257,Z2478,Z2478⟩,⟨(R Z3235 u64 64),Z7652,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3632,Z7787,(R (R Z192 u72 72) u76 76)⟩,⟨Z1293,Z5257,Z1293,Z1293⟩,⟨(R Z1966 u6 6),Z6678,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u124 Z2672 124),(R Z7366 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨(R u124 Z1446 124),Z5483,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2086,Z6839,Z2086,Z2086⟩,⟨Z2843,(R (R Z7443 u64 64) u82 82),Z2843,Z2843⟩⟩,⟨⟨Z970,Z4356,Z970,Z970⟩,⟨(R u87 Z1606 87),(R Z5970 u82 82),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2301 45),(R Z7174 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),(R Z7563 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1108,(R (R Z4961 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1772,(R Z6332 u82 82),Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R Z7293 u16 16) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,Z7673,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3307 124),Z7678,(R u1 Z8 1)⟩,⟨Z1125,(R (R Z4993 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1779,(R (R Z6346 u64 64) u82 82),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R (R Z7298 u16 16) u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3652,(R Z7793 u64 64),(R u1 Z213 1)⟩,⟨(R Z1304 u90 90),Z5264,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u70 Z1973 70),(R Z6700 u64 64),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2682 49),(R Z7372 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3881,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1467,Z5653,Z1467,Z1467⟩,⟨(R Z2098 u72 72),Z6849,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,(R Z7449 u82 82),Z2852,Z2852⟩⟩,⟨⟨Z986,Z4484,Z986,Z986⟩,⟨Z1611,Z5992,Z1611,Z1611⟩,⟨(R u45 Z2312 45),(R Z7179 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3082 124),Z7572,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,Z7703,(R u65 Z32 65)⟩,⟨(R u87 Z1182 87),(R (R Z5013 u12 12) u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1849,Z6458,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7316 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3735,(R Z7817 u64 64),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1321 26),Z5353,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2018,(R Z6773 u16 16),Z2018,Z2018⟩,⟨(R u62 Z2748 62),(R (R Z7391 u16 16) u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4077 u12 12) u76 76),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1507,Z5719,Z1507,Z1507⟩,⟨Z2197,(R Z6877 u64 64),Z2197,Z2197⟩,⟨Z2876,(R Z7468 u82 82),Z2876,Z2876⟩⟩,⟨⟨Z1004,Z4572,Z1004,Z1004⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6232 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),(R (R Z7201 u64 64) u82 82),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3101 124),Z7602,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R Z7740 u64 64),(R u1 Z89 1)⟩,⟨(R u87 Z1198 87),(R (R Z5035 u12 12) u76 76),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1879,Z6572,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R Z7335 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3795,(R Z7847 u64 64),(R u8 Z372 8)⟩,⟨Z1378,Z5385,Z1378,Z1378⟩,⟨Z2047,(R Z6790 u82 82),Z2047,Z2047⟩,⟨(R Z2784 u126 126),(R Z7411 u82 82),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z773,(R (R Z4108 u12 12) u76 76),Z773,Z773⟩,⟨(R u26 Z1530 26),Z5767,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2226 107),(R Z7069 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2892,Z7492,Z2892,Z2892⟩⟩,⟨⟨(R Z1036 u82 82),(R (R Z4926 u12 12) u76 76),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1664,(R Z6264 u16 16),Z1664,Z1664⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7239,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3153 u126 126),(R Z7632 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R Z7775 u64 64),Z141⟩,⟨(R u87 Z1231 87),Z5202,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z1924 109),Z6618,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2661,(R Z7354 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z492 78),Z3830,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨(R u8 Z2065 8),(R Z6817 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2821,(R Z7429 u82 82),Z2821,Z2821⟩⟩,⟨⟨(R u26 Z901 26),Z4266,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1584,Z5810,Z1584,Z1584⟩,⟨(R u43 Z2243 43),(R Z7144 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),Z7535,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u87 Z1082 87),(R (R Z4946 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6304 u82 82),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,(R Z7264 u64 64),Z2483,Z2483⟩,⟨Z3241,Z7657,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z7683,(R u65 Z20 65)⟩,⟨(R u70 Z1135 70),(R (R Z4997 u12 12) u76 76),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1784,Z6366,Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R (R Z7302 u16 16) u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3675,Z7798,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1309 26),Z5271,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z1981,(R Z6747 u64 64),Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3885,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1480,Z5657,Z1480,Z1480⟩,⟨Z2102,Z6853,Z2102,Z2102⟩,⟨(R Z2861 u64 64),(R Z7453 u82 82),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z992,Z4520,Z992,Z992⟩,⟨(R u87 Z1615 87),Z6012,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2316 109),(R Z7185 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3089 124),(R Z7577 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z7711 u64 64),(R u1 Z38 1)⟩,⟨(R u87 Z1186 87),(R (R Z5017 u12 12) u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1862,Z6472,Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z7322 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3758,(R Z7829 u64 64),(R u8 Z309 8)⟩,⟨(R u26 Z1325 26),Z5369,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2023,(R Z6777 u16 16),Z2023,Z2023⟩,⟨(R u62 Z2754 62),(R (R Z7396 u16 16) u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4084 u12 12) u76 76),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1514,Z5731,Z1514,Z1514⟩,⟨Z2204,(R Z7052 u64 64),Z2204,Z2204⟩,⟨Z2880,(R Z7475 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z1008,Z4632,Z1008,Z1008⟩,⟨Z1652,(R (R Z6236 u16 16) u82 82),Z1652,Z1652⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7218,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3105,(R Z7611 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R Z7758 u64 64),(R u1 Z100 1)⟩,⟨Z1212,(R (R Z5041 u12 12) u76 76),Z1212,Z1212⟩,⟨Z1883,Z6582,Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z7340 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z3811,(R Z7852 u64 64),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1389,Z5392,Z1389,Z1389⟩,⟨Z2051,Z6796,Z2051,Z2051⟩,⟨Z2792,(R Z7415 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u78 Z806 78),Z4194,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1547,Z5773,Z1547,Z1547⟩,⟨(R u107 Z2230 107),Z7086,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),Z7502,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z1041 u82 82),(R (R Z4930 u12 12) u76 76),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1668,(R Z6274 u16 16),Z1668,Z1668⟩,⟨Z2435,Z7246,Z2435,Z2435⟩,⟨(R (R u62 Z3181 62) u64 64),Z7641,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3613,Z7779,(R Z165 u12 12)⟩,⟨Z1240,Z5210,Z1240,Z1240⟩,⟨Z1943,(R Z6650 u64 64),Z1943,Z1943⟩,⟨(R u124 Z2665 124),(R Z7359 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u43 Z531 43),Z3837,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1411,Z5460,Z1411,Z1411⟩,⟨(R u8 Z2069 8),Z6822,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2829 87),(R (R Z7433 u64 64) u82 82),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z958 u23 23),Z4294,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1599,Z5831,Z1599,Z1599⟩,⟨(R u107 Z2270 107),Z7159,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3018 43),Z7542,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1096,(R (R Z4954 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1754,(R Z6312 u82 82),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z7279,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3250,Z7663,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,Z7688,(R u65 Z24 65)⟩,⟨(R Z1143 u82 82),(R (R Z5003 u12 12) u76 76),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u107 Z1818 107),Z6410,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R (R (R Z7306 u16 16) u64 64) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,Z7806,(R u65 Z239 65)⟩,⟨(R u26 Z1313 26),Z5284,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z1986,(R (R Z6764 u16 16) u82 82),Z1986,Z1986⟩,⟨(R u113 Z2718 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4055 u12 12) u76 76),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1496,Z5680,Z1496,Z1496⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6857,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R Z7457 u82 82),Z2867,Z2867⟩⟩,⟨⟨Z996,Z4536,Z996,Z996⟩,⟨Z1621,(R Z6174 u82 82),Z1621,Z1621⟩,⟨(R u109 Z2321 109),(R Z7190 u82 82),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3093 124),Z7588,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z7732 u64 64),(R u1 Z45 1)⟩,⟨(R u87 Z1190 87),(R (R Z5023 u12 12) u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1869,Z6480,Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R Z7327 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3762,(R Z7836 u64 64),(R u87 Z343 87)⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨Z2029,(R Z6781 u82 82),Z2029,Z2029⟩,⟨Z2770,(R Z7401 u82 82),Z2770,Z2770⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4092 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,Z5746,Z1518,Z1518⟩,⟨(R u43 Z2214 43),(R Z7057 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2884,(R Z7480 u82 82),Z2884,Z2884⟩⟩,⟨⟨Z1022,Z4690,Z1022,Z1022⟩,⟨Z1656,(R Z6246 u16 16),Z1656,Z1656⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7227,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7618,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R Z7765 u64 64),(R u65 Z117 65)⟩,⟨(R u8 Z1217 8),(R (R Z5047 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1887,Z6594,Z1887,Z1887⟩,⟨(R Z2649 u60 60),(R Z7344 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5398,Z1393,Z1393⟩,⟨(R u8 Z2056 8),Z6802,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2810 u23 23),(R Z7420 u82 82),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4210,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5785,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2235 107),Z7109,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),Z7507,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z4936 u12 12) u76 76),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1672,(R Z6288 u16 16),Z1672,Z1672⟩,⟨(R (R Z2459 u16 16) u64 64),Z7253,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3229,Z7647,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3618,Z7784,(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z1960,(R Z6670 u64 64),Z1960,Z1960⟩,⟨(R u124 Z2669 124),(R Z7363 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3868,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1415 26),Z5476,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2080,(R Z6828 u64 64),Z2080,Z2080⟩,⟨Z2834,(R Z7438 u82 82),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z967 87),Z4340,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1603 87),Z5846,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7169 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7557,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z1102,(R (R Z4958 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1769,(R Z6326 u82 82),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z7289 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3260,Z7668,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,(R Z7696 u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z1178 87),(R (R Z5007 u12 12) u76 76),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z1830 107),Z6442,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z7311 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3716,(R Z7811 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1317 26),Z5293,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z1990,(R Z6768 u16 16),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z7386 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4062 u12 12) u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1501,Z5710,Z1501,Z1501⟩,⟨Z2176,Z6869,Z2176,Z2176⟩,⟨Z2872,(R Z7463 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z1000,Z4552,Z1000,Z1000⟩,⟨Z1630,Z6196,Z1630,Z1630⟩,⟨(R u109 Z2325 109),(R Z7194 u82 82),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3097 124),Z7598,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3493,Z7736,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z1194 87),(R (R Z5029 u12 12) u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1875,Z6498,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3767,(R Z7841 u64 64),(R Z348 u72 72)⟩,⟨Z1368,Z5381,Z1368,Z1368⟩,⟨Z2038,(R Z6786 u82 82),Z2038,Z2038⟩,⟨Z2779,(R Z7406 u82 82),Z2779,Z2779⟩⟩,⟨⟨Z755,(R (R Z4104 u12 12) u76 76),Z755,Z755⟩,⟨(R u62 Z1523 62),Z5757,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u43 Z2222 43),(R Z7062 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2888,(R (R Z7485 u64 64) u82 82),Z2888,Z2888⟩⟩,⟨⟨Z1032,Z4720,Z1032,Z1032⟩,⟨Z1660,(R Z6254 u16 16),Z1660,Z1660⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7234,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),Z7623,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z7770,(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),Z5198,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 Z1892 45),(R Z6600 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u60 60),(R Z7350 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨Z1398,Z5404,Z1398,Z1398⟩,⟨Z2060,Z6811,Z2060,Z2060⟩,⟨(R u87 Z2817 87),(R Z7425 u82 82),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4230,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,Z5798,Z1576,Z1576⟩,⟨(R u107 Z2239 107),Z7139,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7526,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u87 Z1071 87),(R (R Z4942 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1676,(R Z6296 u82 82),Z1676,Z1676⟩,⟨Z2479,Z7258,Z2479,Z2479⟩,⟨(R Z3236 u64 64),Z7653,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3633,Z7788,(R (R Z193 u72 72) u76 76)⟩,⟨Z1296,Z5258,Z1296,Z1296⟩,⟨(R Z1967 u6 6),(R Z6686 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2673,(R Z7367 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u45 Z634 45),Z3877,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u124 Z1448 124),Z5484,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2087,Z6843,Z2087,Z2087⟩,⟨Z2844,(R Z7444 u82 82),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z979 87),Z4368,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1607 87),(R Z5972 u82 82),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2308 45),(R Z7175 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3044 107),Z7567,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1110,(R (R Z4962 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1773,(R Z6334 u82 82),Z1773,Z1773⟩,⟨(R u113 Z2512 113),(R (R Z7294 u16 16) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3295 124),Z7674,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3308 124),Z7679,(R u1 Z12 1)⟩,⟨(R u70 Z1129 70),(R (R Z4994 u12 12) u76 76),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1780,(R (R Z6348 u64 64) u82 82),Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R (R Z7299 u16 16) u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3654,(R Z7795 u64 64),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1305 u90 90),Z5267,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1975,(R Z6708 u64 64),Z1975,Z1975⟩,⟨(R u49 Z2688 49),(R Z7373 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3882,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1468,Z5654,Z1468,Z1468⟩,⟨(R Z2099 u72 72),Z6850,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,(R Z7450 u82 82),Z2853,Z2853⟩⟩,⟨⟨Z989,Z4510,Z989,Z989⟩,⟨(R u87 Z1612 87),Z5994,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2313 109),(R Z7180 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3083 124),Z7573,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,(R Z7704 u64 64),(R u65 Z34 65)⟩,⟨(R u87 Z1183 87),(R (R Z5014 u12 12) u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1850,Z6460,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3737,(R Z7822 u64 64),Z300⟩,⟨(R u26 Z1322 26),Z5356,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2020,(R Z6774 u16 16),Z2020,Z2020⟩,⟨(R u62 Z2749 62),(R Z7392 u16 16),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4078 u12 12) u76 76),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1509,Z5724,Z1509,Z1509⟩,⟨Z2201,(R Z6880 u64 64),Z2201,Z2201⟩,⟨Z2877,(R Z7469 u82 82),Z2877,Z2877⟩⟩,⟨⟨Z1005,Z4576,Z1005,Z1005⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6233 u16 16) u82 82),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z7209,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3102 124),Z7603,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,Z7742,(R u1 Z90 1)⟩,⟨(R u87 Z1199 87),(R (R Z5036 u12 12) u76 76),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1880,Z6574,Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R Z7337 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3799,(R Z7848 u64 64),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1383,Z5386,Z1383,Z1383⟩,⟨Z2048,(R (R Z6792 u64 64) u82 82),Z2048,Z2048⟩,⟨(R Z2785 u126 126),(R Z7412 u82 82),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z774,(R (R Z4118 u12 12) u76 76),Z774,Z774⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5768,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u107 Z2227 107),(R Z7073 u82 82),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,Z7496,Z2893,Z2893⟩⟩,⟨⟨(R Z1037 u82 82),(R (R Z4927 u12 12) u76 76),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1665,(R Z6266 u16 16),Z1665,Z1665⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7240,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u62 Z3176 62),Z7633,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3589,Z7776,(R u8 Z148 8)⟩,⟨(R u87 Z1232 87),Z5203,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 Z1930 109),Z6624,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2662 124),(R Z7356 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u78 Z503 78),Z3831,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1408,Z5450,Z1408,Z1408⟩,⟨Z2066,Z6819,Z2066,Z2066⟩,⟨(R u87 Z2822 87),(R Z7430 u82 82),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z906,Z4270,Z906,Z906⟩,⟨Z1585,Z5818,Z1585,Z1585⟩,⟨(R u43 Z2244 43),Z7148,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7536,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u87 Z1083 87),(R (R Z4947 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6306 u82 82),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2484,Z7266,Z2484,Z2484⟩,⟨Z3244,Z7658,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R Z7684 u64 64),(R u65 Z21 65)⟩,⟨Z1136,(R (R Z4998 u12 12) u76 76),Z1136,Z1136⟩,⟨(R u43 Z1789 43),Z6378,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R (R Z7303 u16 16) u82 82),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,Z7803,(R u65 Z232 65)⟩,⟨(R u26 Z1310 26),Z5273,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u70 Z1982 70),Z6754,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2712 113),(R Z7377 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3886,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1489,Z5662,Z1489,Z1489⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6854,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7454 u82 82),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z993,Z4524,Z993,Z993⟩,⟨(R u87 Z1616 87),(R Z6026 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2317 109),(R Z7186 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3090 124),Z7579,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R Z7722 u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z1187 87),(R (R Z5020 u12 12) u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1864,Z6474,Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R Z7323 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3759,(R Z7832 u64 64),(R u87 Z340 87)⟩,⟨(R u26 Z1326 26),Z5372,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2025,(R (R Z6778 u16 16) u64 64),Z2025,Z2025⟩,⟨Z2757,(R (R Z7397 u16 16) u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4086 u12 12) u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1515,Z5733,Z1515,Z1515⟩,⟨Z2206,(R (R Z7053 u16 16) u82 82),Z2206,Z2206⟩,⟨Z2881,(R Z7477 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z1009,Z4636,Z1009,Z1009⟩,⟨Z1653,(R Z6238 u16 16),Z1653,Z1653⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7223,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7612,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,Z7759,(R u1 Z104 1)⟩,⟨(R u8 Z1213 8),(R (R Z5042 u12 12) u76 76),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1884,Z6584,Z1884,Z1884⟩,⟨Z2626,(R Z7341 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨Z1390,Z5393,Z1390,Z1390⟩,⟨Z2052,Z6797,Z2052,Z2052⟩,⟨Z2795,(R Z7417 u82 82),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z807 78),Z4196,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u78 Z1548 78),Z5775,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2232 107),Z7098,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),Z7503,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1042,(R (R Z4931 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1669,(R Z6278 u16 16),Z1669,Z1669⟩,⟨(R Z2456 u64 64),(R Z7247 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7642 u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3614,(R Z7781 u64 64),Z177⟩,⟨Z1242,Z5211,Z1242,Z1242⟩,⟨Z1944,Z6654,Z1944,Z1944⟩,⟨Z2666,(R Z7360 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z551 107),Z3854,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,Z5463,Z1412,Z1412⟩,⟨Z2076,Z6823,Z2076,Z2076⟩,⟨(R u87 Z2831 87),(R Z7434 u82 82),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z959 u23 23),Z4310,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1600 87),Z5834,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7160,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7545 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z1097,(R (R Z4955 u12 12) u76 76),Z1097,Z1097⟩,⟨Z1755,(R Z6314 u82 82),Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z7282 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,Z7664,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,Z7691,(R u65 Z25 65)⟩,⟨(R u87 Z1175 87),(R (R Z5004 u12 12) u76 76),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z1819 107),Z6414,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7308 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3708,(R Z7807 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1314 26),Z5287,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u70 Z1987 70),(R Z6765 u16 16),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2719 113),(R Z7383 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4056 u12 12) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1497,Z5682,Z1497,Z1497⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6858,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,(R Z7458 u82 82),Z2868,Z2868⟩⟩,⟨⟨Z997,Z4538,Z997,Z997⟩,⟨Z1625,(R Z6176 u82 82),Z1625,Z1625⟩,⟨(R u109 Z2322 109),(R Z7191 u82 82),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3094 124),Z7593,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3488,Z7733,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1191 87),(R (R Z5024 u12 12) u76 76),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1870,Z6482,Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z7328 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z344,Z3763,Z7837,Z344⟩,⟨Z1361,Z5376,Z1361,Z1361⟩,⟨Z2032,(R Z6783 u82 82),Z2032,Z2032⟩,⟨Z2772,(R Z7402 u82 82),Z2772,Z2772⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4096 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1519,Z5749,Z1519,Z1519⟩,⟨(R u43 Z2216 43),(R Z7058 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2885,(R (R Z7482 u64 64) u82 82),Z2885,Z2885⟩⟩,⟨⟨Z1023,Z4696,Z1023,Z1023⟩,⟨Z1657,(R Z6248 u16 16),Z1657,Z1657⟩,⟨(R u109 Z2360 109),Z7228,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3117 45),Z7619,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7767 u64 64),(R u65 Z118 65)⟩,⟨(R u8 Z1218 8),(R (R Z5050 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1888,(R Z6597 u64 64),Z1888,Z1888⟩,⟨(R Z2650 u60 60),(R Z7345 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3820,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨Z2057,Z6803,Z2057,Z2057⟩,⟨(R Z2811 u23 23),(R (R Z7422 u64 64) u82 82),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4212,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5789,Z1572,Z1572⟩,⟨(R u107 Z2236 107),Z7112,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R Z7511 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z1065 u23 23),(R (R Z4937 u12 12) u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1673,(R (R Z6289 u16 16) u64 64),Z1673,Z1673⟩,⟨(R (R Z2460 u16 16) u64 64),Z7255,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),Z7648,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3619,Z7785,(R Z190 u72 72)⟩,⟨(R u26 Z1255 26),Z5248,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1964,(R Z6672 u64 64),Z1964,Z1964⟩,⟨Z2670,(R Z7364 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z558 107),Z3873,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,Z5477,Z1418,Z1418⟩,⟨Z2081,Z6829,Z2081,Z2081⟩,⟨Z2840,(R Z7440 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z968 87),Z4344,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1604,Z5865,Z1604,Z1604⟩,⟨(R u45 Z2299 45),(R Z7172 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),Z7558,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1104,(R (R Z4959 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1770,(R Z6328 u82 82),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z7291 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3261,Z7669,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3392,Z7697,(R u65 Z29 65)⟩,⟨(R u87 Z1179 87),(R (R Z5008 u12 12) u76 76),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1833,(R Z6446 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7312 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3718,Z7812,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1318 26),Z5297,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z1996,(R Z6769 u16 16),Z1996,Z1996⟩,⟨Z2734,(R (R Z7387 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4064 u12 12) u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1503,Z5711,Z1503,Z1503⟩,⟨Z2177,(R Z6873 u64 64),Z2177,Z2177⟩,⟨Z2873,(R Z7464 u82 82),Z2873,Z2873⟩⟩,⟨⟨Z1001,Z4560,Z1001,Z1001⟩,⟨Z1636,Z6198,Z1636,Z1636⟩,⟨(R u109 Z2326 109),(R Z7196 u82 82),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3098 124),Z7599,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3495,Z7737,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1195 87),(R (R Z5030 u12 12) u76 76),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1876,(R Z6532 u64 64),Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z7332 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3773,(R Z7842 u64 64),(R u8 Z359 8)⟩,⟨Z1369,Z5382,Z1369,Z1369⟩,⟨Z2043,(R Z6787 u82 82),Z2043,Z2043⟩,⟨(R Z2781 u126 126),(R Z7407 u82 82),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z756,(R (R Z4105 u12 12) u76 76),Z756,Z756⟩,⟨(R u26 Z1524 26),Z5761,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2223 43),(R Z7064 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,(R (R Z7487 u64 64) u82 82),Z2889,Z2889⟩⟩,⟨⟨Z1033,(R (R Z4921 u12 12) u76 76),Z1033,Z1033⟩,⟨Z1661,(R Z6256 u16 16),Z1661,Z1661⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7236,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3147 109),(R Z7626 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,Z7771,(R u65 Z128 65)⟩,⟨(R Z1223 u23 23),Z5199,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z1898 45),Z6606,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2654 u60 60),(R Z7351 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u26 Z469 26),Z3826,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1399,Z5408,Z1399,Z1399⟩,⟨(R u8 Z2062 8),Z6812,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2818,(R Z7426 u82 82),Z2818,Z2818⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4238,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,Z5801,Z1578,Z1578⟩,⟨(R u107 Z2240 107),Z7140,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u26 Z2956 26),Z7528,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u87 Z1072 87),(R (R Z4943 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1677,(R Z6298 u82 82),Z1677,Z1677⟩,⟨Z2480,Z7259,Z2480,Z2480⟩,⟨Z3237,Z7654,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z194,Z3635,(R Z7790 u64 64),Z194⟩,⟨Z1299,Z5259,Z1299,Z1299⟩,⟨(R Z1969 u6 6),(R Z6688 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u124 Z2674 124),(R Z7368 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3878,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 Z1457 124),Z5489,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2089,Z6845,Z2089,Z2089⟩,⟨Z2846,(R Z7445 u82 82),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z980 87),Z4470,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1608,Z5976,Z1608,Z1608⟩,⟨(R u45 Z2309 45),(R Z7176 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),Z7568,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1113,(R (R Z4965 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1774,(R Z6336 u82 82),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z7295 u16 16) u82 82),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3296 124),Z7675,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41425 ok41425)
